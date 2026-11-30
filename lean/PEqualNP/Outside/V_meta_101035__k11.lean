import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101035__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffffff0000ff00000000000000ffffffffffff0000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xff00f000a0000000ff00f000a0000000ff00f000a0000000ff00f000a0000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffffffffc0c0c0c0f000f00000000000ffffffffc0c0c0c0f000f00000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffffff0000ff00f00000000000ffffffffffff0000ff00f00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffffc0c0ffffc0c0a0000000a0000000ffffc0c0ffffc0c0a0000000a0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffff0000ff00f000a0000000ffffffffffff0000ff00f000a0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffffc0c0ff00f00000000000ffffffffffffc0c0ff00f00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffc0c0ff00f000a0000000ffffffffffffc0c0ff00f000a0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(16, 80), (24, 56), (24, 88), (32, 96), (40, 56), (40, 104), (48, 56), (48, 112), (64, 80), (64, 96), (72, 88), (72, 104)]
def r1sG : List Nat := [16, 24, 24, 32, 40, 40, 48, 48, 64, 64, 72, 72]
def r2sG : List Nat := [80, 56, 88, 96, 56, 104, 56, 112, 80, 96, 88, 104]
def mpG : Nat := 0xfff
def pool6G : List Nat := [79268591198288, 79337042235488]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808000000000808080800000004040000040400000404000004040002000200020002000200020002000201010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80c7c36f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafa5d7c76fad
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_120 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_120 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_120 roots_120 goal_120 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_120 goal_120 := by
    have h0 : isConstB dom_120 goal_120 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_120

theorem low_120 : Lower dom_120 roots_120 goal_120 5 := S_120.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(12, 44), (13, 29), (13, 45), (21, 29), (24, 56), (25, 29), (25, 57), (28, 29), (28, 60), (36, 44), (37, 45), (40, 44), (40, 56), (41, 45), (41, 57), (48, 56), (49, 57), (52, 60), (53, 61)]
def r1sG : List Nat := [12, 13, 13, 21, 24, 25, 25, 28, 28, 36, 37, 40, 40, 41, 41, 48, 49, 52, 53]
def r2sG : List Nat := [44, 29, 45, 29, 56, 29, 57, 29, 60, 44, 45, 44, 56, 45, 57, 56, 57, 60, 61]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [45136232658988, 45187570936888]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333300000000cccc0000cccc0003300330033003300c0c0c0c0c0c0c0c2222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe00f03f01e7df03c7d646e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ff55fa3f5fffff17d7d64ee
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

namespace S_110
def pairsG : List (Nat × Nat) := [(6, 70), (12, 44), (14, 46), (14, 78), (32, 96), (34, 98), (36, 44), (36, 100), (38, 46), (38, 102), (40, 44), (40, 104), (42, 46), (42, 106), (64, 96), (66, 70), (66, 98), (68, 70), (68, 100), (72, 104), (74, 78), (74, 106), (76, 78), (76, 108)]
def r1sG : List Nat := [6, 12, 14, 14, 32, 34, 36, 36, 38, 38, 40, 40, 42, 42, 64, 66, 66, 68, 68, 72, 74, 74, 76, 76]
def r2sG : List Nat := [70, 44, 46, 78, 96, 98, 44, 100, 46, 102, 44, 104, 46, 106, 96, 70, 98, 70, 100, 104, 78, 106, 78, 108]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [81527308692576, 46240864034860, 81424697548870]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555000000000000555500000000aa000000aa000000aa000000aa0141400001414000014140000141422220000222200002222000022225555000055550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0f83c0ec603cf31b32dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xad7ff6f83d4ed697cf73b32dffeab9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_110 == dom_110) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_110 goal_110 := by
    have h0 : isConstB dom_110 goal_110 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_110

theorem low_110 : Lower dom_110 roots_110 goal_110 6 := S_110.noCircuit

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10101010101010101010101010101010, 40, 44)] (by decide +kernel) (by decide +kernel) low_120

namespace S_95
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (13, 29), (14, 78), (15, 31), (15, 79), (16, 80), (17, 81), (18, 82), (19, 83), (20, 84), (21, 29), (21, 85), (22, 86), (23, 31), (23, 87), (24, 88), (25, 29), (25, 89), (26, 90), (27, 31), (27, 91), (28, 29), (28, 92), (30, 31), (30, 94), (64, 80), (65, 81), (66, 70), (66, 82), (67, 71), (67, 83), (68, 70), (68, 84), (69, 71), (69, 85), (72, 88), (73, 89), (74, 78), (74, 90), (75, 79), (75, 91), (76, 78), (76, 92), (77, 79), (77, 93)]
def r1sG : List Nat := [6, 7, 13, 14, 15, 15, 16, 17, 18, 19, 20, 21, 21, 22, 23, 23, 24, 25, 25, 26, 27, 27, 28, 28, 30, 30, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77]
def r2sG : List Nat := [70, 71, 29, 78, 31, 79, 80, 81, 82, 83, 84, 29, 85, 86, 31, 87, 88, 29, 89, 90, 31, 91, 29, 92, 31, 94, 80, 81, 70, 82, 71, 83, 70, 84, 71, 85, 88, 89, 78, 90, 79, 91, 78, 92, 79, 93]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [82562409907792, 82528251498566, 29752501358621]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x4c1067db
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00aaaaaaaa00000000aaaaaaaaffff000000000000ffff0000f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaa00aa0000000000aa00aa00ffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x266a86
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff003ff003cccb320db6ad800003ffffc0f03c0f03f0fc3c0f338e33bcc8000d800d3ffffc000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ff003ff483cccb325db6adaabaafffffd4f53d4f4bf0fd7c5f338e33bcc8005d920d3ffffeadb7eb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 44), (13, 29), (13, 45), (16, 80), (17, 81), (20, 84), (21, 29), (21, 85), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (28, 29), (28, 60), (28, 92), (32, 96), (33, 97), (36, 44), (36, 100), (37, 45), (37, 101), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (48, 56), (48, 112), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (64, 80), (64, 96), (65, 81), (65, 97), (68, 84), (68, 100), (69, 85), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109)]
def r1sG : List Nat := [12, 13, 13, 16, 17, 20, 21, 21, 24, 24, 25, 25, 25, 28, 28, 28, 32, 33, 36, 36, 37, 37, 40, 40, 40, 41, 41, 41, 48, 48, 49, 49, 52, 52, 53, 53, 64, 64, 65, 65, 68, 68, 69, 69, 72, 72, 73, 73, 76, 76, 77, 77]
def r2sG : List Nat := [44, 29, 45, 80, 81, 84, 29, 85, 56, 88, 29, 57, 89, 29, 60, 92, 96, 97, 44, 100, 45, 101, 44, 56, 104, 45, 57, 105, 56, 112, 57, 113, 60, 116, 61, 117, 80, 96, 81, 97, 84, 100, 85, 101, 88, 104, 89, 105, 92, 108, 93, 109]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [80372414570576, 45411110565932, 84890501271648, 84890720165968, 83683834421584, 45200657168428]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x6f92113d
  | 6, 0 => 0xd61221bdce189fc08b6345507330ab09
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00cf3333333222222223333333322222222cc00cc00cc00cc00cc00cc00cc00cc033333333000000003333333300000000cccc0000cccc0000cccc0000cccc00033003300220022003300330022002200c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333333333330000000000000000
  | 0, 1 => 0x333300003333000033330000333300000000cccccccc00000000ccccccce2222222222222222222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4518a06351890643187066435106
  | 7, 0, 0 => 0x4351806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff03f00f8ccccfffff1cd6ff0000fc0ff070000fffff00000000ff000fff8cc0000fc01c06f0f0f003ce0e7ffff000000000
  | 0, 1 => 0xffff00fff0007ffff00000ffffcccccce321cd6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffaa02b00b8eeeefffff7dd7ff0055fd4ff47aaaafffff49055555ff480fffaee0055fd47d47f0f0f027ce4e7ffffaa92b92b8
  | 0, 1 => 0xaaaa00b7f0005555500000b6facccccce323cd6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x2cb8253b
  | 6, 0 => 0xf476c5d5cfc91526c3e03a50b31c75feb1faa86dab927ca7aa938d87a22344f873bf584e5ee3a7ef328aca9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x116989
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 70), (12, 44), (14, 46), (14, 78), (16, 80), (18, 82), (20, 84), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 96), (34, 98), (36, 44), (36, 100), (38, 46), (38, 102), (40, 44), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (64, 80), (64, 96), (66, 70), (66, 82), (66, 98), (68, 70), (68, 84), (68, 100), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (76, 78), (76, 92), (76, 108)]
def r1sG : List Nat := [6, 12, 14, 14, 16, 18, 20, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 34, 36, 36, 38, 38, 40, 40, 40, 42, 42, 42, 48, 48, 50, 50, 52, 52, 54, 54, 64, 64, 66, 66, 66, 68, 68, 68, 72, 72, 74, 74, 74, 76, 76, 76]
def r2sG : List Nat := [70, 44, 46, 78, 80, 82, 84, 86, 56, 88, 58, 90, 60, 92, 62, 94, 96, 98, 44, 100, 46, 102, 44, 56, 104, 46, 58, 106, 56, 112, 58, 114, 60, 116, 62, 118, 80, 96, 70, 82, 98, 70, 84, 100, 88, 104, 78, 90, 106, 78, 92, 108]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [81476237942864, 46309584037932, 46309615358008, 81493417025606, 83744518463532, 81596294910048, 83683851264592]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x8f080e25
  | 6, 0 => 0xfb022fceade52d5477c76deb777b35666d2b30af4900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab55555554000000015555555400000002a802a802a802a802a802a802a802a8055550000555500005555000055550000aaaaaaaa00000000aa00aa000000000141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0x550055005500550055005500550055aaaaaaaa88888888aaaaaaaa8888888800000001555555540000000155555556a802a80000000002a802a800000000055555555555555555500550055005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x6421c06b6452064521a06649210664821067645216
  | 7, 0, 0 => 0x6452106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffff0000fffff0000ff0000fc0ff0e0000ff000fff0000000fc00000e0e0f003cf0cf1c1ccce32ccadffff000000000
  | 0, 1 => 0xffff03f00f11c1cfffffccadffff00000ffff000000fc00000ffff00fc0ff0e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x556d455069292fffff5506ff0055fd4ff0e4949ff480fff09292fffff5506e4e4f027cf0cf3c3ccce32ccadffffaa92baaf9
  | 0, 1 => 0xffaa02b00f1bebefffffddaf6d6d00000aaf9920055fd45506fffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfe916982
  | 6, 0 => 0xef1d8f74d37497c9d208be0ac9dcc0d1a2731a4e14e06d241007ca6d01993be9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x945a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_110 roots_110 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (12, 44), (13, 29), (13, 45), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 80), (17, 81), (18, 82), (19, 83), (20, 84), (21, 29), (21, 85), (22, 86), (23, 31), (23, 87), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 29), (28, 60), (28, 92), (30, 31), (30, 62), (30, 94), (32, 96), (33, 97), (34, 98), (35, 99), (36, 44), (36, 100), (37, 45), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (64, 80), (64, 96), (65, 81), (65, 97), (66, 70), (66, 82), (66, 98), (67, 71), (67, 83), (67, 99), (68, 70), (68, 84), (68, 100), (69, 71), (69, 85), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109)]
def r1sG : List Nat := [6, 7, 12, 13, 13, 14, 14, 15, 15, 15, 16, 17, 18, 19, 20, 21, 21, 22, 23, 23, 24, 24, 25, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 30, 30, 30, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 76, 76, 76, 77, 77, 77]
def r2sG : List Nat := [70, 71, 44, 29, 45, 46, 78, 31, 47, 79, 80, 81, 82, 83, 84, 29, 85, 86, 31, 87, 56, 88, 29, 57, 89, 58, 90, 31, 59, 91, 29, 60, 92, 31, 62, 94, 96, 97, 98, 99, 44, 100, 45, 101, 46, 102, 47, 103, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 56, 112, 57, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 80, 96, 81, 97, 70, 82, 98, 71, 83, 99, 70, 84, 100, 71, 85, 101, 88, 104, 89, 105, 78, 90, 106, 79, 91, 107, 78, 92, 108, 79, 93, 109]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [82580061315152, 46308794113324, 84890283296352, 84848341835820, 84791497934416, 29751963626781, 82700050190406, 82700101505120, 47408102583352, 82700319612998, 82648512352352, 47396228714552, 84890753851984, 29752501358621, 80371976717904, 47344687933484, 81493164380486, 84778616233304, 84899343654983, 47396258861112, 82700051959904, 84899075215430, 84899124760672, 45200690854444, 82528520921158, 83795068267872, 47396257882168, 84898872116817, 82580064450648, 47344687403052, 47396227010616, 82699848861264, 82648311934048, 82528521707598, 47409147170872, 84779084557341, 47343879403564, 84898875321952]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 22
  | 6 => 565
  | 7 => 2108
  | 8 => 908
  | 9 => 54
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x392e062e
  | 5, 0 => 0xde848d00d6bb271bd5f95793d50a4bc2c7f9fe0cc7574e49c4f9e107bc703ee2b7668172a9f6e4ada7416a49855c69ac820b939d81024fc07826a63b5924d75140deab2d2f4c565825ccc4280e2c897a0b21b6e301b49a85
  | 6, 0 => 0x200214f31f9d7a621f8354b01ea9ec001e9de2261e83de8b1e5c9abf1e2eed261e2e0ecf1d301c361ce6d6421c5b0eaa1b6f17b41b6435cc1b2cb0f7199d222918f71405187a414e1873ced117f6bf5a17e3bfd91728966e17286eb2168247c7161fd93715dd05c814551a971428618a12892e2d12086e6711b7366911b2202f10fda3f110eee7671071c0e00ffae7d80f865a3d0f5f1d460f3ae74f0f23844d0d8d21470c14b7660b098add0af646960a83185e0a455a0e0992e2f2095b2f3f07ec62a40784151d06d42aed06639c350663747905ffcd6d05e319340528fa0b036ae72d02f5ce0502a2890c028d10ef01ba75a7013d80ab010d9dd000139ec2
  | 6, 1 => 0x397079cd390b7d7538af89f83860885f3701c37136fbc8d336d4e1c636b561d635ce4f5b35c52ac33521d7ae350b9b29350b736d34ded4b23471648c33e6088d33e5e0d13343dba1333a4d773317d797330717fa32c248e1327ad12e31db5df631affec3309c5b613024edca300a0c6e2fd762572fc238392e4efb182e2b332a2e16c9a32d92a3ce2d5a1cc82d1dd8fb2d072a8c2cf732ca2c2425a32bf31ccf29ef2d9e2989abed292b24b828eef70c2899eeac2890bb6b287014d527ea8fbf277ef5bc27524fb627002e1526d7f3bb25b2dcc5252801ed2492a38e248a2e0a234d801a21c219d6216945e721295e8120509826204b5476200866b020083ef4
  | 6, 2 => 0x55aae479556cfc17551e6229548174e354767eba536974c053532d3c531b0ce852cf22f851775ac551739cd84fd34e254fcb598d4f8a455f4f87a9514f69f53e4f18231e4ed766a84e1523084cefc0a74cdf17f24c65d1834c03a2384a27cbf34a219f0049ffef9e49aed6e948db3ab0483161f447f04dc647ad34a646e16ccd468a24fc4666f1204665d3b74629dd2045f6b1d545c8f01e4595bef4445b2ea243ff47b043f4dc664367cbc9434c1daa4283f7f841b8b7e9418f5a3a40cf06a73fe9c3253e8a769e3e5cba3c3e39be113e2e59313d4872d33d08c6953ce91fdc3ce0411d3c06c8543bf66cda3b9d8f363b8c9f9c3b88e0203af01c353ad6a221
  | 6, 3 => 0x70322faa701126487002b88b6e1b49356e0e2eaa6e0e06ee6e09d64b6e02b6ec6dfad40d6d07de986cfa54176bcb3cde6a7a35e069870919698462ae69843af269702408692f0fda68b336b968a48e9568a46f43689dfd4b685499f7673dafef653b78f36501d3a964d7ee4964996433646d29b7644b000c630d801462aa8dd962a6305d61e24c6b614f9573611c49ab60972b8f609053c6604eab045f9b7c505f1cf7b05f1ccff45eb20b625e6ac8235e6753d35e1b16725ddcec195d44dc125d08d1955cc5d5755ba4d5655b1f9ec35acc24975a83c7cc5a48cd5359a691fb591270ca57e91b0f57d284f05798673c56f9693456be312556bbac0e56928eb3
  | 6, 4 => 0x8cf978fa8cdb9e198c4f117e8c3dde918c1ca8a48bf3a8f28becdb068b0b56388ac5cb2d880d937187f6e2458798f628874d4b5e873517258707c29586cacc0886891bbe8688673e865f098f85b3a6c9852beb30849614468400591f83785377831e7dae8243325481e5faeb819f9f0f819e5ee381786a2a816d3e2a8114005780b9027680a3eb3a800194d27fbbff9e7f5402487ed104ef7e7358817e3244537e14a6897ca180617bb21fd57a36e58879779f4f787ba0db787b791f776b9e4a7730ecb2772574f476e9a68d762a9ca0750b3c00749eb0c97466102373e0b18c73791e2d735cd6ae72a720b67187b044712100b2712001ad711d2fe6703ddb96
  | 6, 5 => 0xacda1faaabd170b2aa1fd37ea98c9692a949f36aa92ca8e7a8ee2cdca8db01a6a884b508a7dd2f69a79d7096a73b1939a5634d9aa552521da53d4025a539bb35a49cd063a46b2ba5a2221114a1bab77fa13dc0a3a058d654a01e9221a0161edd9fc8ffa69eb00d509e98b8de9e7864069e3c2a499dbc7d5f9a02946599c4192b98d66066985df0619856799f97dba3e197b7058b97518e25969c12c395c8a7cb94d354bf9493d54593da41a393d4c98d93d41a7e93c3405a9354430f93320da0932a3eb592ef3a7891e6f97991aec74791a0aabc90b5a7a4901ebe0d8ff9fb088f9522348f2083d58efd1abf8e7e863e8e1b158d8de7032d8dbdcd138d5cab85
  | 6, 6 => 0xcf7bc682cf5ce0b8ce4730b7ce39f71bcdda77a4ccf12754ccb3d778ccb01326ccab5fbbcc9a1e77cc7d9ff1cbc55268cb49ee38c9da5c2dc8b325d2c883443fc7521b17c751f35bc68e8360c602076ac51c89dbc4607c40c3fe4f7dc3b072c2c399a2b7c31c7f9cc1e35e33c1db01c8c1a24a05c19b1eb9c12c87e8c0e0ea6fbfce9f72bf699f15bf16e411bd569718bbb955e2bb02db3fba683543ba680d87b96108cfb903d10cb8b060e1b80eb67bb6abe16ab68b9f05b5fe378db5efdd83b5df477bb5d96780b569951bb55a2a65b54d66bab51b6280b37eaaefb2eaf88ab23c09e6b1454f7fae4f8714ae3fd35dad7ca0a5ad3c1d61ad2fda35ace461af
  | 6, 7 => 0xe827253ce744e28ee704dad0e6983cb2e60d6ff8e5c6b88de5b04d62e5806296e512c94ae4964db3e44672fae442caf3e363b5b7e3390558e28c2cb4e2684c27e1792be1e0d0c36de0b71e52e05251a3dfa743e8df4548b4debdf696de0f692ddde66afddd88ab99dd38b3abdd0a6bdadca733d5dc756591dc6dce7cdc6c6ad8dc618468dbef28cddb615a7edb1642d6da6bedbbda6aa9d9da2ec780da0029c9d9acb87dd9aaf8a2d95f3dd1d9458e1fd9335825d91d26b9d8a9f0f8d79bf90bd761b4d8d7512426d705d8edd6686236d5b43a45d482d852d44dcf11d43ac175d33f6f13d2cea68bd2cc6ac5d2266174d12d4ba0d0a860e0d074d91fcf957a82
  | 6, 8 => 0xfff89809ff563dabff252d11ff06178dfec9a49cfec97ce0fd68fbc1fd113817fcff56c3fbc8e7d0fb8c232efa5be8cdf9fb4ae3f9b0facef88cf433f88adfc8f86d8561f7d6ccbbf77d402ff75b44eff728fc1cf6455ccff63ef70af6264920f5dab644f5497c60f4edeba8f3dc98bbf32a343bf2af167ef24c4ffaf214c75af1ef709bf0f57b6ef0d88cdbf0a87eedf05f9828f0504b6bef76ec00ef680235ee46ce79ee22a67fedf2998ceb7f86d6eb74a76eeb7314b1eafacdc8eace4eaaea8d62a6ea3a5e6ae97c6a0de95b83d5e8d90ea1
  | 7, 0 => 0x5c9580405b5f86d05b0d54a055a94d3054c2f7504daee2e04cf7e7604c8ed3704c274a204c119b904bec3ef0490ad91047e33be0472b37b045ad5920453a716044f8bc2044817e30430e60a0402e11603daa9df03b4ae7b03ac647f03747a5c0350ee2d034829b8032142f60313303703037fac02fb3fde02faa2e102f837d302f1115b02d6b59702b5072002af72fa02af43b6029be8b602553d4c02308880022ee1060218019b0217f6ea020f2afd01ee28b001d9bbc601c8edaf01c0a2e701bf5ad5019d61e401844485017362d0016b7ff10154bd7f0139acb00129d7550126197400fd3ff500cdf52100c659e600babb9b00af4115005d104900139ec2
  | 7, 1 => 0xd732b570d634f9d0cf334f70ce84b330c53cede0c5044100c495abd0c3a54940c33e2950c0fd0530befe3130bec4cbf0bec25030be4a1d60bda75390bc6899d0ba6353d0b9faaee0b6c7e5f0b37ca880b2abbb60b13688d0af3ccdf0ac3c2f00ac27edd0a9620d80a932da20a8a9ccb0a842c460a606dbb0a5779500a56a2dd0a35e04f0a15f3e70a1027590a03363809edd5f109cbe13e09928d3a0990f8f60935c21c089a90f10891d3ec085d631f0854b3340821da9d08188a6807a8ba9d079bf5080797afc70781f07a075b23c207538b61070a077a06eb86ba0693111506795472065dcafe061fa53005f3e1be05def4ab05d95f5205cd0c7905cb0505
  | 7, 2 => 0x16ebb48e16e8ff5b168b241c166030cc162174ac15d145f615c96317158ea45c158c7cfa157a2934155b231b15432df7153fddbe1527cf5b150f0ac714e560e0148683bf146ac20b144c3f8c14415da41414971e13d848441385109f137d159a1360813613502a15134c178f134094ce132ddf4e130fd46b128de7e81250a6cc121894311217d2181217d09b11d6327b11afeca811a83f7a1181a7f2117b67e5116886d511427efe1139a35a110d86001101aadf10911804107ee145103fa6c00ff995ac0ff491300fd601ce0f951dac0f944e600f7a366a0f4dab8f0f3ec5f50e9ae28d0e877d130e4427690e150fb00e0908ff0e02eb100df55ab60d8d2147
  | 7, 3 => 0x1edc11f81e42d59d1e2e27a11e2849d61e22fe391e15127d1e0eed781df0c6181db97ebd1d18c2e81d04ddf91cfaceec1ce07cb21cc097de1c9ac4421c60800f1c5e583b1c5c82561c1b4f211bf5e1041be289bb1bc4a2331baa94c31b9301401b8667f21b6db82a1b5065e51afada881ae869901ab409c31a96288e1a8dba781a6f1cbb1a5e9e631a516f351a3b5f241a1e4ca719cfb57319ba152619796659195c31c7195744361939f47c191b9f8b1919ad6d1907aba919011df918af59f0187aa23a1874ded01851f4c9184b5e311837f0ce180bc52117f479d317f36915178e88c9175e0d31173fb0971735268417294bbb16fa15e016f9ee2416f4d725
  | 7, 4 => 0x27085b0227081a1826e66ee526b8d8fd2686edaf268122ff267a268c2637f0272604df5825dedf7425dd33b025b8ea7e25a220ff255ab8c62557a55d254f1657252081eb249ed592245a8f772457c973244d864024257b6f24226c1b23daaaca23cb1bc3239e1706238f69f12304fb0d22bfdaee22a1d944228a67e1228314d12253364322504032222f34b621f97daf21b89a86218bec96216945e721607633214d3cad21418647213e8e8c213c928e21377990212b7e1e2119d1942107cd1520d44a1520bfad6f20b904b82078754520784d8920525893204a2fe52048d8cd201cd3e82014f6c61febec621fdd55ed1f7f4fe31f73c2921ef403fe1edf54e8
  | 7, 5 => 0x2f30353c2f1cdf502efe3e0c2ef0477e2eeb9d9e2ee4f9422ea2529b2e7d5f9a2e2bc1752e1b1a982dfeff862dd1e7c02dcef4e22dba14ed2d7ec1e82d7340492d46e0c92d10bf462d054bb12cf7359b2cd3970b2ccd9d472cc663a72cbc75032cb0f75e2c11c3112bd1ffa62b87e9732b57f9062b00135a2a7dbc5d2a6e6cd02a6b02b42a23f4e02a1141062a02ed9129e3487529e099c429c92c4f29b65cf0299b334d293f6436293bf0c2291c0d9829018c1128e7344628c747de28b48a2f2891e9e2286818862853830228453d97283e33262839bed8281857b928182ffd27e6dd3527a6ab2b279c0d672773b8db275e02f4274327e3271b94882719477c
  | 7, 6 => 0x36c9134d36bd191836ae2358367e9fd2367181b0364a85543636a40f3622a17935e429ae35aacd8b35a123363582d567357367963563cfcb353188ad352b63633524c51435001e8d34f5a8ff34e5111d34ceb49e34b1ebf234a6bbf3347ab70e346607f8345ff8193449995d33ec63a333dabf4633abf1fe33a2557d332632b2331534613310d3d432e4f5e432c67f7432c545dc32c06a0632b5b44c328181fc325fc72431fd01b231fa49f931b11721318250eb31752b67316a0d303164e7e8313b15c130ea050630dc64e330c1874830b0e69b309e59c23070eca3304fadc83046356f3032fbe930298b252fc63f272fbed9f72fa77c282fa1bc442f6a0f68
  | 7, 7 => 0x3efa2cc43ef440913ee014d13ec585cf3ea6761b3ea1ea353ea0d5ee3e96e1f93e5784fc3e43a00d3e24fb953e0175443dff59f23d9317b13d6d90453d3fa6333d3953f53ced208a3cc63f523cabcc2d3cab25403ca71c6e3c763adf3c7613233c0b4e913bf15eaf3be1bdfc3bdd40a63bcbb1963bac22e33b614e5e3b60154f3af7f12a3adfe3693a8e26883a6769953a18d2d139f0f12a39f0b0df39e9ddb239c9e25339ac2e7f3990b6dd395d73d2393e297539170136390d6cb53904d84038dddf433881096a386169bc3846089138087fa737fe88c437f4cfd037e13b5d37de41b537ccf38237b3f192378487de377e35a0375a48f83704460636fcb228
  | 7, 8 => 0x46115abb4603dc3045d495dc45ccef4a45cce87f459b6cdd4598f8e74517e74444d248dc44c973a044c5664a44b6f53144b5fb63449aec0f44902830448457df446036eb44390ab24434ab2044201b5f43fd673643f0fb0443ed5e4243e2c85b43dcc8b443cd15fb43a3e104436df6ca434e2aa443322d3f42d0432442c9f48642b7951a429fb53d428bfec1428814b9427d6d00425cbab84234e4024208802a4208250f41ff68cf41f09bbb41ee1c4e41c9faa241c98f55415ec5b040be11f740a42f69407c88214077b8d4407773e1405f465d402224164011d0f53fe620f33f8ec7693f7bf80a3f779ba33f674cd43f66c3a93f1870c53f0ca2f23f002887
  | 7, 9 => 0x4daf738d4dab52544d9eef3e4d9dd3c94d974eeb4d66e6e34d3320ad4d2da6704d0635284d00fea84cdeec904c9b77ea4c63f2f74c2ad3174c04f3214c0247bc4bfae40b4bf834c04bf7bf074bcddd2b4ba9c4c84b5bdbda4b4d97c54b4903c74b03f5024b032b994afb74aa4af7ca634adf2e924ada54534ad32cd44ac391134abd17144aa28d594a256f294a1c8d4e4a0af357499f4b434991c11b497a9c3e48fb6fdc489aa3a84891edbb48788c294852973348471d16481b238f4800850a47c39e7f47bfe51347be38d747abc88e478518f747839bf64776b23b476eb6fa472c79c246b64bf3467018b6466fb4c2463687bd46250cd246168c2a4612929c
  | 7, 10 => 0x55c146705599bb5c556ef3b35561a41a555573fe554ac3b75533c8e45525312454ff352254ff0d6654c4408554afdd6d549bb3d4547a41505473a4ae546fb41b53e2c52953d021ab53ba0d835346d4865340aefa533f4b56532a9c40530a146a5309a70b53028e6b52b2bba452ab434552a49ade528bda6c52569880522f72ed51cc636e51bceae651a655f9518a81b5517d032a5175f3085171bdfd512a4ed850e331095053c1a250186e9d50163bdf4fe776f84fb93aca4fa6e9cb4f9b58fd4f7935564f6d14b64f6337d84f0922304ef790314ee0a3f94edadf1c4ed3e7264e93eb564e836e3f4e13becf4df4c9844deb8f024deb255e4dd8e1274dd8b96b
  | 7, 11 => 0x5e0501665dfe07f85dfd2e695dd1373a5d501d965d4a518f5d378f395cea680c5ccf3d1d5cc5affb5cc3198c5c79e6b45c6f7e7f5c6f06355c5ebee25c5e68305c5e381e5c4dae895bf0fa2a5beaa7ec5be9bf4c5bdf3d865bbb63e35bbae5095b8fdcba5ae63bb05adb56825aaf4dde5a9eb6445a9addfb5a82492a5a7d058d5a7aa1765a705b715a3f1ea55a2ad2705a25d20559f3f5ad59ea1b6859913760596bc943595cf186594ce29958fc3f3e58b923b758990b0c5878fb0558712b435870c2c757bd6903578f333a577b60b0575c89275758950457211ea6570ec13856b4d74f56832d6156706fb256606716564ed9b2563011c755e5f96d55d15a34
  | 7, 12 => 0x6674f276665459e0664274c5663d16a966366cee662ec624661cab1865a3f96a65953af26566451d6546d6d4653df48664e4a61b64cc844664c9200f64917cc7647e4341646f49c66462a7856444e27763f6989a63e896a263c74c1963bbd2c66355735763321ea6630f96c562fa3f2962f2ad8e62e9a1cf62d1bbfe628c70a56252acaa6236c44d623649a861ecd3a1618ded466181971b61509309610e0eaf6105ed1760eb095160b4ef9f60674cdf60508264603d677f603cf8c26029312a600d08be5ffe7fcf5fe8db155fce5ded5f57bf115f4037585f153dc55ed23b835eb76e865eb213725e8b0b645e79d2f75e2be11c5e2af37d5e240f755e21f32a
  | 7, 13 => 0x6eabb4126e9fc14b6e93a4626e36c65d6e3170506e0f47026dfca2a66dd6adb06d9f73646d9c3f856d501f986cf2899a6ccea5ed6cb63a036c51a8266c3955c36c183ada6c11d7556bd7c96d6bc3fe3e6bac40aa6b1610486b12ba756b105ed16af45aa56aeacc3e6adc270e6abcc9086ab70fe66aaf79396aa1c1416a3df4676a38353a6a2a681b6a0863af69fd81c769fa57be69d90e1a69bc5eab69b666e96981ab5c6974e50a6963f18b69591b7d694cec216931d8966903158268f20d4768d9138c685cccf8680c233e67f50e0767cebcbc67cdcc3e67ab6d596768140267626fc16756820367501ccf6747949567429e44670e1cb8670bb15e66c92d04
  | 7, 14 => 0x76f2570576edce1f76963864768628ac767c4a657653c7827635c756762ce7f97603029975d8f80b75be4e0675ae762f759c851a75997a1075969a3f758df98c7570a549754a326c752fe18f752e34e674ffc07c74e005d274bf1ee974aa8db57495ee7c747e6c5c744c28c074436bd1742d5f6d73ec8ea573eb9fbf73e0f25573af0b607388ce027375947c737288607356a80d735509027318b350730835df72e919927294d8377252e77f721ca4327208235271d4fb0671865e39713c407e7134cb92712d926170f0696570abd6ca708c04e07047e444703d20ac7002b88b6fc629b76f61bd9c6f5fd4b16f4ed3d16f25326b6f0d31046edad0276ece9a51
  | 7, 15 => 0x7e0ebedd7e0913087e0543c57deab6337dd476297dd44e6d7dab0a4e7d814a4c7d58310d7d367cb37d172f8c7d13eaf27cff4c067cdd35137cc47f257cb867207caad4247c5351487c4de4f57c4788747c45d2bd7c0ee5d77c09507f7bf5e21c7bf4613e7bb465297b6994847b32b7c17b22aca07b205a2c7b0f8c157b0c71ee7ae9533b7abd7d177ab58e727a804b167a6cb7da7a49cba17a26ad697a12264779f31e1879decae479ceda5379bc33b479a21aeb799c2c06796567fb7945febf794199d57903b2ed78e6336778d828ae78c7fc7178a547dd78a437e7789757187884c5e078804a337856e101785591a877cacf20776d562d7713c9a1770960d0
  | 7, 16 => 0x85bd05558597b3f0859514ce858dc14c857885dc8505c93884c43711849f6e4b84961446848f9194847892e48470c927845e76be84554d6184514fa8844ba75f83eef8c883bb23a98395fa12838f554083779b3f834dc4028334e44f83134f628311747d82ee644582e797e4828287ca82739955822613d181fd568a81e30ec381d34bb581980c58817ed1328168d1ec816145a28150ff1981141d2980fa3ff280dbab6280b0623380a42742809a22398090baef80799b188072204780462b637ffefe8f7fd2a2f77fa386e27f7b54437f6643967f0d5c5f7eeebb767ebd748f7ea358697e90890a7e8418b47e836c017e70ae527e6066327e44617c7e1641fe
  | 7, 17 => 0x8e5935b78e112fb38dfb76ec8dc931fe8db848208d906a3a8d7648468d580b3b8d4c72af8cb289aa8c8f94688c4661908c41e57f8c3df0498bde31458bd4864e8ba7fbe18b33a4318b0637128ac2f8b68a93fed68a891d648a6715248a36db318a222c1b89f3052f89a68d6f8972a068894eb3d18949439f890e9ee6890b57878908725088dc4f8288db1f0e88cdd0f988beec068896af0c884a06e788422075883da61f88397952880cee8687f66cde87ef607b87c77d858798f62887741d35875bae16874d449f870de4e786f7343186f6db9086e9adc286e0833686d4761386c2c464868b433b867f2035865b94788639d35d86359f8285ddf83785caad4c
  | 7, 18 => 0x9672941d9669c25c9650510e96416d5295ec23b495e6026195c8b3d795c8a7cb95bc18de957fab2195738f3a953a2518952370f794f202d494c26a9994b45690947a2f1c93f2527193dbdd1893577abc934742739346e5669329b468929e47d1926340b992451e03923a5080923a28c4922dcc259213dceb9203f10891d9e5f491c74ca491c1f68991a06b6c91945fd9913b183991371a809110daea90ff638790faa97290e847ba90e33b3890e07a2190864efd9079741d90779954907002a79035ec3a901b65d28fd751e68f9568fc8f8198448f6852a28f4736618f3b64ba8f2421718f156fc48f0e14ce8ee289038edb3c378ec54b3f8eb62a0d8e65e880
  | 7, 19 => 0x9cc42ee09cc227399ca0039b9c9face29c1dcc969c00885b9be130f59b9919d19b890ca29b7673659b6496b69b5d0e889b246eef9b0d9c679b0cbe509b05a1269aff38ec9afabf3e9ac039ce9aba76649a5bf5f19a552cae9a3e72399a383f6a9a1ae87b9a16eac299ffa31e99d4481999d4205d999aa732999572f6998e81dc99891073996ee66c996a544a9969f8b9995eda829944df5e99314c22991a769d9907b8ee98e9397c98d1323598980c91985df061984822e4983f724e983a80e4982fde0a97bb0c7997ad9c0c97a0baaf979656a29787e53097826af9975b89c197558bde974862259725890996db472e96c8486896c5f82596ba71d396b6da38
  | 7, 20 => 0xa40fe6ada407827ea3f43a8ba3f3ff7aa3ede3aaa3b43106a37f2e3ea37e4e9ca3190697a3120dc9a30fcab5a2fcfb56a2fbb8eea2f70621a2d4b0bba2c9a4c2a2939eb3a2836283a2595a12a1d88848a1c4a359a1b458e3a1a83571a1805d3ea13dc0a3a0ba5741a0ad0be0a08d7b9ca0801229a06895cda03c146ba03607f4a0331f3ea010f3e09ff356169fe9ec669fd30f079fc3045b9fad2b389f774de49f5dbb509f5b69b39f3403d49f25729f9ef5815a9ed43a009e54c8589e522e459e4535ad9e176ecb9e0341399dfe9e7c9db3b2ca9d950c5d9d68ba619d6834e89d4cdf899d45d37e9d39b84f9d2030b59d1992669d12b76f9d11ba299cc5a1d8
  | 7, 21 => 0xaba17a17ab74cbc3ab54532fab40e85fab392a54ab391577ab267fe8ab192b4bab064891aaf7b587aadd1ef4aab8e90baa994252aa991a96aa9420a4aa8805b3aa706fdcaa4dffc0aa0961fca9ff5d3ea9f54c86a9e4f828a9e134e3a9be5ca7a9b78b09a94db1aca92d2baba927b0daa8f88e46a8b2df49a881cff4a84a19dfa8069e47a7a0505aa79f75eda7339f5ca72a4aaaa6eefa16a6d67604a69833a6a696b787a6935b48a664adcfa6572f44a626a7f1a620425ea5f12649a5ecd2b1a5eb437ea5b6fd0da5a5b896a59ba3dfa5577d20a54b9c4ea53a7ac2a5079c5ca4d3afe8a4a0d751a495b6faa47c2b62a465844ca43f1543a43e9933a418a43d
  | 7, 22 => 0xb2df2d80b2d23b4ab2ca0770b25f9167b2115aa0b20a6775b1cdd83eb1a6cc0fb16276e4b111bd77b10c4537b0fc4020b0e19e3db0cb3c40b061f5bdb058ed4db01941b6b010d0e0afffac81affe681aaff5525cafe00e26afdf39f1afbaf1aeafa095e0af9c5338af7c2f46af750a15af6debc9af586127af4ae345af2f93d3af2ac814af24759caf1a1f3baee092f6ae96cd4fae46bcf3ae41a896ae322b3fae25113bae186c7fadf88a58adc1bc9cadbd74a8ad9a4173ad977fb2ad4b575dad49e388ad3a037dacd920eeacd913d2acc4bd5cacbe40f2ac9d4b7eac82173dac7d0e82ac76ca47ac5bd2c7ac523555ac1622fbabde7ba7abbc48acaba21d90
  | 7, 23 => 0xba3a6764ba282891ba2102eeba0d184dba0592fbb9c3cd34b9be1247b99e9bd5b9944523b93ea27ab90aaf0db8d0c4b4b8c43766b8c36772b8adcae5b89a4bd5b888dc0db859b78db84bc6d0b846c6edb7d46b43b7b37183b78e6097b777c4cfb76ee92bb764878cb73dbb3eb6ec5d83b6abe16ab6abb9aeb6a4277fb6a0808bb697a195b6925245b6899df5b6783b91b640f51cb633bef0b620173eb60cddb8b5e996d6b5b8f130b5a4d64fb598aa21b55d571cb55bb435b530286ab5179399b506019ab4ec0e2bb4ebd24ab4b86120b4ae04e4b49d9813b422b485b3dd09e5b3d4c4eeb3c1440ab3bc005ab3791294b378ead8b32dd002b30ac071b30675b2
  | 7, 24 => 0xc1af5cdcc18604b2c170ff63c1609695c1034fb2c0cac8acc09d1c90c0984b31c08f2873c0659019c059c81fc047c27ec044f186c03c5ecdc0026716bffe1095bff03c62bfdc2143bfce9f72bfc356fabfb67be1bfb5d86fbf923d44bf8b3a2cbf83f7c1bf7eeb89bf4999e1bf40bc43bf16cc31bea16afebe86551cbe55795ebe0edd4dbe05d2ffbdddba75bdd6c696bdcc3961bdb613c2bdab94d2bda6d551bd767ab2bd3034d4bcdb1d34bcb49530bc9bd09cbc667450bc5c52a1bc56d4cfbc21c0afbc1a0e58bbf29111bbd64e71bbc40b66bba4b099bb5b3ba3bb3418a8bb1f6992bb08f23ebafc974ebae25455bac6341eba7e2584ba4cdd92ba4748c1
  | 7, 25 => 0xca1b19bcca057ca7c9f7080bc9eeb17ac9c9b956c9bc49cfc9bb3a42c9ba31ecc963e4c0c945605bc906c22ac8ea9f01c8e03e5ec87c470dc87c1f51c861f688c81f2730c819e380c7d6f5bac7b683f0c7a59af4c756b471c7568cb5c6b48785c6ac3bd8c685a84bc6380503c620ae6ec5fd51b4c5c6048cc5baed76c5b429e9c5ab5ab7c56d8e55c56630fac5464492c537b917c5117161c4d19655c4b490a1c4a27a40c43be9b6c427aa15c4273835c42598aac3eaac78c3b556bcc3a8c66bc39a01c8c38757b6c2cf61aec2cd0c77c2c8d12dc2c13aa4c283dc0cc27ba007c25d84bbc23c49c4c22a4911c21e179cc1ef4465c1dcdf04c1d45efdc1c18f9e
  | 7, 26 => 0xd17678aed166f9fbd14c61b5d144a0a0d126340dd11194d4d0f9b3c2d0f8e240d0e5cc5ed0e504acd0dc7e4fd0b8e0d9d0a536ebd0a2f2ecd0797279d0563805d03ecdc3d0343197d033ee28d0298d22d01cb6e7cfba7bf0cf92f234cf8fac33cf8088dccf755041cf4d4c2ecf4b4f55cf007eb0ced644e2ced5fb9ececbb142ce9ae0cdce91621dce763cc4ce6bcf8ace4ff5bace474e05ce46616dce2a00c4cdef5c5ccded4e43cde669d1cdd53e1bcd9d804eccf1fc32ccb1f89dcc864a19cc731093cc5c9d4fcc3dd6abcc2035dccbc5e90bcbaf31f0cb761153cb56767fcb37e1d1cb214f4fcb03894ccaefa567cad1201bcac3a190ca8cb4aaca260dba
  | 7, 27 => 0xd92b7bc2d8c49050d8ab8c6dd85c32a3d832d4f4d82b1f97d81694bbd8083958d7b888aed7b8170dd7a240ded75359d8d74b9fccd73642d7d73134cad72631afd70bc4e8d6cf9d79d69cd7bbd6899badd65b3f0fd654ba97d62b2b33d615db83d5efd82ed5bd402dd5b7f70fd59440b6d57f5945d57e535cd544ecead52267b9d500061ed4f85338d4e71ac7d4d97a80d4d17200d4c22faad42cda16d41d58d6d40d082cd40b140fd3e51f19d3c8e790d3c5372bd3b75591d3a5f1ecd3984e2ad39206b0d37baedcd341098fd2d081b0d2bdc401d2b1965ad2995936d25b7666d202a09cd1fb2282d1b7c9a9d1b51155d1b12bfdd1a91410d1a49f92d19f0515
  | 7, 28 => 0xdf58acbddf56673fdf565032deea97d0dee69a17dee297f6decb2c63deb4d876deb3bb0dde8d753ade7a2fb9de4894d4de303f80de297fe9de1a2cf5ddf1c139dde8cb00dd749ccbdd3a5e15dd35b4f6dd17d239dd0fc000dcda2a33dc9f5b07dc8abbcedc71d6f2dc6c6ad8dc6b6999dc61a627dc4e494fdc40dd8fdc3b4458dc198727dc185a64dbf5f780dbe64988dbb49797dbaaf683db8b9fa6db792978db57c61adb4c28afdb3971b1db33a2eadb2f55cddb1de08adae8fa02dabe21efdaa84752da8eb38fda7d8061da49790bda222d67da117184da0895e0d9f0c788d9ec8cf9d9c529f5d9adeb45d98405e5d969bdaed9653f2fd9521e35d92f797b
  | 7, 29 => 0xe7132e1ee6f73c5ce69c1567e685ffaae61c61aee60d6ff8e603a465e5f35d5ee5e80032e5d3c32de5abbc3ae58bbf71e53a925ee52a800ee510ea6fe4e10f28e4d5976ae4d20265e485ba91e4721336e46b8901e4641298e45caeaee407cce0e403b329e3efa473e3e02e5be3dabf16e3d7eb34e3cb277ee3c85480e3b596d1e3b56851e38292ace36fac04e36e83d1e3314d72e2c1ed41e2bf99fce2aa5bc4e2a40986e27a0b8ee25d25b7e24be533e2443485e238abade22ab7c2e223b97fe21090ece20e9720e20967a4e1e14b26e1888673e185ceece176a78ee1366727e0f8803fe0bf6817e0b26669e057432ce05251a3e0277a65dfdd4bbcdf75648a
  | 7, 30 => 0xee9f484bee8de4b7ee67cfafee587d50ee42a838ee26a438ee25ae5fee1c31ffedc258afedb65947edb1d2a7edae57cdedab5e4fed8889f2ed828e9eed55f665ed3063d2ed2e5410ed2790bbed11b001ecfd6279eca9b022ec953893ec4ed445ec0c0acfebbb41e9ebba1f91ebadf43beb795483eb59dbd0eb47452aeb345697eb0a8804eaf3ab7dea4dbb54ea3aa59bea033a97e9ef556ce9d2a346e9c6c778e9a35f3de99c96b3e995b463e98835d8e95de944e956365ee9000c28e8f0a037e8dda7fbe8a85c02e892bc86e8773174e86fde28e84f7ceae83af8b5e81538b7e7c77049e7ae9ee5e78cfc46e788a9efe779f7cae776c717e75607c9e73c13c8
  | 7, 31 => 0xf76c416df75ce064f7361cbcf6fc0241f6c7e8b2f6be1b59f679b8b1f6767b64f63ef70af636bc91f6103414f59aeb95f4f61812f4dc82a0f4da6fcbf4ad3b21f48dc47df4694b06f40e2feef3ff4328f3b2c976f380d692f3667ca4f2f19ae5f2f16e5ef2d47587f2c866d9f2bc6806f2967310f28da394f28d7bd8f28a24edf287106df264f621f25e5fc3f25056e8f20accbaf1f5de14f19ff405f1750b6bf11a2739f1116d86f0bb5d0ff0b3f493f0b3b958f07c5df1f06eead0f05a6807f02e46a4f018a6a8f008d9a9efed1434efeb3a30efdfcd40efd70c9eefd62251efc2e8cbef90269cef57b508ef56cb55ef4e8159ef485ecbef189e53eeefc172
  | 7, 32 => 0xffd28a94ffb18372ff958801ff6ee95eff3a73d5fed634b2fec58c7cfe932c9efe8e9fb3fe7b5380fe39f8d2fe0093cffdaf2c18fd998430fd97ee0efd8d0b63fd520982fd4ed7b7fd29e40ffd1ec5d8fc6db308fc5978d2fc098cb2fc01cb48fbc92630fba767a1fb9fd784fb6fff00fb5e3d05fb3c0fc5fb0291e7fadceeacfa979d7ffa88a085fa2ef616fa0eb0fff9eac5a8f9d59960f9ceb346f9c94e43f9b0facef992519bf9573119f9494da8f93ef24ef9337a90f92eead1f8d54773f8b91f79f8b68fc1f874c9fbf8727f8df871b84af86ff6def85bc9c3f8489a2df7fd7f57f7f40dc3f7aedcd5f780c77c
  | 8, 0 => 0x1472a59a144d75e413e066d313e03d4013b9b29913b0aa6913a6229013172ba712afea601297dbf8127e0843120d0f3e12034bf411f2fca411d6327b11afeca811aa665d1152b6ee10fb98ac10cf47f7105fae6e100673930fd78a7a0f6354fd0f5b4b4d0ebf39420e1b74d10d0d0f390cd062b30ca67d530c96cc030c8c6ab90c5d09e50c51f0e90b0609310b006cfe0ab35a530a7b81a90a79ceff0a6e173a0a1fa6d609ba04ca0958a757093852f1072f7f9a072b44210703f3cf06eb5efe06d9ccff06313f6305133d1404e2615e04da411703c5ab72039fa6b502c61e3b02b569a2029f3d0301b3d98b018e46f801701e9d0163536b0067243900274461
  | 8, 1 => 0x292cd5a028e43b1e28e371b9278bc2742770017726e769e826c574dd26516308263c19f42629e4ba2603f20d25eb3ab625dedf7425cf8ed225b8ea7e252c39f925050bbd24582c842433e4f423d8dc0a23c8f7f122e5603922643afd224ab55921fceae3216a7a5e21491ba6213adaef211ed87820d44a15204a082920413c611f714bb31f62a8161f598dcd1f233dd11e9031351d6b14241d29cf891cf51ab41c60800f1c4397801bcad3701b7a5e6c1b37b0251afe2ed51ab0bdc01a69146e1a512f1a19adf713194af0fa19056fde18d249fc182316f117f479d317beeb921783eafc177f261c16d70eee168f19c11634e8be15ecdf7b155b231b14e4c638
  | 8, 2 => 0x37db8c59379bce5137839df33758d8c136c21e2336703f89360b263135d77e8e35ca05f63577b4ba351f4ba5351f28e73517af4534a6bbf3348ca9593415ef4933fa8a6f33dd33093380ffa7333debc0330faf9232ffd8c23271372f32624d2e326090e231b11721316461b0315b8c383158e5f73157935130f8a76830be633530ba657c2eeb9d9e2ee480802ecb0af82ecb07db2e5e87332e1d54c32dba14ed2d9c2f0a2d7ec1e82d137bb42d0d3d162cfa0dc62cf9bc572c75d4d22c6412602c54b4db2c07c3d52c05ae5b2b7606152b57d14a2b1fd4852adb030f2a92cbe42a7f57d22a4383fa2a23fcd82a134ad929ea602029cf964b2993b03c2977ee9b
  | 8, 3 => 0x48812873484a46c94824f9f147f169e847aeab8247aa8650479eb2bf476eb6fa4763d5124747e7a84729fcca46b54ddb46a7880d462e36a1460f732745d30e8d45c7f056454ab35b453a4809451c491b451b37f9451304ac44cc331244a1f9124424224d431145a44273a13c4210a9cf41dca50e416b83fa4157e954412b806d4129e34b40bb73743fa2db913f6bf1183f565a033ee651823ea9d6383e70b6583dc259163db6d5af3d421e443d4090303d0801793ceb48163c82caf53c5548163c47a3c83c1a0eb13bef7fd43b772aa23b6409d33b44520b3b20111c3ac240543a9af68e39d18c613958a0f3394fb8b4392da8b6392c4c5d38b5980337e13b5d
  | 8, 4 => 0x5a659f515a3189ca5a2ad2705a10bfd659ad0f6d595bcad8592756c658d9d41758afec955863acf8582b812f57f54dac57897d185709eed656dcfc745648323b5627727b562090c755802c5955621699555817c9551bf51d54faa4b654b439e8546fb41b5464510053ad0ab153580fea533f4b5652ffcd5b52f4ce4052d9dbb352c74340529792315287781552307e3351b693ab5193eedc5148bef550f2b44d4fd860234f82f77d4f3dc68f4f23b3f54ef8d9b44ee79c974d8b8bdc4d4d1ae64d2c78994c976bcf4c5c6bea4c3c24db4c3413564beff0934b9d19a84b7de2204a80849f4a46c8134a225d604a1c8d4e4a1c659249d14abc4982a83a48c49ed0
  | 8, 5 => 0x6c2af9786c21c35c6ba380d86b6945db6af684036aef6af06aad1ab56a971b296a1f299669df908669a020e9698745fb689a8b9367c38335679d2e7c6789331867887f6666a00faf6633c4bb661c891c65c297b665bf9eef65ac0cb865a3f96a6591c7776589e6d0657e3cb1648b31c763e72fb7635573576342d33f6341849a62fb681962e151656256236e6252acaa623d59bb61da8d7c61c4ca0961aab76f6145551e61437d3a612176f460de9ed75fe8db155fdbcaf95f74f2955ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5d2be6265d220a4f5ccd19515c5e68305c09abb45be9bf4c5bd7019d5b104e755abc8ed05ab1743c5aa36222
  | 8, 6 => 0x7bb465297b6994847b4f81ea7b0410d47a72d5957a55ec897a4f05177a4a86af7a11fe8b79eac4a479e8677d79925e63796de2c77947844078ef5fed78dc2667781bbe88781b5a2d7761408c775fe21d771805597703944876ccd572768084537646b1b37610422375ae762f75a33844756a51b37506df3b7433b9e773f2d57473effae773d6544573c806ee739aba4d7349f806733d97b7731551ac72b08f167289c442728000f8726fb1a8721ca432718bd788709007b370253891701382ee6f3bee466efb5b9c6ece9a516ecdba586e9f6f316def1a866ddf9bf86ddf391b6dc9ac696d7021b16ce1db266ccea5ed6ccba2d86ca5b7746c53776b6c3fb0cc
  | 8, 7 => 0x8c2c63ac8bf9ac1f8bf8ef468bd5dd3d8b46ae338b313f378b0f80e88af104c38addefd28abc432d8ab1aaa88a59084f8a2e6d01891d8b73890870db88f3d1a288d9bf0888d988be887fc31787e97044878f7c00873abcfc873a7812869920c3867a87588679d8ee863e8dca85f394f385a5fba68595705b85618e77855fe17684c7ef068494356b84554d6183a2a3aa8379858d8338b34d8324efd28319792382b4986e82912c538245fc6c81fd568a81ae02be81609163815e91d780bf2f2980761e008059a2527fc58d287f1aac2e7ee8f9c37edfe1557e439ce07e29b6107e29734e7dbe67387cc55b347c64df8a7c29ac4f7be7163e7be224367be06ce0
  | 8, 8 => 0x9c975c789c8471599c702a6a9c5450049b35b8879af4a6149ac5a49b9a6fb1559a24df759a1ae87b99f3538199eba47299d191d8999d40fd999769e49958e45c98a02c339832770f980b978697a0baaf97a08bf0974b55c3973ed327971d1063971b78fa96bfd52d969dce769625d4d495f6170295a94f0e9579d74f9575775e95244d0694a40e899462b9ff9430861d942e693393ef512a92586433924c0e449247594f92251e76916cbbed913ca0a8913b183990e558af90bff9e990bb5efa906cc8fd9052b6639016997d8f76f72b8f2bc7448f1371988f0d1f5a8d9f7cfb8d9263128d8d8c8c8d3fc2168d217f1f8d1ef3018cf9d90f8cb3aece8ca42674
  | 8, 9 => 0xb21132e4b1b07a29b12b8a76b110a28cb0ba412eafffac81afe6373aaf3dcd76af1e1cf4ae9a4c6fae97cbcaae320383ae0840e0adeac070adb40031ada8e087ad8f2f48ac857047ac6a2aeaac4113c9abfe9dd5aba938e9aba72f48ab8343f3aaab0016aa83b7faaa2928b5a9b5990ba90a9eb1a8fc6209a8f285a3a8b166afa8836763a7da70eca7a52599a7325707a69ea38aa6980beaa6132c8fa5e1048ba53e5d47a51d260fa4dddfcfa46d1040a3a5a005a2dc573ea22ad984a1b7ccb9a1798e48a1227608a0580e3aa01ea3699fdffdca9f7083209f3ab2489ee876949e80c2f39e5286c59dfe9e7c9dbed3489d7dd3be9d5b548d9d4346a79d1ccf2c
  | 8, 10 => 0xc3a8c66bc397ce49c35c2706c24a4dcbc1d0a481c1c7c6d9c15b53dbc01f313fc007f3c7bef6fdbcbea0b357be91cc00be9151c1be3cff8dbe351768bdab94d2bd29a123bceb6dddbccc0212bc99bf6dbc61b383bc358b80bbfe3380bba1d803bb73ec4ebaf6b536bac7e909ba7e2584ba6412eaba5dd02cba193071ba0fad65b9b6b765b9a9397fb9a197a3b917cd8fb91526ddb8df7cc3b8a6039ab89cf869b7f3667ab77b7096b777c4cfb764c07bb7304f88b6e81122b6d8d75bb6b9fdb8b6b87180b6ad522db64ac61eb521d7e2b4c678f3b428e0a8b38bd90ab38388a0b36f1e86b359fd8cb3491b5db3294770b2eae545b2de2e72b2c3d893b2716118
  | 8, 11 => 0xd7575791d744e4e4d64c5e49d6324223d61f72c4d56a2110d54d50f2d513ef94d4e71ac7d4a2d4acd4555e61d4029aa7d3dcceafd3c2bc15d3261dd9d303e22ad18f0176d134612bd08ef8b3d0343197cfe6e6c3cfe6bf07cf7e006acf2a06eacef34ac7ce984a8ace21b05ace077de0cde2b13ccd75390ecd3d5fe9cd1d64afccbd1ea0cc498e70cbeb459bcb9ed109cb29cfb9cb22ca65cb10881bcb0bf4d2cb078035caa8a944ca78034cca6f605dca0f6bfbc9dc7472c96f945ec963e4c0c95ae30ec949d226c9317ce4c8056c20c7d6cdfec78ef939c712a95cc669b9e1c6160ec4c5c05a0ac5abd254c520b378c4c3a943c4724e40c45d8fa7c404d970
  | 8, 12 => 0xeb6e52dfe98d012ee956365ee955a311e92f5526e90c618ae905cf20e81538b7e8083267e7b46f4be7a23e5ee715d5c7e6f73c5ce6666fb2e646e807e60659a2e605e7c2e5b3348ae5439b84e4ee52bee48b24f7e3db6be9e38914cee28d7487e24d3f82e231d891e1e9a166e1b418c1e19a597ce174a1bfe0d994a5e0ad28e6e08c5b21e02ff8c6dff6d8e6df7e4a35df632782df333469df3041e7deea97d0ded08536de635fcdde1a2cf5dd836026dd55e609dd2676c2dd076f96dcdb46dbdcda0277dc63cb42db9cc1d4da3bba91da117184d9d02d79d980a4dad92f797bd90dbaecd909a4cbd8bf007fd8a058a1d866e599d86244efd76b586dd7618cb1
  | 8, 13 => 0xfdaf2c18fd95197efd6648a9fcfd74c7fc53be82fc519ce6fbd7cab9fbb7c077fba678c4fb8c9ad2fb615ed6fa7fc083fa61561cfa46cffdfa3b72c5f9305a69f891dd94f7f40dc3f7e6fda7f7c4f1aef7705476f6ba45b7f65a6128f61bebd9f5fca222f5e3b212f5d284e5f589f083f52ca743f4e5aef1f4ae1d67f4a87c20f4a756a7f498f3c6f43ab31cf37db4a2f2d80fa1f2cdd8a2f2a17b2cf28e22a6f2806609f1b3c92ff16dda4df1551f9cf0fa02bdf0f93e04f0e506c5f0c94cbff0c136c1f0af7675efd70c9eef56e089ef463ff4ef3c85c6eee682d4ee9ef714ee5c5056ee573222ee18f3a5ece089b5ec628b55ec4d3744ec02065ceb9a0147
  | 8, 14 => 0xffdc5800ffa59132ff958801ff42f187ff11ddb5feb4916afea82cddfe9888c1fe27bbcafe1aa226fdf39789fde618fe
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92febbf6fd7e2409462dec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c45d8fa7c2f82f95be137c31b777c4cfb398956eac905a35abfe9dd5aa83b7faa11191f4904481bd867a875885e9baae7be7163e6aa615616992b6f763e0daa35e7a48b85c4f4d0e4f82f77d4d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f71b37b02519d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ff000000aa000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccffffffff00000000ffffffff00000000ffffc0c0ffffc0c0ffffc0c0ffffc0c0ff00ff00ff00ff00ff00ff00ff00ff00ffffffffaaaa0000f0f0f0f0a0a00000ffffffffffffffff0000000000000000
  | 0, 1 => 0xc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0fffffffff0f00000fffffffff0f00000fffff0f0fffff0f0fffff0f0fffff0f0ff00ff00aa00aa00ff00ff00aa00aa00ffff0000ffff0000ffff0000ffff0000ff00ff00a000a000ff00ff00a000a000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffff00000000ff00ff0000000000
  | 0, 2 => 0xffffffffaaaa0000ffffffffaaaa0000fffffffffffffffff0f0f0f0f0f0f0f0ffccffcceeccccccff00ff00aa000000f0f0f0f0f0f0f0f0f000f000a000a000ffffffffc0c0c0c0ffffffffc0c0c0c0ff00ff00aa000000ff00ff00aa000000f0f0f0f0e0e0c0c0f0f0f0f0e0e0c0c00000000000000000ffffffffffffffff
  | 0, 3 => 0xffffffffffff0000ff00ff00ff000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffc0c0ffffc0c0ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffa0a0a0a0ffffffffa0a0a0a0cccccccccccccccc0000000000000000ffffffffffffcccc0000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 4 => 0xffffffff00000000ffffffffffffccccffffccccffff0000ffff0000ffffffffffffffffff00ff00aa00aa00f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0c0f0c0e0c0c0c0f0c0f0c0e0c0c0c0ffffffffc0c0c0c0ffffffff00000000ffffffffa0a00000ff00ff00a0000000ffffffffffffffffffff000000000000
  | 0, 5 => 0xffffffffffffffffffffffff00000000ffff0000ffff0000ffff0000aaaa0000ffffffff00000000000000000000000000ff00ff55ff55ff00ff00ff55ff55ffffffccccffffcccc0000000000000000ff00ff00ff000000ff00ff00ff000000ffffccccffffccccffffccccffffcccceeeecccceeeeccccaaaa0000aaaa0000
  | 0, 6 => 0xffff0000aaaa0000ffff0000aaaa0000ffff0000ffff0000ff000000ff000000aa00aa00aa00aa00aa00aa00aa00aa0033333333333333333333333333333333ffffffffaaaaaaaaffffffffaaaaaaaaff00ff00ff00ff00ff00ff00aa00aa00ffffff00ffffaa00ffffff00ffffaa00ff000000aa000000ff000000aa000000
  | 0, 7 => 0xffff000000000000ffff000000000000ffffffffffffffffff00ff00ff00ff00aaaa0000aaaa0000aaaa0000aaaa0000ff00ff0000000000ff00ff00000000000000000055ff55ff0000000055ff55ffffffffffccccccccffffffffccccccccf0f0f0f0f0f0f0f0f000f000f000f000ffffffffffffccccaaaaaaaaaaaa8888
  | 0, 8 => 0xc0c0c0c0c0c0c0c0f0c0f0c0f0c0f0c055555555555555555555555555555555ffffccccffffccccffccccccffcccccccccccccccccccccccccccccc8888888800ff00ff55ffffff00ff00ff55ffffff0f0f0f0f0f0f0f0f0fff0fff0fff0fffff00ff00ff00ff000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 0, 9 => 0x5555555500ff00ff55ff55ffffffccccccccccccffff000000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffffffffffa0a0a0a0a0a0a0a00000000000000000ff00ff00aa00aa00fffff0f0ffffc0c0fffff0f0ffffc0c0ffffff00aaaaaa00ff00ff00aa00aa00f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0
  | 0, 10 => 0xffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffffffffffffccccffffffffffffccccfffff0f0fffff0f0f0f0f0f0f0f0f0f0f0c0f0c0f0c0c0c0f0c0f0c0f0c0c0c0ff00ff00ff00ff00ff00ff00aa000000ffffccccffffccccaaaa8888aaaa88880f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff0000ff00ffff00ff0000ff00ff
  | 0, 11 => 0xffffffffffff0000ffffffffaaaa0000aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffffffff0000ffffffff00000000ff00ff00ff00aa00ff00ff00aa00aa00a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000ffff0000ffff0000ffff0000ffffffffccccffffccccff00cc00ff00cc00ffffffffccccccccffffffff00000000
  | 0, 12 => 0xfffffffff0f0f0f0ff00ff00f000f000f0f0f0f000000000f0f0f0f000000000ff00f000f000f000ff00f000f000f000ccccc0c0c0c0c0c0ccccc0c0c0c0c0c0fcfcccccfcfcccccfcfcccccfcfccccc00ff00ff00ff00ff00ff00ff00ff00ffff00ff00f000f000ff00ff00f000f000f0f0f0f0e0e0e0e0f0f0f0f0a0a0a0a0
  | 0, 13 => 0xffff0000ffff0000aaaa0000aaaa000033333333333333330000000000000000ffffffffeeeeccccaaaa0000aaaa0000ffffffffaaaaaaaaffffffffaa00aa00fffff0f0fffff0f00000000000000000ff00f000ff00f000ff00f000ff00f000ff000000ff000000ff000000ff000000f000f000f000f000f000f000f000f000
  | 0, 14 => 0xccccccccccccccccffffffffffffffffff00ff00cc00cc00ff00ff00cc00cc00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0cccccccccccccccccc00cc00cc00cc00aaaaaaaaaaaaaaaaaaaaaaaaaa00aa00ffffffffaa00aa00ffffffffaa00aa00ccccc0c0ccccc0c0ccccc0c0ccccc0c0fffff0f0fffff0f0ff00f000ff00f000
  | 0, 15 => 0xcccc0000cccc0000cccc0000ccccffaaffaaaaaaaaaaff00ff00aa00aa000000ffff0000ffff00ffffff00ffffffffffcccceeeeccccffff0000aaaa0000ddddccccddddcccc5555000055550000ffff0000ffff00000000ffff0000fffffffff0f0ffff0000ff00f000ff000000ffffffffaa00aa00ff00ff00aa00aa00
  | 1, 0 => 0xffcccccceeccccccffcccccceecccccc0000000000000000ff00ff00ff00ff00fff0fff0faf0faf0ff00ff00aa00aa00fffff0f0ccccc0c0fffff0f000000000aaaa8888aaaa8888aaaa8888aaaa8888ffffffff00000000fff0fff000000000ffffffffaaaaaaaaff00ff00aa00aa00ffffffffffffffffaaaa0000aaaa0000
  | 1, 1 => 0xffffc0c0ffffc0c0aaaa8080aaaa8080ff00ff00ff00cc00ff00ff00ff00cc00bbbb3333bbbb3333aaaa0000aaaa0000ffffff00ffffaa00ff00ff00aa00aa00ffffffffffffffffaa00aa00aa00aa00ffffc0c0ffffc0c0ffffc0c000000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffc0ffc0c0c0c0c0ffc0ffc0c0c0c0c0
  | 1, 2 => 0xf0f00000f0f00000f0f00000f0f00000ff00ff00aa008800ff00ff00aa008800f00ff00ff00ff00ff00ff00ff00ff00fffffffff00000000ffaaffaa00000000ff00ff00ff00ff00aa00aa00aa00aa00ccccccccccccccccc0c0c0c0c0c0c0c0cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfff00ff00fc00fc00ff00ff00fc00fc00
  | 1, 3 => 0xff00ff5fff5fff00ff00ff5fff5fff000033330000333355557777555577773030303030303030303030303030303000003f3f00003f3f00003f3f00003f3fff00ff0000000000ff00ff00aa00aa00ff00f000aa00a000ff00f000aa00a000ffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 1, 4 => 0xcccccccccccccccc8888888888888888ffffffffccccccccff00ff00cc00cc00ffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaaffaaffaaaaaaaaaaffffffffffffffff00ff00ff00ff00ffcccccccccccccccccccccccc00000000ffffffffc0c0c0c0ffff0000c0c0000000000000ffffffff00ff00ffffffffff
  | 1, 5 => 0xccccccccc8c8c8c8ccccccccc8c8c8c8a0a0a0a0a0a0a0a0a000a000a000a000ffffcccceeeeccccffffcccceeeeccccf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0aa000000aa000000aa000000aa0000005f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0fc0c0c0c0c0c0c0c0c000c000c000c000aaaaaaaaaaaa8888aaaaaaaaaaaa8888
  | 1, 6 => 0xffffffffeeeecccc0000000000000000ffffffffaaaa0000ff00ff00aa000000f0f0f0f0f0f0f0f00000000000000000ff00cc00ff00cc00ff00cc00ff00cc00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffffffffffffffff00ff00ff55ff55ffafaf0000afaf0000afaf0000afaf0000ffffffffa0a0a0a0ff00ff00a000a000
  | 1, 7 => 0xcccccccccccccccccc00cc0088008800aaaa0000aaaa0000aa000000aa000000fffff0f0f0f0f0f0ff00f000f000f000ff00ff00f000f000ff00ff00a000a000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffffffffffffccccffffffffaaaa8888ffffccccffffcccca0a08080a0a08080
  | 1, 8 => 0xffffffff00000000ffffff0000000000ff00ff00fa00fa00ff00ff00aa00aa00ffffffffa0a00000ffffffffa0a00000ff00fc00ff00fc00ff00fc00ff00fc00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c00000000000000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffccccccffccccccaa888888aa888888
  | 1, 9 => 0xcccccccccccccccc00ff00ff00ff00ffff00ff00ee00ee00ff00ff00aa00aa00ffff0000ffff0000fff00000fff00000a000a000a000a000a000a000a000a000ffccffccccccccccff00ff0000000000ffffffffffff0000a0a0a0a0a0a00000ffffccccffffccccaa008800aa008800ffffffffcccccccc0000000000000000
  | 1, 10 => 0xffffffffff00ff00ffffffffaa00aa00ffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000ffffffffffffffffff00ff00a000a000000000000000000000ff00ff55ff55ff8080808080808080a0a0a0a0a0a0a0a0ccc0ccc0c8c0c8c0ccc0ccc0c8c0c8c0aaaaaaaaaaaa0000aaaaaaaaaaaa0000
  | 1, 11 => 0xffffffffeeeeccccffffffffaaaa0000ffff0000ffff0000ffff0000ff000000fff0fff0faf0faf0fff0fff0faf0faf0f000f000a000a000f000f000a000a00000003333000033330000333300003333ff00ff00ff00ff0000ff00ff00ff00ffffffffffffffccccff00ff00ff00cc00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
  | 1, 12 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffccccffffccccaaaa0000aaaa0000ffffffffffffffffaaaa8888aaaa8888ff00ff00ff000000ff00ff00aa000000ffffffffccccccccffccffccccccccccfff0ccc0fff0ccc0fff0ccc0fff0ccc0aaaa3333aaaa3333aaaa3333aaaa3333
  | 1, 13 => 0xffffffffaaaaaaaa0000000000000000ffccffcceeccccccffccffcceeccccccffccffccffccccccff00ff00ff000000ffffffffeeeeccccffffffffeeeeccccf0f0f0f0f0f0f0f0f0f0f0f0f000f000ffffffff00000000aaaaaaaa00000000ffffccccffffccccffffccccaaaa888800ff00ff00ff00ff00ff00ff55ff55ff
  | 1, 14 => 0x333333330000000033333333ffffffffff00ff00aaaaaaaaaa00aa00ffffccccffffccccccccccccccccccccf0c0f0c0e0c0e0c0f0c0f0c0e0c0e0c0ffffffff0000000000000000ffffffffff00ff00ff00ff00ff00ff00a000a000fffff0f0ccccc0c0fffff0f0ccccc0c0f0f0f0f0f0f0f0f0f0f0f000f0f0f000
  | 1, 15 => 0xfffff0f0fffff0f0fffff0f000000000ffffffffffffffffff00ff00aa000000ff00ff00aa00aa000000000000000000fff0fff0ccc0ccc0fff0fff0ccc0ccc0fff0fff0aaa0aaa0ff00ff00aa00aa00ff0000ffff0000ffff0000ffff0000ffffccccccffccccccffccccccffccccccffffccccffffccccffff8888ffff8888
  | 2, 0 => 0xf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffffffffffffffffa0a00000a0a00000cccccccccccccccccccc0000cccc0000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0fffffffffffffffff0f0f0f0a0a0a0a03f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f8080c0c08080c0c08080c0c08080c0c0aa00aa00aa00aa00ff00ff00aa00aa00
  | 2, 1 => 0xffffffffff00ff00ffffffffff00ff0000000000ffffcccc00000000ffffccccffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000fff0fff0fff0fff0ff00ff00ff00ff00ffffffffcccccccccccccccccccccccca0a00000a0a00000a0a00000a0a00000cccccccccccccccc5555555555555555
  | 2, 2 => 0xffffffffffccccccffffffffffccccccff00ff00aa00aa00aa00aa00aa00aa00cfcfcfcfcccccccccfcfcfcfccccccccffffffffffffffffccccccccccccccccffaaffaaffaaffaaffaaffaaffaaffaaffccffccccccccccffccffccccccccccaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aa00aa00aa000000aa00aa00aa000000
  | 2, 3 => 0xaaaaaaaaaaaaaaaaaaffaaffaaffaaff00000000000000005555555555555555afaaafaaafaaafaaafaaafaaafaaafaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaafafafafafafafafafafafafafafafaf00000000550055000000000055005500ffffccccaaaa8888ffffccccaaaa8888000000000000000000ff00ff00ff00ff
  | 2, 4 => 0xffffffccffffffccffffffccffffffccffffeeeeaaaaaaaaffffeeeeaaaaaaaafffff0f0f0f0f0f0fffff0f0f0f0f0f0fffffffffffffffff000f000f000f00033333333333333332222222222222222ffffffffaaffaaffffffffffaaffaaffaaaaffffaaaaffffaaaaffffaaaafffffffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 2, 5 => 0xfffffffff0f0f0f0fffffffff0f0f0f055505550555055505550555055505550ccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffff00000000000000005f5f5f5f5f5f5f5f00000000555555550000000055555555ff00ff00fa00fa00ff00ff00fa00fa00aaaaaaaaafafafafaaaaaaaaafafafaf
  | 2, 6 => 0xcccccccc00000000cccccccc00000000aaaaaaaa00000000aaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaa00000f0f00000f0f00000f0f00000f0fffffffffffffffffffaaffaaffaaffaaffffffffaa00aa00aa00aa00aa00aa00fffff0f0ffff0000fffff0f0ffff0000ff00f000ff000000ff00f000ff000000
  | 2, 7 => 0xf0f0f0f0f0f0f0faa88aa88aa88aa88aa88aa88aa88aa88f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffffaaaaffffaaaaaaaaaaaaaaaaaaaafff0fff0fff0fff0aaa0aaa0aaa0aaa0ffffffffffaaffaaff00ff00ff00ff00ffffc0c0c0c0c0c0ffffc0c0c0c0c0c0
  | 2, 8 => 0xffffff00ffffff00ffffff00ffffff00ffffffffffffffffffffffffaaaaaaaaaaffaaffaaffaaffaaffaaffaaffaaffff00ff0fff00ff0fff00ff0fff00ff0ffff0fff0fff0fff0fff0fff0fff0fff0ffccffccffccffccffccffccffccffccff00ffffff00ffffff00ff00ff00ff00aaaaffaaaaaaffaaaaaaffaaaaaaffaa
  | 2, 9 => 0x55555555555555555500550055005500ffffff00ffffff00ff00ff00ff00ff00aa00a000aa00a000aa00a000aa00a000aaffaaffaaffaaffaaaaaaaaaaaaaaaacfcfcfcfcfcfcfcf000000000000000000ff0fff00ff0fff00ff0fff00ff0fff0f000f000f000f000f000f000f000f00aa00ff00aa00ff00aa00ff00aa00ff00
  | 2, 10 => 0xcccccccccccccccc8800880088008800ffffffffffffffffff00ff00ff0000005500550055005500550055005500550055554444555544445555444455554444fffffffff0f0c0c0fffffffff0f0c0c0afafaaaaafafaaaaafafaaaaafafaaaaffccffcceecceeccffccffcceecceeccffffffffffffffffff00ff00f000f000
  | 2, 11 => 0xccccccccccccccccccffccffccffccff00ff00ff00ffffff00ff00ff00ffffffffffffffccccccccaaaaaaaa88888888ffffffffffffccccffffffffccccccccffffffffffff0000ffff0000ffff00005050505050505050505050505050505033333030333330303333303033333030ffffffff00000000ffffffff55555555
  | 2, 12 => 0xffffffffffffaaaaffffffffaaaaaaaaffffffffffffaaaaffffffffffffaaaaccccccccccccccccffffccccffffccccfcfcfcfcccccccccfcfcfcfcccccccccfafafafafafafafafafafafafafafafa33333333333333333030303030303030af00af00af00af00af00af00af00af0055555555505050505555555550505050
  | 2, 13 => 0xaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a800333333003333330033333300333333000000000000ffff00000000ffffffffffffffffffffccccffffccccffffccccfafafafafafafafaaaaaaaaaaaaaaaaa5555555555005500555555555500550000000000ffffffff00000000aaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaa
  | 2, 14 => 0xff00f000ff00f000ff00f000ff00f0ff00fa00ff00fa00ff00fa00ff00fa00ffccccccffccccccff000000ff000000ccccccccccccccccccccffffccccffff00550055005500555555555555555555ccccccccccccccccfcfcfcfcfcfcfcfc000000005f5f5f5f000000005f5f5f5f0000000000000000aaaaaaaaaaaaaaaa
  | 2, 15 => 0xff00ff00ff00ff00aa000000aa000000000000000f0f0f0f0f0f0f0f0f0f0f0f00ff00ff0fff0fff00ff00ff0fff0fff00000000000033330000000000003333ff00ff00ff00ffffff00ff00ff00ffffffaaffaaffaaffaaffaaffaaaaaaaaaaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffffff00ff00ff00ff00ff00ff00
  | 3, 0 => 0x55550000555500005555000055550000ffff0000ffff3333ffff0000ffff333300000000000000000000000055555555ffff0000ffff0000ffaa0000ffaa0000ffffffff50505050ffffffff50505050ffffffffffffffffffff0000aaaa0000ffffffffffffffffaaffaaffaaffaaffccccccccccccccccffccffccffccffcc
  | 3, 1 => 0xffff0000ffff0000ffff00ffffff00ffa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3fffffffffffffffffff0fff0fff0fff0ffffffff55005500ffffffff55005500cccccfcfcccccfcfcccccfcfcccccfcfffffffffffffccccffff0000ffff0000
  | 3, 2 => 0xff00ff00ff00ff00ff00ffffaaff00aaaa0000ffaaff00aaaa0000aaaaaaaaaaaa0000aaaa0000aaaa000000000000555555555555555555555555fffffffffafafafafffffffffafafafa000000000000ffff0000ffff0000ffffaaaaaa00aaaaaa00aaaaaa00aaaaaa00ffffffffffffffffffffffffaa00aa00
  | 3, 3 => 0xaaff00ffaaff00ffaaff00ffaaff00ffffffff00aaaaaa00ffffff00aaaaaa0000000f0f0f0f0f0f00000f0f0f0f0f0faaaa00aaaaaa00aaaaaa00aaaaaa00aaffffffff00000000ffccffcc00000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ff00ff00ff00f000ff00ff00ff00f000ffffffffffaaffaaffffffffffaaffaa
  | 3, 4 => 0xffffffffffffffff00000000aaaaaaaaff00ff00ff00ff00a000a000a000a000a0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffffff0000cccc0000ffff0000cccc0000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffcccccccceeeeeeeeccccccccafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaf
  | 3, 5 => 0xf0f0f0f0f0f0f0f0f000f000f000f00000f000f000f000f00ff00ff00ff00ff0000ffff0000ffff0000ff000000ff00aaaaaaaaaa00aa00aa00aa00aa00aa00ffffffffffff0000aaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfccfcfcccccfcfcccccfcfcccccfcfcccc
  | 3, 6 => 0xffffccccccccccccffffccccccccccccffaaffaaffaaffaaaaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaa0000aaaa0000ffffccccffffccccffffcc00ffffcc00ffffccccffffccccffffcccc00000000fffffffff0f0f0f0ffffffffa0a0a0a0ffffeeeeffffeeeeaaaaaaaaaaaaaaaaaaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 3, 7 => 0xaaaaaaaaaa88aa88aaaaaaaaaa88aa88000000003f3f3f3f000000003f3f3f3fffffffffaaaaaaaaaaaaaaaaaaaaaaaaffff00ffffff00ff00ff00ff00ff00ff33333333333333333300330033003300afafafafaaaaaaaaafafafafaaaaaaaa0000000000000000aa00aa00aa00aa0000000f0f0000ffff00000f0f0000ffff
  | 3, 8 => 0xffffffff33333333ffffffff00000000aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000fffffffffffff000fffff000fffff000fffff000ffffffffccccccccffffffffcc00cc00ffffffffffffffffffffff00ffffff00ffffffffa0a0a0a0a0a0a0a0a0a0a0a0ccccccccccccccccdddddddddddddddd
  | 3, 9 => 0xffffffffff000000ffffffffff000000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00fffffffff0f0f0f0ffffffff0000000055555555555500005555555555550000ccccccccccccccccffffffffccccccccaaaaaaffaaaaaaffaaaaaaffaaaaaafffffffcfcfffffcfcfffffcfcfffffcfcaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0
  | 3, 10 => 0xff00ff0000000000ff00ff00000000ffffffff00000000ffffffff00ff00ffffffffffffaaffaaffffffffaaaaaaaafffff0f0fffff0f0ffff0000ffff0000003300333333333300330033333333330000000000000000ffffffffaaaaaaaa0000333333333333000033333333333333333333333333333333000033330000
  | 3, 11 => 0xffff0000cccc0000ffff0000cccccccccccccccccccc8080808080808080ff0fff0fff0fff0fff00ff00ff00ff00ffffff00ffff0000ffffff00ffff0000ffffffffffffffffffffccccffffccccffffffff00ff00ff00ff00ff00ff00ffffffffffffff0000f0f0f0f0f0f00000ffffffffeeeeeeeeaaaaaaaaaaaaaaaa
  | 3, 12 => 0xffff0000ffffccccffff0000ffffccccff00ff00ee00ee00ff00ff00ee00ee00aaafaaafaaafaaafaaafaaafaaafaaaf00000000ffffffff00000000ff00ff00cfcccfcccfcccfcccfcccfcccfcccfccffffffffffffc0c0ffffffffffffc0c0aaffaaaaaaffaaaaaaffaaaaaaffaaaaff00ff00ff55ff55ff00ff00ff55ff55
  | 3, 13 => 0xffffffff00003333ffffffff00003333ffccffccaa88aa88ffccffccaa88aa88ffccffccffccccccffccffccffccccccaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffffffccccffffffffffff000000ff00ff00aa00aa00ff00ff00aa00aaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0
  | 3, 14 => 0xf0f00000f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0aaaaaaaaa0a0a0a0ffffffffffffffffff00ff0000000000ffffffffffccffccff00ff00ff00ff00ffffccccffffccccf0f0c0c0f0f0c0c0aaaa8080aaaa8080aaaa8080aaaa8080eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee000000000f0f0f0f000000000f0f0f0f
  | 3, 15 => 0xffffffffffffffff50505050505050500f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cffffcccc00000000ffffcccc00000000aaaaffffaaaaffffaaaaaaaaaaaaaaaaa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0ffffffffffffffffff000000ff000000ff00ff00ff00ff00f000f000f000f000ff00ff00ffffffffff00ff00ff00ff00
  | 4, 0 => 0xcccccccccccccccc00cc00cc00cc00ccaaaafafaaaaafafaaaaafafaaaaafafaaaaaaaaaaaaaaaaaaa88aa88aa88aa88ffffffffffffffffffffffffcccccccc00ff00ff00f000f000ff00ff00f000f0ffffaaaaffffaaaaffffaaaaffffaaaaffff3333ffff3333ffff0000ffff0000a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
  | 4, 1 => 0xffffffff00000000ffffffffaaaaaaaafffff0f0aaaaa0a0fffff0f0aaaaa0a0ccffccffccccccccccffccffccccccccffffffffffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff0000000000cccccccccfcfcfcfcccccccccfcfcfcfffffffffffffffff5555000055550000000000000000000055ff55ff55ff55ff
  | 4, 2 => 0xffffffff55550000ffffffff555500005544554455445544554455445544554455555555555555555050505050505050000000003333333300000000ffffffffffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0000000ff000000ff000000ff000000fffffffffffffffffffafafafaaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaa
  | 4, 3 => 0xfffffffffcfcccccfffffffffcfcccccffffffffeeeeeeeeffffffffaaaaaaaaff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcf00ff00ff00ff00ff0000000000000000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffffffffffffffffffaaffaaaaaaaaaafffffcfcffffccccfffffcfcffffcccc
  | 4, 4 => 0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc000f000f000f000f000f000f000f000fffffffffccccccccffff0000cccc0000ffffffffffffffffff00f000ff00f000ffaaff00ffaaff00aaaa0000aaaa0000ffff0000ffff0000ffcc0000ffcc0000fff0fff0aaa0aaa0fff0fff0aaa0aaa0ffffffff0000ccccffffffff0000cccc
  | 4, 5 => 0xffffffffaaaa0000aaaa0000aaaa0000ffff00ffffff0000ffff00ffffff000000550055555555550055005555555555ffffffffaaaaaaaaffff0000aaaa0000000000005555ffff000000005555ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaffffffffccccccccf0f0f0f0c0c0c0c0
  | 4, 6 => 0xf0fff0fff0f0f0f0f0fff0fff0f0f0f0cfcfcfcfcfcfcfcfccccccccccccccccaabbaabbaabbaabbaabbaabbaabbaabb000000ff000000ff00ff00ff00ff00ffffffffffffffffff5500550055005500fffffffffffffffffafafafafafafafaffffff00ffffff00aaaaaa00aaaaaa00ff00ff00ff00aa00ff00ff00ff00aa00
  | 4, 7 => 0xffffffffffffccccffffffff00000000ffffffffffccffccffffffffffccffccf0fff0f0f0fff0f0f0fff0f0f0fff0f0ffccffccffccffccaa88aa88aa88aa88fffffffffcfcfcfcfffffffffcfcfcfcffffccccf0f0c0c0ffffccccf0f0c0c0ffffccccffffcccceeeecccceeeeccccffffffffffffffffffffffffa0a0a0a0
  | 4, 8 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f055555050555550505555505055555050ffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0cccccccccccccccc888800008888000033333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff000000ffffffff00ff0000ffffffff00ff000000ff00ff00ff000000ff00ff00ff0000
  | 4, 9 => 0xffffffffeeeeeeeeffffffffeeeeeeeeffffffffaaaa8888ffffffffaaaa888800000000000000005555ffff5555ffffffff3030ffff3030ffff3030ffff3030f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffffffffffffffffffffaaaaffffaaaafffffffffafafafaffffffffaaaaaaaaccffccccccffccccccffccccccffcccc
  | 4, 10 => 0xffffffccffffffccff00ff00ff00ff00ffffffffffffffff000000005555555500000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafff00ff00f0000000ff00ff00f0000000fffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00fffffff0f0fffff0f0aaaaa0a0aaaaa0a0
  | 4, 11 => 0xffffffff30303030ffffffff3030303033303330333033303330333033303330ffffffffffffffffffffaaaaaaaaaaaaffffffffccccccccffffffff88888888aa00aa00a000a000aa00aa00a000a000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffccffffccccffffffccffffccccf0fff0fff0fff0ff00ff00ff00ff00ff
  | 4, 12 => 0xff00ff00ff0fff0fff00ff00ff0fff0f0000000000000000550055005500550000ff00ff00ff00ff55ff55ff55ff55fffffffffffffffffff0f0f0f000000000cccfcccfcccfcccfcccfcccfcccfcccfaaff0000aaff0000aaff0000aaff0000ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff
  | 4, 13 => 0xccccffffccccccccccccffffcccccccc000000000000ffff000000000000ffff5555555555555555555500005555000055555500555555005555550055555500aafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030ffffffffffffffffffffffffaaaa0000
  | 4, 14 => 0xffff0000ffff0000ffffffaaffffffaaffffffaaffffffaaffffffffffffffffeeeeeeeeeeeeeeee0000000000000000ffffffff00000000ffffeeeeffffeeeeffffeeeeffffeeeefffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff0000000000003333000033330000ffff0000ffff
  | 4, 15 => 0xffffffff0000000000000000ccffccffccffccffccffccffccffccfffffffffffffffffffffffffff0f0f0f00000f0f00000f0f00000f0f00000f0f0fffffffffff0fff0fffffffffff0fff0ffeeffeeffeeffeeffeeffeeffeeffee00000000ffff000000000000ffff00000000000000000000f0f0f0f0f0f0f0f0
  | 5, 0 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000005500550055005500550055005500550f0f00000f0f00000f0f00000f0f0000ffffffffff00ff00ffffffff00000000003300330033003300330033003300330000ff000000ff000000ff000000ff000f0f0f0f0f0f0f0f0000000000000000
  | 5, 1 => 0xfffffff0fffffff0fffffff0fffffff000000000f0f0f0f000000000f0f0f0f00000ffff0000ffff0000000000000000ffffffffffffff00ffffffffffffff00ffffff00ffffff00ffff0000ffff0000fffffafafffffafafffffafafffffafaf0f0f0f0f0f00000f0f0f0f0f0f00000ffffffffffffffffffccffccffccffcc
  | 5, 2 => 0xf0f0f0f000000000f0f0f0f00000000ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00ff00ff00ff00ff00ff000000ff000000ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 5, 3 => 0xfffffffffffff0f0fffffffffffff0f0fff0ff00fff0ff00fff0ff00fff0ff00fffafffafffafffafffafffafffafffa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x400c02004005
  | 5, 0, 0 => 0x1c0340a0140050000402c0c03c005000040740c0180050701b034020001a60000402c0c0181950100b0080106000605c0400c020580060000402c150180050000401c140140050000b020140140050001302c120180050000402c12044005000100100b0300f50000e0340c0140050000402c0a0240050000801c06014005
  | 5, 0, 1 => 0x402c0c0900050000402c1208c0050002202c0c0180050000b084060140050000400c120180050002007c060141e5
  | 6, 0, 0 => 0x3a02c080e41e0018000100b008060e00060000400c3700806001800020360181e0d00060000b020060d4340018000cc0407402018006000040b83201805001800010310c0060140060002f0b802018050b58000100b018180b000605c0402c02018000adc000100b0a824078006000100102902c0c01980002c020182809c006000040980b030060018000100b09406014006
  | 6, 0, 1 => 0xb00848014270018000400402c0211c1e60000402c0201846065800010450d8390780060000b02039078340018000102e008060600060000402c32018440018000100b0180510c0060000402c0a01805001800010360141e108006000330100b0080f0018000100b094060144160000403426008400018000fc1f018050780060000400c3e0183d00180002c3c018050ec006
  | 6, 0, 2 => 0x402c2a1501e0018000100b14c060140060000402c021485100180002c50018050780060000402c060144f0018000a4080d8060780060002902c08018350018000704e008060780060000402c3e1341800180002c0c020060140060000402c3e0184c0698000100b04806060006000100100b12c060158000104a02c021000060700402c0c01800069c000100b12406014006
  | 6, 0, 3 => 0x402c3e018280018000400402c0c0181860000402c5c018050018000400b0080f0782760005d02c5c0180500180002c020145b09c006000130100b0084d00180001002018521680060000402c590e41e00180006c5802c020180060000402c0215c180018000102e03006014006000560100b030060018000100b03055014006070040340210000069c00010360e405118006
  | 6, 0, 4 => 0x402c020244c0018000100b194640780060000402c0c18c060018000100b0181e1881960000402c0c0184400180004c0b0f0060d4006000330880b008060018000e8040d8390780060000402c610241e0018001600402c021800060000402c320180500185f0100b008060600070003a02c080185e0018000a40b020390780060001002036018050798000400b02006014356
  | 6, 0, 5 => 0x402c020186d00180002036018051000060006c02c08018050018000cc0402c020900060000402c051442c00180402c6a014400006b7000040d839078340018000100b024401880060000402c6a060400018130100b1a4680780070001002c080e40507980002c6719805078006000040b8021200500180001003008160f40060003a0100b0305100180002c080185e0d0006
  | 6, 0, 6 => 0xb020061d03500180002c08018051cc0060007202c3c018340018000100b1a8711000060000402c7001440001800010060142c1680060000403036018050018000100b19418078006000171600b0080600181c0104a008240780070000400c020186f0018000100b030341440060000402c0c018001b98000100b0f8480140060001b0100b008090018000e80403006168006
  | 6, 0, 7 => 0x40b802014510018000100b1f0020180060002902c080185e0018000100b008061ec00600004008060141e1e98001740b03006014006000041e4060141e00180002c080e4051000060000b1e008018050018000100c01834168006000770400402c0c01980002036018180780060000b02006060350018000100c01c060140060000402c761d41e0018000203601874078006
  | 6, 0, 8 => 0x1702c610180500180002036018050f40060003a0100b204060018000100b048051440060000b020390601e0018000100b0f80516c0060000b020391d01e001800010290d8390780060000b00806148270018000100b03c1e18800606c040340b00800069c000100b030390140060000402c02018800ad8000100c0185a1fc0060000402c7e01805001800020060141e1f4006
  | 6, 0, 9 => 0x40a40c0185a0018000400402c8611c1e60000402c060b0000698000100b214060140060000402c8101834001800040040d8390141e60108402c020181e001c000100b0080620c196000720a40b0f00600180001012018051680060701b02c0201800069c0002c820e4050780060700402c0213418001c000400402c020244060001002c08018051798000102902c0c144006
  | 6, 0, 10 => 0x402c020188d0018000100b230060140060000b020060148b0018000100302c0c018006000101c80b0f0060158000400402c0203c3560108a02c020181e001c000100b008061001960000b008890141e0018000100b22068078006000100100b030051458000100b21c0c0180060003a0100b094060018000e8040085b1680060000b020390143d0018130100b0dc02018007
  | 6, 0, 11 => 0x3a0100b0280600180002c08018741780060001302c3c1a01e0018000100b094140140060000b030060d0270018000100516c62168006000040d839014400018000100b03006244006000040b802018000698000100b240090780060000b018050b0270018000100b0080623c0060000402c25018340018000100216c341680060000402c8e0181e06580004004030060145a6
  | 6, 0, 12 => 0x40340c25c0500180003833034020140060000402c3e018520018000100b008060f4196000040d8390601e0018000102902c9601800605c0400c0b00806001c00010360e4740780060000402c950141e00180002c940180524c0060000402c78018050018000100b048060001a6000040340b028050018000100b03006248006000040a40b2040600180002c0801818178006
  | 6, 0, 13 => 0xb04806014270018001c80b0f0060600060000402c9a018050018000100b26468078006000040e4050787d0018000102902c25018006010030f0690181e001c000400402c81018056000080d8050785100180002c08014351440060000402c0c060510018000700b028060140060000402c6a014980018000100b0901e1880060002e00806014270018000100b028060d0006
  | 6, 0, 14 => 0x100100b09406015800040040080516c5a60000402c060149f0018000100b008062780060000402c0c0189d0018130100b008160f40070000402c860180522d800010020183d2700060002902c0c0182700180002c081a01807800600008018050d45a00185f0100b008060001a700004030060605a001800010360e4050f4006000100100b030060698000400402c9b018056
  | 6, 0, 15 => 0x4c0402c020186f001c000100b0c80629c0060000402c02018520018000400b0300601427600004298360181e0018000100b298060d4006000040a40b028060018000203601805294006000080e4050785a001800290080d8060140060000402c060148b28d8000100b0c8062880060100b284020181e001c000e80402c320180060003601805078a000180002c0601435280006
  | 6, 1, 0 => 0x402ca60e41e00180002c080e405294006000100100b0280601580002ca40203901400600004008052a85a0018000100b20406060006000100cc0402c0203d8000400402c020901e60000402c810187400180001003008062000060000b0e405078a0001800010030183d1880060000402c320183400180002c080e4a90780060000402c0c1d4050018000100b008062a0196
  | 6, 1, 1 => 0x402cb00180500180002c080145e1440060000402c0c018af00180002c08018052b8006000042b40b030060018000102e008061100060000402c2501818001800010020605b1680060000402c4d060620018000102e0f8060140060000402c02078510658000100b1d8ac0780060000b02006014ab001800020360181e0001a60000b020060d40006980005c0400c02018006
  | 6, 1, 2 => 0x402c0c018a7001800010020244016800600008018051785a0018000100b2d8060140060000402c0c058052d58000100b018050b00060000402cb42cc1e00180002c080e4052b80060000b03006060270018000100b03006288006000040a40b0c806001800010361a0180780060000b02039078000698000100b018052c800600004008060785a06580001029008b1144006
  | 6, 1, 3 => 0x4008bb0141e0018002e802018050780060000402c0c050050018000e80402c02120006000041a8060146f0018001c80b0f0051440060000402c0a0181800180002c060145e280006000100100b0c8060158002e40402c020180060000402c060a0620018000100b030060d00060001001003008060f58000100b008062e000605c0402c02018002ddc000100b23824078006
  | 6, 1, 4 => 0x402cc430c1e0018000100b03006000c260000b02006014c10018001c83c018051680060000402c02018c00018000100b094062fc006000080d806014be0018000100b2f4050780060000402ca60185e00180400c0b0f0060d4007000100100b0080f1198000100c014511680060000400c2a0181e0018000100b2f006014006000040d8392a41e0018000100b030061fc006
  | 6, 1, 5 => 0x100b00806014ca001c000102902c0c0180060000402c02018c90018000107025c050780060000402c480146200181b0100b00806000c87000040080f0785a0018000100b04806014006000c70d8060141e0018000100b31806014006000100100b0084d0618000bc0b0c8060142d6000c502c3e01805001800010360e4052940060000402c020901e0658000100b2d075078006
  | 6, 1, 6 => 0x40a40b0084800180001081018051680060000402c0c1440006980002c0801805330006000100100b030060158000703f008060781960000b0080607827065800010360e4052b80060000402c32018180018000100b204051440060100b32c690181e001c000100b03006000c86000040d839078000698000400402c020182860000b02006178000698000e80402c0216c006
  | 6, 1, 7 => 0x402c02018d00658170100b00806000c87000130100b030060018000100b0181e33c006000360e405078270018000100b12c06014006000580100b33806001800010cd0e4050780060000402c25014510018000100c0185a0001a60000e02c0c0180500180402c0201801014007000100100b03c1e1898001c80b0f0060001a60000402c0516c6200180002c020244009c006
  | 6, 1, 8 => 0x40d839014be0018000100b0304d0600060000402c0c018d800180035c0b0f0060140060000b0080f078270018000100b030061d0006000043580c01805355800030060145a09c0060000402cd40180500180002036018050d40060000402c06014d30018000102501805168006000100100b008480158000400402c0203cd260000b03005144270018000100b03006344006
  | 6, 1, 9 => 0xb020390141e0018000100b030061c40060100302c3c1a01e001c000100b0300636c00600004028060145a0018000400402c020145b6000080d8390141e00180002c080e4050d40060000402c060141e3698000100b0c84801400600004008240785a0018000100b204060001a6000080d8060141e0018000bc0b008480142d60000402c0a014510018000100b36406078006
  | 6, 1, 10 => 0xe2020360181e00180002ce2020060d40060000b0300609c000698000100b384680780060000402c02018e000180037c0402c020180060000402c3e0244000180037808018050780060000402c061486200180002c810180509c0060000402c25018000698000100b00824294006000040085b168000698000100b374dc0140060000400c0b0084d0018000100b03016060006
  | 6, 1, 11 => 0x402c0c120050018000100b028060001a60700402c0c01818001c170100b008160600070000402c020183506580002c250180509c0060003a0100b0182c0018000080516c5a09c0060000402c02018e50018000100b008063902b60000402ce3018050018001dc0402c0c0180060000402c2a0181e0658000100b0c805144006000100100b0080f1018000100b030062fc006
  | 6, 1, 12 => 0xb00824078270018003b00402c12018006000040d8390143500180002c083ac050780060000402c0c0180900180002c32018053a80060000402c060d02c00180002c8102006014006000043a40b008060018000100b018053a0006000080d8060145e0018000100b0300639c0060000402c020141e3998000100b030dc0600060000b388080e41e0018000103201805168006
  | 6, 1, 13 => 0x402c25018053bd80002c080e405178006000040b802018a20018000100b3b8120180060000402ced0181e00180002c0a0180509c0060000b02006014930018000100b1a8c30780060001c0803e018050798000400402c0203c3d6000100100b008061498000cc080d80601400604c0b0f0690181e001c000e8040b802018006000040084d0605a0018000703f00824078006
  | 6, 1, 14 => 0x402c0c3d0050018000100b03068060006000040b802018340018000100b03005144006000040b802018a700180002c0201805078f36000170100b0081100180002c25020060140060003a0100b048060018580100b008061300070000402c0c018c30018000100b218470780060000402cf201805001800010f102c02100006000040d8f00141e001800010360e405078006
  | 6, 1, 15 => 0x1c06c0d008050018001c80b02006014006000043e8060141e0018000100b3e40c01800600004030060145a001800010f8008061bc0060000402c0c018f70018000100b048060d0006000040a40b0182c0018000102e018051880060000b0f006014f600180001026008061bc0060000402c0c018f50018000100b0c8060001a600004008060a05a0018000cc0b02039014006
  | 6, 2, 0 => 0x1305c0b0080600180002c080141e1080060000402cfc1a01e00180002c320180509c00606c0402c02018000adc000400402c060142c6000580100b030060018000103e0145b1680060000402cfb0180500180002c0c018053a800600003008060f4270018000100b32c060d400600045020360181e001800010031a468078006000100e80402c0c01980002ce202006178006
  | 6, 2, 1 => 0x40a40b048060018000100b204060140060000402c3e0901e0018000cc0402c020181960000402c0c018000ad8000400402c02079026000080d806014460018000100216d01168006000100100b40006015800010021200516800607004034020181e065c1c3fc0201805078007000100100b030060d1800010810d8060140060000402cfe018050018000100b09406014fd6
  | 6, 2, 2 => 0x3a02c08018350018000100b0310701400600004094070180500180002c080e405118006000c502c06014620018000100b03091144006000100102e008060158000100b204390140060000402c0c01800069800010360e4051780060000402c3e0180541980002c08164060780060000402c0c019050018000100b030064100060000b0084d060270018000100b00903060006
  | 6, 2, 3 => 0x40040080f0785a60000402c02019080018000400402c1201805600033010360e4050018000e8080d806078006
  | 7, 0, 0 => 0x3a0100b42c060780070000402c020190a0d400700033008060145a09c007000040f83601805294007000040f8390141e1680070000e0100d008050780070000402c0601509188007160040340b008060780080000402c060f4620001a7000100e80402c3e0181e70000400c0b008060f40070000402c020180522c4170003a02c020183d09c007000130100b008680780070000402c020181824c007000000100b09406014006
  | 7, 0, 1 => 0x402d12008061180070000402c3e0141e1444170000b018180786209c0070000402c0c018680140070000402c06015111880070003a01002078511680070002902c020188309c0070000402c2a018054400070702f03402018050780080010f02c3c0180510000700033010d600806014d57000040c40b030060140070000402c020181e4380070000402c062881e1880070000402c060d43418800700004434060141e430007
  | 7, 0, 2 => 0x402c02018054680070000402c02078510006e7000040a51902c02018007000330100b008063600070000b020060141e460007000330100b008061d00070000b008080181e0001a70000402c02014b1144007001170100b008060780070001001002018050f45a7000580100b0f8060780070000402c02018054580070000402c024541e1440070000402c02018800001a70000402c0c019140140070000402d130180524c007
  | 7, 0, 3 => 0x3a0100b0080c018007001220100b00806014007000100100b00806015217000040a40b009200780070000402c060151f460007000043580b008060782b70000402c020151e1440070000402c02018054740070000402c160141e188b570000403402018051bc0070000002c0c0180509c0060000402c3e0e4a90780070000402d1c008060d0007000330100b0084d0600070000402c2a0141e14400700004008060151b168007
  | 7, 0, 4 => 0x44982902c02018007000044940b0081e0001a7000560100b00824078007000100100b01805078a37000040080606040168007000170100b008060001a700004008360141e1440070000b00806014c109c007000100100b008750141e70100b1a406490050780080000402c06078a7188007000100100b008061001a70000402ca40f8060140070000402c020181e48c007000043c40b008060780070000402c0c01805000417
  | 7, 0, 5 => 0x40081e0d051168007000040a8060141e1680070001c0106a0180507800700004008060785a0006e70000402c3e018741180070001c0103700806014007000770400402c020785170010f02c3c01818078007000330100b4a4060140070000402c02018054a0007000040f8060141e1684170000402d1c018051880070000b008060f43409c0070002902c020184009c0070000449c0b2d0060780070000402c0201846000c87
  | 7, 0, 6 => 0xc702c3e018050780070000b008064b41e09c0070005d02c020141e1440070000402c020192c0780070000402c02018054ac0070000402c3e018181180070100d02c020181e0002b80000402c02014514a80070010f0100b030060140070000402c3e0e4052940070700403402018050f400800004008060151e168007000000100b008240780060000402c02018050b00070000b00806014d009c0070000402c0218c06294007
  | 7, 0, 7 => 0x720100b008060600070000402c02030060d00070000402c06078621fc0070000402c3e018052ac0070000402c020580907800700004008064845a0001a70000402c02018353dc0070000402c02018054c80070000b018050f46209c007000044c53001805078007000330100b0080636c007000040f8360181e0001a70000402c3e018350001a70012f05c0b008060140070000402c02018054b80070003a0100b008a5144007
  | 7, 0, 8 => 0x40081e1445a1fc007000100e80402c02018357000040340b0f8051000070000b0181e188274dc007000100100b00806015367000330100b008160600070007704004008060785a70000402c76018050d4007000100113502c020180570003a0100b0f8061000070000402c02014404d0007000040141e144621680070000b008060148009c007000330100b008061c40070000402d330180524c007000000100b02806014006
  | 7, 0, 9 => 0x580100b008060d40070000402c6a018051180070001702c020180509c007000330100b030060140070000402c020181e3dc007000040a40b00816078b570003a01002018a51680070000402c3c0180522c007000330100b4e4060140070000402c0c018051880070000402c250300601400700004008061185a0001a70001002c0201805100277000044e00b0080607800700004008060145a4a80070000402c8601805100007
  | 7, 0, 10 => 0x560703f008060780070000402d3d0141e4f00070005602c020181e09c0070000b008550141e09c0070000402c3e0145e1440070000402c02058c30780070000b008060153b09c0070002f02c02018051182d70000402c0229434144007000130100b008061180070000402c02018054e80070000402c2a018052940070000402c3e2441e1440070010f02c3c018050f4007000040a40b018351880070000402c02294a7144007
  | 7, 0, 11 => 0x100100b008060f41a70000402c3e0e4052b8007000043343e018050780070000b008051185109c0070000402c3e018400d000700004008360180529400700004008390141e1680070000400806015401680070000402c3e018051300070000402c020601e4fc007000100e80402c020181e7000040a40b470020180070003a0100b008064f80070003302c02018270001a70000402c3e0e41e0001a70000402c060144028c007
  | 7, 0, 12 => 0x1002c0201818078277000100100b008060151170003a5180402c0201800700004008060603d1680070000402c060154528c0070000400806294a7168007000040a40b0181e1880070000402d4401805078007000100100b008060d434700002018054845a09c0070000402c0529451188007000040a40b50c680780070000402d42030060140070003e0d8060141e09c0070000b0f8060143509c00700004504060141e168007
  | 7, 0, 13 => 0x720100b03006014007000770cc0402c020180070100302c020f0060780080000402c020601e524007000040a40b42c06078007000040f8060145e1680070700402c02018090780080000402c0201805520007000100102902c3e0181e70000402d120181e1880070000b008061340509c0070000400806294341680070002902c020183d09c0070000402c02019030140070000451c690141e144007000040980b0f806078007
  | 7, 0, 14 => 0x402c060601e28c0070001b0100b0f80601400700002018051185a09c0070012f008660141e1680070000402c02018350002b70000402c02480051000070000402c060154c1880070000402c02048060140070000b00805144274d8007000100100b018050d46270000402c02078510014b7000040a402078511680070000402c060141e5280070000402c0201818484007001460100b00806288007000330100b0f805144007
  | 7, 0, 15 => 0x1460100b0080629c0070000402c6a018055340070000402c020191e0001a7000040a40b0080c018007000100100b47002018057000330100b008480140070000402c0607862000c870000001003008060f40060000402c2a0181e0001a70003a0100b0080620c0070003a0100b1a806078007000040180529462168007070330100b008060600080003a0100b0dc020180070001c0fc3e018050780070000b0f8060141e09c007
  | 7, 1, 0 => 0x100100b01805078627000330100b0080639c0070000402c060153e188007000040d8060141e4600070000402c06014354600070000402c61018050d400700004008360181e0001a7000330103e018051680070000b0f8390141e09c007000100100b50c680141e7001460100b008060d00070000b008630181e09c0070003a0100b0f8060f40070001702c020f0060140070000402c020e40529400700004008062945a1fc007
  | 7, 1, 1 => 0x402d50018050780070000402c3e0180553c0070003a0cc0402c061880070001002c02018050f42770000402c1e144620001a7000040340b03006014007000000100b0c8060140060000400c0b0081e1440070003a02c020785109c0070000201805168274d80070700402c02018c30780080000402ce1008060780070000402c86018050f40070003a0100b53806078007000040a40b0f80620c007000560100b00806340007
  | 7, 1, 2 => 0x12f02c02198052940070000402c6a0181e0d00070000402c37008060d00070000402c0201552144007000330100b00806024007000040a40b008a51440070000402c020192a0001a700010010020141e1445a7001460100b01805188007000044d40b00806060007000040f836018052f80070000b008060151b09c0070000402c060141e28d1870000402d51030060140070001c0100b008240780070000402c3c01435144007
  | 7, 1, 3 => 0x3a008060785a09c007000100100b0080c018057000040a40b0f8061000070000402d56018050780070000402c020184636c0070003a0100b008065540070000402c02018055500070003a0100b008065140070000b008060604009c0070000402c060141e4600070000402c060143d28c0070000402c6101805078007001530100b008060780070001002c020181e09d3770000402c3e01805304007000100cc0402c86018057
  | 7, 1, 4 => 0x402c06014831880070000402c3c1a018078007000100102902c020183570003a0100b23806078007000040f006014351680070000402c37018051880070003e02036018050780070000b0f808018050d40070000451c6901805294007000040980b008060d40070003a010d600806078d57000040181e1885a0001a70000402c020181e1480070000b0f8060141e09c4170000400c020181e1680070000402c3e0183d0d0007
  | 7, 1, 5 => 0x3a0100b008065680070000402c020181e5640070000402c0205818118007001580100b008060140070002f02c060141e1882d7000040a402018a5168007000330100b01834188007000130100b0181e1880070000402c390141e4600070000402c020188b55c0070000b008060151e09c0070000402c3e018053400070001c0fc2a018050780070000b0081e0d05109c0070000b0a8060141e09c0070000b00806078270006e7
  | 7, 1, 6 => 0x4008062441e1680070000402c0657c1e460007000100100b008052945170015c0100b008060780070000402c060141e5780070000402c3e018052000070000b0141e1446209c0070000402c02480050f40070000402c020181e5740070015c1740b00806078007000330100b0080630c0070000456c0201805118007000020d8060141e09c0070003a0100b008ac078007000000100b0084d0600060000402c0201493144007
  | 7, 1, 7 => 0xb00806014274a8007000100100b448020181e70000402c0c0c0060140070000402c3e0180547c007000330100b0080514400705c040340b00806014008000020181e0d05a09c007000170100b048060140070000402c02018055840070000402c02019550d0007000770400b008060782770000402c02019450d00070000402c0201805580007000100102902c020181e70000b0f808018050780070000402c3e0185e0001a7
  | 7, 1, 8 => 0xb0f8080e40507800700004008062481e168007000170100b0f8060140070000402c060141e460417001460102902c020180070000402c06294620001a70000402c06060351880070000402c0c58c060140070000400c0b008062940070003a02c02018a509c007000040080601493168007000100100b0f8060144070000b00806118270001a70000402c020181e5880070012f02c6119805078007000330100b00868060007
  | 7, 1, 9 => 0x4358060141e188d57000560100b0f8060780070000b00806100274dc007001671740b00806014007001660100b030060140070001001002018052945a7000040a40b00806390007000060141e1885a09c0070000451c690181e0001a7000330100b008063d40070000402c06015551880070000402c0601545188007000100116502c020181e70000402c3e59006078007000044940b0f805078007000040080510051168007
  | 7, 1, 10 => 0x402c3e014461440070000402c063601e188007000770100b008061180070000b0080609d360001a70003a0100b008060781970000402c061d01e1880070003301002018051680070000b008390141e09c007000020181e1687f09c007000000100b008060a0006000330100b008063dc007000330100b0f8060001a7000040342600806078007001670100b008060140070010f02c3c0141e1440070000402d1c00806060007
  | 7, 1, 11 => 0x2f0a40b008060782d70000b00806294a709c0070000402c020180553c007000100100b008060153e70000402c02018912940070000402c02018055a80070000b00806014275a4007000040f806015211680070000402c060155a1880070000402c691a018078007000044940b194050780070000402c2a018053400070000402c3e5a006014007000040a40b1a806078007000330100b3e4020180070000402c3e01805330007
  | 7, 1, 12 => 0x400818078511680070000b0f8060145e09c0070000b0f808018050784170000402c020181e5b80070000b008060141e5b40070000402c3e0184d014007000100e8330100b008067000000100b03006014006000040a40b0f8060f40070000b008062943409c007000045b00b00806078007000720100b00805144007000100100b0081e1441a70003a0100b030060780070003a0100b008065ac0070000b008060603d09c007
  | 7, 1, 13 => 0x402c0201974078007000040f80601446168007000330102902c061880070000402c02018055cc007000331600402c020180070012f0100b0084d014007000100100b009720181e70003a0100b008091000070000402c02018055c40070002902c020785109c007000105180402c020180570010f0f0060141e1680070000402d422d006078007000100e80402c020197070003a0100b008065bc007000044c40201805294007
  | 7, 1, 14 => 0x10010020181e1681a70000402c060786236c0070003a0100b018461880070000402c060141e5dc0070000400cd6008060780070000402d12008061000070000202036018050780070000b00808018050d40070000402c02030060600070000402c060141e0b00070000402c3c018350001a70000402d76018050780070000400806014981680070000b018052946209c0070000402c025d406078007000041280b00806078007
  | 7, 1, 15 => 0x3302c3e0180509c0070000402c0c0181e0d0007000040a40b008065540070000402c02018570140070000402d13030060140070000402c3e18c060780070000402d7801805118007000040a40b00806514007000100100b00806014837000100100b1a8060141e70000b3883e020060780070003a0100b0080622c007000100100b0dc020180570000402c0c01805000b57001471a4060141e09c007000720100201805168007
  | 7, 2, 0 => 0x40a40b238060780070000402c060141e5f40070000402c020181e5f00070000402c160601e188007000040340225c052940070000402d1c030060140070003a0100b0f81e144007000100100b21806014467000100cc0402c020183470001004c0402c020181e7000560100b0a80607800700029008060785a09c0070000402d7b018050780070000402d7a008060140070000b008060157909c0070000402c061c41e188007
  | 7, 2, 1 => 0x402c06078624dc007001460bc0b008060142d70001002c020141e1442770010f02c3c018052940070000402c060156b18800700004008050f4511680070000402c020141e5f80070000402c02060a5144007000560100b008060d40070000402c060145e4600070700402c02018051300080000456c060141e1880070000402c860141e1440070000402c3e0180546c0070000402c0201840000c87000100100b0f8060143d7
  | 7, 2, 2 => 0x402c0611834188007001830100b008060140070000402c020190a118007000000100b008480140060000402d82008060140070000402c02018056040070000402d8000806078007000330100b008060002b70000b008060f4274dc0070000402c02018930001a70000402c3e01874100007000100cc0402c060146270000402c020180547c0070000402c02018055fc00700004008060789d168007000040a40b00806568007
  | 7, 2, 3 => 0x3a0100b008061bc0070003a0100b0080661c007000046180b008060780070003a0103e0181e1680070000302c020181e09c0070000402c020188b0d00070000b008080e405078007001460100b0c8060140070000402c02018056140070000402c3e018181000070000402c02015211440070000400c021a406078007000040f836018050d4007000046100201805294007000100100b018055c062707004034020181e0001a8
  | 7, 2, 4 => 0x400806060a5168007000100100b008060155570000402c3e218060141e70000402c3e0783414400700004218060141e1680070018a0100b00806014007000100100b00806015457000560100b008060780070000402c02019890780070003a0100b0091b144007000330100b008064140070000402c050785128c007000100100b008060603570000b0181e188270001a7000330100b00806410007000046200b00806078007
  | 7, 2, 5 => 0xb008060158e09c0070000402cfc00806078007000330100b00891144007000040f836018050780070000402d8d0141e4600070000b0f808018051780070000402c02630050780070000402c060148b1880070003a0100b008062a00070000402d8b0e4050780070002902c02018a509c007000330100b01805460007000330100b1840601400700010008060141e1682770115b02c02018051000080000402c3e01805478007
  | 7, 2, 6 => 0x402c02018a52740070000b008062441e09c0070000456c02018056540070000402c6a01805100007000100100b008060155a7000770100b0181e1880070000402c020180565000700004008750141e168007001930100b030060140070000402d3d0601e18800700004008060141e6480070000b008060159109c007001900100b008060140070000463c060141e460007000100e80402c860181e700004008061005a0001a7
  | 7, 2, 7 => 0x44d40b008051440070000402c020186f0d00070000402d12008060f40070000402c02019870d00070000402c060141e65c007000040f806078341680070002f02c02018051002d7000040a40b00806078197000130100b008061000070010f02c3c0181e0001a70000b008060145e09c0070000402c020186f29c0070000402c3e01805078a370000401805078a31680070000402d9600806014007000330100b00907014007
  | 7, 2, 8 => 0xb66c3e018050780070003a0100b00806668007000040a40b008065ac0070003a0100b008351440070003a0100b0f8062940070000402c02018463dc0070000b008060149309c007000040a55b00806078007001460100b008060600070000402c3e018460001a70002f0100b00806078c870000402c3e018054a80070000402d9901805078007001980100b03006014007000040f8360e4050780070000402c3e0e4050d4007
  | 7, 2, 9 => 0x400402c0203c1e60000402c0639c1e188007000000100b0080516c0060000402c060146f1880070000402c0601587188007000100102902c020197070001002c02018052942770000402c060159c188007000720100b008060001a7000100cc040a40b0080670003302c3e020060140070000b008051005109c0070001c0100b03006014007000040a40b03006078007000330102602c020180070000b008062481e09c007
  | 7, 2, 10 => 0x402c9001805078007000046780b008060140070000402c65018050780070000402c6a018180780070000402c3e3c0050780070000402c3e0e405078007000040f8060785a1fc00700004009200141e1680070000403429008060f40070000402c3700806060007000100100b00806078db70000402c020141e674007000040340b008c3078007000100e80402c020184670000402c020183d000c870000402c0546c51188007
  | 7, 2, 11 => 0x402c3e018180f4007000130bc0b008060780070000402c02018056800070000402c020180567c0070000402c06014a528c0070000402c060241e1880070000402c1f01805078007000040a40b01846188007000040f836018050784170000402c3e018050d44170003a0100201835168007000580100b008061180070000402c3e018740f40070000b008060157009c0070000402c021d4052940070003a0100b0081e144007
  | 7, 2, 12 => 0x40a40b0f81e1440070000402c02018056940070000b008180785109c00700056011a4008060780070003a0100b1d8060d40070003a0100b0080668c007000043783e018050780070000402c02019a22940070000402c3e0195f0780070000402c2a018050d40070000402c02018350006e7000040a40b0080622c0070100b1a8060141e0006b80000402c02015a11440070000d008970141e09c00700002018051005a09c007
  | 7, 2, 13 => 0x402c02018056ac0070000402c020188336c0070000b00806015aa09c0070003a010020181e168007000100100b008061183470003a0cc0402c0c0180070000402c0c6a4060140070000b0f8060144609c0070012f02c3e198050780070001c0100d00805100007001220100b018051880070000402c026a01e1440070000b008060142769c007000100100b030060141e70000402c0201805698007000330100b01818188007
  | 7, 2, 14 => 0x4008060d4341680070700403402018053400080007202c020180509c0070001002c020181e09c1a70000402c2a018050780070000402c3e0141e6bc00700004008060f45a0001a7000770400402c02018357001460100b030060140070000402c060159a1880070000402c060141e6b8007000040f8060141e6b40070000402d78018056b00070000402c064281e1880070000402c050d4511880070000b008060149809c007
  | 7, 2, 15 => 0x100100b01805118627000130100b008060f40070000b00808018051780070000402c3e018055e4007000040a40b008066c400700002018180785a09c0070000402d1c00805144007000040a40b008066c00070000402c0630c1e1880070000402c6a018050f40070000402c02018185540070000402c02018185140070000402c6a0187107800700004008062881e1680070000402c70018050780070000402c0201805478007
  | 7, 3, 0 => 0xb020060e4050780070000402c37030060140070000402c05078511880070000402c06078a30001a700004008160141e168b57000100100b008060148b7000040a40b0091b144007000046cc0b008060780070000b0f806014274d8007001b20100b00806014007000330100b018050b00070000402c02018460002b7000040a43e0181e1680070002f02c02018050f42d70000402c02019210001a70000402c3e0e405078417
  | 7, 3, 1 => 0x402c02018054a800700004008360e4050780070001c0102600806078007000040a40b5e006078007000330100b030060d00070000b008060789d09c007000100100b0f8050785170000b008050f45109c0070010f02c3c01805304007000d70100b008060140070000400806078a71680070000402c680601e188007070330100b008060001a800004018050d4621680070000402c020184036c0070000402ce20f806078007
  | 7, 3, 2 => 0x3a02c3e0181e09c0070000b0081e144274dc0070700402c020184d014008000100100b03006014007000046dc0b0181e1880070003a0100b008066d80070000402c0205818100007000040980b008066d40070003a0100b00806294007000100102902c860181e70000402c06014464600070000402c063d41e1880070000447002018051680070000402c61018051180070000402c06015a3188007000046d00b0f806078007
  | 7, 3, 3 => 0xb00806060a509c0070000402c060141e6f00071581c0100d00806078008000040f836018051780070000b218060141e09c0070000402cf90181e1880070000402c02030051440070000401805078621680070000402c3e0181e6ec0070000402c02015ba1440070000402c06078623dc0070000456c02018051000070000450c680141e168007000100100b21806015b9700004008060141e6e00070000400c0b0f806078007
  | 7, 3, 4 => 0x402c020181e6f80070001c1600b008060780070002f0100b0c806014007000100100b0080546c517001460100b008480140070000442c060141e1680070000402c3e20406014007000040a40b008351440070000402c0201805500007000040a40b0f806294007000100100b008060146f70000402c06015bd188007000100100b00806015877000044d40b008060001a7000100103e018050785a700002018050f45a09c007
  | 7, 3, 5 => 0x402c0201805704007000020181e168274dc007000560cc0402c02018007000330100b008550140070000b008750141e09c0070000402c3e3ac050780070000402c3e018056440070000402c02019c02940070000402c3e018056380070000b00806100270001a70003a0100b008062ac0070000402c02018055a40070007202c020f0060140070000b008060152109c0070003a0100b008066fc007000100e80402c06078627
  | 7, 3, 6 => 0xb0f8060783409c0070003a0100b00824078007000040080c01805168007001c30100b0f8060780070000402c200f8060141e7000580100b0181e1880070000402c020195f078007000100100b008060241e7000330102e00806014007000100102902c020184670000b01805078a309c0070000402c3e018910780070000b02069018050780070000b0f80801805118007000047083601805078007000040980b00806118007
  | 7, 3, 7 => 0x770100b00806100007001c70100b008060780070000402c0201805718007000100cc0402c020181870000402d120081e1440070000402d431a0052940070003a0100b0181e4600070003a0100b184060780070000402c3e0180524c0070000402c0c01818078007000044c43e018050780070000b008060141e7142d7000040a40b0081e144007000330103e0d8060140070003a0100d02c02100007000047106901805078007
  | 7, 3, 8 => 0x402c020183d36c0070700402c02018181000080000402c6101805444007000100100b008060159a7000100100b0181e0d0627000100100b008050d45170000402c020141e6bc007000000100b00806148006000047240b008c30780070000402c06015b61880070000402c3e0e4051780070000402c0248005720007000040340b1840507800700004008060141e6b40070000402c3e014401440070000402c06014a5188007
  | 7, 3, 9 => 0x402c3e634050780070000400c0b008060d40070003a02c020183509c0070001072c0402c020181e7000040340b008051300070000b00806294274dc00700004008970141e4d00070000402c06060461880070000402c0207851000c87000100100b0080630c1e7000330102902c0c018007000330100b0f8060140070003a0100b008061300070000400805294511680070003a0100b009070780070000402c0201805728007
  | 7, 3, 10 => 0x402c610181e0d00070000402c3e018057380070003a7340b008060780070000402c3e1d01e1440070000402c02018057300070000402c06078620002b70000402c02058180f4007000040343e25c05078007000040f806014401680070000463c3e01805078007000330100b008061100070000402c020181822c007000040a40b008066f400700004448020181e168007000040340b008400d00070000402c060d4620001a7
  | 7, 3, 11 => 0x402c020181e7400070000b25002018052940070000402d1c008060001a70000402c3e018051784170003a0100b018401880070000402c3e0601e1440070000456c02018050f4007000100100b008680601e70001001002018050d45a7000330100b0f8390140070000402c0232c06078007000100100b008050785170003a02c3e02006078007000330100b008630180070000402c0607834460007001cf02c3c01805078007
  | 7, 3, 12 => 0x402c3e018052600070000402c3e018056a8007000046103e018050780070003a06c0402c020180070000402c020181e74c007001460100b0080514400700004008060785a000c87000100100b00806015a37001d20100b008060140070000402c020181e7440070000402d78018051000070000402c6a01805668007000040340b014401880070000402c064141e1880070000402c064101e1880070003a0cc0402c02144007
  | 7, 3, 13 => 0x40f8061d01e168007070040342a01805078008000720100b0f8060140070000b008060150909c0070000b008060f4270001a7001d602c060141e4600070001b0100d02c02014007000040f036018050780070000402c020181e6ec007001d50100b008060140070003a0100b0194518800700010011b702c020181e70000402c020184c0d0007000100100b218060144070000402d8021806078007000040a5d400806078007
  | 7, 3, 14 => 0x40d8060e4050780070000402c02018181bc007000040081e1445a0001a7000040a40b008066d80070000402c020181861c007000040f8060601e1680070000402c02204060140070000b008060151109c007000100100b3e4020181e7000040a40b008062940070001001002018050785a7000100cc0402c0c0180570000402c91078511880070000b008062881e09c0070000b008060d43409c007000100100b00806078f77
  | 7, 3, 15 => 0x402c060158128c0070000b008160141e09cb570000402c060143575c0070000402c020190a1000070000402036018050780070000402c08018050d4007000041143e0d8060780070000402c060144c1880070000402c6a0141e1440070000b0f8080181e0d00070000402d12008062940070000402c3700805144007000330100b0f8060144170002902c3e0181e09c0070003a0cc040080616800704c043580b00806078008
  | 7, 4, 0 => 0xe80402c0c0180060000402c3e0143d144007000770100b008060f40070000402c02030060001a70000b00806078a709c0070000b00808018051180070000b018050d46209c0070002f02c020141e1442d7000330100b00834144007000130100b0081e1440070002f0100b03006014007000330100b0a806014007000330100b008060006e70014601002018051680070003a0100b008067600070000402c0610034188007
  | 7, 4, 1 => 0x3a0100b008063040070001c06c0b008060140070000402d4e0141e1440070000402c0651434188007000047706901805078007000100102902c0607862700033010020d8060140070000476c0b008060782b7000101600402c020181e70001c0fc020181e0d0007000040980b0181e1880070000402c060141e7680070000402c0c018051440070100b00806764050780080001b0100b008060d00070000402c3e0181e274007
  | 7, 4, 2 => 0x10ff02c020180507800800077040330100b0080670000b50c680141e09c0070000400c0b008160780070000402de0018054a80070014602c02018053a80070000402c3c0e405078007000041a8060141e1680070000402c450f80607800700004008060785a77c0070000402c3e0141e108007000330100b014511880070000402c020184c7780070000402ddd0141e1440070000402c020180524c0070000402c02019b036c007
  | 7, 4, 3 => 0x1002c3e018050782770003a0100b00806340007000331740b00806014007000040f8060143d1680070000402c02294510001a70000402de00180507800704c0402c021a406078008000560100b00806118007000000100b018050b00060001c0fc060141e1880070002f008060141e1682d7000040a40b008240780070003301002018341680070000b018050786209c0070001b0100b0180518800700013010020181e168007
  | 7, 4, 4 => 0x20141e1445a09c007000040f83601805118007001e20100b008060780070000402c080e405078007000040a40b008065500070000402c06015e11880070000b020061a0050780070000402c0201555144007000ec05c0402c020180070000402c02015451440070000b42c060141e09c007000040a40b0181e4600070000b008060787f09c007000040a40b184060780070000402c02094060140070010f02c3c018050d4007
  | 7, 4, 5 => 0x1e702c020181e09c0070000463c02018050780070000402de601805078007000100100b008060604670000402c3e1d4050780070000402c02018403dc0070000402c02018057940070000b0f8060141e7900070003301006014621680070000402c3e018400001a70000402c02634050780070000402c3e0180548400700004358020141e144d570000402c0278c1e144007000000100b030060d00060003a0100b0183d188007
  | 7, 4, 6 => 0x402c060141e7a800700004008062945a0001a70000400806060351680070002f0100b00848014007000100100b218060143d70000b0080c0180509c007000040a40b00806130007000330100b0083901400700033010020185a1fc0070000402c06015e9188007000100100b008060d41a70000402c02018051480070000402d78018050f40070003a0100b00806200007000040a40b018831880070000402c3e018057a0007
  | 7, 4, 7 => 0x402ded0a8060780070000402cc4018050780070002902c3e02006078007000107b00402c02018057001eb0100b00806078007000100100d02c02014407000130100b008062940070003a05c0402c020180070000402c06014c1188007070041a4061a005078008000040080601555168007000040080601545168007000100e80402c020184070000402c6a018052940070000402c3e164060780070002902c020183509c007
  | 7, 4, 8 => 0x330100b030060600070000402c32018052940070000402c02018053d800700004008063601e1680070003a0100b00855078007000330102902c0214400700004008061d01e168007000100100b01805079187001ef0100b00806078007000100100b184060141e70000402c060f4341880070000402c020190a0f4007000040a40b018401880070003a0100b008064ec0070000402dee00806014007000580100b00806100007
  | 7, 4, 9 => 0x402c020785136c0070001b0100b028060140070003a0100b008461440070000b008080181e0d00070002902c020181e09c0070001b0102902c020180070000402c06014d0188007000000102e008060140060000b008660141e7c0007000100100b008910785170000402c02018800d0007000044d40b0f8060140070000b008052945109c00700004008060155a1680070000402c690e4050780070000402c3e0e405118007
  | 7, 4, 10 => 0x3a0100b008061340070000402c86018050d4007000100100b008061003470000402c02028060140070000b0f8060144009c007000100100b008060144c700033011471a4060140070003a01002019211680070000402c02018830002b70000400c0b008067c80070003a0103e0d8060780070003a0100b0f8060d4007000040a40b019451880070000402c0c019f1014007001460100b008060001a70000402c3e018054d8007
  | 7, 4, 11 => 0x402c37008060001a7000100102602c020181e70000402ded0080607800700002018052945a09c0070003a0100b7d0060780070000402c02019f3078007000040340b0084d014007000000100b048060140060000402c0c018050b0007000044940b0081e0d00070000b020060141e188007000040340b1a805100007000330102900806168007000170100b008060d00070000402c06014801880070001002c02018050d4277
  | 7, 4, 12 => 0x402c02018400002b7000100100b018051006270000402c0c0141e1440070003a0100b0f8060780070000402c3e018051184170000402c060158118800700004008060785a36c0070003a01002018461680070000b0080607827000c870000b7e0060141e09c0070000402c020141e7dc0070001002c3e020060141e70000456c020141e1440070000402c02018057d80070100b7d4061a0050780080000402c6a0181e0001a7
  | 7, 4, 13 => 0xb02036018050780070003a0100b03006014007000100100b008055c05170000402d640181e188007000044940b0141e1880070000402c3e018054240070000402c3e0183d0001a70000402c2a018051180070000402c02018460006e70000402c027e418078007000170100b018051880070000402c060143528c007000000102902c0c018006000100cc0402c020145170000402c02058052600070000402c020581868c007
  | 7, 4, 14 => 0xb0081e144270001a70000402c550141e1880070000b0f8060601e09c0070000402c3e018054440070100b7e8061a005078008000100703f008060141e70000402c060153b1880070000400806484341680070001002c02018050782770001006c0402c020180570000b008060153e09c007000040f8360181e0d00070000402c3e018350d00070000b0f8061d01e09c00700004008061c41e1680070000402c020183d3dc007
  | 7, 4, 15 => 0x402c020141e7f8007000567f40b008060780070000b008060141e7900070000402c61018051000070001c0f069018050780070003a0100b24006078007000330100b018620001a70000402c3c01805178007000330100302c020180070000400806015fc1680070000402c06015fb1880070003a0100b0f8390780070700b0f0061a005078008000100100b0180551462700004008160601e168007000560100b0181e188007
  | 7, 5, 0 => 0x3a0100b0080646c007000040180548462168007000100cc04008060145a70000402c060141e28c0070000402c06016001880070000402c3c0180524c00700004030060141e1680070000402d680180518800700004008060785a4dc0070000402c02018057fc007000100e80402c020183d70000402c06014cc1880070000402c051185118800700004008060156b1680070014602c020180509c0070000402c0601440460007
  | 7, 5, 1 => 0x402c02019550001a700004008060145b1680070000402c06134051880070000402c02019450001a7000040a40b0183d188007000048080b03006014007000048040b008060780070000402c02480050d4007000580100b008060f40070000402c0801805178007000100100b018180786270001001002018055c05a7000040080611834168007000100102902c020188370000402c020148b144007000770400402c02018467
  | 7, 5, 2 => 0x40340b008181000070003a0100b0f8060784170002902c02020060780070000b008060148309c0070000b1a8060141e09c007000330100b00806244007000040a40b008062000070000b0dc020180509c007000000400402c0c018056000020181e168270001a70000402c02018a536c007002040100b00806078c870000402c060141e80c0070000402d1c0f8060140070000402c0216406078007000770100b0081e144007
  | 7, 5, 3 => 0x4008060148b1680070003a0100b0a806078007000040080601606168007000040980b00806100007001d602c3e01805078007000044640b008060140070000400c0b00868078007000040d8061a0050780070000402c061d01e460007000100100b00806014c170003302c020183409c0070001302c020181e09c0070000402c3e018058140070000402c3e0e41e0d00070000401805118621680070005f0100b00806014007
  | 7, 5, 4 => 0xb538060141e09c007000170102902c020180070700402c02018052600080100d02c02014400006b8000330100b008062480070000402c02018058240070000402c88008060780070000402c0201805820007000100100b008060f4347000100102902c020184070000402c06078a381c0070003a0100b008064780070000b0f808018051000070000b0f8060143d09c0070000402c060601e4600070000402c6101818078007
  | 7, 5, 5 => 0x3a0100b078511880070000b0f806078274dc007000330100b780060140070000402c020c8060140070020c02c08018050780070003302c060146209c007000100100b00806014d070003a010020d8060780070000402c630181e1880070000402c0c018052940070000402c020146f1440070000402c02015871440070000402e0b018050d4007000040f8050785116800700077010020181e1680070000402c0201a0a078007
  | 7, 5, 6 => 0x3a0100b008064a8007000040a40b009680180070001083c0402c02018057000040a40b00846144007000048380b008060140070000b00806294270001a70000402d780141e1440070000402c060151b1880070000b008060603509c0070000402c3e030060140070000402c068341e1880070000402c020183d0002b70000402c060159f188007000100100b018050f46270000402c4e008060780070000402c0201818130007
  | 7, 5, 7 => 0x402c2a0181e0d0007000330100b798060140070000402c06015a51880070000b008060155509c0070001002c02020060141e70000b2503e01805078007000100100b218050785170003a1740b008060780070000402c02018a74780070000b008060154509c0070000402c02019c04780070000b0f80801874078007000040a43e0d806078007000040a40b0f8060d4007000040080601610168007000100100b00806014807
  | 7, 5, 8 => 0x100100b600020181e70000402c020151d144007000040a40b008061340070000402c6701805078007000040080546c511680070000402c0606040188007000041a4060141e848007001460100b00806014ef70100b0f069018180780080000402c0284406014007000d6008060141e09cd57000040080639c1e1680070000402c020191e0d00070000b0f80801818078007000040340b00871100007000330100d00897014007
  | 7, 5, 9 => 0xb008060155a09c007000100112502c020141e70001b0100b008060600070000402c020181e8500070001005c0402c020180570000b008063601e09c007000330100b018057a800700004008360181e0d00070000402e13008060140070001c01003008060780070000b008061d01e09c0070003a01006078621680070000402c060143d4600070000402c81018050780070000402c61018050f4007000330100b00818144007
  | 7, 5, 10 => 0x48600b008060780070000402c0606145188007000040a40b0f806078007002170100b008060140070000402c060151e18800700004008060241e1680070000402c02018058580070003a0100b008390780070000402c1e0d051188007000045e0060141e1680070000402c02018058540070000402c024281e1440070000402c06078620006e70001c0fc02018180780070000402c3e014a5144007000100100b009640181e7
  | 7, 5, 11 => 0x100100b008051185170000402c02120052940070000402c0c01805000d570000402c02019c0078007000040d8060141e1880070000402c02018344a8007000040a40b03006014007000100cc0402c020181a70000402d120f8060780070001c08002018050780070000402c0c0181e0001a70000b2083e018050780070001001086018050785a7000101580402c020181e70000402e19008060140070001302c020f006078007
  | 7, 5, 12 => 0x40f806014a51680070000402c02018050ec007000040980b008060f4007000770400402c06078627001460102e008060140070700402c02018400001a80100d02c020181e000c880001001002018054845a7000330a40b0080609c0070003a0100b0f806178007000040a40b0f839078007000100103e0d8060141e7000100100b0f806014357000100100b009680180570000402c0286805294007000330100201818168007
  | 7, 5, 13 => 0xb008060d4274dc0070005d02c060141e1880070700435802018051000080000402c06118620001a7000000100b030060600060000b00806078db09c0070000400c0b008061180070003a02c020184609c0070000402c06014624a8007000100100b008061340570000402c060141e28e1b7000100102902c020183d70000b0f808018050f4007000040181e0d06216800700004008064281e16800700004008050d451168007
  | 7, 5, 14 => 0x560100b0080620c0070000402cdd03006014007001d602c02018050780070000b008061c41e09c0070000402c023d41e1440070000402c020188b0001a70000402e1d018050780070000402c060141e1880070000402c2501805078007000040080630c1e168007000330100b008062740070003a0100b018a51880070000002036018050780060000002c08018050d4006000040a40b0080646c0070000402c0201a1c078007
  | 7, 5, 15 => 0x3a0cc0402c3e018007000048883e018050780070000402c02078513dc0070000402e210080601400700220010020181e1680070000402c3e078510001a70000b008160601e09c007000044940b008640780070021f0100b008060780070021e1600402c020180070000402c0201809294007000046dc0b0081e1440070000402c3e018054f80070000b00808018051000070003a011471a4060780070001001002018051185a7
  | 7, 6, 0 => 0x402c02015bd1440070000b030060141e09c007000330100b21806014007001460100b0f8060140070000b008060156b09c0070000402c02490180780070000402c3e0185e0d00070000402c390141e188007000040181e1885a1fc0070000402cf90081e14400700004008680601e168007000040a40b0f8060784170000402c020180588c0070000400805078511680070003a0100b008065e4007000330100b03005144007
  | 7, 6, 1 => 0x402c060786281c007001460100b008061100070000402e24018050780070001002c02018055c0277000100e80402c020785170000402c060603d1880070000402c02030060140070000b008061183409c0070000402c06294a71880070000402c02018a548c007000040a40b00806478007000100cc0b00806014277000100100b0f8390141e7000040a40b0a806078007000100100b008630181e70000402c9900806078007
  | 7, 6, 2 => 0x580100b0081e14400700004008060785a3dc0070000002c080e4050780060000402c020186f0001a7000330100b008750140070000402c02019870001a70bc0400c0b008060780080000402c0201818200007000100100b008060151b7000040f8060785a0001a70000402c360e405078007001930100b0084d0140070000b00808018740780070000402e25008060780070000402c0629434188007000560100b00806100007
  | 7, 6, 3 => 0x435802018051bc0070000b018051186209c0070100b08002018180780080012f02c660141e188007000040f836018051000070006c0100b0f8060140070000402c3e0180520c007000330100b0180528c0070000402c02018c3294007000040a40b078511880070000402d12008060d40070000451c690181e0d00070000402c370f8060140070000b0080801818078007000330100c018051680070000402c61018e7078007
  | 7, 6, 4 => 0x170100b00806060007000100e804008060785a7000040a40b008064a80070000b008060d0274d80070700402c02018240780080000b008060148b09c007000100100b008060604070012f0100b1a8050780071600402c02058060780080000402c020181e270007000045b15b008060780070000402c0689c1e1880070000402c680141e8980070000400806015bd168007000330100b0f8060d0007000130100b0f806078007
  | 7, 6, 5 => 0x58010020181e1680070000402c02018058ac007000100100b0081e0d0517000100100b0a8060141e70000402c02018058a80070000402c0201835000c870000b0f8050785109c007000170bc0b008060140070007702c020181e09c0070000402c02015b6144007000044940b008180780070000402c021a0182940070000b008060162909c0070000402c0201a28078007000560100b238060780070000402c02014a5144007
  | 7, 6, 6 => 0x3a0100b00806178007000040a40b0083907800700010010020d8060141e7000046dc0b00806294007000040080601548168007000040f836018740780070000402c3e018740d40070000402c3e018051cc0070000b01805188274d80070000402df5018050d40070003a0100b00806644007000040a406078621680070003a0100b008066380070000402c0601579188007000100100b008060151e70012f0100b03006014007
  | 7, 6, 7 => 0x3a0100b0080624c0070000402c3e018055540070000400806015b61680070000402cf9008062940070000402c3c018350d00070000402c3e018055140070000b00808018050f40070000402c02078510002b70000400806014a5168007000100100b0141e1446270000402c02018a53dc0070000402c0c01805168007000040080606121168007000040f836018180780070000402c3e018180d40070010f02c3c01805118007
  | 7, 6, 8 => 0x3a02c060786209c007000048b8060141e188007000100100b008061181a7000040a40b0f8061780070000402c02018058b4007000100100b008060152a70000b0080546c5109c0070003a0100b008401440070000402e2c0080601400700010010020181e0d05a70000b0080639c1e09c0070001c02c3c018050d40070000b008060146f09c0070000b008060158709c0070003e018050785a09c0070000402c3e0e405100007
  | 7, 6, 9 => 0x330100b008062bc0070000b008060241e09c00700004008060d45a0001a70002902c020184609c0070000402c0507851460007000040f8060141e1f40070012f0a40b008660780070000402c610141e1440070000402c3e0180556800700033010ad02c020180070000486131008060780070000402e30018050780070000400806060461680070000402c02018058bc007000100e80402c02018a570000400c0b0181e188007
  | 7, 6, 10 => 0x560100b00806078197001460100b00806014007000330100b204060140070000402c060141e8d00070000402c02018058cc0070003a0100b008065c00070001002c86018050782770000402c028c8052600070000402c6a018050d400700004008060785a0002b7000560100b008060f4007000040a40b018a518800700010010060141e1885a70000402c02018058c4007000580100b008062940070000b0080607827438007
  | 7, 6, 11 => 0x402c060158e188007002380100b008060140070000402c3e018051004170000402e370141e1880070003a0100d008970780070003a0100201840168007000100100b008390141e70003a0100b798060780070002f02c02018050d42d700010010020181e1687f7000330100b00806288007000130100b008060d40070000402c020189329c0070000402c028d81e1440070000402c3e0e4740780070000402c02018058d4007
  | 7, 6, 12 => 0x2902c02018274d8007000100100b008060603d7000000100b008060781960000402c2a018051000070000402c02018400006e70000402c062441e188007000330102902c3e0180070000402c020144c14400700004008064141e168007000040f836018050f40070003302c020181809c0070000402c02018930d00070000402c060159118800700004008064101e1680070000402c0201a392940070000402c3e0e418078007
  | 7, 6, 13 => 0x100100b0f8060145e70000402c3e0181e36c0070000402c6a018050780070023b0100b008090780070003a0100b0f8061180070000402c020181e77c0070000b008060159a09c007000048e80b008060780070000b0181e0d06209c00700004018050791816800700004184060141e1680070000b008050d45109c007000330100b00816014b570000b0f806014a509c007000330100b030060001a70000402c060145e188007
  | 7, 6, 14 => 0x40340b008052600070000402c05100511880070000402c02015611440070000402c86018051180070000402c02018058f00070000402c062481e188007000100102902c020785170000b0080630c1e09c0070000b0f8080141e1440070003a0100b008062600070000400891078511680070000402c06014931880070003a0100b008066a8007000040980b0081e144007000044c4060141e188007000330100b0080629c007
  | 7, 6, 15 => 0x1b0100b008051440070000402c3201805078007000040080610034168007000000100b008091000060000002c0801805178006000100100b0180529462700004008060144c168007000770400402c020184070000402e3d0141e1880070000402c0c0184d0140070002f0102e0080601400706c043580b008060140080001002c02018051182770000402c0c01805000ef70003a1c80402c02018007000104bc0b008660141e7
  | 7, 7, 0 => 0x402c060141e900007000040a40b0f0060d40070000402d421d8060780070000402c2a018180780070000402c0551451188007000330100b01805188007000330100b094060140070023f0100b0080607800700010011471a4060141e70000402c020141e4fcb570000b008680601e09c00700002018050d45a09c0070001c0fc020141e1440070023e0100b1d806078007000330100b50c680140070000b008050785109c007
  | 7, 7, 1 => 0x402c020181e90c0070000b00806015a309c007000330100b008061fc0070001001029008060785a70000400836018740780070003e020060141e168007000100100b00806015797000100cc0402c3e0180570000402e42018050780070024102c060141e18800700004098020181e1680070000402c06015701880070000402c060144628c0070000402c3e0e4050f40070010f02c3c0181e0d00070000402c0201818478007
  | 7, 7, 2 => 0x40a40b008831440070000402c02018059180070000402c02018059140070000402c06014a54600070003301002014511680070000402c610180529400700004008360181807800700004034970141e1880070000401805100621680070001002c020180509d36700000010360e4050780060000402c3e018460d00070000402c02018809100070003a0100b0083d1440070000b008063d41e09c007000330100b42c06014007
  | 7, 7, 3 => 0x2490100b008060140070000402c02019e30780070000402c069201e18800700002018050785a09c0070001b01002018051680070000402c02244a5144007000720100b008060d00070000402c02018a51480070003302c0c0180509c0070000b00806078273dc007000043580b030060140070000402c18078511880070000b0f806078270001a70012f1600b008060780070000402c02018055140070000402e471a005078007
  | 7, 7, 4 => 0x492802018051bc0070000402c02480051180070003a010020183d168007000107480402c02018057000330100b00806000c270000402c3e0180522c0070003a0100b218060780070000402c06014981880070000402c06015aa188007000130100b008160780070000402c02018184a80070000b0f8060141e280007000000100b030051440060000402c8e018050780070000401805514621680070000b3e4020181e09c007
  | 7, 7, 5 => 0x40a40b00840144007000001c80b0f0060140060000402c0201805934007000100100b0f006014357070040342900806078008000100100b600860181e70000402c0c05806014007000720100b01805188007000100100b0181e1881a7000040a40b0080624c007000049300b00806078007000100100302c020181e70000402c3e018050f4417000100e80b00806078277000044c429008060780070000402c3e92c05078007
  | 7, 7, 6 => 0xb0f808018052940070002902c060786209c0070000b0f0060141e9440070003a0100b00806484007000560100b008062a0007000040980b008062940070005802c020181e09c0070000402c02018a55740070000401818078621680070000402c020183536c0070000402c02018059400070000b2903e020060140070024f0100b030060140070024e0102902c020180070000402c2a018050f40070000402c020183d0006e7
  | 7, 7, 7 => 0x402c0201805958007000330102902c020180070000402d29018050780070000402c0c1a4060140070003a0100b0181e28c007000000100c01805168006000040340b008400001a70000402d4303006014007000043e00b0080629400700004008060141e954d570000402c02018059500070000402e53018050780070003a0100b008750780070025202c3c01805078007000100102902c02018a570000402c3e29806078007
  | 7, 7, 8 => 0x402c3e018741780070000b00806015b609c0070000402c060141e960007000100100b008062441e7000000100b0080f0780060001c0fc02018052940070000402c060789d1880070000b00806014a509c0070000402c050f4511880070000402c06079180001a7000040a40b95c060780070000402c610181e0001a70000402c02058180d4007000100100b008060159170000402c3e86805078007000100100b008060158e7
  | 7, 7, 9 => 0x1001131008060141e70000402e5a1a0050780070000b008080141e1440070000402c3e0151b1440070000402c3e01818178007000040a40b008061480070001002c020181e0d0277000049640b0080607800700004008060f4341680070000402c02014801440070000402c3e018051bc0070000402c3e0180561c007000100100b008060145e70000402c020181e36c007000770400402c020183d70000456c02018050d4007
  | 7, 7, 10 => 0x40a40b0f8061180070000402c06060a51880070000b008060d4270001a7000330100b00806000c87000049740b00806014007001660103700806014007000100100b008051005170000b008060604609c0070000402c02019210d00070025c0100b008062940070000402c020184c0001a70010f0a40b0f0060780070000402c610180596c007000100100b008060149370001c0100b008060781970000402c0c01805000fd7
  | 7, 7, 11 => 0x402e6101805078007000040a40b31006078007000040a40b008b30780070026002c060141e75c0070000402d30018050780070000b00806078270002b7070130100b00806078008000040a40b008062600070025f0100b008060780070000402c060783428c0070001002c060141e1882770000402c0c018054a8007000170100b008051440070000402c020181e97800700004018050f4621680070000402c3e01809078007
  | 7, 7, 12 => 0x402c06100620001a705c0402c020580601400800002020060141e1680070100b0f0690181e0001a80000402c0601521188007000560100b0081e144007000100cc0402c020180570000400c0b008061000070003a02c020184009c007000720102902c02018007000040080601480168007000330100b0f8061d00070000b0f8080181e0001a70012f0100b008090780070000402c020153b1440070000451c6901818078007
  | 7, 7, 13 => 0x402c0c018dc014007000100100d008970141e7000770100b008060d40070001001002018051005a7000100100b0080603c1e70000402c3e01a640141e70000402c0201a630780070000b00806060274d80070000402c06016621880070000d02c020144009c007000330100b008510001a70000b008064141e09c0070000402c750141e188007000330100b0f806060007000330100b8c0060140070000b008064101e09c007
  | 7, 7, 14 => 0x1043c0b0f0060141e70000b008910785109c007000100100b0081807851700004009640181e1680070000402c02018059980070000402c06514620001a70001701002018051680070000400805484511680070000402c3e018056680070000402c02018059940070001c0fc020181e0001a70000b018050791809c0070000b184060141e09c007000040f8360141e1440070000402c3e014351440070001b0100b008060001a7
  | 7, 7, 15 => 0x402c024f4180780070000b008061003409c0070003a0100b00806444007000100100b008060149870000b008060144c09c007000100100b00806015aa70000402c0c0189701400700033010020185a0001a7000000100b204060140060000e0cc0b00806014007000100100b0f80601446700056010020181e168007000044d40b008060d00070000402e67018050780070000402c3e018c3078007000040a40b0083d144007
  | 7, 8, 0 => 0x402c02298060780070000b00808018052940070000b00806118274dc007000044d40b01805188007000130cc0402c020180070000402c020181e9a40070000402d200141e1880070000402c3e1a0180780070000402c3c018180d4007000101c80402c02018057002680100b00806014007000040f806014351680070000400968018051680070000402c3e0141e144007000040080511851168007000330100b1a806014007
  | 7, 8, 1 => 0x330100b0c8060140070000b018051006209c0070000402c02018059b00070000402c3e0180568c007000100a40b008060782770000400806134051680070003a0100b01835188007000040346a25c050780070002602c020181e09c007000040a40b218060780070000402c06014624d80070001001002018180785a7000000100b030060001a60000402c060166b1880070000402c02018059a80070003a0100b00816078b57
  | 7, 8, 2 => 0x40f8060141e168007000040a40b008750780070001b02c020180509c007000100100b008050f45170000402c3e0181e3dc007000100100b218060143570000402c0259006294007000044940b008052940070000402c02018056c00070003f008060141e9b80070000402d78018050d4007000046dc0b0f8060780070003302c020145109c007000330100b538060140070000402c02018059b40070000402c86018056e4007
  | 7, 8, 3 => 0x10020145b168006000040b802018052940070003a0100b0181e1880070000402c020181e9c000700004008069bc1e1680070003a0100b50c68078007000560100b008062940070000451c0b030060140070000b018055146209c007000040a40b0181e28c0070000402cf90f806078007000100100b008060789d7
  | 8, 0, 0 => 0x100b0f806014a5001c000e80402c02019f1078008000043580b00806014350020000100d02c0201805294008000000cc0402c0201818001c000700402c02018050f40080010f02c0201805078270020000100b008060141e36c008000000400402c8601805079c000e80402c0201805118008000000100b008060241e001c00000040a40b00806118007000000100b5e0060141e001c000cc0402c0201805000d58000330102902c02018050020000100b0180507851188008
  | 8, 0, 1 => 0x402e72008060141e0020000000402c020141e14400700004008060141e16a710020000bc040a40b008060780080003302c0201805078270020000100258c060141e168008000043580b008060141e002000000100100b008060144670000b008060141e1882700201c4bc0402c02018050780090000402c0205806014350020000000402c02018c3078007000000100b0181e0d062001c000400402c0201805100008000000100b008064281e001c000000402c0201435144007
  | 8, 0, 2 => 0x402c067c405078620020000000402c3e0181e0001a70010f02c020f0060141e0020000100b008060141e95400800000011b702c020181e001c0002d42008060141e09c0080024f0100b008060141e0020000000402c02018f5078007000040340b008060780006a0000100b00816018050780080000402c3e018970141e0020000102902c020181e144008000000100b008680601e001c000000400806014351680070010f0100b00806014c10020000100b50c02018050d4008
  | 8, 0, 3 => 0x402c02018050d4000b60004bc330100b008060140080003a0120202c020181e0020000402f0100b008060141e80000402c02018050791e0020000000402c02018056f40070000402c0258c06014a50020000100b44c020141e1440080000402c3f00806078340020000000402cf9008060780070000402c3e008060144600200000004008060141e1680070000449c0b008060141e0020000100b50c0201805078008000000cc0402c0c01805001c000000402c020181e3dc007
  | 8, 0, 4 => 0x402c3e018680141e0020000100b008060141e4a80080000402c024f4060141e0020000e80402c060141e1880080000444c02018050785a0020000400402c02018050f4008000000102902c0607862001c0001002018050785a000b58000330100b008060145a002000000580100b00806078007001460bc0402c02018050020000100b0fc060141e1880080000451c0b0f8060141e0020000400402c0201805078518000000403a0100b00806079c000100b008060141e7c0008
  | 8, 0, 5 => 0x100b0080606046001c008ec3a0100b00806078008000048080b01805078620020000100b0088601805078008000040a40b008067c41e0020000e80402c3e008060780080000402c020180507a26002000000100100b008060783470000002c3e0180507827001c004bc0402c021a005078008000000100b00806015b6001c000120202c020181e0d0008000000100b00806014a5001c000102902c02018051180080003a0100b008062941e0020000340b008060141e09c008
  | 8, 0, 6 => 0x402c3e00806078340020000700402c020141e144008000000100d02c0201440001c00012730a40b008060780080000402c0201805078a30020000003a0100b008061000070010f0100b0f8060141e0020000100b008062941e0d00080000402d1300806014a50020000bc0402c0201805100008000000100b00806078000adc000100b008062941e29c008001cf0100b008060141e002000000100100b01805078627000000100b008060d400069c000100b50c02018055e4008
  | 8, 0, 7 => 0xb0096301805078270020000100b0f8060141e1880080002f0100b008060601e0020000000402c022441e144007000100100b008067c40507a0000e80402c020181e000d580700402c02058060141e0024000cc0402c020184d014008000047100b008060141e0020000100b018052941e188008000100127402c020180507a0000e8040a40b00806078008000000100b0180507918001c000cc0402c0201805000ef8000000100b184060141e001c000114702c02018050d4008
  | 8, 0, 8 => 0x100100b0fc020180507a0000100b3e402018050780080003a0100b00806078003220000127602c02018050780080000002c02018050d427001c000100b008060141e3dc008000049280b008060141e0020000114702c0201805078008000000100b0080610034001c000100b008069d4050780080005d0100b008060141e00200007004008060141e168008000000100b008060144c001c00011b702c02018050780080000402c0201914014350020000cc0402c3e01805078008
  | 8, 0, 9 => 0x6c0402c0201805001c00000330100b008051440070012f0100b00806014460020000403a0100b008060141e80000402d420f8060141e0020000000402c06014401880070000402c3c1a4060141e002000000100102902c020181e70000402c02058062481e0020000000b0f8080180507800700033010d602c0201805002000000040980b008060780070000402d3300806014a50020000100b0f836018050780080000402d13008060780006a0000100b0080601435000418
  | 8, 0, 10 => 0x43580b00806015aa0020000003a0100b008060f4007000100100b9dc020180507a0000700402c0201805294008000040a40b008062941e0020000100b0f806198050780080024f0cc0402c02018050020000bc0402c02018050f40080000402c060141e188003560000000402c0601545188007000040a40b018050786200200043c0402c02018050d4008000330100b00816018050020000100b00a0b01805078008000000703f008060141e001c000000b008060141e09c007
  | 8, 0, 11 => 0x402c02018050d4620020000100b008060141e4d00080000b44c0201805078270020000100b008060141e4fc0080010f0100b008060141e00200002c020180507827000b58000100100b008069e00507a0000000402c060601e188007000040a40b0f8020181e002000000040a40b0080620c007000330100b0086901805002000040048080b008060141e80000402c020180511827002000000330100201805168007000330100b50c0201805002000010026a4060141e168008
  | 8, 0, 12 => 0x330100b008060152a0020000100b008060141e524008000100100b00806014a507a0000000402c020183d0d0007000047700b008060141e002000000040a40b008061000070012f0100d02c020141e0020000100b9e802018050780080020c0100b0f8060141e0020004bc3a0100b008060780080000402c02018050789300200002c0201805078279e4008000040340b0f8060141e0020000100b91c0201805078008000100100b0080507851002000000000100b03006014006
  | 8, 0, 13 => 0x402c0201805079c50020009ec0402c02018050780080001c010d6008060141e0020000100b42c0201805078008000000100b018050f462001c005180402c0201805294008000100100b0f8020180507a00004004008060141e1680080000402d4200806014350020000700402c020181e0001a80000402c0201805078620020000100b009a9018052940080003a0100b008060785a0020004bc0402c02018054440080000402d43008680141e0020000e80402c0201805100008
  | 8, 0, 14 => 0x112502c020141e001c004bc0402c060141e1880080000005c0402c0201805001c000100b0092001805078008002040e80402c020181e0020000cc0402c02018970140080000451c0b00806015910020000100b0080607834168008000000400402c0201805101c000100b08002018050780080000402c020f006014460020008f80402c02018050780080000002c02020060141e001c004bc0402c020181e0d00080000402c3f008060601e0020000000402c0201805200007
  | 8, 0, 15 => 0x402c060141e1885a002000000330100b008060001a7000040340b00806014350020000100b0f963018050780080001c010021a4060141e002000010d602c02018051180080000402c020181e0d027002000000560100b00806078007000000100b008550141e001c000100b008060141e9b8008000100102902c020180507a01c0100b008061a005078009000000100b008060153b001c000100b96802018050780080000402c028c8060141e0020000000402c0259006078007
  | 8, 1, 0 => 0x330114702c020180500200001002018050785a9f0008000000100b0080613405001c00000040a40b008060f40070000402c3e00806014400020000100b0081601805118008000000400402c0201818079c000100b018050786209c0080000001002018054845a001c000100b0f0061a005078008000048080b008060601e002000000040f83601805078007000000100b0f80601435001c000000402c025a006014007000000100b0080511851001c000700b008060141e09c008
  | 8, 1, 1 => 0xb009a901805078270020000e8043580b008060780080000402c3e008061d01e0020004bc040a40b008060780080000402c027d4060141e0020000cc0402c0201914014008000330100b008061a0050020000100b00806060a50780080027d0100b008060141e0020000000402c3e018050780070000001002018051185a001c000100b50c02018051180080020c0100b008060141e0020000102902c020180520c008000040340b008060141e0020000e80402c02018050f4008
  | 8, 1, 2 => 0x100b008060151b001c000700b0083c018050780080001c0100b00806014d000202f0100b00816018050780090000402c027e8060141e002000000100100b008060143d70000402c020f006078340020000102902c0201805100008000000e80402c0207851001c000cc0402c02018050004180000402c3e008060601e0020000003302c020180509c007000000100b0f8390141e001c000000402c0218c060780070002f0100b00805078510020000100b01a7e0141e188008
  | 8, 1, 3 => 0x100b0f8060141e105c00010d602c020181e0d0008000000e804008060785a001c000e80402d4300806078008000040a40b008b40181e00200043c330100b00806014008000000100b0080606040001c000100b0f0060141e1880080002f01002018050785a0020000102902c020181e09c008000040340b008160141e00200093c3a0100b008060780080000402c69018680141e0020000100b00806014460002d80003a0100b008160181e0020000100b44c3e01805078008
  | 8, 1, 4 => 0x1660100b008060141e0020000000400836018050780070000402c0205806078340020000400402c02018050785a8000043580b01805078620020000100b0f802018050f40080001002c0201805078270020000100b018050786275c008000000100b008060151e001c000000402c0207834144007000000100b0a8060141e001c000000402c020181e0006e7000104bc0402c020180507a0000100201805078511680080000402c021a8060141e0020000e80402c021a406078008
  | 8, 1, 5 => 0x1740b008060141e001c000000402c02018460001a70000402c1601805078620020000000402c02018054a80070000402c021a406078340020000bc0402c020180529400800000010020181e0d05a001c000100b50c020181e0d00080000402d330f8060141e0020000400402c0201805078278000001dc100100b00806079c001580402c0201805078008000000100b0141e14462001c000cc0402c0201805188008000560700402c020181e0020000100b5380201805078008
  | 8, 1, 6 => 0x10020181e1687f001c000100b008060141e8480080000b008060141e09c009fe0000100b1a4060141e188008000330100b50802018050020000102902c020f006078008000040a40b008060143d002000000040180507862168007070040340b008060141e0024000100b50c060141e188008000044340b008060141e0020000113102c02018050780080000402c0201805294510020000003a0100b00806294007000040a40b00806078db0020000e80402c0201809078008
  | 8, 1, 7 => 0x402c0201914014460020000100b4700201805078008000000100b0f8060145e001c000100b0fc020141e144008000040a4d602c020181e0020000000402c02018a50d0007000047240b008060141e0020000e80402c0201897078008000000100b008060603d001c000000402c02018a529c00700004008060141e16a810020000100b00805078510028080012f0100b00806014400020000114702c0201805118008000000100b008390141e001c000700402c3e01805078008
  | 8, 1, 8 => 0x40a40b008160181e0020000100b0080601446000418000000100b0180529462001c000100b008060144009c008000100100b0083c0180507a0000000b008060144609c0070003a0100b0080507851002000a0c0402c0201805078008000004bc0b008660141e001c000100b01805078620002d80000402d3d0180507862002000000040a40b0081e1440070000402c020180507a820020000100b00806014a51bc0080002f0100b008060780006a00001002019f10141e168008
  | 8, 1, 9 => 0x1c0100b0a8060141e002000040043580b008060141e80000402c020141e146840020000e804008060141e1680080000402c02018180785a0020000e80402c020181e3dc0080000002c020180509d36001c000e80451c0b008060780080000001029008060785a001c00011270a40b00806078008000040a40b50c020181e002000000330100b0f8060140070000402c3e6a4060141e0020000000451c6901805078007000330100d02c02018050020004bc0402c0201818078008
  | 8, 1, 10 => 0x100100b008160180507a0000100d02c021a0050780080002f02c0201805078270020000100b01805078a31880080003a0100b008064501e00200064c0402c02018050780080003a0100b008061a01e0020000700402c02018050d40080000402c0201818078270020000100b018970141e188008000000400402c020141e145c000100b4cc02018050780080000402c02019f1014a50020000100b0080c01805078008000048080b008050785100200043c0402c0201805118008
  | 8, 1, 11 => 0x102902c02018a5001c000001001002018050785a7000100100b50c020180507a0000100b008052941e1440080000402c0201805118620020000102902c020181e0002d80000402c3f00806014a50020000114702c020181e0d0008000000100b0f00601435001c006600402c02018050780080003a0100b00806078001060004bc0402c02018050f40080000b008060141e144270020000000402c06078620001a7000000100302c020181e001c000003a02c020181e09c007
  | 8, 1, 12 => 0x2c020181e0d027001c000100b50802018051180080000402c02018050f4270020000000402c0201891078007000330100b009630180500200043c3a0100b008060780080000402c02a1c060141e0020000114702c060141e1880080000402c0201a860141e0020000100b0f8020141e1440080003a0100b00806014a50020000100b508021d4050780080000402c020f006014400020000700402c0201805078008000100100b008690180507a0000100b008060141ea14008
  | 8, 1, 13 => 0x402c3f008060780006a000000100100b00806014a570000002c060141e18827001c000100b0083c01818078008000040f802018050785a0020000000402c0201440144007000040a40b0080630c1e0020000120202c02018052940080001c0100d008060141e0020000100b019140141e1880080000402c061a005078620020000000402c020180524c0070000001131008060141e001c00010d602c0201805100008001660cc0402c020180500200001002018052941e168008
  | 8, 1, 14 => 0x402d430080601440002000010d602c0201818078008000100100b008860180507a01c0100b00806a2405078009001460100b008060141e0020000100b0080507851000d580000402d78008060141e002000011db02c0201805078008000000cc0402c0201805001c0043c0402c020181e0d0008000040a40b00805078510020000e8330100b008060780080000402c0205806014400020000100ba203e018050780080000402c060141e188001060000e80402c020181e188008
  | 8, 1, 15 => 0x330100b00806014002d600001029008060141e1680080012f0100b0080639c1e0020000400402c02018970141e80003a0100b508020181e0020000010f02c3c018050780070000451c2902c020181e00200002c02019f10141e09c008000100100b00806014350020000100d02c0201805118008000000100b0081807851001c0043c0402c060141e1880080023e0e80402c020181e0020000128a02c0201805078008000000100d008970141e001c00000040080601440168007
  | 8, 2, 0 => 0x1002018180785a001c000100b50c02018180780080000402c020180507a510020000102902c0201914078008000040a40b008061a01e002000000720100b00806014007000000400402c020181e069c000000402c0201805260007000048080b008060780006a0000cc0402c020181e0d0008000330100b44c02018050020000100b0083c018050f40080000402c02058060601e0020000100b0080607834188008000000100b0f80601446001c000100b0f80201805294008
  | 8, 2, 1 => 0x40a40b00806014a50020000000402c020181e2740070000402c02018a50780006a0000000402c020143d1440070bc040340b008060141e0024000400451c0b008060141e8000043580b008060143d0020000e80b008060141e09c008000040a40b00806078001060000100b01805078620021b8000330100b01805078620020000128b02c0201805078008000000a40b0080607827001c000100b00869018180780080000402c0201805100000b60009480402c0201805078008
  | 8, 2, 2 => 0x20202c0201805078270020000100b0f8060141e144008000100100b008061a00507a0000003a0100b0f806078007000330100b0080c018050020000100b0f8060141e4600080010f0102902c020181e0020000100b0f8020181e0001a80028c0100b008060141e0020000100b508060141e1880080000402c02058060143d0020000bc0402c3e01805078008002600100b008060141e0020000e8040340b008060780080000402c0201805294ea0020000100b0080601545078008
  | 8, 2, 3 => 0x100b0080610000069c00660330100b0080601400800004008060141e16800a360000000402c0201805484007000040a40b00806078000ae0000100b018660141e1880080000e0100b008060141e0020000100b00876018050780080012f0100b00805078510020000001002c02018050782770000402e88008060141e00200000004008060143d1680070000402d43008060143d00200064c330100b00806014008000000100b00806060a5001c000000402c8601805078007
  | 8, 2, 4 => 0x451c0b00806014400020000100d02c060141e1880080000402c020141e144270020000410f0100b008060141e80012f01002018050785a00200002c02018052941e09c008000000100b0f80607834001c000e80402da4008060780080001c0cc0402c02018050020000cc040a40b00806078008000000100b01805078a3001c000102902c020181e1880080000b008060141e09e8e0020000100b0080507851168008000040340b00806078340020000000402c021d405078007
  | 8, 2, 5 => 0x330100b009a9018050020000102902c02018660780080000002c020180510027001c00040330100b008060141e8000100100b008060141e18a0000003a0100b008060d400700004008060141e168270020000100b0080645005100008000000113502c0201805001c000bc0402c02018050d4008000000100b009200141e001c000e80402c0258c06078008000040a40b508020181e0020000128f02c02018050780080000b0f80201805078270020000100b008060143d0002d8
  | 8, 2, 6 => 0x100b008060f400069c000400402d42008060141e80000402d42008060153e0020000100b00806014a5168008000000e80402c020181e001c000100b008060141e4600080000b008060141e09c003560000100b00861018050780080002902c0201805078270020000bc0402c0201805078008001460cc0402c02018050020000100b0f8067c4050780080012f0100b00806014a50020001583a0100b008060780080000451c0b008060601e0020000100b0080601440000418
  | 8, 2, 7 => 0x100b018050d462001c000e80402c020181e000b58000000100b008160141e2d5c000e80402c3e01805078008000100100b008061980507a000000040a40b0f8060780070000402d6301805078620020000100b00806014a509c0080000002c020181807827001c000100b0fc3e01805078008000330100b0dc02018050020000000402c02018350d0007000040342902c020181e0020000100b00a90018050780080000402c020f0050785100200043c0402c0201805100008
  | 8, 2, 8 => 0x100b50c680141e001c000100ba4c02018050780080000402d8b0f8060141e00200043c0402c0201818078008000000100b4700201805001c000100b00806014401880080012f0100b184060141e0020004bc0402c020181e0001a8000040083c018050785a0020000100b00a92018050780080000b0f802020060141e0020000129102c0201805078008000043580b0080507851002000040330100b008060140080003a0100b44c020181e0020000114702c02018050f4008
  | 8, 2, 9 => 0x402c020181e09c0006a0000100b008060143d000418000000100b42c060141e001c000700402c0201805118008000044340b0180507862002000000100100b0f8060141e70000435802018050785a0020000000b008060143d09c00700004a500b008060141e0020000100b0080601545188008000000100b0180507862001c000120202c3e018050780080000402c020580507851002000040040340b008060141e80000402c02019140143d0020000100b008060785a0001a8
  | 8, 2, 10 => 0x402c060141e188002d600001002058060141e168008000040a40b009630181e0020000100b0083c018052940080000402c060141e1890c0020000cc0402c02018180780080000002c020181e09d37001c000100b008060601e1880080000402c020180507a810020000100b008690141e1440080000402c02019f90141e0020000000400805078511680070000402d4300805078510020000100b44c020181e0d00080000402c0205806015a30020000100b5080201805100008
  | 8, 2, 11 => 0x100b0080529451001c0002c020180507827a54008000049cc0b008060141e0020000100b00805078510002d8000043580b00806014a500200002c02018050785a09c008000560102902c020181e00200001143008060141e1680080003a0100b0080601435002000000040a40b008060d40070010f0100b008060143d0020000100d02c6a018050780080012f02c0201805078270020000100b44c060141e1880080000402c3e018052941e0020000000402c0203006014007
  | 8, 2, 12 => 0x402c0201a640141e0020000100b50c0201805294008000330100b030060141e00200001002018050785a0002d8000000400402c02018050d5c000100b0080507851a5c0080000402c020f0060780006a0000000402c3e018051000070000402c0205806014a50020000000402d1200806078007000100100b009630180507a0000100b008060143d188008002960100b008060141e0020000100d02c0201805100008000000102902c020181e001c000703a0100b00806078008
  | 8, 2, 13 => 0x100b0f8061d01e001c00010d602c020181e0001a8000040340b008060601e0020000700402c020181e0d0008000047242902c020181e0020000102902d13008060780080000402c02018052951e0020000100b00806015bd0780080000402d42008060143d0020000100b62c0201805078008000000100b0080607800321c00010d602c0201905078008000040a40b00806078002d60000100b0086901805294008000040a40b0f8060141e0020000000400806014a5168007
  | 8, 2, 14 => 0x402d43008064101e0020000115b02c02018050780080000402c02058060780006a000001460100b00806014007000040f8020d8060141e0020000100b0f802018050d40080001c0100b01805078620020000cc0402c02018051440080100d02c0201805078001ae4000003a0cc0402c02018007000000100b0081e14400069c000e80402c026a406078008000000100b0f8060601e001c000400402c0201805118008000000400402c0201805079c000cc2f0100b00806014008
  | 8, 2, 15 => 0xd602c0201805078270020008ec0402c0201805078008000000bc0b008060141e0b5c00000330100b008060d00070000004c0402c020181e001c000100d02c02018050f40080000402c3e008060141e0020000100d02c0201871078008000000100b1a8060141e001c000000402c37008060140070000402c021a4060780006a0000400402d13008060141e800000010020181e16800069c000100b50c020181e0001a80000402c02018056d81e0020000114702c020141e144008
  | 8, 3, 0 => 0x100b0080606035001c00070040a40b008060780080000b0081601805078270020000100b0080507851000418000000cc0402c0601462001c000100b0080625c052940080000402da901805078620020000000b008050785109c007000000100b538060141e001c000100b0f8020e4050780080000451c02018050785a0020000100b01805078624f0008000040a40b00806014350020000403a0100b008060780080000402c0245005078510020000000402c3e018050f4007
  | 8, 3, 1 => 0x402c3e018050785a0020000100b0f8020180507841800004008060141e16800106000000043580201805078d570000b00869018050782700200043c0402c020141e1440080000402d12008060141e00200000002018050785a09c0070000b50c0201805078270020000000402c0201805554007000000100b0080601545001c000100b00806490050780080012f0100b0f8060141e00200001002019140141e168008000000100b0080629400069c0001002018680141e168008
  | 8, 3, 2 => 0x402c0201868014a50020000100b0080507851188008000100700402c020180507a00043c04008060141e1680080000402c020141e145490020000400402c060141e1880080000402c3e01805078270020000e80402c021d806078008000000100b008060155a001c000124a02c02018052940080000451c0b00806014a50020000100b0082a018050780080000402c0201a75014a5002000011c202c3e01805078008000040a5fd02c020181e0020000cc0402c02019f1014008
  | 8, 3, 3 => 0x4008060141e1885a0020009800402c060141e188008000000100b00806078db001c000100ba600201805078008000000e80402c0201846001c000100b018055141e1880080000402d13008060601e0020000000b00806014a509c0070003a0cc0402c02018050020000bc0402c02018051180080000402c02154060141e002000011db0a40b00806078008000000cc040a40b00806001c000102902c026a406078008000330100b00805078510020000112502c0201805078008
  | 8, 3, 4 => 0x100102902c020181e0020000100b00806014a524c00800000040330100b00806015c0002c02018970141e09c008000100100b009a90180507a0000000402c0c01805078007000000100b008060156b001c000100ba640201805078008000330120202c02018050020000000456c02018050780070010f0100b00806014a50020000000402c02058180780070000451c0b008060780006a0004bc0402c02018050d40080003301002018050785a0020000100b508020141e144008
  | 8, 3, 5 => 0x402c3e020060141e0020000100b00806014a5188008001cd0100b008060141e0020000100b0f8060e4050780080029a0100b008060141e0020000700402c02018051000080003a0bc0402c020181e0020000000b00806078270001a70000402c02018050d4270020004bc0402c02018050780080000402c3e008060145e00200001142008060141e168008000040340b008060159a002000000100100b008060157070000402c3e0f0060141e0020000000402c02018460d0007
  | 8, 3, 6 => 0x10f0100b008060780006a0000000402c3e0141e144007000330100b0f80201805002000000770100b008060780070014702c0201805078270020000100b008060141ea540080000451c021a4060141e002000010d602c3e01805078008000040340b00805078510020000000402c020180522c007000047080b008060141e00200001002018660141e168008000330100b00806014a50020000bc0402c02018a20780080003a0100b00806078510020000000402c0601446188007
  | 8, 3, 7 => 0x103e018050785a001c000100b50c3e018050780080000402c028c806014a50020008100402c02018050780080012f0100b008160141e0020000100b00806014a52600080000b0080645005078270020000100d008060141e168008000047500b008060141e00200002c02018680141e09c0080001c0bc0b008060141e0020000100b50802018052940080000402c3e058060141e0020000700402c02018180780080002f0100b00806078340020000100b008b401805078008
  | 8, 3, 8 => 0x402c020f006014350020000cc0402c020181e0001a8000000e80402c0607862001c000100b008069f8050780080000402c020181e1880006a0000100b00806198052940080000b008060141e09c001060000000402c020151b1440070000402c3e1a4060141e0020000bc0402c060141e188008000000100b008060146f001c000000402c020180561c007
  | 9, 0, 0 => 0x100b008060141e0004180000b008060141e09c0070100b00806450050780080100b008061a0050780080114702c02018050780080000402c020181e0001a70100b0080625c050780080000402c02018052940070100b008060141e0002d80100b008690180507800800004008060141e1680070100b50c02018050780080100b00816018050780080000402c020141e144007010d602c02018050780080100b0083c01805078008
  | 9, 0, 1 => 0x400402c0201805078008000330100b008060140070100b009a9018050780080700402c02018050780080100b44c02018050780080100b008060141e000b580000402c02018050780070000402c02018050d40070100b00963018050780080000402c3e018050780070100d02c02018050780080100b00806198050780080100b50802018050780080cc0402c02018050780080100b008060141e18800843c0402c0201805078008
  | 9, 0, 2 => 0x102902c02018050780080000402c02018051000070100b0f802018050780080100b00806014a5078008000100100b008060141e70120202c02018050780080e80402c0201805078008000040a40b008060780070100b0fc02018050780080100b008067c4050780080000402c060141e1880070000402c020181e0d00070100b008060141e1440080003a0100b008060780070bc0402c02018050780080000402c0201805118007
  | 9, 0, 3 => 0x100b008060141e09c0080100b008060141e1680084bc0402c02018050780080000402c02018050f40070000402c02018180780070100b008060141e000d58
  | 10, 0, 0 => 0x402c0201805078007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x39c00000fc00fc00ff00000ff0fc00fc3ff03f003f0f0f0fc0f0ce3e0e33e300000000ffffffffff00000000000000000ffff000f00fffffffe3ffff00000000fff000ffff003fc00000000ff00000ff00000d8000ffffffff0000000000000000000
  | 0, 1 => 0xff00000ff0fc00fc3ff00000000fffffffffffc00fc000fc00fc00ffff000ff0fffffffffe38c00000000fff000039c0039800000000ffff000000ffffffc00e00000000000fff00000000039800000000ff00000ff0e000e03e3000000000000fff000000000000
  | 0, 2 => 0xffffffffff039cda800ffffffffff00000ff0fc00fc3ff03f003f00000fff000039c00000fc00fc00000000000000000039800000000ffffffffffe000e03e3000000000000fff000039c0000000000000ff00000ff0e000f83e300000000fffffffffffffffffff
  | 0, 3 => 0xfff000ffff00000e38ce38ccccce38cca039cdab9a00000000ffff000000ffffffc0000000000ffffffffffffffffc00e000e000ffffffffff0000d839a03f003f0000000000000000000003f003f0000000000000000000000000000f000000f00e000e03e3
  | 0, 4 => 0xffffffff0000000000fffffffff03f003f0ffff000000ffffffc00ffffffff0000fff000039c0039800000000ff00000ff0fc00fc3e300000000f000000f00e000e03e300000000ffffffffff000000000000000000000fff000000000000ffffffffffff000000000000000
  | 0, 5 => 0xffffffffffffffffff00000000000000000ffff000000039cda8000000000000000000000000000001c73ffffffff000ffffc63ffc6703f003f00000000000000000000000000000000fff000ffff0000003f003f0fffffc0f0cfffffffe303f003f0cccc000000039cda800
  | 0, 6 => 0xffff000000039cda800000000000000000000ffff00000e38c00000000e38000039c00398fc0ffc0f0f0f03f0f31c1f1cc1ce38ce38cffffffffff039cdab9affff00000000fff000039c00398e38c0000fffffff000fffffff98000000000000000000039c00000
  | 0, 7 => 0xffff000000000000000ffffffff0000fff000ffff003fc00000000cccc000000039cda800000000000000fff0000000000001c73ffff0000000000fc63ffc6703f003f0ffffffffffe3e0e33e3fc00fc000000000000fc00003fc03f003f0cccce38cca039cdab82
  | 0, 8 => 0xf000000f00fc00e03ff1c731c7333331c7335fc632546503f003f0f0f0fc0f0cffffe33e303f003f0f0f0fc0f0c0380c2382ffffffffffff000ffffc63fffff03ff03ffffffffffff03ffffc03ffff00000000000000000000000e000e000cc00000cc00000d839a
  | 0, 9 => 0x1c731c73ffff000ffffc63ffc6703f003f0ffff000000000000000e000e000ff00000ff00000d839affffffffcc00000cc00000d839a000000000000fff000039c0039800000000ffff000ff0fffffffe3e38c00000000fff000039c00398fc00fc00ff00000ff00000d839a
  | 0, 10 => 0xe38ce38cff00000ff00000d839a03f003f0fffffffffffffffffe3fc00fc00ff00000ff0fc00fc3ff00000000f000000f00fc00e03e3ffff00000000fff000039c0000003f003f0cccce00c08039cdab8203ff03ff00fffff00f03ff03c000000ffff0000fff0000000ffc03
  | 0, 11 => 0xffffffffff039cda800e38ce38c0000e38000039c0039800000000ffffffffff000000000e38c00000000fff000039c00398fc00fc00cc00000ff00000d83ffffffffff0000ffffff0000003ff03f003f00000fc0000ffff003e003f003f0ffffffffff000000000
  | 0, 12 => 0xfc00fc000000fff000fc00003fc00000000ff00000ff0000000000fc0000000000000000fc00003fc00000000f0f0000f00e000e03e303f003f0fff0fc0f0cffe0ff3e30000ffffffff000fff0000ffc03fc0000000000fff000fc00003fce000e000ff00000ff00000d839a
  | 0, 13 => 0xcccc000000039cda800fc0ffc0f000000000000000000003f003f0cccc000000039cda800e38ce38cffffffffff039c00398fc00fc000000000000000000000fc0000000000000000ffff003fc000000000000000000ffff00000fc0000000000000000fc00003fc
  | 0, 14 => 0x3f003f0fffffffffffffffffff03f000000000fff000e3e0003e0fc000000f000000f00fc00e03ff03f003f00000fc0000e3e0003e0e38ce38ccccce38cca039c00398e38c0000ffffffffff039c0039800000000f0f0000f00e3e0e33e3fc00fc000000000000ffff003fc
  | 0, 15 => 0x3f003f00000fc0f0c0000003e3e38ce38c0000fff000039c00398ffffffffffffffffff0000fffff03f003f0ffff000000039cda80003f003f03333000000fc6325400000000000000ffffff0000003ff000000000000000000ffff00000e38c00000000fff000039c00398
  | 1, 0 => 0x3f003f0f0f0fc0f0ce3fce33e3000000000000fff000ffff003fcff8cfc000000fff000039c0039800000000ffff000ff000000000003800380cccce00c08039cdab8200000000ff00fffff0000000000e38ce38c0000fff000039c00398ffffffffcccc000000039cda800
  | 1, 1 => 0xcccc000c00039cdab8203f000000000fff000ffff003e0fc0ffc0fcccc000000039cda800e38c00000000fff000039c00398ffffffff0000e38000039c0039800000000ffff000f0000000000003ff03ffff00000ff003ff03c0000000000f000ffff00e000e03e3
  | 1, 2 => 0xff00000000fc00fc000038000000000fff000039c00380fc0003ff00ff00000ffc0003ffc00000000ccccfffcca000000000ffff00000000e38000039c0039803f003f0f000000f00e000e03e303ff03fff0ffffff0fe3ffe3fe3fff000000000fff000ffe0003fc
  | 1, 3 => 0x1fffffffffff000fffffffffc67fc0ffc0f33331ff3f7fc632547dfc00fc000f000000f01c001c01cffffffff0000fff0ff00000001c000000000000fff000039c00398e00000000000000000039c0039800000000f000000f00ffffe03e3fc00fc00cc00000cc00000d839a
  | 1, 4 => 0x3f003f0c0c0e00c080380c238203f003f00000fff000e3e0003e0ffffffffcccce38cca039cdab9ae38ce38cccccfffcca039cdab9affffffffffff000fff0000ffc0303f003f0f0f0fc0f0c00000000000000000ffff000000e000e0000ffffffffffff000ffffffffffff
  | 1, 5 => 0x3800380f0f0fc0f0ce380e23e3e000e000000000000000000039803f003f0fffffc0f0ce3fcfbbe3fc000000ff00000ff0fc00e03ff000000000000000000039c0000003ff03ff33fffff00fffff27c00000000000000000000e000003e003800380cccce38cca039cdab82
  | 1, 6 => 0x3f003f00000000000000000000000000000000fff000039c00000fc00fc00000000000000000000003f000000000fc0000ffff003e0fc000000ff00000f00fc00fc3ffffffffffffff000ffffc63ffc6700000000ccff00000003ffdbc00e000e0000000fff000000000398
  | 1, 7 => 0x3f003f00000fc0000038000380000000000000000000039c00000fc00fc000000000000fc00003fcfc0000000000fff00000000039803ff03ffff00fff00ffc00fc000ffffffffffff0000000000003ff03f003f0ffffffffff039cdab8203f003f0cc00000c000000d8382
  | 1, 8 => 0xfffffff000000000000ff8c00000000fff000039c0039800000000ffffffffff0000d8000fff000000000fc0000ffff003fc00000000ff00000f00fc00fc3e3000000000000000000000000000e38c0000cccce38cca039c0039803f003f0c0c0e00c08039cc2382
  | 1, 9 => 0x3f003f0ffff000fff0000ffc03e3fc00000000fff000039c0039800000000ff00000000fffffc000e0000000000000000000000039803f003f00000fff00000000000000000000cc00000cc00000d800003f003f00000e00000039c0038003f003f00000000000000000000
  | 1, 10 => 0xffff0000ffffffffff039c00398ffffffffffff000000ffffffc00000000000000000000000000000ffffffff0000fff00000000039800000000ffff000ffffc63ffc6700000000cc00000cc00000d839a03800000f000fc0f00e380e03e300000000cccce38cca039cda800
  | 1, 11 => 0x3f003f0ffffffffff039cda80000000000ffff000000ffff00000ff8cfc00ff00fffff0ff9cfc3ffe00000000000000000000000398fc0ffc0f000003f0f300000001cffff0000ffff000fff0000ffc0303f003f00000fff000ffff003e003800380f0c0e00f08e380e23e3
  | 1, 12 => 0xf0f0fc0f0ce000e03e3fc00fc0000fffff00f03ff03c0003f003f0cccc000000039cda800ffffffffcccce00c08039cdab82000000000000fff000039c0000003f003f0f0f0ffff0ce3e0e33e303f00000ff00fc0f00fffffc3e3fc0ffc0fcccc03f0f3039cda81c
  | 1, 13 => 0xe38ce38c000000000000000000003f003f0f0f0ffff0ce3fce33e303f003f00000fff000ffff0000003f003f0ffffffffffe3fcfbbe3fc00fc00ff00000ff0fc00003fc00000000cccce38cca00000000003f003f0fffffc0f0c039cdab820000ffffffff000ffffc63ffc67
  | 1, 14 => 0xfc0ffc0f00000000001c1f1cc1cffff0000cccce38cca039c0039803f003f0f0f0fc0f0ce3e0e33e3e0000000f000000f00e000e03fb000000000000000000fffffffffffff00000000fff00000000039800000000ffff000ff0e3e0e33e3fc00fc00ff00000000fc00fc3fc
  | 1, 15 => 0xfc00fc00ffff000ff0000000000ffffffff0000fff000039c00000e38c0000000000000000000000003f00000ff00fffff0e3e0e03e3e38ce0000000fff000039c003980000ffff0000000fffffff0000303f003f0f0f0fc0f0cffffe33e303f003f0ffffe00c08fffffff82
  | 2, 0 => 0xe000e000ff00000ff0e000f83fbffffffffcc000000000000d800003f003f0f0f0000000e3e0e300003f00000f000fc0f00e3e0e03e3ffffffffff00000ff00000d839affffffff00fffff00f03ff03c0000000000c000000f000000c03e3e38c00000000fff000039c00398
  | 2, 1 => 0xffff0000ffffffffffffff003fc03f003f00000000000fffffffe30000ffffffff000fffffffffc0300000000ffff0000000000ffc00fffffc000000fff000ffff003fc03f003f0f0f0fc0f0ce3e0e33e300000000cc000000000000d800003f003f033331c7335fc6325465
  | 2, 2 => 0x3f003f0ffffffffffffffe33e3e38c00000000e38000039c0039803f003f0f0ffffff0fe3e0e33e3fffffffff0f0fc0f0ce3e0e33e3ffffe38cccccfffccaffffdabfe03f003f0f0f0ffff0ce3e0e33e3e000e000cccce38cca0000d839a000000000000e38000039c00000
  | 2, 3 => 0xe38ce38cffffe38fff039cfff9b0000000033331c7335fc6325465e3ffe38cccccfffcca03ffdab9ae38ce38cccccfffcca039cdab9ae3ffe3ffccfffffccf03ffdbf9a1c7300000000000000fc630006403800380fffffc0f0c039cdab8200000000ffff000fff0000ffc03
  | 2, 4 => 0xffff03f0ffffffff0cfffffffffe38ce38cffffff8fce039cdab9afc00fc00ffff000ff0fc00fc3ffffffffff0000000000fc00003fcfc0ffc0f0c0c0380c2001c18818e38cffffffffffffff039cfff9bffffffffccccffffff039cdabfffc00fc00ff00000ff0fc00fc3ff
  | 2, 5 => 0xfc00fc00fffffffffffc00fc3ff1c731c0033001c7330fc632406503f003f0f0f0fc0f0cfffffffe303f003f0f0f0fc0f0cfffffffff0000000033fffff33fffff27c651c731c730000000000fc6325465ff8c00000000fff000ff9c003fce3ffe3ffcccce38cca03ffdbf9a
  | 2, 6 => 0x3f003f00000000000e3e0e33e3e38ce38c0000000000039cdab9ae38ce38cffffe38cca039cdab9a03ff03ff0000fff00f000000000ffffffffccccfffccaffffdabfee38c00000000e38000039c0039800000000ffff000ff0ffffffc00000000000000000000ffff00000
  | 2, 7 => 0xfffff00f03ff03c00e38c0380c0c0e38c08039cc239afc00ffffffff000ffffc00fffff0000fc00ff00000ff00000fc003e38ce38ccccce38cca039cdab9afffffc00cc00e38cc0039cd839affffe38c0000fff000ffff003fc00000000ffff000f00e000e03e3
  | 2, 8 => 0xffff0000fffffff000ffffffffcffffffffffffffffff039cdab9ae38cffffffffe38fff039cfff9bffff03ff0000fff00fffff003fcfffffc00ff00fffff0fffffc3ffffff03f0f0f0ffff0cffffe33ffffffffff0000fff000ffff003fcffffe38cccccfffcca039cdabfe
  | 2, 9 => 0x1c731c7300001c7000fc6300064ffff00000000fff000ffff003fce00000000000000000039c00398e38cffffcccce38cca039cdab9a03ff03ff000000000000000000003ffffffffffffffff0000ffc0303ff00000000fff00003ff00000ffff00000000fff000039c003fc
  | 2, 10 => 0x3f003f00000e00000038000380ffffffff0000fff000ffff000001c73000000001c7000fc63000640070007033331c0304fc632546100000000fffffffffffc00fc3e3e38ce38cccffe38cca03ffdbf9ae3fc03f0f0f0ffff0ce3fce33fbffffffff0000fff000fc00003fc
  | 2, 11 => 0x3f003f0fffffc0fffe3e0fffe3ffffffffffff000fff0000fffff03f003f0cccce38cca0380c238203f003f0ffffffffffe3e0e33e300000000ffff000000ffffffc001c001c003300000330fc0024065fc00fc000f0f0000f01c1f1cc1c00000000fffffffffffc6325465
  | 2, 12 => 0xe38ce38cffffffffff039cdab9ae38ce38cfffffffffffffffff9a03f003f0fffffc0f0cfffffffe303f003f0fff0fc0ffce3e0e33e3ff8cff8cffcce38ffaff9cfebfffc0ffc0f0f000000f01c001c01ce3ff00000000fff00003ff003981c001c0033331c7335fc0024065
  | 2, 13 => 0xe380e380cccce38cca0380da39afc0ffc0f0f0f03f0f300001cc1cffffffff0000000000fffffffff03f003f0fffffc0f0cfffffffe3ff8cff8ccccce38cca039cdab9a1c73000033331c7335fc6300064ffffffff0000000000039cdab9ae38ce38cffcce38ffa039cdab9a
  | 2, 14 => 0xfc00ffff000ff00000ffc03ff8c00000000e38000ffff003fc03f003f00000000000ffff0000003f003f0f0f0ffffffe3e0e33ff00001c7333331c7335fc632546503f003f0fff0fc0ffcffe0ff3ff1fff1fff0000000000ffff27c6500000000cccce38cca039cdab9a
  | 2, 15 => 0xffff00000000000000039c0000003ff03ff00fffff00f03ff03c0003ffffffffff000fff03ffffc03fc0ffc0f000000000000000001cffffffff0000fff000ffff003ffffffe38cccccfffcca039cdab9ae38ce000cc00e38cc0039cd839affff00000000fff000ffff003fc
  | 3, 0 => 0x3333000000fc6325400fc0ffc0fffff000000ffffffc1c000000000000000000fc632546500000000cccc000000ffffda8001c001c00fffffffffffc0024065ffffffffffff000000039cda800ffffffffffffe38fff039cfff9b03f003f0f0f0ffff0cffffe33ff
  | 3, 1 => 0xffff000fffffffffc03e380e380ccc0e00cc80380da39afc00fc00ffff000ffffc00ffffffc00fc0fff0f000ff3fc00fcfffffffffffff00fffff0fffffc3ff1c730000fffffffffffc630006403ff03fff0f0ffff0fe3e0e33e303f003f0ffff000000ffffffc00
  | 3, 2 => 0xffffffff000fff0000ffc0300000000ccccfff000039cda80000000000cccc000000039cda8001c731c7333331c7335fc6325465ff8cff8cffffffffffff9cfebffffffffff0000ffffff0000003ffe38c0000cccce38000039cdab98ffffffffffffffffff039c00398
  | 3, 3 => 0xffffffff000fff039cffc03e38c0000fffffff000039cdab9803ff03ff0000fff00f03ff03c000000e38ccccc000cca039cda80200000000f0f0ffff0c000000000e000e000cccc000cc0039cdab9afc0000000000fff000ffff003fcffffe38cffffffffffffffdabfe
  | 3, 4 => 0xffffffff0000000000039cdab9affff00000000000000000000398e000ffffffff000fff0000fff9b00000000ffff000000e3e0e3000e38ce38ccc00000cc00000d839a03f003f0fcfcff8fcee3e0e33e3e3ffe3ffcccce38cca039cdab9ae3ffe3ffccccfffccf039cdab9a
  | 3, 5 => 0x3ff03ff0000fff00003ff00000000003ffffff000fff0000ffc03ffffffff0000fff0000000003fce38c00000000e38000039c0039800000000cccce38cca039cda800e38ce38ccccc000000039cda800fff0fff0fff0fc0ffcffe0ff3ff03f003f0f0fffc0f0ce3ffe3fe3
  | 3, 6 => 0x3f003f0fffffc0f0ce3e0e33e3ffffe38ccccce38cca039cdab9a03800380cccc000000039cda80003f003f0fffffc0000fffffffe003f003f0fffffc0f0c000000000fc00fc00ffffffffff0000d839ae3fce3fccccce38cca039cdab9aff8fff8fcccce3fcfb039cdab9e
  | 3, 7 => 0xe38c0380cccce38cca039cc239affffffff00000000001fff1fc1ce38ce38ccccce38cca039cdab9a0000ffffffff000fff0000ffc03fc0ffc0f000003f0001c1f0001ce38ce38cccfffffccf039cdab9a000000000000e38000039c00398ffffffff0000fff00f0000003ff
  | 3, 8 => 0xfc0ffc0fffffffffff000000000e38ce38cccccffffff039cdabff000000000000000000ffffffffffc000000ffff000000ffffffffc03f003f0ffffffffffe3e0003e0fffffffffffffff000ffffffffce000e000cc00000cc00000d839a03f003f0f3f3fc7f3dffe3e77e7
  | 3, 9 => 0xffffffffffffff00000e38ce38ccccce38000039cdab98fc00fc00ffffffffff0000000000000000033331c7335fc632540003f003f0ffffffffffe3e0e33e3e38cffffcccce38fff039cdab9bfff0fff0fffffc0ffcfffffffffe000e000cc00000cc00000d839a
  | 3, 10 => 0xffff000fff00000000000000000ffffffffff0000ffc03ffffe38cffffffffff039cdab9afc00fc00ffff000000ffffffc00fc0ffc0f0f0f0000f31c1f1cc1c00000000ffffffffff039cdab9afc0ffc0f000003f0f31c1f1cc1cfc0ffc0f0f0f0000001c1f1cc00
  | 3, 11 => 0x3f003f00000ffffff0000003e303f003f0c000000c000000c0382ffff03ff0000fff000ffff003fc00000000fffffff000ffffffc00fffffffffffffc0f0cfffffffe30000ffffffff000fff0000ffc0300000000ff00000ff0fc00fc000e3fce3fccccce38cca039cdab9a
  | 3, 12 => 0x3f003f0ffff000000fffffffe3e3fc00000000fff000e3fc003f8e38ce3ffccffe38ccf039cdbf9affffffff0000000000ffff003fc03ff03f0f0f0ffff0ce3ffe33e300000000fffffffffffffffffe3e38ce38cffffe38cca039cfff9affff1c730000fff000ffff257fd
  | 3, 13 => 0xfc0ffc0fffffffffff00000001ce38c0380f0f0ffff0c039cc239a03f003f0f0f0ffff0cffffe33e3e38ce38cffffffffff039cdab9a03f003f0ffffffffffffffffc000000e38cffff000fff0000da802e38ce38cffffe38fff039cdab9ae38ce38ccc00e38cc0039cd839a
  | 3, 14 => 0x3ff03ff00fffff00f03ff03c00fc00fc00cccce38cca0000d839affffffff0000fff000000000000ffff03f00000fff000ffff003fc03f003f0ff00000f00fc00fc3e300000000cccc000c00039cdab82e3fce3fcfcfcff8fcee3fcfbbfb03ff03ff000000000003ff03c00
  | 3, 15 => 0xffffffff3300000330fc002406503ff03f000f0fff00c03ff0300000000000fffffc0f0c000000000ffffffffcccce38cca039cdab9ae000fc00ff00000ff00000fc39bffffffff0000000000ffff00000ffff00000000000000fc00003fcffffffff0000fff000ffff003fc
  | 4, 0 => 0x3f003f0f0f0000f0c0000e3003ff8cff8ccccce38ffa039cdabffe38ce38cc0c0e38c08039cc239affffffffffffffffffe3e0e33e30000fc00ffff000fff0000fc003e38ce38cffffe38ccafffffff9afc0ffc0fffff000000ffffffc00e000e38ccccc000cca0000dab9a
  | 4, 1 => 0xffffffffff039cdab9ae000e000ffff000ff0039cdab9a03f003f0fffffc0fffe3e0e33e3ffffffffffffffffffffff003fcffff00000000fff00000000000003ff03fff0f0fc0f0ce3ffe3fe3ffffffff3333000000fc632540000000000ffff1c7ffffc63ffc67
  | 4, 2 => 0xfffffffffffc63254001c73007030301c7304fc63210651c731c733300000330fc0024065fc0ffc0f0000000000fffffffffe000e000cc00fffcc00000d839a0000ffff0000000fff000000003ffffffffffcce38ffa039cdab9ae38ce38cccccffffff039cdab9a
  | 4, 3 => 0x3f003f0ffffffffffffe0ff3e3e3fce3fcffffffffff039cdab9affff00000000000000ffff003fc03f003f0f0ffffff0fe3ffe3fe30000ffff0000000000000000000fc00fc00cc00000cc0fc00d83feffffffffccccfffcca039cdab9a03f003f0fffffc0ffcfffffffe3
  | 4, 4 => 0x3f0f0f0000f0ce000e33e3000003ff00ff00000f000003c0003f003f0ffff000000e3e0e3000ffffffff0000000000ffff003fcffff0000cccc000000039cda80000000000f0f0000000ffffe3000e38ce000ff00fffff0039cd839a03f003f0ffffffffff0000003e3
  | 4, 5 => 0xcccc000000039cda80000000000ffff000fffffffffc001c731c733333000335fc6325465e38ce38cffff000000039cda800ffffffff0000000000fc63257ffffffffffcccce38cca039cdabffffffffffcccce38cca039cdab9a03f003f0ff00000ff0e000e03e3
  | 4, 6 => 0xfc00fc00ffff000ffffc00fc3ff03ff03fff0f0fc0f0ce3e0e33e3e38cff8fcfcfe38cfb039cdef9a0000ffffffff000fff0000ffc03ffffffff00001c7000fc6300064ffffffffffcce38ffaff9cfebffffff0000cccce38000039cdab98e38c00000000fff000ffff00398
  | 4, 7 => 0x3f003f0ffffffffff000000000ffff03f0ffffffffffffffe33fffc00fc00ffff000ff0fc00fffffffff03f0c0c0e38c08039cc239afff0fff0ffffffffffffe0ff3ff00000000fffffc0f0cfc00fc3e303f003f0fcfcfc0f0ce3fcfbbe3ffffffffffffffffff0000d839a
  | 4, 8 => 0xfc00fc00ff00fffff0fc00fc3ff1c001c003333000330fc6325465ffffe000cc00000cc00000d839a03f003f0c0c00000000380c2000fc0ffc0f0f0f03f0f3000000000ffff00000000fff000ffff0000000000000ffffffffff0000ffc0000000000ffff000fff0000ffc00
  | 4, 9 => 0xe3fce3fcffffffffffe3fcfbbfb03800380ffffffffff039cdab82000000003333fffffffc63257fffc00fc00ffff0000f0ffffffc1cfc00fc00f000000f00fc00e03ffffffffffffffe38ccafffffff9aff8cff8cffffffffff039cdab9a03f003f0fffffc0f0ce3e0fffe3
  | 4, 10 => 0xffff03f00000fff000ffff003fcffffffff0000000000fc6325465000000000000ffffff0000003ffe38ce38cccfffffccf03ffdbf9a000000000000fff000fc0000000fc000000fffffffffffc00003fc0000ffff00000000000000ffc03fc00fc00cccc000cc0039cdab9a
  | 4, 11 => 0xfc00fc00ffffffffff1c001c01cfc0ffc000f0003f0f01c1f1c01cffffffffffffe38cca039cdab9a03f003f0ffffffffff0380c2382e00000000000e38000000000398fc00fc00ff00000ff0fffffc3ff03f003f0ffffffff0cfffffffe3fc00ffffffff000fff0000ffc03
  | 4, 12 => 0xffff03ff0000fff000ffff03ffc0000000000001c7000fc63000640000ffffffff1c7ffffc63ffc67ffffffffff00000ff000000000003f003fff0fffc0f0fe3e0e3fe300000000ffff000000039cffc00ffff00000000fff000fc00003fc0000ffffffffffffff0000ffc03
  | 4, 13 => 0x3f003f0f0f0ffffffe3e0e33e3ffffffff00000000000000003ff1c731c733333000000fc63254001c73000033331c7000fc6325464e38cff8cffcce38ffa039cfeb9be38cffffcccce38cca039cfff9bfc00fc000f0f03f0f31c001c01cffffffffffffffffff039cda800
  | 4, 14 => 0xffff000000ffffffc00ffffe38cfffffffccaffffffffefffffffffcfcff8fcee3fcfbbfb00000000ffffffffff000000000e3fce3fcffffff8fceffffffffbfffffff0fff0fffffcffffff3ff000000000000ffffff000000000fc0ffc0f0000ffffff0000003ff
  | 4, 15 => 0xffffffff000000000000000000003f0fffffffffc0fffe3e0fffe3fffffffffffffffffffc00fc3fffc00fc000000000ff00000003fffffffc00fffffffffffffffc3ffffffe3fcfcfcffffcefffffbbff000000000000000000ffffffc0000000000ff00000ff0fc00fc3ff
  | 5, 0 => 0xfffffffffff0fc0ffcffe0ff3ffffffffffff00000000fc00fc00000001c7333330003350000254010000000000ff00000003ff03c00ffff0000ffffffffff0000000000000fc0f0f0f0000f300001cc00ffff00000000fff0000000003fc03ff03ff0000000000000000000
  | 5, 1 => 0xfffffc00fffffffff0ffffffffffc00fc000000000000fc00fc3ffffffffff0000000000000000000ffff0000ffffffffffffffffffcffff0000ffff000000ffffffc00ff8cff8cffffe38ffafffffffff00000000ff00000ff0fc00fc000fffffffff0f0ffff0cffffe33ff
  | 5, 2 => 0xfffff00f000000000ffffffffffffffffffffffffc00ffff00000000000000ffff003fcffffffffffff000ff0fffffffffffff0000ff00fffff0ffff003fcffff00000000000000ffff00000ffff0000fffffff000ffff003fcfffffc00ff00000ff0fc00fc3ff
  | 5, 3 => 0xfc00fc00fffffffffffffffffffffff0000ff00fff000fffffc3fcffffff8cffccfffffafffffebff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x49254925ffff492000ffffffc88fc90fc90ff00249ff0fc84fc3ff27f027f0f0f0fc0f0ce3e0e33e3924a924affffffffff4929001346db56db5ffff6d2f00fffffffebffff00005555fff550ffff483fcd34ed34effaab6dfff6e94da9bcffffffffaaaa924aaf9252b7e43
  | 0, 1 => 0x24902490f500249f50ec84e83ffda4ada4afffffffffffdadfc1bcfdb5fdb5ffff6dbff0ffffffffff3ce00005555fff5506fbd483bc49254925ffff492000ffffffc88f2ca00005555fff5506dad483bcb490b490ff00249ff0e880e03f7924a924affffffffff492900134
  | 0, 2 => 0xd34ed34effffffffff6fbdda9bcffffffffffaab6dffffed6ffffff7fe27f0f5f5ffff5ceffdeb3fffc90fc90ff00249ff0fc84fc3ffb6dab6daffffffffffe9a9e03f7d34e00005555fff5506fbd481bcf490f490ff00249ff0ec84f83ff0000000055556db5506dad481bc
  | 0, 3 => 0xdb6fdb6fffffffffffffffffdbce38ce38ccccce38cca279cdab9a6db56db5ffff492a00ffffffecbdb6fdb6fffffffffffffffffdbcf2caf2caffffffffff6dadd83be27f027f0a0a0900a0c8240a3243ffffffffaaaa924aaf9252b7e4324902490f000240f00e080e03e3
  | 0, 4 => 0x6db56db50000000000b6d6ffecb6ff56ff5ffffd92a0cffffffecbffffffffffffffffffffffffffffc90fc90ff00249ff0fc84fc3fff4902490f500249f50ec84e83ffb6dab6daffffffffffc929a0377d24ad24affffffffff6dadd81bcffffffffffffdb6aafdb7bb7e43
  | 0, 5 => 0xffffffffffffffffffdb7bb7f7749254925ffff492000ffffffc88924a924aaaaa924aaf0000000000c31ffffaaaa000aaf9042b7c436ff56ff5aaaa900a0c9252b7e43db6f00005555fff550ffff481bc6ff56ff5fffffd2f0cfffffffeb67f467f4ececd10a0ca7dcfbacb
  | 0, 6 => 0x41044104ffff4920006fbdda88849254925ffff492000ffffffc88e38c00004444e38440279c48398d80fd80f0f0f03f0f31c1f1cc1cf3cef3ceffffffffff6fbddabbeffff00005555fff550ffff483fcfbef4925fffffff550fffffffbc4104000055554920006fbd48088
  | 0, 7 => 0xffff492000492900000fffffffffffffffffffffffffff41044104cccc410000279cda888924a00005555fff5504929001340c316db500000000009042b7c43b7fab7faffffffffffebe9e33f7fc90fc90ff00249ff0fc84fc3ffffffffffeeeef3ceefb7defffdb
  | 0, 8 => 0x24902490f500249f50ec84e83ff1c731c7333331c7335d863254656ff56ff5fffffd2f0cfffffffeb27f027f0f0f0fc0f0ce3e0e33e32cb1ffffaaaa000aaf9042b7e43036f036f00ffdb600f037b03c00ffff00000000924000925200240e080e080cc00208cc02484d839a
  | 0, 9 => 0xc310c31000000000090422544127f027f0ffffd92a0ccb69a3243f080f080ff00249ff06c84d83beffffffffeeaab2ceefb6d6fffdb0000000055556db5506dad481bcfdb5fdb5ffff6dbff0ffffffffff3ce4104fffffff5506fbddabbcfc90fc90ff00249ff0fc84fc3ff
  | 0, 10 => 0xf3cef3ceffaab6dfff6e94dabbeffffffffffffffffffffffffffffdb5fdb5ffaa249ff0fed6ffffffc902490f500249f50fc84e83ffffff00005555fff550ffff483fc6ff56ff5eeeef10e0cb7defffcb036f036f00ffdb600f037b03c00924a6db55555fff5504929b7d37
  | 0, 11 => 0xdb6fdb6fffffffffffffffffdbce38ce38ccccce38cca279cdab9adb6fdb6fffffffffffdb7bb7d34fbef00005555fff550ffff483bcf490f490cc00249ff02484d83ffb6dab6da0000b6dfff0000003776ff56ff5fffffd2f0cfffffffebb7fab7faffffffffffcb69a3377
  | 0, 12 => 0xfedafedafffffffffffdadfc3ff90009000ff00249ff0480000134fc90000055556db550fdad483fc24902490f0f06c0f00e1a0e03e36ff06ff0fff0fc0f0cffe4ff3eb0000ffffaaaa000aaf0000b7c03feda00005555fff550fdad483fcf490f490ff00249ff0ec84f83ff
  | 0, 13 => 0x49254925eeee410000b7deffc88d80fd80f0a0a0240a3101214c00f7fef7feeeeed34aafa7dcfbacbf3cef3ceffffffffff6fbddabbefdb5fdb5aaaa000aa09252b7e43fdb5000055556db550ffff483fc492500005555492000ffff48088fc9000005500249550fc84483fc
  | 0, 14 => 0x27f027f0f5f5fdbf5cefedeb3ffb7fa00005555fff550ebe9403f4fc902490f500249f50fc84e83ff27f027f0f0f0fc0f0ce3e0e33e3e38ce38ccccce38cca279cdab9af3ce924affffffffff6fbd483bc25b025b0f0f06c0f00e3e0e33e3fdb5fdb5ffff6dbff0fffffffff
  | 0, 15 => 0x26d026d00000b40f0c000000363f3cee38cddddfffdda6fbddabbeb6dab6da0000b6dfff00000037767f467f4ffffd92a0ceffdfbacb2ff12ff1b3b3982a0cda63a764349254925aaaa2495509252b7d34d925d925ffff6dbff0ffffffdbcf3ce924affffffffff6fbd483bc
  | 1, 0 => 0x67f427f0f5f5fd2f0ceffdeb3eb0000000055556db5506dad481bcffdefc90ff55fffff0ffbdfc3ffb5b0b5b0ffff6dbff0cb69a337763846384cccce10c08279cdab8a924a924affffffffff492900134f3cef3ceffffffffff6fbddabbeffffffffeeeed34aafb7deffecb
  | 1, 1 => 0x6db56db5eeee610e00b7defffcbffff00005555fff550ffff483fcd90fd90fcece4340a3379edec88fbef4925fffffff550fffffffbcffffffffeeeef3ceefb7defffdb6db56db5ffff6d2f00db7bb7f6391259125ff00249ff04a5203d34b6da2490f555ffff50e9a9e03f7
  | 1, 2 => 0x48004800ff00000000fc84fc088f3ce00005555fff5506fbd483bcfc90036f55aa24955ffc844bffc924a924affffffffff492900134ffff00004444f3c440b7de483d827f027f0f0a0b40f0ce2c0e33e327ff27fff0ffff6f0fe3fbe3fe3fffa00005555fff550ffed483fc
  | 1, 3 => 0xd35ffffaaaa000aaf9252b7c43900a900a11110ef1f3482100034d800d8000f000090f01c041c01c924a924a000092d0ff000000014924a00005555fff5506dad481bcf184000055556db5506fbd483bc6db52490f5556d2f00ffffe83ebfc90fc90ee00208ee0b484fc3db
  | 1, 4 => 0x27f027f0e0e0f00e0ca3c0e33c3b7fab7faffffffffffebe9e33f7ffffffffeeeef3ceefb7defffdbf3cef3ceffffffffff6fbddabbeffffffffaaaa924aaf9252b7e4327f027f0f0f0fc0f0cc360a3363b6dab6daffffdb6aafe9a9e02c36db56db50000000000b6d6ffecb
  | 1, 5 => 0x27d027d0f0f0fc0f0ce3a0e23e3e080e080cc00208cc02484d839a67f467f4fffffd2f0ceffdfbbebfc90b490ff00249ff0fc84e83ff410400004444410000279c480880b6f0b6f33ffdb600fdb7b27c0024902490f000240f00e080e03e3e38ce38ccccce38cca279cdab9a
  | 1, 6 => 0xf7fef7feaaaa924aaf8250b3a43d34ed34effffffffff6fbdda9bcfc90fc90aa00000aa09000b42436ff500005555fd2500ffff483e8fc906c90ff00249f50fc84fc3ffffffffffaaaa924aaf9252b7e4341254125ccff49200027ffdbc88f2caf2caffffffffff6dadd83be
  | 1, 7 => 0x27f027f0f0f0fc0f0ce3e0e33e341044104cccc410000279cda888fc90fc90ffff6dbff0fdadfc3fffeda00005555fff550fdad483fc4a4a4a4aff0092400ffc84fc08824902490ffff492000492900243fffffffffffffffffffffffffff6ff56ff5eeaab00e0cb6d6fffcb
  | 1, 8 => 0x924a924affffffffff492900134ffde00005555fff550ffbd483fcd24ad24affffffffff6dadd81bcfff500005555fdb550ffff483fc6c906c90ff00240f00fc84fc3eb24902490a000000a008000a0243e38c8208cccce38cca279c483986ff527f0e4e4f10e0cb7deeb3cb
  | 1, 9 => 0x27f027f0a0a0900a0c8240a3243f7fe00005555fff550effd483fc49254925ffff492000ffffffc88e08000004400208440248448398b7fa27f0f5f5ffff5ccb69a3377db6fdb6feeaab2ceefb6d6ffd986ff56ff5eeeef10e0cb7defffcbb7fab7faaaaa924aaf8240a3243
  | 1, 10 => 0xffff924affffffffffffff483fcffffffffffffdb6aafffffffecb49254925aaaa0000009252b7c00fffffffffffffffffffffffffff00000000000000000000000000020802080c400208c402484c839a27d02490f050fc0f00e3a0e03e3c30cc30ccccce38cca279cda998
  | 1, 11 => 0xf7fef7feffffffffffeffdfbbff49254925ffff492000ffffffc88ffdefc90ff55fffff0ffbdfc3fff080000055002495506c84483bc900a900a000002d0f3000000014ffff00000000924000925200240fffffffffffffffffffffffffff27902790f0c0e40f08e380e23e3
  | 1, 12 => 0x26d026d0f0f0fc0f0ce1a0e03e3fc90fc90aa55492aa09129b42436ff56ff5eeeed10a0cb7deffecbffffffffeeeef34eafb7defffcbdb6f00005555fff550ffff481bcb7fab7faffffffffffebe9e33f76ff56c90ff55fd2f00fffffc3ebd10ed10ecccc43d0f3279cda89c
  | 1, 13 => 0xf3cef3ceaaaa924aaf021092a02f7fe27f0f5f5ffff5ceffdeb3ffffff27f0f5f5ffff5cffffeb3fff7fef7feffffffffffeffdfbbfffc90fc90ff00249ff0fc84fc3ff924a924aeeeef3ceef0108001106ff56ff5fffffd2f0cfffffffeb0000ffffaaaa000aaf0000b7c03
  | 1, 14 => 0x48054805000000000014161cc08ffff924aeeeef3ceefb7de483d86ff56ff5fafafc0f0cf3f2f7fe3f4902490f500249f50ec84e83ff924a924aaaaa924aaf248448088ffff00005555fff550ffff483fcb5b0b5b0ffff6dbff0ebe9e33f7fc90fc90ff00249ff0fc84fc3ff
  | 1, 15 => 0xfdb5fdb5ffff6dbff0db7bb7f77ffffffffffffffffffffffffffff3ce00000000924000021000200b7fab490ff55fffff0ebe9e03f7f3cef080ff55fffff06fbdd83be4925b6da5555492aafffff4808b6ff527f0f5f5fd2f0cffffeb3eb6ff56ff5fffff92e0cfffffffcb
  | 2, 0 => 0xf490f490ff00249ff0ec84f83ffffffffffeeaa924aafb6d6ffecb27f027f0f0f0d80a0ce3e0e32c327f02490f050fc0f00e3e0e03e3ffffffffffaab6dffffed6fffffdb6fdb6f0affdb60af137b17c0024902490c000240f002080c03e3e38c00005555efb5506fbd483bc
  | 2, 1 => 0xffff924affffffffffffff483fc6db56db50000000000b6d6ffecb4925ffffffff492aafffffffc8b00004925aaaa0000000000b7c00fffffc90ff55fffff0fffffc3ffb7fab7fafafafe4fafe3e0e33e340004000cc000000002484d808827f027f0b1b19c3b1cca61a3267
  | 2, 2 => 0xffffb7faffffffffffffffeb3fff3ce00004444f3c440279c4839827fa27faf0ffff6f0fe3e9e33e3fffffffffafafe4faff3f2f7fe3ffffe38cddddfffddaffffdabfeb7fa27f0f5f5ffff5cebe9e33f7e288e288cccce38cca258cd839ac30c00004444e38440279c48198
  | 2, 3 => 0xe38ce38ccccce38cca279cdab9a0000000011110c3110482100024e3efe38cccddfbecca27ffdab9af3cee38cddddfffdda6fbddabbee3efe3efccfffbeccf27ffdbf9a0c310000000000000090420004063c463c4fffffd2f0c6fbddabaa000000000000000000000000000
  | 2, 4 => 0xffff6ff5ffffffff5cfffffffffe3cce3ccffffffafce6fbddabbafc90fc90ffff6dbff0fdadfc3ffffffffffffaab6dffffed6fffffd80fd80f0e0e03c0e3141e1cc18f3ceffffffffffffff6fbdfffbff7def7deccccf7dfff279cdabfffedafedaffaab6dffffc84fc3ff
  | 2, 5 => 0xfedafedafffffffffffdadfc3ff1c731c1033111c7330d863240656ff56ff5f0f0fc0f0cf7f6fffeb27f027f0f0f0fc0f0ce7e4eb3eb0000000011554d31104929000240c310c310000000000904225441ffde00005555fff550ffbd483fce3ade3adcccce38cca27dedbf9a
  | 2, 6 => 0x25b025b00000000000a2c0e32c36184618400000000002694daa8ae38ce38cffffebacca6fbddab9a024a024a000092400f000000000ffffffffffffffffffffffffffff3ce924aeeeef3ceef279c48398d925d925ffff6dbff0ffffffdbcd925000055556db550ffff481bc
  | 2, 7 => 0x55492000012900000e38c2380c4c4e38c48279cca39afc90ffffffaa249ffffc84fffff0000fc90aa00000aa00000b4003ebadebadeeeee38ccab7defff9afffffc90ee44f3cee0b7defc3dbfffff3ceffffffffffffffdabfe24902490ffff6d2f00e9a9e03e3
  | 2, 8 => 0xffff4925fffffff550ffffffffcfffffffffffffffffffffffffffe38cffffeeeee38eef279cfff9bffff024a5555fff55fffff483fcfffffc90ff55fffff0fffffc3ffffff27f0f5f5ffff5cffffeb3ffffffb6da5555ffffffffff483fff7dee38cccccf7ddda279cdabfe
  | 2, 9 => 0x1c731c7333331c7335d86325465ffff4925fffffff550ffffffffce18400004444618440279c48398e38cffffeeeee38eef279cfff9b27ff27ffa0aa924a0f8252a3e43024affffaaaa924aaf0000b7c03036f00000055db6000037b00000f7de00004444f7d550279c483fc
  | 2, 10 => 0x27f027f0e0e0f00e0ca3c0e33c3fffffffffffffffffffffffffff1c73000011111c7110d863000640c710c7133331c2304d86325461fedafedafffffffffffdadfc3ffe3ade3adccffebacca27ffdbf9af7fe27f0f5f5ffff5ceffdeb3fffffffffffffffffffffffffffff
  | 2, 11 => 0x27f027f0f0f0fc0f0ce3e0e33e32490ffffaaaa000aaf0000b7e43b7fab7faeeeef3ceefa3c8e33d3fffffffffffffffffffbfbf7ff7db6fdb6fffffdb6aafffffffc881c101c103300041330d80024065d805d8050f0f01b0f01c1f1cc1c924a924affffffffff492900134
  | 2, 12 => 0xfbeffbeffffffffffffffffffbefbeffbeffffffffffffffffffbe27f027f0f5f5fd2f0cefedeb3ebb7f0b7f0fff0fc9ffcebe0e33f7ff9cff9cffcce79ffaff9cfebffd80fd80f0f0a02d0f31c161cc1ce3ef00004455fbe44027ff483981c521c5233331c7335d82124065
  | 2, 13 => 0xe388e388cccce38cca278cda39a900ad80f0a0a02d0f3000014c142490249000000000002484482cbffffffffffffff6faffffffffebff9cff9ceecce38eeab79cfebdb1c73104233331c7335d863000646db56db50000000000b6d6ffecbf38cf38cffcce79ffa6f9cdabbe
  | 2, 14 => 0xfdb5aaaa000aa00000b7c03ffbd00005555efb550ffff483fc6ff527f0f5f5d92a0cffffeb2cb27f027f0f0f0fc9f5ce3e0e33f700001c7333330c333548212542527f027f0f5f0fc9f5cefe4eb3ff0d350d350000000000925227c41000000004444618440258c48198
  | 2, 15 => 0xffff00004444d34000b7de482c8012501250055492000037b03c000125ffffaaaa000aaf0252b7c03000000000000000000000000000ffff24905555fff550ffff483ffffffe38cddddfffddaffffdabfee38ce080cc44e38cc0279cd839affff924affffffffffffff483fc
  | 3, 0 => 0x82108213333082000d8632540049254925ffff492000ffffffc8800000000000000000000000000049254925ffff492000ffffffc889e5a9e5affffffffffd92924175ffffffffffffdb6aafffffffecbffffffffeeeef3ceefb7defffdb27f027f0f5f5fdbf5cefedeb3ff
  | 3, 1 => 0x49254925ffff492000ffffffc88e380e380ccc0e08cc82784da39afc90fc90ff00249ff0fc84fc3fffc90fc9fff0a249ff3fc84fcffffffffffffffffffffffffffffff9e7b924affffffffffd96b0017427fa27faf0f0fe4f0fe3e0e33e3ffffffffffffdb6aafffffffecb
  | 3, 2 => 0x6db500000000000000b7c03d34e4104ddddfff5506fbdda9bcc30cc30cccccc3088a279cda8880c310c3111110c3110d86325465ffdeffdeffffffffffffbdfebff249024900000249550000000377e38c4104cccce38440279cdab98fffffffffffffffffffffffffff
  | 3, 3 => 0x4104ffffeeee410aaf279cffc8bf3ce4104fffffff5506fbddabbc036f036f000092400f025203c004104e38ccccc41088a279cda88a924a924affffffffff492900134e184e184cccc618cc0279cdab9affff00005555fff550ffff483fcfffff3ceffffffffffffffdabfe
  | 3, 4 => 0xffffffffaaaa924aafb6d6ffecbffff00004400b2c440b6d6483d8e080ffffeeaa208eef2484fff9b01200120ffff492000ebe9e3080e38ce38ccc88a28cca2694dab9ab7fab7fafefeffcfefe3e8e33f3e3efe3efcceef3cccf27dedbf9ae3cee3ceccccf3cccf279cdab9a
  | 3, 5 => 0x36f036f00ffdb600f037b03c000000036f00aa00000f000003c00b6dab6da0000b6dfff000000377e38c8208cccce38cca279c48398db6fdb6feeeef3ceefb7deffd98e38ce38cccccc3088a279cdaa8afff0fff0fff0fc9ffcffe4ff3ff27f527f5f0fffd2f0ce3fbe3fe3
  | 3, 6 => 0x27f027f0fffffd2f0cebe9e33e3ffffe38cccccf3cccab7dedabda63846384ccccc10808279cdaa8a6ff56ff5fffffd2f0cfffffffeb6ff56ff5fffffd2f0cdb7bb7f63fedafedafffffffffffdadfc3ffeffdeffdeeeef38eceb7defffdbf38ef38ecccce3dcfb279cdab9e
  | 3, 7 => 0xe38ca388cccce38cca279cca39a49254925000000000016561fc08f3cef3ceeeeef3ceef279cdab9a4925ffffaaaa000aaf9252b7c03d80fd80f0f0f03f0f31c1f1cc1ce3cee3ceccfffbeccf27bddab9a000000004444618440258c4819826da26da000092400f000000243
  | 3, 8 => 0xda4fda4fffffffffff593b14d34e38ce38ccccce79dda279cdabbe000000000000000000248448088fdb54925ffff6db550ffffffffcb7fab7faffffffffffebe9e33f7ffffffffffffffffffffffffffff2caf2caeeaab2ceef2484d839a27f027f0f1f1fc3f1cebe1e33e7
  | 3, 9 => 0xdb6f924affffffffffffff481bce38ce38ccccce38cca279cdab9afedafedaffffffffffd929b43771863186333331c7335d8632542427f027f0f5f5fdbf5cebe9e33f7e38cf7decccce38eef279cdab9bfff5fff5fffffdbffcfffffffffe288e288cc88a28cca2484d839a
  | 3, 10 => 0x924aaaaa000aaf000000000924a924affffffffff492900134fffff3ceffffffffffffffdabfefdb5fdb5ffff492aa0ffffffecb4805d80f0a0a0000a314161cc080000000055556db5506dad481bcd80fd80f000002d0f314161cc1cd80fd80f0f0f0360a31c1f1cc08
  | 3, 11 => 0xb6dab6da0000b6dfff00000037727f027f0e0a0b00e0ca2c0e33c3ffff036f55fffff55fffff4bffcdb6f4925fffffff550ffffffdbcffffffffffffff6faffffffffeb924affffaaaa924aaf0000b7c03db6fdb6fffaab6dffffed6ffdbcf7fef7feeeeef3ceefa7dcfbbdb
  | 3, 12 => 0x6db56db5ffff492000ffffffecbf7fe00005555fff550effd483fce38ce3efcceee38ccf279cdbf9a6db56db50000000000b6d6ffecb27ff27f0f0f5ff6f0ce3fbe33e3fffffffffffffffffffffffffffe38cebadeeeee38cca279cfff9affff0c315555fff550ffff6d7fd
  | 3, 13 => 0x924a924affffffffff492900134f3ce23c0f5f5ffff5c6fbdca3beffff27f0f5f5ffff5cffffeb3ffe38ce38cddddefbdda6fbddabbefffffffffffffffffffffffffff0000f3ceaaaa000aaf000092802e38cf3ceeeeee38eef279cdab9ae38ce38ccccce38cca279cdab9a
  | 3, 14 => 0x24a024a0055db600f012900000fedafedaeeeef3ceefb58cfc3dbffffffffffffffffffdb7bb7f77ffffb7faffffffffffffffeb3ff6ff56ff5ffaab40f0cfed6fffeb61846184cccc610c00279cdab8ae7fce7fcfcfcff8fcee7fcfbbfb012501250000000000025203c00
  | 3, 15 => 0xffffffffbbaa965bbfda52b7e67036f036000f5db600c037b0300002400240fffffd2f0c492900120f7def7deccccf3ceef279cdabdbe080fc90ee00208ee02484fc39bffffffffffffdb6aafffffffecbffff00005500b6d550fed6483fcffff6db55555fff550fffffffff
  | 4, 0 => 0x27f027f0a0a0900a0c8240a3243f79cf79ccccce79ffa279cdabffe38ce38ccccce38cca279cdab9afffffffffffffffffffbfbf7ff70000fedaaaaa000aaf0000b4003ebadebadffffebaccafffffff9ad92fd92fffff4b60a3ffffffc88e080e38ccc88208cca2484dab9a
  | 4, 1 => 0x924a924affffffffff6dad481bcf184f184ffff6dbff06fbddabbe27f0b7fafafafc0fafe3e0e33e3fffffffffffffffffffffffffffffff00005555fff550db7b0037427f527f5f0f0fc0f0ce3f2e3fe3ffffffffbbbb9a6aafda73b7e430000000011110c3110482100024
  | 4, 2 => 0x9a6b9a6bffffffffffd96b255341c73047031311c7314d863210651c731c733322145335d8422546548054805000000000034965cc88f2cae080dd55fffdd06dadd83be0000b6da0000000aaf000000003ffffffffffeef7dfffffdeffffff3cef3ceccccf7dfff279cdabbe
  | 4, 3 => 0xfffafffaffffffffffffedff3fff7fef7feffffffffffeffdfbbffffff00005555fff550ffff483fc27f027f0f0f5fd2f0ce3e9e33e30000ffffaaaa000aaf0000b7c03fc90fc90ff00249ff0fc84fc3ffffffffffffffffffffffffffffffff5fff5fffffdbffcfffffffff
  | 4, 4 => 0x249027f0f0a0240f0ce080e33e30000036f00aa00000f000003c00b7fab7faffffdb6aafebe9e32c3fffffffffffffffffffffffffffffff4104ccccd34000b7dedaac849254925ffff492000ffffffc88f3cef080ff55fffff06fbdd83beb6dab6daffffffffff492900377
  | 4, 5 => 0xd34ed34eeeeed34aaf279cda8884925db6fffff492aafffffffc880c311c732222000225904225441f3cef3ceffffdb6aaf6fbddaa8a2cb12cb10000000000904225643e79ce79ccccce38cca279cdabdbefbdefbdcccce38ccab7defffdbb7fab7faffaab6dfffeac0e33f7
  | 4, 6 => 0xfc90fedaffaa249ffffc84fc3ff27ff27fff0fafe4f0fe3f2e3fe3e38cfb8fcecee38ceb279cdef9a0000b6da0000000aaf000000003ffffffffbbbb9e7bbfda73b7e67ffffffffffeef7dfffffdefffffffff4925eeeef3c440b7defffd8fbef00005555fff550ffff483bc
  | 4, 7 => 0xffffffffffffffffffdb7bb7f77ffffb7faffffffffffffffeb3fffc90fdb5ffaa249ff0fc84fffffffff27f0e4e4f3ce4cb7deeb3dbfffafffaffffffffffffedff3ff6ed06ed0fffffd2f0cfdadfc3eb6ff56ff5fefefd0f0cf7fefffebfffffffffffffffffffffffffff
  | 4, 8 => 0xfedafc90ff55fffff0fdadfc3ff1c311c3133330c3330d86325465ffffe080cc00b2ccc0b6d6d83da27f027f0e0e0d00a0ca3c0e32c3d80fd80f0f0f03f0f3181b14c14ffff00005555fff550ffff483fc924adb6fffffffffff4929b7d340000db6faaaa000aaf0000b7c00
  | 4, 9 => 0xf7fef7feffffffffffeffdfbbfff3cef3ceffffffffff6fbddabbe0000000011112cb550482100134d925d925ffff49b0f0ffffffc9cfc90fc90ff00249ff0fc84fc3fffffffffffffffbeeeffffffffdbffdeffdeffffffffffffbdfebff27f06ff5fafafc0f0ce3e0f7fe3
  | 4, 10 => 0xffff6ff5ffffffff5cfffffffffffffffffaaaa924aaf9252b7e43000000000000249550000000134e38ce38cccddebacca27bddab9ada4a00005555fff550fdad481bcfeda924afffffffffffdad483fc00006db500000000000000b7c03fdb5fdb5eeee618ee0b7defffdb
  | 4, 11 => 0xda4ada4affffffffff5d2d1c13cd80fd8000f0503f0f01c1f1c01cfffffffffffffbeeeffffffffdbb7fab7faffffffffffebe9e33f7e28800004444e38440258c48398fdb5fc90ff556dbff0fffffc3ffffff6ff5ffffffff5cffffffffffc90ffffaaaa000aaf9000b7e43
  | 4, 12 => 0xffff01255555fff550ffff4bffc0000000011110c31104821000240000ffffbbbb0c3bbf4821b7c27ffffffffffaab6dfffda52b7f7727f027fff0fafc0f0fe3e0e3fe341044925eeee410000279cffc88ffff00005555fff550ffff483fc924affffffffffffff4929b7d37
  | 4, 13 => 0xb7fab7faf0f0fedfffe3e0e33f72490249000000000000000002431c731c733333186225d863254411c73082133331c7110d86325464e38cff9ceecce38eea279cfeb9be38cefbdcccce38cca279cfff9bd80ad80a0f0f03f0f31c0d1c01cfffffffffffffffffffffffffff
  | 4, 14 => 0x55554920006dad48088ffffebadfffffffddaffffffffefffffffffefeffcfeff7feffffb0000000055556db550492900134effdeffdffffffafceffffffffbfffffff0fff5fffffcffffff3ff924a924a0000b6dfff000000134900a900a000026d5f3000000134
  | 4, 15 => 0x6db56db500000000009252b7e4327f0fffffafafc0fafe3e0f7fe3fffffffffffffffffffffffffffb490b4900000249ff0000000377fffffedafffffffffffffffc3ffffffe7fcfdfdffffdefffffbbff492549250000000000b6d6ffc880000000055002495506c84481bc
  | 5, 0 => 0xfffffffffffafedffffff6fffffffffffffffaa924aaffed6ffecb00001c7322220002250000254010125012500ff492000037b03c00ffff924affffffffffdb7b003740000d80f0a0a0000a3000014c00b6da00000000b6d550000000374036f036f00aa92400f025203c00
  | 5, 1 => 0xfffffdb5fffffffff0fffffffff6c906c900000000000b484fc2cbb6dab6da0000924aaf000000243ffffdb6fffffffffffffffffffcffff4925ffffdb6000ffffffec8ffbdffbdffffefbffafffffffffd800d800ff00249ff0fc84fc1bcfffffffffffffffffffffffffff
  | 5, 2 => 0x24a024a00ffdb600f012900000fffffffffffffffffffffffffff6db500000000000000b6d6482c8fffffffffffffffffffffffffffffff9000ff55fffff0ffff483fcffff00005555db6000ffff482c8ffff0000fffffff550ffff483fcfffffc90ff00b6dff0fed6fc3ff
  | 5, 3 => 0xfffffffffffffffffffffffffffffff4800ff55fff550fffffc3fcffffff9cffddfffffafffffebff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 667 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 667 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 667 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 667 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 8
  | 6 => 179
  | 7 => 1607
  | 8 => 814
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc93e71f2c6e06cb04e3d70dc4a361ed43fc519d12ba348b321b68f60020664db
  | 6, 0 => 0x55ed2883554dfabc5377849a51cc636e51a655f951757aec4e7db20b4cdc87214c6012a149f101864880946947b4e397471ddc2546ca999d466328b545621213454cb5bd44fdffa044201b5f43df981b41ca0d23410d27393e99ef9e3e0442763d5fc14b3ae6a3e9380b6bdb37e13b5d33a6665631f1bcc72f4639412ba055de2b3002752a7dbc5d29a65c5c2851546125a0957920ee2f5c20e3e3f020cf87b71df0c6181c7ad31c1b170dd219a84a201901e26c18248a4d1540e3401410899b1376156a130ed02e0ccf676e0b2e3bca0a842c46072c01b9068b6eee05efdad005b96dd7051d9a5b04f9082204bec3ef01f8f6d901d6219e01c3407e00f3665b
  | 6, 1 => 0xb640f51cb2230afdaf29a3c0acc84e18acacef26ab375820aa4cbf03a9bf6b2ca983298fa8828871a831fda4a7926221a780fe4da3184761a1b80439a1659029a15e10c49fc6b3aa9b8ece9e96566d4b9585283c93d7d62a92ec5baa92c7fbc09262c17a924c344a922788ad90ff638790a11c8a9019f0fd8ffe943a8e8212568e10b16d8c0cd9a88b9166628b3412978aaa57128a97df1187446d2786c711c0816aeeaa7ffefe8f7fc765b07f01c8f97d290ec87b9e51597b74241e7abeba9876dcfa4e7588418974ae906c7199a544704e735c6fab46ff6e835cb36c2b42e5663f13dd60a975a85f56a08c5db7610e5c9f82ee5b59703c5819318b57db35ec
  | 6, 2 => 0xffd28a94fcfd7e33fbb77e2ef7a60109f76338caf6bdedb3f43e5c13f24e4e9af17c188bf0e03319ee843f1fed0b9d53eccd9e83e8b85151e86fde28e41d4261e38292ace36620b8e3094c3de2aff313e0617b7adfd418c5dcd10e5fdb3f6172dac7f6acd8a2ea11d85c32a3d832d4f4d78756a7d411fb02d341098fd25b9705d14769ded0c4d2ccd0060fb8cc285ccbcae58509cae00d6dca5d285dc966462dc91c1862c6df0765c661dc5ec4e80ccec27fd51ebf92ec54bee32669bbcc9c4ebb73fcddbb67a10fb6abb9ae
  | 7, 0 => 0x98c97f209882cc409700b8f0959526e093852f109380fd4093394830909518d08ff05a508c5f60d08c52c010897378e0877477e083dc174080ed280080d9ecc07f001d107cc565d07807e45077c0398076cf04a0769d0c807682a9a074f5184073101d6072f7f9a0703f3cf06f9416206ec477606eb5efe06d9ccff06d0221406b47e1e06702c4b065e0f15064eee3f05bb124b05adbcb604f27c6e04da411704bc78390469870f03d1c106039d8bc802f3ef2a02bd11b102b569a20285c8da025be68501dfd2d501b3d98b01986d0c018e46f801701e9d01520e14012c01f600fe0bba00fcbcf600fc454700e3454100ddacaa00d459b800173993000dbc7d
  | 7, 1 => 0x1320e2ab12dfbd1b12b0971f12a578e81297dbf812903fdc1285c3ea124f981e123adc0e12373fbc12344f221218da5a120d0f3e11bc74d31152b6ee1145afce11279cb410f0ded710e7060f10d0e74110a7b39f1090d493105fae6e0ffd77280fd0eae90f9f9f670f950e8e0f7888db0f6354fd0f3ad1d20f1efc4f0eda3acc0e725e450e657e930e3a65150e2f667c0e2c2b5b0e1f77880da73adf0d69f8b30d3721ed0d314a0d0ceb38800ca67d530c51f0e90c3989910bff36ba0bf9682a0bf766050bc14fd20ba10a2d0b8ad0ed0b5905fa0b5267ab0af91c830ad222a80ac65b250a9c659f0a91bd830a6e173a0a448bfe0a27a3d709ff173d09fcc312
  | 7, 2 => 0x1e164d8a1e01f7391db1811b1daf3f791d74b63d1cf51ab41cf3364a1cd68fb91cbc460c1caf01861c82a3bd1c71e4881c355ec21c159b971be5404a1bcad3701b7c88eb1b61e0a31b5e1ca21b37b0251b06643c1aa030a61a8af6b41a523d9b19f6988819d25a4c193520121931313f18fa936918f6745818ee90b718de6b0e18784c7618734bb3185335d217f731ec17b89e1b179f56e0177f261c17496375170a4a6016ff47ca16d9da4616aed34e1699f5e416672ff01666cf1b163e723d163044fe161547e015f90cac15bdb9671557faf4153e33c315323cde143a56b4142c76a41403919013b0aa6913a74aa013593a4e13381194132dd71f132cab82
  | 7, 3 => 0x28c575b728c261c228b5cf0b28a985ec2899f5ac28727a44285c4dd9284b5f0428124cda27fca41c2795f4ba2792ed33278bc274278a8ea8273ffb7f26bde4b626b72d6c268b5817267147bd265d76572604191425b09a14252993fe24fb646024cb278a249782d92433e4f424122c432409cb5223f4142323d66c01237cdf752372d72e236cd5f9233fc4e7233d998e231151c222fe1ce922ee679722e5603922b8d0112277646122508b8922253089220960de218e6eda21491ba620ec95f420e5525020daacc320ae5540205b4efb200ded93200418631f83d1e61f545e271f4709081f23ed1d1e99c3001e7de7211e6fda161e6a217b1e4bb9171e21ba52
  | 7, 4 => 0x30f8a76830f7131730e893b330cc821c30be633530ba657c30885a0730166e86300dcf042f996bda2f8b44352f547a8d2f3b37e52f3605002f2ce4cc2ec2fd5d2e7439b22e5e87332e51cea52e2d98992e2af0ab2e25c9652e17c79a2df55b692dc2b55f2d9f33e42d9ecf902d7813492d47ec322d3c4e342d0d3d162ce16d0d2c89e7172c76e7bc2c6d3d172c6000622c51623f2c46766c2c43a7dc2c0bc31d2c027c432be875e42ba205482b986fc92b92157d2b57d14a2b46e2812b2ee6b12ae907422a9d14172a79db8b2a5c92ff2a1f19042a06d64b2a05234829ea602029d8b8d129cd4a9829a144a8299da084296ceded29689b07295b615628f5d420
  | 7, 5 => 0x3c3132a73c0ba7ee3b8dcaae3b6fa6533b56b80b3b44520b3b1b696c3a98b8af3a14a5ed3a13611739b58883399419c3398a6ff03926d0fb390a1faa38b4604b38552e723801516237ffac0337ed4d173798d139379113693782deef3757743e375409f4373f368236e9b4de36d57e933674f554362166ce3619a3e63610934135d77e8e35d59c2235d2ac5935c8ed593577b4ba3540b386351f89b035182b3f35179ab534ffb5ba34ed7fbb341c8f3c33fed9d133f4f10c33e5cd2933dd330933d4889233c82142338d7ef43347b6d53305f1ec32f95b2332c021e83293c93d32607e9c3249a4e73245056c3204fa4d31ddb2e431d426d331cb1f3230fdb598
  | 7, 6 => 0x47791e774763d512470492d146ef871d46cd6ef246a7880d46690a424663f4dc45d30e8d45c7f05645553f88453b51c8453a4809450872be44b9d7f2449cab7f447888454424224d43eda43a43ca99a443c02be1437dc22f4357b9f7432daa8d432582244313e07742c2937d426a403241fd432741f503d841eee5e741dca50e41d1236f41802cd7417515c3412b806d4128b85840b0f8cf4088dc53406c7ca24062af3140615e6b405830e33ffaff393ff1df053fea01423f8a892c3f565a033f341a963ee490dc3e9e3d9f3e9706b43e87bd2c3e80882b3e64f3fa3e0eeced3e06d4c33da1925e3d79f0be3d53b7463d1524cf3cdde42c3c766e513c761563
  | 7, 7 => 0x506bb8a3505c8c794ff47d504fe2b4ad4fc893494fbbe0534fad27fb4f9572af4f82f77d4f794c924f6f3c6c4f3dc68f4f3155844f29e0d14f10b6a24f07017e4ea8df604e9d84f34e8b8b504e50438c4e0cadc64e04f6154e04851c4d993b704d9065bf4d5c95d24d5727714d4045134d0eb2024cc975b84cc393ce4cbfb1264cafc42b4c940c4e4c76caea4c5c6bea4c573e6d4c3c24db4c350c634b9d19a84b3c5c0f4af6c6034ad8304c4ac5b9a74aad0a2c4a80849f4a77870c4a50ca294a1cc89e4a1c65924a011a0449f3b1cf49dd75b749d14abc498de1cf4982a83a495d7fa148eba98648d1af474888e639487e9e8f485aadf0484a46c947cdac8a
  | 7, 8 => 0x5c8581a55c6626a65c64ed535c34b5515c09abb45bd7019d5bcef71f5bce6d9b5b5bdba75b28a3cd5b0364165af9d14a5a659f5159a76ea1596ccb5f5913de8958a719bf587d30345843081a5801c42a57b3b76857896fd0577cac46576d74ab57070c4f56d2ddef56b3e7e056a319c9569187ca566cd1dc56650c99564a2530563d0efb562a450e5627727b5613d8ca5600458e5581ad605565e3aa55601229551bf51d54f92f2554c5c3a154ac180854ab2a7e54aaae385476faa35463fdb554096d6653c3c5a053ba1c825392541d536a91e253580fea52ffcd5b52d7e4e85282debb526d246d51b27c0b5127d968511fbe8b50f6596350b72e2150afb9de
  | 7, 9 => 0x67887f6667828600675ff004675cdf6967506bad674332d7672b654a66dbb40166ad9f406623482a661f6e2b6608295f66076d526599a71c65392d3d6526cf0a6522b22b6520fc5c64e7d4c564bc79c5647e4f74647651c3640ea77363e0daa363d7187c6368653462fb681962ccf2c4628166f9627501436261d50e625000bf62369c916221ed7b6212ade96200f11861cd611161c4ca0961b05537615a61ae612176f46107235260ec502060c2b5c860ad96c660acf94160a4d64560633bfc5fe2f2035fc5e48b5fb94ce95ef28c9d5eec8e9d5e7a70745e7a48b85e704c8d5e62ce025e5e75555ded0e415dde03f45dd4e3c05d94d62e5d81b6995d448e25
  | 7, 10 => 0x710a37f770fde92470f86d2570e818fb70b3204d709007b3708d871c70607915703652456fea429c6fbaedab6fb786d66fb3b7ec6f7281f56f58f7c36f4287fe6ee49ddb6ed685a06e872d706e5fed456e295eb96e0704176def1a866dd17aba6dc9ac696d6340dd6d463c936d438a076d2332576d1b0e596cd6c8606cb6ebe16cae71b66c951aa06c1996f76ba88bf96ba380d86b828e3b6b7f01cc6b71051d6b2975c86b141f176af397156aef6af06acca3e36ab8e6676a77f3216a7398016a5d6d8d69df9086691b674b68f996fa68e1c6ae68825ff8686cbb4268631a7e68619d0b6841a67f683c854e680b800c6807888b67cc0688679e9220679d2e7c
  | 7, 11 => 0x7d6c15fc7d573e807d0d2faf7cf842807c4770d37c23b9497c0960437b7157147b57b2a27b4e4f277b4e07a07b3c6fc47b2cdee67b1569587af0fce87aaf3c347a9af9cf7a5278047a2dbd7279b41a43796f77757947844079166a9a78ef5fed78dc266778bfda43789a9bef788830f17827639378012687774daf85771b1afa76ff402276abe47e76689af476658cb3765476527645af40763e52c07618654275fda0f175d37858759330d27516bf66750eb978750cc31e74dd188573dc929073dba24373dafdd97399d7b67347d38f731551ac72fb49e772df4f9f7289c44272562a0c722f1a60721be5d971bb6861719afeef717cb6c0716726357165b75e
  | 7, 12 => 0x868e9052867a87588676cf71864a17618624ab3a861c2e0f860495ee85af0b4385ab29b3854b18bd853986be85325e86852758b684dd550f84b099f884948c638494356b846045eb842f35f48418d0d18413f42283bdb7d783b7251783b5fb2483b3d10983af0ef983a1def0837e504a832734518303c5de82f8a7a782f8317e82cf094782bdd06b82649a208259ad8b81ced8ce81c2e35d81ae02be81a401858159c9f08115236180e6c36080761e008031dae5801f1555800163fe7fefb15a7fcfd85c7f7740317f6653577f570ff07f1aac2e7f16c98d7f0b25807f0181c57ed72b9e7eb23ee67e3b5cd77e36f1407e1a41d17e17f8337d87add67d7f39fa
  | 7, 13 => 0x8ff34ee78ff1716e8fe4f7088fceb74d8fc7441f8fb77d0c8f8e1f5d8f3d7c9e8f1371988f0439188ef38f198eebe2598ed7b53c8e1e958b8deb1aab8de5b3888da333cb8da15e9c8d9f7cfb8d9a8b918d87d9978d6196138d44168d8d32f1478d31ab898cd964bb8cb3aece8c0c10e38bcc62508b96d4848b313f378b02c9b08b00c48f8ac96ee18abe55c88aa6c8a88aa5a0ec8aa2b39f8a6c67b38a35996589fa684089a8159289926ebf898c180c8985c13e897e9e5c896d434e896c9c9e890870db8907695388f3d1a288ae4774882df267881bae098812a9be880948ff87e64047879cb8be874670d28739ef8786f378b486edd94586a4b7d68698f625
  | 7, 14 => 0x9ad50d409abd2e659a76712c9a63a1d99a3a2cdd9a323d879a2a8d2f99e4ee74999769e4998905879958e45c99410154993a630598d5e95c98d1428798c009e39871d748983e43a2981c1dba97b63d4197acbdb19791c1349757991a97457b0a9741ea31971b8fdd96f8904f96e4dc7b96d51fb796a2bc8f969ecea0969980ad965f42d896482b6395c3dd109582e9cd957ad50395774b2a956f33f794aef7e794a40e899430861d93da54a193745b2a92f58e76929de29c921064289208ed7491ef0dee91bbdcff91a709bb919790cb91755c6c9163212f915e54919116e8259113a2ba90f27a0090e1406c907ffca9906cc8fd9064906e9063591e903084ac
  | 7, 15 => 0xa53e5d47a5196083a4fe67a5a4e9eed6a4dddfcfa4d55030a4cde5cda4b936b7a4a9a228a48c7509a488fc3ea46ae2b5a454e127a447af73a4375f37a41cfef3a407a841a3a292e9a37e9414a2c013dda22fb625a20951b7a1bba7cca1b1b3b8a14e09a6a144e972a11191f4a108de05a0a291f7a02c1f6a9ffbf4c79fa5e8189f73db939f6208409f3ab2489ef1b5419ee8402f9ecddde99ecb03679e9ddfd89e7284d89e2ad7de9df6a5c29dede79d9d833d0d9d693aad9d577f529d3f32d69d2587949d16fe069ccda7509cc20a7c9cbdc6f39c8b4a339c65cebf9c60dd669c5450049c542b6c9c1426b59c115c8e9bc6f2c49bab27c59b75d31c9add7a5d
  | 7, 16 => 0xafc067caafba7b93af95b2a8af6a57a8af1e1cf4af1bc730af18598aaecd5a69aec2a81dae532b4aae42d19aadcaebecadc0bf04adb39d25ad87244fad3c9579ac65e7a8ac52b293ac1fcc24ac124d99ac013418abfe9dd5abc4f88babb50135ab5b74a9aafd39a3aafa63baaac29592aaab276baa90f698aa66fef0aa24efd1aa1d5a1caa05fb8da9de97f6a93fb1fca920185fa8dc3fafa877353fa84df81ca84c7657a7e08a16a7df69cca7d8b92da7d3d57ba7c9973aa7a52599a728b084a7243d11a70ff54ba6b27d86a6980beaa6971700a6778070a668c145a644a55aa637c91aa5fb1a82a5f5ae79a5df2d46a5b70c88a5b26d8da5ae07a4a56db6db
  | 7, 17 => 0xba3ba995ba307dcfba1050b3ba0c3f24b9b0e6b0b9a197a3b999a188b98847d3b95c4acbb918c9e5b908a40ab9042b79b9012b50b8e1ccfeb8df7cc3b8d73c9cb8c6f41fb89cf869b82f4b4cb8154242b7ae08a2b7abe818b7a1f54db7599c14b754e947b74f92f3b6fad843b6b87180b69bac16b61a2026b5f12616b5e76f9bb5c067b4b5a40fa5b5a174f8b57cd63cb57b861fb5062ef2b4c678f3b4a9bec8b465892bb46086f6b43b05b8b399a7ccb398956eb30c7f63b2e5cbcfb2de4f3db2c8fd75b2b322e4b2a1d77eb21132e4b1d6f7a8b1cfdef2b1a96937b17be717b151df95b12b8a76b0c05a58b0b64245b03607c1b026f193b01f7f16b0040d53
  | 7, 18 => 0xc518da20c50741ccc506b13dc4852913c47e3942c47709d4c45d8fa7c45af3f8c41bf71ac40f2df1c403b7dac3781d1dc33fde0ec33a5035c30144a4c2e1893ec2a846c5c244f79fc22fc1bdc1ee7b23c1e6d52bc1ae50e5c19019f2c1816788c1498822c11c134cc0c41093c07bc497c0684832c03691f8c00c683dbfee87bcbf9f569dbf96f89dbf87a256bf6134c6bf2d29afbef72578bef6fdbcbedeba0fbe8be309be5ac951be4a9776bd8f8998bd816734bd67066dbd5deb7cbd5007a4bd48b0adbd0f724abcb9d0f1bcaeb2babc9c0c5fbc4b637fbc440292bbfe3380bbd9aa7dbb9d753fbb65c3acbb43bf1abb34bab4bb3314debace1b3bba83340e
  | 7, 19 => 0xcf7262f4cf426a46cf380029cebd5b67cead288fce98c8f3ce984a8ace860bb7ce4da72fce30afc8ce21b05ace143b7dcdf784aecde2b13ccdd1fc9ccdb1a3c1cda6858acd88a925cd888398cd679067cd3d5fe9cd0b513bccbd1ea0cc57ed5fcc478247cbedf5bbcbe758aecbc0b069cb20670fcabd3711cabc25a9ca9d5ba4ca78034cca3cff01c9e68fbfc9cbc5f0c9bb2ccdc9b7449fc994b0ecc98ecf11c952a32ec91f10f5c8c49cb4c8bb1e6fc8a98c70c890acabc8677298c831047bc7e90048c7e261f9c7d6cdfec7778c84c7701672c745f76dc71ad989c6ba2a7fc669b9e1c639282cc5f7f547c5c38ed1c5c05a0ac5aec93ec55a2346c53386e3
  | 7, 20 => 0xd9f94efcd9e22a7dd9434aa5d9245769d90dbaecd8c55910d8c02ba6d89ff128d882a68fd7c9d0fdd7b78622d7afbafdd79fc674d7618cb1d72c570dd70b5b35d67b275fd6724d8dd64c5e49d633f60ad6324223d61f72c4d5f297e5d5c22955d58069dad56132d8d54c1081d4f9c91cd4c3fe82d4a2d4acd4a27a0dd4872c3ad46a395dd44bf036d411b917d3e17c61d3dcceafd3a750bdd3a72901d39c51fed34f0269d349a2bdd33c15ccd2f06e18d2ca58bcd2ba8ec5d2abcf64d28a48fcd260198fd1d4c5dad18a5fd0d165bd89d154c6f5d12ff64bd10cbcb7d10a9143d108534dd0ddf4f4d0590796d02833bad008803ed0070b00cfb91ec9cfb0dcf9
  | 7, 21 => 0xe2409462e2269ec9e1fee47de1d906c6e15bf8cae15b21d8e13c4d92e123dac1e11b01c6e0f0d7fce0c3e70de08e32fbe07e1902e02ea024dfcc4edcdfc005fcdf7e4a35df6be908df5e8ecfdf4694d9df2f56a6df0df2f6dedfcd84de98d7abde97e035de96f6d5de83f0e0de6f41cade635fcdde5c4386ddc4d42fdda7b50cdd9a92e1dd8c6fafdd777b33dd6aa711dd5737c6dd3d3700dd375138dd29083cdd1950dedd076f96dd0386cadca9fd68dc9b5adedc475d5cdc3ecb7bdc16dd87dbf17df2dbef145fdbb46fdbdba99926db640746db2d4183db126aabdade628fdad3b4f7dac79d07dac2c7c8dac23ca4da889faeda4d867dda208f12da17b84a
  | 7, 22 => 0xecfba301ece089b5ecd489f7ecb0f16cec3446d8ec296628ec22759aec1a55b1ebbf6fd7eba62559eb7388ebeb693e5beb5b6847eb31f22aeae20535ead9fd4deac536a7eab87239ea86bbddea724ce4e9e951a2e9d5f3dbe9c81d94e9ba1903e98525dfe97ea80fe97086a6e965b42be92f5526e9109f27e85a06bfe835be74e83190e8e8196dc2e7e1bd1ee7d97a98e776ca17e7759e87e74ea068e6b13fbde668c321e65905a8e602ac70e5fce83be5eb0704e5cf861ae4fd9b43e4fa7372e4d7559fe4b06ecde45e84abe43165f4e42b15fce3e840e8e3d9d697e3d1af63e3a3e955e3670e88e343fdbae315edcae30f56ece2e25028e2a5312be24d3f82
  | 7, 23 => 0xf70f0a71f6d24ef4f6a6a6fdf6819ca5f60933aef6016e92f5ef83e5f5e3b212f5c085b6f5a8419df59009adf55daa45f55246cef4e6690cf4d3bca8f4cd8230f4b52652f4a87c20f4959a9af494a606f4737d4cf41d8411f3f424f1f3e928d1f3c280c9f3670e55f2c921e4f2a610a9f28e22a6f278ce99f273bf4af2426102f22a66b7f1fa5ccff1e4bf45f1cc1a80f16413b5f0f93e04f0f635b8f0efa983f0eb88a8f0af8180f0ab1446f08ed41fefa14a5eef7bc3b0ef67149aef3c85c6ef23c38bef20aaeeeee682d4ee5c41c7ee573222ee4b3756ee4424d3ee27e5b4ee23b6ebedde4b17edd9983fedacc351ed755617ed5c2079ed3c9defed10be9e
  | 7, 24 => 0xff10318fff002d24feda9194fed01455febaaa94fe9edf05fe9888c1fe611dbdfe5521f7fe2600bafdf39789fde618fefddb0856fd9c6aa0fd9364acfd5a7d4ffd3b8b21fd0dbf9cfcef2995fcead502fce43c25fcd10508fc79fb90fc792c06fc4d47a0fc2a563dfc29c4fafc1f910ffbb3eaeffb8547f4fb7b65c8fb762a92fb70e3a1fb3647f0fb15e084fb0571d7faff9335faa106b5faa06856fa685976f9b23920f9b12052f9a492cff9450ecff90d2aacf90d0fe3f905cab7f8e60afef8bf6ecff8b10098f894c522f88b93dff884a177f8718d19f86e9ce7f85763bff838a23cf82972b5f7db01daf7c4f1aef7bc009cf7b57b24f78595cbf7410804
  | 7, 25 => 0xffef333fffd52eb8ffd147e4ffa51c9eff52c743ff49b02fff206256
  | 8, 0 => 0x10bf01891082a12f0fc3b1df0f3fa5900f3ad1d20f0eb80d0ea43b7c0e0815b50dcb36fc0dc84fe20d82bce40d1f0d050c773f860c61d3620c0d30c80bfe0a830b15f2c70a944c7d0a7c280e0a39349c09de22d109d68ccf09cffd8209b19a3509362f25092d7b59091c8009090539cd08f35af2089092cb084ce4640833f081082f42f207db97c807c4f17b074f5184069910f8068a02260650719205dedabf057b545f0542e9eb053879fc04f8aa7204d9263804c063540455b2390449746d03b7b65303976f440335e21d030b9f2e02364b0c022591170207384501dbcf080177affb012c952501203cb5011ae94c00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x254a64ef24ebbc02242898c82406283b23d66c0123ba19b0237cdf7523771c992374e4992337f35b22fecb4122a83ace227957f7217a73ff21462e5920fe59dd20e98c7920d53b2f209f67772073dbac1fdf7d941f6c42e51f3737ef1f1de2f31e4a28f41e1f0c7f1dedaf2f1d6cc1251d12c60c1cca14431cb620801c4f9d401c21cf931bfa5e071b5837d81b23c1681aea0a4d1a9c5f011a8a871e1a80a4a91a3c9bce19d9378519cec221191da051179e92531795e897165c071915d5932115c9f8f4158378621526407d14577e26143b447a13d5d67113753dcd13741cbf136fccfe12859ef01203cd3d11f56dd811984aaf1148f4dd1134d98b11337061
  | 8, 2 => 0x3a5d6d8d3a3de66b39def1f939b9f00639b5888338e13390386f3fd6378e462f375cae673739210536b8da2f36a4a3bc3674907336650291360eea8235758c3a353ad8eb351a71ab34fa3e9534f24128346eef69343d60ba340a2dc332f7a62632ebe777321af59831f62cad31e4c1ee31cd2cc231caa44b316d48f42efa42272ed6cecf2eaf12402e8161812e5ad0f42e4d59812de250752dc2dfc42dbc729b2d85324f2d5db3a82d4e2c012c3f58a52b6edaf12b6276682b61d0852af013f42ac29ecb2a709c1529c14690299e18fb298a64c9294fefd2294880552946da2728d33cda28c93b4a281f543527dc96a027b71d742795f4ba26404a9025b09a14
  | 8, 3 => 0x4f47666b4ea4dd984d654bd94d60ad1d4d1f0d0a4c197ce34b8bd0864ad6c4c94a65ae6f498946894979bcf2487a726248729a87485d335648262bfc47b97a1f479b573f475dbbe84732c7a14719203d4674aa7a46710d2045f21165455186bb44fac76444bce07c4464ac9d440ef93743ef3faf43ce3f714328eb0143007ac442a96605426ce24241f729fd41bedf3841a5e61041579f7d4127055141082a1640fbaa5140e84f8e404f1c0b404bf1994004bb263ff68f7c3f465bba3f3c68383f2081f13ef803273e95daab3e8e344a3dd5d1c13d79f0be3d64d1663d5b38783d4653de3cecc7523c7335f03c72e43a3c5a87423b7a38d33ab903833a93fdb6
  | 8, 4 => 0x62e4a82461f6fab761ba2ea661acaf40619d587e616e6cfb615fcb71611f4c9560e2837260800df6606bdc575ffebdc45faa0f485f42f66a5f0aed525f0070025efc72495e7a48b85dfdfb1f5df356535df314645d9313835d2960755cf92bd15cd9d4965c99a7b05c4f4d0e5c2d31435b9300ff5b642e405ad63cb15a718fc25a04d7e2586cdc5d5843cc14582c6ced57071c3856f6dacc56e8bb2356d70d6f56cab36256be7b5a56bc14ea5628883b55ca6f1f55b0691a5566f34b5534d3d154e7127f547a381d53f686ff53f2a6e153af9a6d53a138d5536d36bc5288adbf5259d3f65214412e51e8ca485169f3c25146eedb50d3f8894fb656414f8c4ec8
  | 8, 5 => 0x75835276757c98e975799391744b2fc67432ac4a73f5bfea73f1f2d1730253f472973ea3723112c2722f1a60716e180b712eded37124643070c409cc709f29e0706ee542701cc08b6ffb47d66ff842d26fe334a96fdeeb236f7703606ecbe70b6e6019a66def14606db13d6a6d097f346c7230226c6fb5386c3b3fd86be59fe46bdfc9916bd100ab6ba28d866aa615616a49ed7c69f7689d6992b6f76990f250696c7d4d6905f1de68cac957687be4eb686b79bd67fd978d67372ecf67226952670c27f966a83bea668492776673a3f365a9e554658d4dec653f8376652ae403650d018564fe0ced64ea79b1642c250c640b0b2163e0daa3632cf89862fdb383
  | 8, 6 => 0x896c615487d44ae6879cb8be878bfb77873e452386ca8c4985e9baae85096e75848e7339847d64f5847427a6845f52cd84515c628418d0d1838f1173834f78638335bccb8326c83f82f60cfb82bdd06b81a96b4a81825f168166b8128162dfe380f86743808328c38065600a805cdfa1800163fe7fe33ba27fd0a08c7f4e6f717f3218677eb1fcf27e66cd0b7e1a41d17df89e587ddf8e827dc5044a7d7af2fe7cd1c3137cc8d37b7c5b23ec7c5139427bf5a68f7be69e977ba151157ba115fd7b9511f57b71e4607b34b1e67b0689127a915ed17a7d51517a73dcc579eed83c78bbf1df789c2ad678684b4e77cb535676f5200b769239d87656ba3b76524825
  | 8, 7 => 0xa02f27be9fe86e8d9f9d36f59f665d639f1e214a9ed6f20d9ea809f79e9534d49e937c8b9e7fde839e6b37349e2ebeaa9ddc40279d99e6009d74f3089c2db8489b2729919a6434249a2e810c99e605dd9980045f99601a5b99563c299953801d988a940b9856c76d9838f144973ed5bb971576b396d0746a96207c3895b9b45395a5e4029510fdda94ba15be94354ce09422854893ed392e936e5d7d92e0a5cc92b76c1d92271bc39222e77091d4f78c90bdf752904481bd8fd5b8278f7e85b78f7b7f1a8ebcd71a8e6174548e2c693f8dbb17a38d7050208d6196138d4cfa1f8cf5db518ca08ee28c564a1f8bfe1f158a80765f8a4c21108a31c075896c9c9e
  | 8, 8 => 0xb7687b7fb68da774b6074455b5f3d32ab54ee1f2b4bc9425b4005fd8b3a73663b398956eb30751c1b2f317fab288bb04b270e6dfb1c03c6db1b9b89cb1835a13b0def860b02a5e0aafb0ccd5af18598aaec60e88ae42d19aada2c284ad5b52d7ad59fbe6ad2b887fad0ecbffac905a35ac0707d9ac03c689ab24231eaa913bfaaa8f5ebaaa57ed2baa179779a9dcb0daa9167427a87d0737a854886da8249728a81cf1a1a7d86a90a7d6ccb2a7b45779a787170ba7451c10a729c84aa6c36e48a641cd3da637c91aa595d4a4a4df4548a4b1058ea477a994a44f8f04a4219285a3bc95ada31aba40a2856c09a1f93924a11191f4a0d911b6a0996627a08a9f8f
  | 8, 9 => 0xc93813c2c89dcc01c88e04d1c7ca2bc0c7b2b977c7a1eb60c74fc98cc749d4ecc6ff1725c6961c3bc665ab70c65c11b6c5d12534c5bd75a7c5bc8b76c5b466f5c57106b6c56e85b2c4fea445c4a0b612c401c7bcc3c94e1ec3b2d527c31a71ffc2f82f95c28895cfc2838668c25b793ec24ca125c2054b3fc1c961a3c1a17268c1905420c188a4c0c13ca045c11ea7c2c1162fb5c0b1d38bc0aa5105bffa6377bf932072bf5373f7bf203be4bf043721beeed9bebeaa9bedbe46a967be447e4cbe137c31bd919daabcfc50b1bca76cc7bc493651bc1bf5eebbec2fc5bbe65413ba1050b3b95c4acbb94a71c2b8e99161b8d96746b8acea46b8aa9a25b873dd03
  | 8, 10 => 0xdb8f2f5ddb22e5a3dac79d07daaf06cdda67937eda40aaa2da3e4308d9d7a6ccd9ce1a0cd98aad38d96314cbd8a178c2d85ec19bd7a55292d7202886d70629ebd6d9413cd6cc961cd5a17579d58cc4afd5785759d56e1b5dd544fd3ed4faffb6d4950c5cd3770f2dd33ae6d7d3360f72d2ef6187d2ef3c3dd2e7ae7fd2cc32a8d292fa8ed220727dd170931fd1300d07d12c9509d0a58c92d0a04b2ccfeaf2a6cfa4eee7cf3c511ccf2bfc21cee4c0d7ce88a557cdfdc547cdf784aecd2c68a3cd221a8ccd087d4bccf7257bccb1442eccaea0ebcbf8a2e1cbc2a3a1cb644391cb56f0a8cb4cccc0caea6e3dcacc134fcaada87dca6bc390ca247a61c9a9074b
  | 8, 11 => 0xf0fd7c3cf0cb414af0ca0198f07ed1b1efced22eefa22a00ef83ac5cef20aaeeee43f5cfed4cb68ced407379ecdca221ecd2ff23ec49cb77ebbf6fd7eb94363ceb693e5beb387d72ea52f08fe9c11186e9b49d18e9b0e5b2e92179cde7f270b6e7919837e7529919e7484ecae6c9add1e6c5ad87e6b6c017e682d354e65117a9e62d067de5b9d19ce591dc4ae548998ee52a3fb8e4f1973be4491768e42de242e3e7eb29e39c45fae2b31bb3e2699555e2409462e1daa23be18cd7c5e1693461e11b01c6e079795be052c65fdffc3c88dfdc66f4df752a01dec9a6b6de2301cddde4342cddcd7784ddcd5c28dd4e61d9dcae7700dc11c6f9dbe4cf51dba8f6f6
  | 8, 12 => 0xff4ee851ff175aa7ff1600c5fe2600bafe02d276fdcbb131fdae81a5fcd07d12fc481500fbb07c3ffb7f6cb6fb7dff07fb692170fb443382fb10db2cfaea3f8cfad91c3efa8ae9a3fa15893bf9f4cbb4f98822def8213c27f7e6f7f4f6b1a46cf6775773f65cc7a3f649ea54f50052a3f4ea3e47f4d53b27f4985f28f42190f3f412b20ef3f7ad9df3b5d1abf39a63bcf3481209f2d2750bf2becd6af29f9c74f284aa95f2721ab8f2355aabf1714c2bf1585dc2f110d2ec
  | 9, 0 => 0xfbb07c3ff98822decd087d4bb2f317faaa179779a31aba409222e7707b9511f5586cdc5d3f2081f1343d60ba15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xdd61101301
  | 6, 0 => 0x6210120300364402010062101203000000000500611012010000000004000000000000000c010200000000000000000000000000000000000000000000000000000000000000611012030000000005000000000000000000050000000000000000c102000000c1020000000003000000000000621012030000000000
  | 6, 1 => 0x46095201000000000400364402010000000005000000000400000000000062101203000000c102000000000000000000000000000000000000000000611012010046095201000000000000000c01020000000000000000000000000000000000000000000000c10200000000050061101203000000000000000c010200000000050062101203006210120300000000000000000000000000000400000c0102
  | 6, 2 => 0x6210120300000000000000000000000000000000000000040000000005000000000500000000000000000000000000c1020046095201000000000000000000000000000000000000000000460952010000000000000000000500304c520100000000040000000000000000000600000000000000000000000000000500000c0102000000000000000000050061101201000000000000621012030000000004
  | 6, 3 => 0x621012030000000004000000000000000c010200000000000061101201000000c10200000000050000000004000000000400000000010000000000000000000000621012030000000000000000000000000000000000000005000000000400000000040046095201000000000000000000000000000000000000000000000000050000000004000000000400000000000000000004000000c1020000000000
  | 6, 4 => 0x36440201000000000000611012030000000000000000000400000000000046095201000000000000000000050000000005000000000500000000050036440201000000000000000000000000000005000000000000621012030000000004000000000000000000000000000000000000000000000000000000000006000000000500000000000000000000000000000500000c0102
  | 6, 5 => 0x400000000040062101203000000000000000000000000000006000000000000000c010200000000040000000004000000000000000000040000000006000000000500000000050000000000000010810100000000030000000000
  | 7, 0 => 0x400000000000000000000000000000500000000040000000003000000000100001011030000000001000000000100000000000000000003000000000500000000050000000005000000000300000c010300000000010000000000000000000000000c110100000000020000000002000000000400000000010000055103000000000100000000050000000001000009510300001011010000000000
  | 7, 1 => 0x50000000000000000000500000000000000012101000000000500000000050000000004000000000500000000050000000005000000000500621012030000000000000000000100000161010000040101000000e103000000610100000000050000000000000000000000000000010000000001000000a103000000000200000000000000000005000000610100000000050000000005
  | 7, 2 => 0x5000000000200000000050000095101000000000000000c1101000000a1030000000005000000e10100000000040000000005000000e101000000610100000000050000000000000009510100000c010300000000060000000000000000000000000141010000000000000000000400000000050000000003000000000600000000040000016101000000a101000000000100000000050000000004
  | 7, 3 => 0x6210120300000000020000000002000000000200000000040000000000000000a10300000000050000000004000000e10300000000010000012103000000e10300000000050000095103000000000400000000040000000002000000000400000000050000000000000000000000000000020000016103000000000100000c0103000000000400000000050000000004000000000100000000050000000005
  | 7, 4 => 0x50000000001000000000500000000000000000005000000000500000000030000000002000000210100000161010000000003000000000200000000000000000005000001210100000000040000000004000010110100000000000000000001000001210300000000000000000003000000000500000000050000000000000000000200000000050000095103000009510100000000050000095101
  | 7, 5 => 0x600000000040000012103000000210100000000000000016103000004010100000000040000006103000000000400000000000000000002000000000500000000040000000005000000000500000841030000015103000000c102000000000100000c110100000000000000000005000000000500000000040000000000000000610100000000000000000000000010110300000000000000000005
  | 7, 6 => 0x161030000000004000000000500000000040000000005000000610300001011010000000005000000e103000008010300000000000000000005000000a101000000000500000841030000000001000001410100000000050000000004000000000000000000020000000002000000000000000000040000101101000009510100000000030000000006000000000200000000060000000005
  | 7, 7 => 0x500000401030000000000000000e103000000000600000000000000080103000001610300000000000000095101000000000100001011010000000000000000000100000c01020000002101000000000500000000000000000005000000000500000000050000014101000000000600000000000000000005000000000600000c510100000061010000000002000000000000000000030000000003
  | 7, 8 => 0x61030000000004000010810100000000000000000006000000000400000000000000000004000004010100000121010000015103000000000400000000040000012101000000000000000000000000000004000000a1010000000005000000000400000000000000016103000000000300000000010000000003000000e101000000000100000000020000000000000000000000000000050000095101
  | 7, 9 => 0x200000401030000012103000000000300000000020000000001000000000000000000030000000000000000000000000000050000016101000000000300000000050000002101000000000400000c1101000000a10100000000010000000004000000000000000000040000000006000000000400000000010000000000000000000400000000060000101101000000000300000000030000000005
  | 7, 10 => 0xa10300000401030000000000000000000400000c110100000c110100000000040000000000000000000100000000040000000000000009510300000000060000000004000000000100001011010000000005000000000000000021030000000001000000000500000000020000015103000001410100000000030000000005000000e10300000000000000006101000001510300000000060000000003
  | 7, 11 => 0x5000000000500000000040000015103000000000600000c110100000000050000000003000000000500000000010000000001000000000200000000040000000001000000000000000000040000000005000000000500000000040000000004000000e101000004010300000c1101000000000100000161010000000005000000000100000000000000000002000000000600000000050000000000
  | 7, 12 => 0x60000000000000000000400000000010000012103000000000500000161010000000000000001610100000000040000000000000000000400000c11010000000006000000e103000000a1010000000001000000000000000000050000000000000000000300000000040000000005000000000500000000030000012101000000000100000000010000000000000010810100000000040000095103
  | 7, 13 => 0x50000000004000000610100000c010200000c01030000000004000000000000000000050000000002000000000200000000020000000003000000000100000000000000000005000000000100000000050000016101006110120300000000030000000003000000000000000c0102000010810100000000050000080103000000000000000000050000000004000000000000000c01030000000002
  | 7, 14 => 0xe103000000000400000000000000000000000004010100000c11010000000004000001610300000141010000000000000000000000000000050000095101000000000400000000050000101103000000000100000951010000000000000000a103000000000400000000020000000002000000610100000000060000016101000001610100000c01030000012101000000000400001011030000000000
  | 7, 15 => 0x30000101103000000000400001011010000000004000000000200000951030000108101000000000500000000030000000000000000e1010000000006000000000300000000030000000001000000000000000000050000000002000000000000000000000000000004000000000000000000040000000004000000000000000000060000000004000000000000000000020000000005000000e101
  | 7, 16 => 0x50000000001000000000000000061010000000000000000000500000401010000000003000001610100000000040000000005000000000500000000040000000000000000000200000000040000084103000000000000000000020000000002000000000400000000020000000004000000000300000000020000000005000000000300000000050000000003000001210300000801030000000005
  | 7, 17 => 0x951010000055103000000000500000061030000000003000000e1010000000002000000a10100000000050000000004000000000000000000050000000004000000000000000000040000000004000000000500000000050000000006000000000500000000000000002101000000000500000000060000000001000000000000000000000000000005000001410100000000040000012101
  | 7, 18 => 0x4000000000000000000060000000000000000e1030000000005000000000400000000050000000006000000000400000000020000000006000000000000621012030000014101000000000000000c510100000161030000000006000008410300000000040000000001000000000400000000040000000001000000000000000000050000040101000000000400000000000000000004
  | 7, 19 => 0xe1030000000005000000610300000000040000000004000009510100000000000000000003000000000500001081010000095103000000000400000000060000000005000000000400000000050000000002000010810100000021030000000000000000000000000000020000000004000000000100000000020000000005000000000400000000010000006103000000000400001081010000000006
  | 7, 20 => 0x4000000000000000000050000012103000009510100000000050000000004000001210100000000040000101103000000210300000151030000000005000000000500000000030000000003000000000400000151030000006103000000000600000c0102000000000500000000020000000000000000000200000c1101000000e10300000000000000000006000000000400000000000000000000
  | 7, 21 => 0x6000000000500000000060000000005000000000400000161010000000005000000000500000000030000095103000000000400001011010000014101000000000500000000020000080103000000e10300000000030000000005000000000400460952010000012101000000000500000000020000084103000000000500000401030000000004000000e10300000000010000000005
  | 7, 22 => 0x6000000610300000061010000000000000000000000000151030000016101000000e103000001210100000000000000000000000008010300000951010000000006000000a10100000000040000000002000000e10300000141010000000006000001210100000000050000000005000000000400000000020000000001000000000200000000020000000000000000000100000151030000000005
  | 7, 23 => 0x6000000000500000000000000000000000000e1010000000005000000000500000000040000000004000000a1030000000001000000a10100001011010000000002000000000500000000040000000000000000000400000000000000000002000000a1030000000002000000000300000000020000000005000000000000000000000000000004000001510300000021010000108101
  | 7, 24 => 0x4000000000300000000050000000005000000000500000c110100000000020000000002000000a1030000000005000000000400000121030000000003000000000000000000010000000000000000000500000061010000000004000000000500000000000000000003000000000400000000030000000001000008010300000c010300000000000000000001006210120300000000000000000002
  | 7, 25 => 0xa1010000000001000000000500000000040000040101000000000200000000060000000006000000210300000000000000000005000000e101000000000500000000050000000004000000000400000000050000000001000001210300000000030000000005000000000000000000000000000003000000a1030000000004000000000400000000000000000004000000000000000000040000000004
  | 7, 26 => 0x400000000040000000000000000000200000000050000016101000000000100000951010000000002000000000100000000000000000000000000000300000000040000000006000000000100000000040000000004000000e10100000000000000000001000000000400000c1101000000000200000061010000000001000000000400000000040000108101000001210300001011030000000005
  | 7, 27 => 0x4000000a101000000000000000000050000014101006110120100460952010000000000000000000100000000030000000002000000000300000000060000101101000000000000000000020000000005000000e10100000000000000000006000001210300000000010000000004000000000500000000060000000005000009510100000000050000012103000000000200000000020000000000
  | 7, 28 => 0x5000000000500000000050000000000000000000400001081010000000001000000000000000000030000006101000000000000000c110100000c5101000000000200000000050000000004000000000200000000000000101101000000000500000000040000095103000000000300000000000000016103000001610100000121010000000005000000e103000000000500000000020000000004
  | 7, 29 => 0x12101000000000600000000040000000006000000000100000000040000000005000000000500000151030000000000000000000500000021010000000000000001410100000c010300000000050000000005000000000400000000050000000000000000000100000000000000000000000000000000000000040000000005000000c10200001011030000000005000000000000000000000000000005
  | 7, 30 => 0x50000000004000009510300000000050000000001000000610300000000030000040103000000000000000000050000000004000000a103000000000400000000010000000000000000000100000000000000101103000000000500000000050000000005000000000500000000000000000000000000000400000161010000000000000000a1030000000005000000000400000000020000000005
  | 7, 31 => 0x2000000000400000000050000000003000000000200000000040000000000000000000400000401030000000000000000e103000000a10300000000000000000002000000000500000000000000000000000000000400000000040000000005000000000300000000040000000002000000000500000000050000014101000000000100621012030000000005000000000400000000040000000006
  | 7, 32 => 0x500000c1101000000000000000000000000000001000000000600000c51010000000004000000000300000000040000000004000000000500000000030000000000000001210100001011010000000004000000000000001011030000101101000000000000000000050000000004000000000400000000010000000000000004010100000000000000016101000009510300000000050000000001
  | 7, 33 => 0x400000c0103000000000000000121030000000005000000000100000000040000002101000000000100000000030000000002000000000400000151030000084103000000000100000000020000012101000000000400000000040000000003000000000300000000000000000006000000000600000000040000000000000000000000000c0102000009510300000000010000000000
  | 7, 34 => 0xc0103000000000300000c01030000000005000000000400000c1101000000000200000801030000000005000000000400000000000000000000000000000300000000020000016101000001210100000000050000000005000000a101000000a101000001610300000000000000000000000000210300000000000000000005000000000500000000050000006101000000000500000000030000000005
  | 7, 35 => 0x5000001610300000000030000000005000000000400000000050000095101000008010300000000030000000000000000000400000000010000000000000010110100000000050000000004000000000500000121010000000000000000000600000021030000000000000000a1030000000001000000000000000c11010000000000000000000000000000040000000005000000e1010000000002
  | 7, 36 => 0x1000000000200000c110100000401030000000000000000000400000c11010000000000000000000400000000050000000004000000000400000000000000000004000000000000000000000000040101000000000100000000000000000004000001210100000000000000000000000001210300000000060000016101000000000200000801030000000002000000000200000000050062101203
  | 7, 37 => 0x50000000005000000000000000000050000000004000000000200000c1101000000a101000000000400000000000000000001000000000400000000050000012103000000000400000000050000095101000000000400000c01020000000005000000000600001011030000015103000000000100000021030000000003000000000400000021010000000000000000000100000000060000000006
  | 7, 38 => 0x50000000002000000000400000000020000000004000000610100000141010000055103000000000000000000060000000004000000000000000000050000000002000001610100000000000000040101000000000000000161010000000002000010110300000000040000000005000000000500000951010000000004000000000100000000050000000002000000000300000000020000000005
  | 7, 39 => 0xe1010000000004000000a10100000121010000000005000000000500000000020000000004000000000200000000050000006103000000a10300000000010000095103000000000600000000000000000004000000000000621012030000016103000000000500000000050000095103000000000500000000000000000000000000c10200000000010000000005000000000000000000000000000005
  | 7, 40 => 0x4000000000500000000050000000002000000e103000000000400000000040000000004000000000200000000000000000005000000000000000000040000000004000000000400000000050000000004000000000000001011010000000000000000a1030000000000000000000400000000060000000000000000000000000c010300000061030000000005000000610100000000060062101203
  | 7, 41 => 0x5000000000400000c010200000021010000000004000000000500000000000000000005000000000500000000010000000003000000a10300000000050000095101000000000100000000050000000000000000000000000000020000006103000010110300000000030000000005000000e10100000000050000000004003644020100000000010000000001000000000400000121010000000000
  | 7, 42 => 0x5000008010300000000020000040101000000000000000000020000000000000000000400000000060000015103000000a1010000101103000000000500000000000000000001000000000200000c0102000000e10300000000060000000002000000000100000000050000000001000000000400000000050000000001000000000500000000050000000005000000000000000161010000000004
  | 7, 43 => 0x3000000000000000951030000000000000000000500000000050000000001000000e101000000000300001081010000000001000000000200000000040000012103000000000100000000020000000004000000000200000000030000000000000000000400000151030000000002000000000400000000020000000004000000000000000000040000000001000000000400000000010000016103
  | 7, 44 => 0x4000000000400000000050000000004000010810100000000040000101101000000000200000000040000000006000000000000000000000000000000000001610100000000040000000000000000000000000000000000000000000000610100000000000000016103000000000100000000040000000005000010110300000000060000000003000000000000000000040000000001
  | 7, 45 => 0x200000551030000084103000000000500000000010000000000000001410100000000050000000001000000000400000000060000000003000000000100000401030000000004000000000400000000050000000003000000e101000009510100000c110100001081010000000005000000000600000000040000084103000000000400000141010000101101000000000500000000020000000001
  | 7, 46 => 0xa10100000061010000000000000000000000000401030000016101000008010300000000010000006103000000a1010000095103000000000600000000040000000000000000000400001081010000040101000000000300000000050000000000000000000200000021010000000000000000000500000121010000000004000000c10200000000030000016103000000000200000000000000000002
  | 7, 47 => 0xc51010000000000000000e103000000000000000000050000000000000000000600000000010000101101000000000000000000040000000005000000a1010000000000000000000400000000000000000002000000a10100000000050000012103000001210100000c01020000000004000000000000000000010000095101000001610100000000050000012103000000000000000000000000000000
  | 7, 48 => 0x1000000000400000000050000040103000000000200000121030000000004000000000000000000020000000006000000610300000000040000000004000000000000000000020000000006000000e10100000000000000000003000000000400000000020000000004000000000200000000020000000004000000000400000000050000000004000000000400000000050000002103
  | 7, 49 => 0xc1101000000e10300000000030000000006000000000500000000000000000000000000000600000000020000000003000000000400000000010000002103000000000400000000010000002101000000000600000000010000000001000000000200000000020000000004000000000600000000050000000000000000000000000c010300000021030000000000000000000600000000000000000001
  | 7, 50 => 0x4000001210100000151030000000001000000000500000000060000000005
  | 8, 0 => 0x3000000000000000000010000000001000000e101000000a1010000055103000000000000000000050000000002000000000100000000030000000003000000000000000000020000000003000000000000000c110100000000050000000004000000000300000000010000000002000000000400000951010000000000000000000200000121030000000001000000000100000061010000000004
  | 8, 1 => 0x30000040101000000000100000000030000000001000000e10100000000050000000000000000000300000000000000000000000000000400000161010000000001000000000300000121030000000002000000000300000000040000002103000000000000000000060000000001000000000200000000020000000000000010110300000000020000000001000000000300000000030000000003
  | 8, 2 => 0x1011030000000004000000000000000000000000000001000000000500000000050000000002000001410100000000020000000004000000000400000000050000000003000000000200000000010000000005000000000100000000030000000000000000000200000000040000000001000001610300000c11010000000004000000000000000000030000000004000004010100000000050000000003
  | 8, 3 => 0x1210100000000010000000005000000610100000000030000000003000000000300000000000000000004000000000300000951010000000000000000000400000401010000000001000004010300000000050000000005000000a1030000000005000009510300000000020000000001000000000200001011030000000000000000000000000000050000000004000000000100000000000000016101
  | 8, 4 => 0x8010300000000000000000005000000000000000000010000000005000000000300000000010000000003000000000400000000020000000004000000000400000000050000000005000000000000000951030000012101000000e1010000000004000000000100000000020000000000000000000000000000050000000004000000000100000000020000000003000000000100000841030000000003
  | 8, 5 => 0x5000000000200000000040000080103000000000100000021030000000001000000000300000000010000000003000000210300000000010000000001000001610300000000010000000001000000000100000000010000000001000000000200000000000000000003000000000500000000010000000001000000000400000c010300000000040000000001000000000500001081010000000003
  | 8, 6 => 0x1000000000600000000000000000004000000000300000000040000000003000000000100000000000000000003000000e101000000000300000000020000000002000000000400000000040000000003000000000100000000000000000005000000000100000000010000014101000000000000000000030000000003000000000300000000020000000001000000000400000000050000006101
  | 8, 7 => 0xa103000000000000000000020000000002000000a103000000000000000061010000000004000000000400000000010000000001000000000300000121010000000005000000000500000000030000000005000000000200000000030000006103000000000300000000030000000001000000000000000000000000000001000000000400000951010000040103000000000300000000030000000005
  | 8, 8 => 0x30000000001000000e103000000000100000000030000000000000000000100001011030000000004000000000300000000050000000002000000000100000000040000000004000000000500000c0103000000a1010000000004000001410100000000040000000001000000000400000061030000000002000000000500000000040000000000000000e101000000000300000000040000000003
  | 8, 9 => 0x16103000000000200001011030000000001000000000200000151030000000006000000e101000000000100000000010000000001000000000200000000040000000000000000000100000121010000000001000000000100000000050000101101000000000000000000010000000005000000000500000000020000000004000000000100000000030000101101000000610100000000020000000001
  | 8, 10 => 0x4000000000400000000010000000001000000000200000000050000000005000000a1010000000002000000000400000000010000000000000000000400000951010000000002000000a101000000000400000000000000000001000000000500000021010000000001000000000200000161030000000001000001410100000000000000000003000000000100000021010000000001
  | 8, 11 => 0x10000000000000000610300000000030000000005000000000300000c11010000000004000004010300000000000000000001000000210300000000040000000004000000000100000000030000040103000000000100000000020000012101000000000000000000010000000002000000000200000000000000000003000000000600001011010000000004000000000000000000040000000004
  | 8, 12 => 0x1610100000000030000000000000000000100000000010000000001000009510100000000030000016101000000000400000000030000002103000000000200000000050000000004000000000100000000010000000004000000e10300000000010000000005000000000300000000040000000004000000000200000161030000000002000000000100000121030000000003000000000500000c1101
  | 8, 13 => 0x4000000a10300000000010000000003000000000300000000010000000003000000000000000000000000000001000000000100000151030000000001000000000300000c0103000001510300000000050000000002000000000400000000030000000004000000000500000c01030000000003000000e1030000000000000000000100000000020000000001000000000300000121010000000002
  | 8, 14 => 0x30000000001000000000300000401010000000000000000000300000000050000000003000000a10300000000050000000001000004010100000021010000000005000000000200000000040000000002000009510100000000010000000003000000000300000000020000000001000000000100000000040000000002000000000100000000040000000004000000000400000000050000000001
  | 8, 15 => 0x300000000000000000003000000000000000000030000095101000000000100000000050000000000000000000100000000050000016103000000000200000000030000000005000000000400000000030000012103000000000100000000040000000005000000000500000000000000000005000000000500000000050000000000000000000100000000050000095103
  | 8, 16 => 0x200000000040000000003000000e1030000000004000001610300000161010000002101000000000300000000010000000001000000e10300000000000000000002000000000000000000000000000000000000000100000000000000000002000008010300000000030000000002000000610300000000040000000001000000000500000061030000000001000000000000000000050000101101
  | 8, 17 => 0x20000000000000004010300000000000000000004000000000100000000050000000002000000000300000151030000000001000000000300000000020000000001000000000500000000020000015103000000000500000000060000000001000000000100000000030000000001000000000100000000030000000001000000000000000000000000000000000000a10100000401030000000004
  | 8, 18 => 0x40000000003000000000400000000030000000005000000000400000000030000000000000000000300000000050000000001000000000000000000030000000001000000610100000000000000000001000000000400000000020000000002000000000200000c01030000000004000000610100000000030000000003000000000500000c11010000000003000000000100000951030000000002
  | 8, 19 => 0x5000000000300000121030000000000000000000300000801030000000002000000000400000c010300000000010000012103000000000100000000050000000000000000000500000000010000000001000000000300000000030000000005000000e1010000000000000010110100000000000000000002000000000300000000010000000004000000000400000000050000016101000000e101
  | 8, 20 => 0x1000000000200000000040000000005000000000300000000040000000000000000000400000141010000000000000000a101000000000200000000020000000002000000000100000000010000000001000000000300000000010000101103000000000000000000030000000001000000000100000000040000002101000000000000000000010000000005000000000500000000040000000002
  | 8, 21 => 0xc5101000000a103000000000100000000000000000002000010110100000061010000000000000000000100000000010000000004000000000100000000030000014101000000000000000000010000000001000004010100000000030000000001000000000000000121030000014101000000000100000000050000000003000000000100000000010000000001000000000500000000040000000003
  | 8, 22 => 0x95103000000a101000000000200000000050000095103000001610100000000000000000001000000000500000000000000012101000000e1030000000003000000210100000000010000000003000000000300000000000000012101000000000500000000020000000001000000000400000000020000000004000000000300000000010000000003000000610300000c110100000000010000000005
  | 8, 23 => 0x400000000040000000003000000000000000000000000101103000000000400000000030000000005000000e1030000000003000000000100000c11010000000002000000000100000151030000000003000010110100000000010000000000000000000500000000040000000005000000000500000061030000095103000000210300000000020000000001000000000200000000030000000005
  | 8, 24 => 0x10110100000000040000000003000000000300000000030000040101000000000300000000020000000002000000a10100000151030000000003000008010300000000030000000004000000000100000000050000080103000000000200000000010000000001000000000500000000030000002101000000000300000c1101000000000100000000010000000003000000000000000000020000000001
  | 8, 25 => 0x300000951010000000000000000000300000000040000000003000000a1030000000000000000000000000000030000016101000000000100000000010000000001
  | 9, 0 => 0x3000000000300000000030000000001000000000300000000010000000001000000000100000000010000000003000000000300000000010000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 4 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 5 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 6 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 40 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 565 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 560 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 565 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2108 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 2096 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2108 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512)))))) (range_split (range_split (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640))) (range_split (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)))) (range_split (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832)) (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896))) (range_split (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 (range_split z7_1024 z7_1040))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 z7_1104)) (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 z7_1168))) (range_split (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 z7_1232)) (range_split (range_split z7_1248 z7_1264) (range_split z7_1280 z7_1296)))) (range_split (range_split (range_split (range_split z7_1312 z7_1328) (range_split z7_1344 z7_1360)) (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 z7_1424))) (range_split (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 (range_split z7_1552 z7_1568)))))) (range_split (range_split (range_split (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 z7_1632)) (range_split (range_split z7_1648 z7_1664) (range_split z7_1680 z7_1696))) (range_split (range_split (range_split z7_1712 z7_1728) (range_split z7_1744 z7_1760)) (range_split (range_split z7_1776 z7_1792) (range_split z7_1808 z7_1824)))) (range_split (range_split (range_split (range_split z7_1840 z7_1856) (range_split z7_1872 z7_1888)) (range_split (range_split z7_1904 z7_1920) (range_split z7_1936 z7_1952))) (range_split (range_split (range_split z7_1968 z7_1984) (range_split z7_2000 z7_2016)) (range_split (range_split z7_2032 z7_2048) (range_split z7_2064 (range_split z7_2080 z7_2096))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 908 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 896 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 908 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split z8_336 (range_split z8_352 z8_368)) (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432))))) (range_split (range_split (range_split (range_split z8_448 (range_split z8_464 z8_480)) (range_split (range_split z8_496 z8_512) (range_split z8_528 z8_544))) (range_split (range_split z8_560 (range_split z8_576 z8_592)) (range_split (range_split z8_608 z8_624) (range_split z8_640 z8_656)))) (range_split (range_split (range_split z8_672 (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768))) (range_split (range_split (range_split z8_784 z8_800) (range_split z8_816 z8_832)) (range_split (range_split z8_848 z8_864) (range_split z8_880 z8_896))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 54 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 54 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282366920938164792069516291855089664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_101035__k11_aux

theorem PEqualNP.Outside.V_meta_101035__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938164792069516291855089664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938164792069516291855089664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101035__k11_aux.upper, PEqualNP.Outside.V_meta_101035__k11_aux.lower⟩
