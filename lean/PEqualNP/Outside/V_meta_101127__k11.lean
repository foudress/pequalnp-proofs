import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101127__k11_aux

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

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcccccf0f0c000ff00000000000000fffcccccf0f0c000ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffeccccf0f0c000ff00000000000000fffeccccf0f0c000ff00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 78), (20, 84), (22, 86), (24, 56), (26, 58), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (38, 102), (40, 56), (42, 58), (42, 106), (44, 60), (46, 62), (46, 110), (48, 56), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (66, 98), (68, 84), (70, 78), (70, 86), (70, 102), (74, 78), (74, 106), (76, 78), (76, 92), (80, 84), (82, 86), (82, 114), (88, 92), (88, 120), (90, 94), (90, 122), (96, 98), (100, 102), (100, 116), (104, 106), (104, 120), (108, 110), (108, 124), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [14, 20, 22, 24, 26, 28, 28, 30, 30, 34, 38, 40, 42, 42, 44, 46, 46, 48, 50, 50, 52, 52, 54, 54, 66, 68, 70, 70, 70, 74, 74, 76, 76, 80, 82, 82, 88, 88, 90, 90, 96, 100, 100, 104, 104, 108, 108, 112, 112, 112]
def r2sG : List Nat := [78, 84, 86, 56, 58, 60, 92, 62, 94, 98, 102, 56, 58, 106, 60, 62, 110, 56, 58, 114, 60, 116, 62, 118, 98, 84, 78, 86, 102, 78, 106, 78, 92, 84, 86, 114, 92, 120, 94, 122, 98, 102, 116, 106, 120, 110, 124, 114, 116, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [50707564745784]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc0003fff80380fe00fe01fe1e3c78007e7e466019ef1c5e700331f736de57ffffff000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffea147fffae3d4ff0afed9fe9e3c7915fe7e56657bef1c5e72af33f736de57ffffffa92747
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(14, 78), (15, 79), (20, 84), (21, 85), (22, 86), (23, 87), (24, 56), (25, 57), (26, 58), (27, 59), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (38, 102), (39, 103), (40, 56), (41, 57), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (45, 61), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (66, 98), (67, 99), (68, 84), (69, 85), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (74, 78), (74, 106), (75, 79), (75, 107), (76, 78), (76, 92), (77, 79), (77, 93), (80, 84), (81, 85), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (96, 98), (97, 99), (97, 113), (100, 102), (100, 116), (101, 103), (101, 117), (104, 106), (104, 120), (105, 107), (105, 121), (108, 110), (108, 124), (109, 111), (109, 125), (112, 113), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 38, 39, 40, 41, 42, 42, 43, 43, 44, 45, 46, 46, 47, 47, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 66, 67, 68, 69, 70, 70, 70, 71, 71, 71, 74, 74, 75, 75, 76, 76, 77, 77, 80, 81, 81, 82, 82, 83, 83, 88, 88, 89, 89, 90, 90, 91, 91, 96, 97, 97, 100, 100, 101, 101, 104, 104, 105, 105, 108, 108, 109, 109, 112, 112, 112, 112]
def r2sG : List Nat := [78, 79, 84, 85, 86, 87, 56, 57, 58, 59, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 102, 103, 56, 57, 58, 106, 59, 107, 60, 61, 62, 110, 63, 111, 56, 57, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 98, 99, 84, 85, 78, 86, 102, 79, 87, 103, 78, 106, 79, 107, 78, 92, 79, 93, 84, 85, 113, 86, 114, 87, 115, 92, 120, 93, 121, 94, 122, 95, 123, 98, 99, 113, 102, 116, 103, 117, 106, 120, 107, 121, 110, 124, 111, 125, 113, 114, 116, 120]
def mpG : Nat := 0x1fffffffffffffffffffffffff
def pool6G : List Nat := [51811388118072, 120239494943822, 120083785594993, 77095591295310, 57296060113720, 100292306942065, 55157166396728, 120238807078001, 118876899850580, 78535362492494, 78458052163662, 100257946810466, 58743464545848, 119980705069140, 47671039906872, 50707581588792, 78199264524373, 78267714648163, 115832170632248, 99154140674402, 78268117301326, 78199399725134, 58399866708792, 123614248712305, 32355185484344, 85055122854990]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 48
  | 6 => 404
  | 7 => 1806
  | 8 => 883
  | 9 => 42
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc99b65c9
  | 5, 0 => 0xcce775cfb21aae50b114b4bea604e15aa31ef6f8a06267fc9f1131439dd0cc819a832911974c76b6973c48d996b549ba950afb5b8826b6e580a501e87d0c3f557b13aa6a75f8630b73dcbe0b5ec579c75d7dca924c4f20364b124fd2496a5adb462d7872373ae06d2ca0f3f22a5b532428a8e8ad24ef17ef22451adb222883a42226b03f21b8eac3207e5ffb1cafaac813f55b551282793f0ca921ce0c935e020bfd948b0bea1a690ba9ff2d06810cd705ef52a005eee0d802a0e811029d25cd
  | 6, 0 => 0x11cc76e711c9966f115db22c11449c5c1139122610f35785109e77481065c99410108a040f7c8c130f5dce130e7bbb700de084310d714e130cf95e9b0cd928c50cd1d9140ccc32980cb54e9a0bbbec000b9d5cb20b372eae0b11471b0aca98500a8d824809811d4a097f03250944bef208e3205a08b11dd40863b3ff07b86f3a078fe4080722653706ee78d0067dfdd10670b24e064798de05b83d0105aed41605a5eb8b0595471e0549c06c04ee6d67047c4d1003ec625603eb20ac039201200310dbe0029029f8025b3ce8024f99d901c6b5520190ece2014e5bef013d80ab0134d5d801311a3e011950f7010d8a2c00f6d60b00d4796d00d1bf3f00115254
  | 6, 1 => 0x2eee79b92e90120c2e51258d2dc277e72db2f07e2d9447ee2d2b59232cebe20b2c6866752c0753bf2be195f32a7b249b2a1ca6cd2a0d106829ad48e3298cfacb28963566273a14b326bc0c25259fccc72542272d252f27e024d2b392248c8bfe23b66f3a232ec2312084ec661fa289221fa247d61f8dc9211e6f0eae1d633a601cd15fc01c9472461c8224e01bfe14261b2444ab1b176fe11ad894cf1ac318e71aa19a431a9203a61a67736b1a6300cb187199ee1836442517f6bf5a17440a6c16d5548716cc547a16a63e3715b69ed5155cab27153a2125152dae9a14d914fb14ac551614539fc5144640b81428d2c213ecee35133958aa12a93e4712087181
  | 6, 2 => 0x4739126946982b5a465008264648437e461d5f2245bf009d4599817a454b52b344b7100c4480493d4467df034431fffe441ee5034346ee8942c679e8425f8c9842154ffd41e89702400a78633e4c2ba73e485c0e3e2a55273dee8eaa3d4b0fe63d3423a23cc953333c2dcb633bf2384a3bf173d33bb3dfd23bb224683ab1377c3a0f5f49391fc90a3918c762386f36d2386912733819da1637c6401437ac8ed8378311793701c3713700cc3136ef5f1436afdc3535de728435c2b94335970b97350b46b5347aa6c6345ff819342a54a2340c06a7336ec9d7336759cd32ebfb0e32af7688328d6a4b320b21bf31cc075c31b83a173173774f30d6b87e2f8f9a76
  | 6, 3 => 0x60cce5f65fcd97a15ea3b1235ea0617f5e0cd01e5e048e135dbfd0b05d7dca925d0790215cdba91e59fd5def59bcf00f594311d458c2443558c1b4b257cfc9c95730dc3756d820d6568c7829562ac7fe55f2271455ec3cfd5531e53f55173b0654b03b23548fc67b542d7d6853eff04153b429c453a1cb20535a31a653551c6752d9dddb52a0b5815212f7b3519be1ed514032a750de276f50dad7805049770150383d6c4fc9b8f24e629fe14e359f214e34d1ec4dda61ab4d9787324d6908924d59fb3d4d2e24f94cb76efb4bec5cb14be347d44be2f8bb4b69caea4b1e6b644aa2102f4a92e9ea4a722e714a219f004981fd5a49166370490f44fa48cff1a4
  | 6, 4 => 0x8b3b39f089c43bf7899a0b7989655847895eab6788fdaf5c88c32a798848f5f187f6e24587b037a585c7a7088572b7088442c0388413959982e3f6ce8205853d81db331d81924a247fc118277f54d1e87de06e917db561587cc1434178d9115978aeb1e67825dddd7823762a77ba2e74772e90b976ddcd1c76b5a1fa763903d2758974cd73e339367376e27772eeee7272ded15f72a55ffe72a1443872170d3f7160cb437009635a6ff7fd0c6f1c74b16e8238a46e2490dc6d3ba9c16caa1f246ca5eb006c8ff7f26c68d8916bd2b3196a9ca33c6a7babac6a3cd09a69883fa26928ab4967d783e2679812786726051766d4d4a1668cc3ff63b79af4618ecc98
  | 6, 5 => 0xc2e12111c25d1285c23f5d1bc18e893ec0560409bfdf6be3bf51f69bbb564fa5b96108cfb93ef939b9263e38b7a3f10ab7352d10b500b272b3dbc8e1b3d276a7b36cc8c7b34b37dcb220a267b1c02771b1bf8979b1b5d538b0b71230b03d7a55b027ff78af31f3d2adf4fb33ad8e8544ad53efd2a98a673da731161ca618b5b3a60148cda5a863bda4e90f71a44b54d0a36fad52a24a4416a0bd73eea07f39a69eaa1f649df70ea59dbea4229dbc7d5f9d75d2bf9c99097f997e70dc995b412e9883d919974be66f9602a2959590e1c39304814192358ca391bbb311907e80cf8fee97a38f3ecd3d8f1f51a98de911448cf978fa8cdb9e198c08c1be8b72df23
  | 6, 6 => 0xfd548ca6edc51443e7e853bce43d74a3dd48df8cdd30f5a5d6b55f37d4bb9b4cd14c4b84cfb6a8f3cf39a1c4cec20afdcdcf772dccfda244cce775cfcb6ac838caa0837dc9439cb4c89932d6c76b4d5a
  | 7, 0 => 0x4d30b6e04c8ed3704c274a204b784ae049cc46f049c212e04952179048b09aa047e33be04597f0c044817e30409a9b20406ef93040352d803f8ce1903d8d98203ac647f03ab2eb5039d8bc8037b8987036ac18803652a72034829b803436add031927a1030285c302f837d302d6b59702c0323a02af43b6029260bc02887f3e02862a770285c8da026b0ef8025be685025b3ce8024a6857021c5ebd020bdbd001f2ab5901d9bbc601cb171101c7c30c01c0a2e70151c79901261974011950f7010c7b6f0104198300fb141900e3454100d8554d00c923eb00bd337000a618750099c77000957acb008fd60700828467005c1ca10033ea5b0026efe000086ca6
  | 7, 1 => 0x9380fd40929abb7092077a6090035de08ff991c08ff05a508ec05ad08d2564308b8619108b5a2c808b11dd4089e3b37089a90f10891d3ec087bc6d5087b508f0877c89808756717085d631f085b4148085741900854b334080ed28007f001d107bb35ab07b3f6a507809de40778739c076ca8b5075b52c50758499e07356dfd072f7f9a0728576d06f3af7a06eb86ba06e6a5af06e3e31806e2624606e1b52406da9beb06b831c806a7373d06a5887306931115068504fc067b72fa06702c4b0630f1ee062261d5061fa530061c45b5060df973060dadcc05b0d54a057547160573648d056c0a5805356f3f0531292b052e909a05154b010508f76c04e2684b
  | 7, 2 => 0xe6fa2b50e5087eb0e393a150e34febe0e18e35e0e150fb00dd129210dcbec5d0d8014360d7142740d69f8b30d1c85c60cde70a10ccb350e0cc3bc770c7697f70c51f0e90c5044100c3670f10c33e2950bfd43840be626c50baf790e0ba10a2d0ba052fb0b9faaee0b9d5cb20b57c2f90b5267ab0b4507a70b37ca880b0bcbd80b0786ce0ae507220ad222a80ad0f4b90ac65b250a9c659f0a91bd830a88d25d0a8682730a7485a10a6e173a0a6775ad0a5fd68b0a5779500a5100080a503fce0a4866b60a4627ff0a35e04f0a16031a0a106d070a03363809f9386e09ecdd2d09e8b8d709e815d909c7034909928d3a098548980975d7d20944bef2093deaba
  | 7, 3 => 0x13f1825713db80c413cca60e13b644a213a9910b13870ab2137d159a13675ed813525e14130fd46b1302a25012e1a7ed12d1ff7e1297dbf81295148f124f981e12468c3812373fbc122445001217d218120d0f3e11ed677b11bc458511949130119315e11184775f115dfbf9115b7150114521371143454a110d86001100ace410fa400110e7060f10d8fc0c10c2f50510a1038e1092fa6510820ec2105286ac101d8e9e1019c3b4101631ce100cd41a0ffd77280fdc72e50facef040fa60b880fa5fd120fa5401f0f9f9f670f7c8c130f65f0c00f5d2be60f4dab8f0f4879e00f34d85c0f1eed950f050e7a0f00e8f20efe9d130eda3acc0e9bf3170e9bbe83
  | 7, 4 => 0x181c0ca31815c0da17fc2e0c17f82e6017f3691517e67a6017e63dee17dcf0d817d0b1b817bf34b417a6ddae179f56e01771ffda175f864b175e0d31175808f0172286eb17115e69170a4a6016ebb48e16e0664516d9da4616d2a80516c0768316aed34e16a7009316940d8a16672ff016658c1a166030cc165c2d7e165ad6cc1651579f163d5819163d2d17163044fe1629b54d16184375160187df15fa42c915e7beba15e1007b15c9631715c87a0115bcb09215611b671557faf4152e33751525feb91524509814eff6b114e9bf2214a7a45914a557e014a27132148bcc92147ae8ee146ac20b14517377143cdd4214260f3d1404aaa313fdc17713f61b8c
  | 7, 5 => 0x1d734cf61d54a8761d3c2d0e1d3b11581d01ac191cf51ab41ceb37d71ce40faa1cdfae901cd13cea1cadccc41ca890f01ca7503e1c9e75a21c9b82401c8014c21c71e4881c355ec21c1fbec51c1edb651c1b4f211c0f84c21bf5e1041bd8fca61bd7173a1bcad3701bc966091bbca6341baf46be1b81a0291b77b3c31b4ae3291b4580a61afcf6d91af33dff1ae869901ad303bf1ac2fba41abab8251a8af6b41a8938d41a7d1fc81a57d96b1a156fdb19f6988819edad7f19c3355719a3723619a027c1198d37cb195e111b193520121931313f192e1160191fe1571910df2a190d62d6190c087619011df918d90b4118be3e00188ddd571885cd541874ded0
  | 7, 6 => 0x221d024921fd997521fc0c0b21f97daf21b89a8621aef5ac2192358f21833ea1216d20eb21377e6e211fb18b210621ad20fa014820d7c66920d44a1520cd21e820cc784520beddf120ae554020a3fdbf20917237208e2214208cfc25208cecac2086e9f0204a2fe52022f7f5201ce9d32014f6c6200418631ffdbfd21ff036351fe61bc21fdd55ed1fb56d7a1fb278471f8edde81f88a60e1f4709081f33d85e1f0a80901ebb6f221ea8cf621ea7bdea1ea56c551e6fead41e6a2cb51e54eed61e4c00cf1e4bb9171e40eba91e22fe391e1458bc1e12f9cd1e106b711df8bd821df416091df3caa41df2033f1de9b2d51dcc09181dcbd4a91d8e46ca1d8ba0af
  | 7, 7 => 0x27240e7a26ee0abc268b5817267a268c26668a4326653d7e265d765726360693263428a32616ccf42604191425fe02b425fbf88525de164a25c8bcd825c134f625b8ea7e25b64e9e25b09a14259602d1259527902592bbe825615580254d36b02542272d254128a7253caa9a251ff9a0250d448f24fefc2624e08d7224b2ba81249ed592248f15d7248c8bfe248b05f6246cacb824510b1c241e76af24032b8823f4142323daaaca23d66c0123c3d3e623af8cc4238c1e28236e290823519404234d75252346bf042325fd22232165ee231151c22307a13a22fa8dcb22ee679722e2f89f22d4f88022bed4602290d0282277646122732d06222d056d222105b1
  | 7, 8 => 0x2d1f897c2cf997152cf1b2a32cd197e92ccdadfc2cc663a72c8fca552c76e7bc2c680b9e2be638e72bdfc8002bd80c312bc41b672bb276332ba14e5f2b895bc02b6ded562b6264c42b57f9062b41ce8e2b2ee6b12aff62512ae9ebb22ae907422adb17f52a9d14172a97c1d22a838c252a7b249b2a5c92ff2a4e6ff529f8957f29e3487529cd4a9829ad3a9429ab40a12992d30e296ceded2931c02929059b4d28f4c9af28b48a2f28aa1f2d28a985ec289e16f4289969d02877ab4128727a44284d8d95283e12892834324928115a8227f0a73527e6ad5c27c9f28b27b71d74279bda77278b7ca5278056112773b8db2736b7132730c365272ca486272a9588
  | 7, 9 => 0x329b66cd3293c93d328181fc327dfa05326d85593269850132607e9c325fc724323e3076323d584732385ea9322ea591321c086431fa58a831e4767f31932a86318250eb30fdb59830f8a76830ea050630cc821c30cb4cad30c187483096061d3084f21b305d900f303cc274300855542fd41c552fce003c2fc206492fbed9f72fa77c282fa68c182fa1bc442f996bda2f60310a2f591bec2f4f3ae72f45eb3b2f3605002f3496002f2ce4cc2f01caf22ec3067e2ea2529b2e7a9d432e5b0b2a2e5488252e4448f12e376a9e2e2d98992e2a65232e17c79a2e08965c2dfeff862dfb64412de1a7bd2dc2dfc42da28bf22d964cd22d8fa4172d5218362d3c4e34
  | 7, 10 => 0x393dcc743927368d390ddb2c390a1faa386169bc38460891380135dd37ed4d1737d726b9377e35a037754f5e3768ce1f3765cffc37535db63750b8e237235dc336ce6dfa36c96b7d36c2c61036b1bf2b36ae235836a54b32369d1aea369a158a3684790b36823e5536633b5d365aa9d43652973f364a85543642a918362166ce361b784d3615600935d23ec835ab76f5356b7b9e356865c8354007b03535c065352a87163510abc134f5a8ff34ee810e34d99d8934d89f3034b1ebf2347febe2347ab70e345ff8193431acea342ef2dd3422af8e34194d7934126f5e33f4f10c33b070ed33a2557d3394978f338ca333338ad150336bcf10335a973e32b0d2f1
  | 7, 11 => 0x3eb17d2b3ea6761b3e9706b43e7ea2cb3e70278a3e4b1ee13e43a00d3e2400eb3e06d4c33df1af803deb313c3dab0aa53da1925e3d8a41553d45f12b3d459d153d3953f53d306db33d2f48c03d2edc593d0b30453cf65e7f3cf65b663cf23fa03cabcc2d3c763adf3c6736603c5936f63c41a1ca3c338dad3c3132a73c1d7d8b3c1464d73bdd40a63bc6ce883bc53a363bbfd1513b9c97af3b8dcaae3b772aa23b614e5e3b56b80b3af7f12a3abf5c353aafa0d53a7944eb3a6e72be3a6dfa2b3a6769953a5a8dcf3a15bdcf39fd135939f0b0df39c4b5a939c351b339a231d339896197398866643981a120397755e63960c47f395d73d2395d477e395041b7
  | 7, 12 => 0x448f6a414482dbe7446036eb445e0ad8443990f3442e6dcc4417dafc4412fe8643eb0c784361a93f434e2aa4432d4a3a432c711e4316f3cd4305b75b42fea59e42eea78f42ea671542bf322f428bfec1427d6d0042669154425cbab8424d1e51421a610e421912b44207394041f812fb41dca50e41d1236f417754764173eeaf412ec884412de94d4128b858411cef8641193d554112e01640f555e240f0688c40d2088b40b9507d4094529b40802c95407c8821406732c94062af31404f3bbe40438986403f4462403d4dc3401e74e2401969123fea01423fd7371e3fbaa9753fb62fd73fabc81d3fa462ac3f4384b93f1870c53f0d88523ed61ff13ec2225c
  | 7, 13 => 0x4bec6c984bea8d404be803844be2eb4c4bb054c54ba183034b7ab18f4b5bdbda4b4b224f4b1ddb444b01ae4b4af7ca634ae07b7b4ad8304c4ad4bf8d4acb698b4a9105ab4a77870c4a4c44124a2528ee4a0ee07149d14abc49b890734982a83a496f69e7496638ed495d7fa1494aa0a149208f6d48eba98648d1af4748be5a6148a074f0487e9e8f485aadf0484b38dc48471d1647b430ce4793b53d4767001747596af547575b0e473b8c36472ee203472b46ac47227eea471a17ac470492d14699e1244634331746250cd2461875a545eb763a45d8022045b5c21a4598f8e7459003fa4575c7ca45553f884536b55c44f1bd3d44e90a1544e89d0944c5664a
  | 7, 14 => 0x53b74a9a53b54383539ee27653877f18533f520a5320374052fb25a852f5349d52e892b352e70f8f52bd5ae9529eb812525eb74b52564fcc51fa356a51bceae6519b33e65192d435518cea22517d032a517586c7516870d55132e2df512a4ed8511a28bf50d3f889507f314850447e7d503ee0055033f4515025c54b4febbf384fd735c54fce385c4fc893494f8217a04f794c924f7385d94f475a144f3dc68f4f29e0d14f2366ae4ebfaadc4e82f7614e6491014e04f6154deb8f024dd64c174dd2f6ac4d9dd3c94d8ff10f4d745a754d6518eb4d00fea84cef058b4cc975b84cbfb1264cafc42b4ca12d4d4c87408b4c83a5fa4c6c56834c5d378e4c55cdc7
  | 7, 15 => 0x5ae63bb05acaf7bb5abda2825aa9b1995a659f515a4f1bf45a3f1ea55a38ce965a25d2055a1f30785a1bef2859fde2ca59c7dc1a59b96e7759a7643759936b9e5991bd9f5991b0c8598fc8a5595a8fb5593190ac591952a058d2377058c2443558b753e758abd5f6585f81d55843081a58309b8b5821f3d65810bbf3580bbd955800866f57ef206b57e3f66c577cac4656b5173b56b3e7e056996fef568df1eb5600458e55d71e3d55b87fe255a24069559ae24355919f6c556ef3b3556012295506e367546d71fb546097c0545847565442c47554357bce543448ec5432c2115410e65d540e4a005406d71e5402e19b53fe502253e2c52953d69f4a53ba0d83
  | 7, 16 => 0x610e0eaf610723526105ed1760fb732f60c7496560b4ef9f609c33b860946d55604d690f602730d06026668c5fe1b2e85fd8f5d75fd6473d5fa1511e5f88f1b45f57bf115f4ccf1d5f4173ee5f1c13215f13bdfb5ef28c9d5ec9c80b5ea4491d5e70166b5e656e0b5e60fb0d5e4d2a625e240f755e21f32a5e087dba5e0501665dfd2e695ddd122b5dd98a345d78e3785d5c93365d557ca95d47b12f5d448e255d378f395d2a089a5d1f060f5cf744735cdf973d5cde37275cc5affb5c9683485c5f2fc45c4423e25c33a1f05c09abb45c071ca95bfa40e15beec3b25beaa7ec5be1c1aa5bc1c96e5bbb63e35ba40c035b5bdba75b56835f5b2f385c5af9d14a
  | 7, 17 => 0x68f996fa68f4ce7068cf74db68cadd7a68c920746810f87c67f8662167ba188f679e9220679d2e7c67886c836782860067607f7d67506bad67429e446734e6cc66e9484066dbb40166cbbb6066c3c21666a5e3ea6689ded7662ec6246620dbfc6603490f66028f3c65cb6ba365a3f96a65a071736565243c655ad617654ca81965036bf264e7d4c564df1eeb648545f66482279c645d12ab6444381b64271bc1640b0b216401096263e67dd563c66b9b638280e963598c06632f3cb5632c73bd630a18df62e9a1cf62e3bf6262d1bbfe62c37339627e9643626014076236c44d622700646201cc4d6200f11861eaee6b61e7721761c4ca096176ff93612176f4
  | 7, 18 => 0x720bcf6a71f0a60171ddfec971d703ac71d2adb971d1ec5d71d18b37719899b97188c43a715faa2e713c407e70f0696570e77dc570abd6ca709007b3708c04e0706e7105706a167b705a60a2705096567041b6be703e3a6a703d20ac6feafa706fe18a426fb99b076f61bd9c6f0d31046e93a4626e730c246e379d406e2bd4996e295eb96d5cf94d6d3864836cfe579d6cf2dada6cf2899a6ce793366cb71cf26c8448876c5f0b096c55282c6c3b3ed06c3955c36c0ef7276be535766bc734426b828e3b6b704acf6b34f9f16b12ba756af397156ac05b686a9842116a8a66346a77f3216a7750716a7398016a71bd546a5d6d8d6a0cd278698375266929db10
  | 7, 19 => 0x7a7e1f3b7a7d51517a6cb7da7a33cbf27a18cae879f6d08479d5109f798b3f53796ca7a079405c137929a61478cfeaa478c5d11c78af36c178a679a978975718788830f1787d85aa786b0650786ac26e783dceec78273e6277f5cd5477cca6d977b14e727791050e77808246776d562d77210dc976b425d476963864768628ac7567283f754a76b375421adf753367917522dad3751f57d874ffc07c74fcac3d746eb095746a552e744b2fc673bb31c973a2ad45739dd0d77399d7b6737b8eb17378819a73728860734e6b7073405c567318b35072fb49e772f059f372d46a6072b66a1272b15712729ab36a728c1df77265fc277261ed79725c1e6272395a88
  | 7, 20 => 0x83bdb7d783b60a8a83b1fbbd8398e332835d25dd83337b9383134f6282c7909582bdd06b82b7bdb082af60f182a48f0e829df3368269d18282649a208252b7ba821ac34682087de481a40185813e4678813bbc6e8130b352812d36fe80b062338096d1e380761e0080699b7880685adb806297bd804ad9dd7ff077797fefb15a7fa386e27f7740317f0d5c5f7ee2ae6c7e0913087dfe23147dd76e347db561587d9ae7617d870b357d6c15fc7d4e079d7d2177ed7d0a8db37d07e4427cf9946c7cea26557caee35a7c7c8b577c5a822b7c4de4f57c06d0a07bfd909a7bf5e21c7bd4fcb57b92d5907b6994847b5428607b4e07a07b35cfc17af6e92c7aa2ea43
  | 7, 21 => 0x8deb1aab8db185918da15e9c8d93fd858d4c72af8d44168d8d391bff8d321c798d31ab898ccaae4e8cc75b0d8c5bedf68c2d8d838b240d1c8b1197d98a6a438a8a344baf89fc1541899a0b79898d9a64898c180c89602e078959ec9e89517772893746ee893736818923114b88dc4f8288d88a2d88c32a7988a91eb688856b3a88100a5d87c5dd0987bc9a84878ee1848737080086ff096b86db185886a6bff68698f625868e9052868ac88b86543c5d8647bd1d8645f2558615c61d8611d767860495ee85eba8d1859142d4857a9b808576cc73856331c0852758b684d1ef8584b0128484a63bd9848f9194847892e484408b86840328a083f258eb83e6ada8
  | 7, 22 => 0x993a630598d5e95c98d14287988348d2988194bd9878f881979656a29757991a9749932f96d95f659699d7ee967f0342966c1a70963ad88e9631d63d95da990595cf48e895b92b569574a01095738f3a956998aa956579cb9564ff67955aa24e9537d78c950f71d2950e8f5a94e862f894e3145094cd206b94be327a94b35c5a9487dfc69412f55d93c53f1393b70d169330a26b92cbdb9a91eef7d3919a97cf916abb3b915194519148ac6d914695639117501e9113a2ba9110daea91109a7f90e37b6190dcb83e90bed4758f978ba18f5a87fa8f2bb52c8f156fc48f0e14ce8f0439188eef412e8ec5d16a8e8f31768e6aeefe8e51afca8e0f87228df3f588
  | 7, 23 => 0xa48c7509a46ae2b5a411b0a7a36fad52a359989fa3120dc9a2feb719a2ed63c6a2d4b0bba2d128c4a299a634a28f9fb3a28cf627a23591f7a209c314a20951b7a1cdfa4aa1c4a359a1b2eee7a13bc272a0fd57dfa0fc0317a0c698b2a0801229a03607f4a020cf0b9fa7d0499f8d98769f1f2f9e9e4b06549e1e2fe69df4e16f9dede79d9dbfc3e49d94ea5e9d8b78239d7852c19d6834e89d4c36309d1eedb49d1cd3b69cf576d99cea299f9c6c5b109c542b6c9c33970f9bd8e9f99b78c7539b7673659b56ddee9b2db2459b0e5f319aff38ec9abc16a09a9c48d39a9a9c9d9a76712c9a5d01ff9a552cae9a383f6a9a057c5799f61f77994f0535993fbe53
  | 7, 24 => 0xb17be717b16d63a3b0f9b8a0b0b64245b06b73f1aff3f7a7afc067caafb0dd90afa095e0af95b2a8af39fd97af29480eaedcd46baeb1f0d4aea20834ae88d311ae322b3fae261604adede56aadc0bf04ad97e07ead977fb2ad3a037dacadb6c1ac9d4b7eac93430fac65e7a8ac2a84c5ac124d99abdbc5feabc3169aabb50135aba2eb84ab739c09ab392a54ab2b35feaa5056b2aa3e2e3aaa34e810a9cf8fa6a9b9bcbfa96e0869a954f54ba9084913a8d35f4ba8c8c70fa8b65b9da7beda6da6daaecca6d67604a6971700a668c145a640357ba62644baa60148cda5ecd2b1a596f8baa5131d6fa50521e2a4d55030a4d3afe8a4c9cd0ba4bc5e18a49e2640
  | 7, 25 => 0xbfee87bcbf4c849dbf33a383bf127549bed35d5dbe6838b1be455becbe0edd4dbda6d551bd816734bd3559e1bc62989dbc4588b9bba7e2a8bb08f23ebace1b3bbacbd0f8babe8c3aba8f6825ba5aac42ba307dcfba2541ddb9b17a84b995c9d2b94cd0e8b9355c5ab9344ae2b9113bbdb908a40ab89c9b0fb89a4bd5b8734063b84b57f0b8326cf4b7ae08a2b7a1f54db777c4cfb769e23db6c626e1b6c19e31b655f301b5f12616b5c72fceb5a4d64fb56f331db54488cab50de9bfb50a61c8b47ea17ab47928f6b4581ccab4098ec8b374fb76b358ba44b350a29bb34acaf8b32dd002b2f4e5c3b2eb83eeb2e488ceb2b65ccfb23aac22b1ea7882b1da8bec
  | 7, 26 => 0xd140a754d130158dd10d2693d0aad1dcd09a36e9d0916c12d066fb3cd045cd86d020475ccf007eb0cedc42dace98c8f3ce85770ace143b7dce08cc85cdd1fc9ccdb5eb8acd679067cd3d5fe9cd27f3c5cd1e72efccb0237dcc8bc1fbcc88d239cc478247cb4a570dcb1388dccad384d9ca572870ca413250ca0578e5c9f7080bc9e741a6c9b8d592c91f10f5c87f4718c854c46dc825cba5c8064942c800b15fc6adc326c5f8d7a5c5d810bac57678aac56630fac55a2346c537b917c4852277c48290e4c465a25dc463f80ac4198dc8c40ccf2bc3569fdbc3246cf4c31dbbbfc2a9caabc24e5a2fc17e92afc14a74a5c11c134cc0560409c02b1d27bff9f808
  | 7, 27 => 0xf4a87c20f4809262f3643e79f30456d4f270447af22a66b7f0af8180ede010e7edbdd211ed565736ed4a3ecaec7bd2e2eb8a2c20ea86bbdde9d38161e95de944e8da68f3e87e4c4ee8551ca6e6e25abfe668c321e6422b07e603d098e53c10bfe4d7559fe4ae3a4ae3d9d697e3ce679fe38db4d9e2a5312be1ed1569e1a18727e13c0a65dffcea8ddeea97d0debaf748dc7b0814dc185a64dbbe72bfdb57c61ada8dfd71d9ec8cf9d9d9559ed98c9dbad8d973fcd8b3a6c1d8465216d723b091d6cee20ad66a4724d654ba97d64c5e49d600ba5dd5dd21aed51bee2fd43ee6d4d3984e2ad33df032d31eb0b6d2c617f7d2bf91f9d275bea4d24a3b68d227c0c0
  | 7, 28 => 0xffdf9f6afe1ab7c0fde618fefd77de46fd1521c2fc5978d2f9a1a99ef89ec72ff84907b6f7b1fd97f72cb833f635287ef59c2682f55246ce
  | 8, 0 => 0xa39349c0a332f510a318f150a2c15650a1fa6d609de22d109d68ccf09b19a3509362f25092d7b59090539cd08ff991c08f35af2089092cb088e2d48084ce4640833f081082f42f207db97c807c4f17b078c2302074f616d074f5184072f7f9a06f8520306e1b52406b831c8069910f8068a0226068504fc0681adb40630f1ee0611f02b05dedabf0542e9eb04f8aa7204d9263804c06354048b09aa0449746d04372296040b579703c5ab7203b7b653039fa6b5034fb32f0335e21d030b9f2e030285c302c61e3b02b2e7c002aad2c5029f3d03025d084f02364b0c0207384501dbcf08012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x13525e1413172ba712dcf80212afea601297dbf8127e084312621fea12125046120d0f3e1203cd3d12034bf411f56dd811f2fca411aa665d11a74fbc11984aaf1134d98b1133706110fb98ac10cf47f71088948f100ddd37100673930ff72b020fd78a7a0fccaf800fc3b1df0f5b4b4d0f3fa5900f3ad1d20f0eb80d0ebf39420ebc67fb0e6e27760e5087eb0e1ba54d0e0815b50dc84fe20dadfa5a0d7d6c860d3268a60ce9471e0cd5cba30c96cc030c773f860c6a0e1c0c61d3620c5d09e50c51f0e90c3965cf0c0d30c80bfe0a830b0609310adca4e30abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a7084620a6e173a0a6775ad0a4627ff
  | 8, 2 => 0x1fdcceb81f6c42e51f598dcd1f233dd11f1de2f31ee09f861ebe6d631e9031351e6c691a1e1f0c7f1dedaf2f1de9b2d51d6cc1251d29cf891cf51ab41ceb37d71cca14431cb620801ca7503e1c726da01c4f9d401c429a3b1bfa5e071bcad3701b7a5e6c1b5837d81b2c93f61afe2ed51ac0a6871ab270b81a8a871e1a69146e1a3c9bce1a0a904719d9378519cec22119adf713194af0fa190c087619056fde18f6971718d249fc18be3e0018668b02182316f117d0b1b8179e92531795e897168f19c1166078f415ecdf7b15c9f8f41526407d14d8760714a557e0143b447a13f1825713e03d4013d5d67113b9b29913a622901398ef5013741cbf136e7e03
  | 8, 3 => 0x2d3767d92c75d4d22c54b4db2c1b908a2c07c3d52b7606152b6edaf12b6276682b61d0852b1fd4852adb030f2a92cbe42a68cb132a4383fa2a23fcd82a134ad92a03bd0c29cf964b29c1469029bd37e229ad3a94299e18fb2946da27292cd5a028e43b1e28d33cda28c93b4a28c111d3286ba29d283e128927b71d742770017726e82b01263c19f42629e4ba2617efd52603f20d25c7729b25b8ea7e25b09a142592bbe825050bbd24b7414724582c84242898c82406283b23d66c0123c8f7f123c3d3e623ba19b023511c7e22e9472922e2f89f22cbe4a5227957f72272cfa3224ab55921fceae321bca959211ed87820e76f1520d7c66920d44a152073dbac
  | 8, 4 => 0x3a4ff25939fd135939b5888339a231d33958a0f3393070e138fa1ff638e1339038bf936638b5980338066d96378e462f37599ab23758d8c136b8da2f36703f89360eea82360b263135fd664935d682b235a63ddb357b3705351f28e734fa3e9534ee810e342ef2dd3415ef49340a2dc33320e7c3331bd8e2330fd5ca32f7a62632ebe77732c6f13132b0d2f1327bf05332624d2e326090e2321af59831fa58a831f62cad31e4c1ee31caa44b316461b031579351313616a930f8a76830ef0df930290db42ecb0af82eaf12402e8161812e5ad0f42e4d59812e33970b2de250752dc2dfc42d9c2f0a2d964cd22d8fa4172d85324f2d616a342d5db3a82d4e2c01
  | 8, 5 => 0x479eb2bf475dbbe84747e7a84732c7a14729fcca4719203d467d24f34674aa7a46710d20465f8381465611ed462e36a1462a81b745f2116545c4a49d44fac76444a1f91244542e9c443d19be4340ea8c431145a443007ac44273a13c426ce2424210a9cf41dca50e41bedf3841a5e610416b83fa40fbaa5140c24e17404f1c0b404bf1993fb6052e3f96d4a93f6bf1183f3c68383f22939f3f2081f13ea9d6383e8e344a3e70b6583e26646d3dd5d1c13dd234a33db6d5af3d79f0be3d4653de3d421e443cecc7523ceb48163cc3a4413c82caf53c6736603c1a0eb13bef7fd43bec44403b7a38d33b772aa23ac240543ac0c3fa3ab903833a9b4ae03a5d6d8d
  | 8, 6 => 0x563eb4525628883b55d71e3d55ca6f1f55802c5955432b3054faa4b654acda40548865cf547a381d53a138d55398c6f253203740530624a652f4ce4052d9dbb35288adbf528823fa528778155259d3f652564fcc5214412e520cb61851e8ca4851b693ab5132e2df50d3f8894fd860234fd5168d4fd261444f47666b4f3dc68f4f23b3f54ef8d9b44ea4dd984d8b8bdc4d654bd94d6518eb4d625a1e4d4d1ae64d1f0d0a4d0926484ceeee9e4c976bcf4c197ce34beff0934bb054c54b8cf7014b8bd0864b68370a4b1a6c944a46c8134a3e124249d14abc498803884982a83a493fdda948f213334881287348729a87485d335648262bfc47b97a1f47aa8650
  | 8, 7 => 0x650d018564ea79b1648b31c7640b0b2163edca6b63e0daa3638c7ff9632f3cb5632cf89862e4a82462df2e2262af06496256236e623d59bb61ea5a3f61c4ca0961aab76f6176ff93615fcb71615cecf96123ef47612176f46119ebcc60de9ed75ffebdc45f0070025efb95e65ed814615ec4e5225e76f40d5e46c38d5e2929975e10b92b5dfdfb1f5df314645d5a6afc5cd9d4965ccd19515c99a7b05c83f2055c4f4d0e5c19f3645c09abb45c0969285b642e405b03cc9f5aec5f875abc8ed05ab1743c5a659f515a5db14f5a4f1bf459e3bf5459e10fc758d9d41758afec95583fe4dd57273c3757071c3856f6dacc56e8bb2356cab36256bc14ea56821911
  | 8, 8 => 0x7265fc277261ed79724be98d723112c271d18b37712eded37124643070c409cc709f29e0709007b3700d6a296ffb47d66fe72bac6fe334a96fdfd4706fc23a426f18262b6efb5b9c6e9f6f316e99fac66ddf9bf86ddf391b6db13d6a6c6fb5386c53776b6be756ea6bdfc9916bc50eb06ba5f3e66ab65cf36aad1ab56aa615616a43e06669f4777369a020e96990f250698745fb696c7d4d6905f1de686b79bd6845dcd76820446d6810f87c67fd978d67c38335679d2e7c6734e6cc6718f764670c27f966c3c21666a83bea66a00faf668492776633c4bb66337e2b65a9e55465a3f96a65a07173659bd6d4658d4dec6589e6d0657e3cb1655ad617653f8376
  | 8, 9 => 0x80bf2f298096d1e380761e00805cdfa1800163fe7fe33ba27f4caa8d7f3218677f07cb617eb1fcf27e66cd0b7e5546467e439ce07e29b6107e22d36f7e1902957cd1c3137caee35a7c5139427bf5a68f7be7163e7be06ce07ba115fd7b71e4607b6994847b4f81ea7b4906297adff66a7a915ed17a7d51517a72d5957a71e2597a4a86af79fcbc39796de2c778e8b0d578684b4e781bbe8877f911f877d54625778082467761408c775fe21d7703944876f5200b769239d8763302ef75a33844757c98e975799391755088bc7546e97a7506df3b74c2d76b744b2fc67433b9e77432ac4a74202eff73d84285737e3fee7340ec5072f0848b72de8bd972ddcc4d
  | 8, 10 => 0x9631d63d95beaa369575775e94be327a94964da3946db52f942285489403e07a93ef512a936e5d7d92e0a5cc92b76c1d925f47ca924c0e4492251e76922391349176e3119117501e90f3b9b090bdf75290bb5efa904481bd90063eec8f532f108f07ff298f0439188e8a72468e51afca8dc667328d9263128d7d2b808d6196138d2ca4e58cf9d90f8cf5db518cac0e998bf9ac1f8bf8ef468b240d1c8b1197d98aebb8cd887fc317887d9a7e87eccaff873e452387229b298679d8ee85e9baae85618e7785096e75848e733984833e2e847427a6843c130383f51b858379858d82bdd06b8269d1828245fc6c81825f168166b8128162dfe3813494a080f86743
  | 8, 11 => 0xaf29480eaf18598aad512624ad3efc7bac905a35ac88f15aac040c56ac03c689aba938e9aba72f48ab8343f3ab623f55aaa5def9aa913bfaaa8f5ebaa9dcb0daa9167427a89c5e09a87d0737a854886da7d6ccb2a7b45779a69ea38aa6132c8fa5b90342a5979a20a5131d6fa4c972f6a4bc5e18a3bc95ada3a5a005a2b5914ca11191f4a0cdf1f59fdffdca9f796eda9ea809f79e937c8b9e3da5289d9b0b2d9d88b8ae9d74f3089d1eedb49c35912b9be8037b9b2729919af4a6149ac5a49b99f3538199d191d899b0d3c299a889eb9980045f99563c299953801d98a02c33988a940b980b97869749932f973e1753971b78fa971b0b0c96c7ac3d9676bde9
  | 8, 12 => 0xcf7e006acf2bfc21cf1e1ca8cd8669b3cd75390ecd3d5fe9cd27f3c5cb510693cb4a5d35cb0bf4d2caff024acacc134fcaada87dca6f605dc749d4ecc6ff1725c665ab70c57678aac50d2899c4c3a943c4852277c439c78cc401c7bcc32161ebc31a71ffc2f82f95c28895cfc23db30dc1c961a3c1a17268c0b1d38bc05ae385be3cff8dbceb6dddbca76cc7bc493651bc4588b9bbec2fc5bb73ec4ebb314856b94a71c2b9344ae2b917cd8fb91526ddb8d96746b89f86c5b893fc46b7f3667ab777c4cfb6c71285b655f301b54ee1f2b5416367b38bd90ab36f1e86b34acaf8b3491b5db3294770b2eae545b2aee19fb2840b19b1b9b89cafdf0f0dafb0dd90
  | 8, 13 => 0xff26a433fde618fefbb07c3ff76ac41ff4ea3e47f4a87c20f3e99500f2721ab8f16dda4defced22eef463ff4ed235708ea35130de9b49d18e90c618ae87f2d23e6e25abfe6c9add1e5439b84e4ee52bee48b24f7e3e7eb29e3db6be9e39c45fae2699555e1b418c1e02ff8c6dff6d8e6dfae7212df995cf2df752a01deea97d0ded08536ddcd7784dd4e61d9db9cc1d4d980a4dad8a058a1d85ec19bd64c5e49d6069045d5785759d553ab03d54d50f2d4950c5cd4289873d4029aa7d3261dd9d2ef6187d292fa8ed0a04b2c
  | 9, 0 => 0xfbb07c3ff4ea3e47ddcd7784d54d50f2d292fa8ecd3d5fe9c439c78cc2f82f95b777c4cfb34acaf8ac905a35a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe83f2081f13dd5d1c13d421e4431caa44b2eaf12402a92cbe425b09a14227957f719d9378515d5932113753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeee0000eeee0000eeee0000eeee0000ffffffffffffffff0000000000000000fefeccccfefecccc0000000000000000f0f0c0c0f0f0c0c00000000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00fefeccccf0f0c0c00000000000000000
  | 0, 1 => 0xffff0000ffff0000ffff0000fffffafafafaf0f0f0f0c8c8c8c8c0c0c0c0cccccccccccccccc0000000000000000ccccccccccccccccccccccccccccccccfffefffef0f0f0f000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffcccc00000000ffffcccc00000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
  | 0, 2 => 0xffaaffaaff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f00000000000000000eeeecccceeeecccc0000000000000000e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0fefefcfcfefefcfc00000000000000003333333333333333fffffffffffffffffafafafaf0f0f0f00000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 3 => 0xcccccccc00000000cccccccc0000000000ff00ff00ff00ff00ff00ff00ff00ffff00ff0000000000ff00ff0000000000eeeeccccee00cc00eeeeccccee00cc00ff00ff00ee00cc00ff00ff00ee00cc00eeeecccc00000000eeeecccc00000000eeeecccceeeecccceeeecccceeeeccccfefefcfcf0f0f0f00000000000000000
  | 0, 4 => 0xf000f000f000f000f000f000f000f000eeeecccccccccccc0000000000000000ffccccccffccccccff000000ff000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffff00ffffff000000000000000000fefeccccfcfccccc0000000000000000ff00ff00cc00cc00ff00ff00cc00cc00fafafafaf0f0f0f0fafafafaf0f0f0f0
  | 0, 5 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0fefefefef0f0f0f00000000000000000ffaa0000ffaa0000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f00000000000ffffffff00000000fffffffffffa0000fff00000fffa0000fff00000fa00fa00f000f000fa00fa00f000f000fff00000fff00000fff00000fff00000
  | 0, 6 => 0xfffffffff0f0f0f00000000000000000cccccccccccccccc8888888888888888f0f0f0f0f0f0f0f0e0e0c0c0e0e0c0c0fefeccccf0f0c0c0fefeccccf0f0c0c0fffffffff0f0f0f0fffffffff0f0f0f0ffeecccc00000000ffeecccc00000000ff00cc00ff00cc00ff00cc00ff00cc00ccccccccccccccccc0c0c0c0c0c0c0c0
  | 0, 7 => 0xfffeccccfffecccc0000000000000000fffafffaf0f0f0f00000000000000000ffee0000ffee0000ffee0000ffee0000ffffccccffffcccc00000000000000001111333311113333ffffffffffffffffcccccccccccccccc8888888800000000ffff0000f0f00000ffff0000f0f00000fafafafa00000000fafafafa00000000
  | 0, 8 => 0xfafafafaf0f0f0f0eaeaeaeac0c0c0c0ffeeccccffeeccccffaa0000ffaa0000ffff0000ffff00000000000000000000010101010f0f0f0ffffffffffffffffffefefefef0f0f0f0fefefefef0f0f0f0cccccccccc00cc00cccccccccc00cc00ffeeffee00000000ffeeffee00000000fffa0000fffa0000fffa0000fffa0000
  | 0, 9 => 0xffcc0000ffcc0000ffcc0000ffcc0000ffffffffffff0000ffffffffffff0000ffff000000000000ffff000000000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee000000000f0f0f0f000000000f0f0f0ffafaf0f0f0f0f0f0fafaf0f0f0f0f0f0aaaaaaaa00000000aaaaaaaa00000000ffffffff000000000000000000000000
  | 0, 10 => 0xfafafaaafafafaaa0000000000000000fffafffaf0f0f0f0fffafffaf0f0f0f0eeeecccccccccccceeeeccccccccccccffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffaaffaa00000000ffaaffaa00000000cececccccececccccececccccececccceeeecccceeeeccccaaaa0000aaaa0000
  | 0, 11 => 0xf0f00000f0f00000f0f00000f0f00000fafafafaf0f0f0f0aaaaaaaaa0a0a0a0ff000000ff000000ff000000ff000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00f0f0f0f000000000f0f0f0f000000000cccccccccccccccccccccccc00000000ffffccccffffccccffffccccffffcccccc33cc33cc33cc33cc33cc33cc33cc33
  | 0, 12 => 0x33333333cccccccc33333333ccccccccfafafafaf0f0f0f0fa00fa00f000f000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8fefefefefefefefe0000000000000000eeeeeeeeeeeeeeee0000000000000000fefefefef0f0f0f0fafafafaf0f0f0f0ffeeffee00000000ffaaffaa00000000fffaf0f0fffaf0f0fffaf0f0fffaf0f0
  | 0, 13 => 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fffefffefffefffe00000000000000000000000000000000fffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0fffffffff0f0f0f0ffffffff00000000fafafafafafafafaaaaaaaaaaaaaaaaaff22ff22ff22ff22ff00ff00ff00ff0033333333333333333333333333333333
  | 0, 14 => 0xffeeccccffeeccccffeeccccffeeccccfafafa00fafafa00fafafa00fafafa00fefeccccccccccccfefecccccccccccc00113333001133330011333300113333fefefefefcfcfcfc0000000000000000ffaa0000ffaa0000ffaa0000ffaa0000ffffff00ffffff00ff00ff00ff00ff00ffccffcc00000000ffccffcc00000000
  | 0, 15 => 0xfafafafaf0f0f0f0fafafafafafafafafafaaaaafafaaaaa0000000000000000ffeeffee00000000ffccffcc00000000aaaaaaaaaaaaaaaa00000000000000000ff00ff00ff00ff00ff00ff00ff00ff0fafaf8f8f0f0f0f0fafaf8f8f0f0f0f0fafafafaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 1, 0 => 0xfffefffe00000000fffefffe00000000fefeccccfefeccccfefeccccfefecccceeee0000cccc0000eeee0000cccc0000fafafaaaf0f0f000fafafaaaf0f0f000ffffffffffffffffff00ff00ff00ff00ffaaffaaff00ff000000000000000000aaaaaaaa000000000000000000000000ffaaff00ffaaff00ff00ff00ff00ff00
  | 1, 1 => 0xee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffffffffffffff00000000ffeeeeee00000000ffeeeeee00000000ffccccccffccccccffccccccffcccccc0505050505050505ffffffffffffffffffffffff00000000ff00ff0000000000fefefafaf0f0f0f0fefefafaf0f0f0f0ff00ff0000ff00ffff00ff0000ff00ff
  | 1, 2 => 0xffffffff00000000ffff00000000000011113333111133331111333311113333fafafffff0f0f0f0fafafffff0f0f0f0fafac8c8f0f0c0c0fafac8c8f0f0c0c0ffeecccceeeeccccffeecccceeeeccccfcfcfcfcf0f0f0f000000000000000000f0f0f0f0f0f0f0ffffffffffffffffffafafafafafafafa0000000000000000
  | 1, 3 => 0xff00f000ff00f000ff00f000ff00f000ff00ff00ff00ff000000000000000000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5fafafafaf0f0f0f0faf0faf0f0f0f0f0fafafafafafafafafafafafafafafafaf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffff0000ffff0000ff00000000000000
  | 1, 4 => 0xeeeeeeeecccccccceeeeeeeeccccccccfff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffffccccccccccccccccfafafafaf0f0f0f0fffffffff0f0f0f0aa55aa55aa55aa55aa55aa55aa55aa55fefefefefafafafa0000000000000000ffeeccccffeecccceeeecccceeeecccc3333cccc3333cccc3333cccc3333cccc
  | 1, 5 => 0xffff0000ffff00000000ffff0000ffffffff0000ffff0000ff000000ff000000050505050f0f0f0f050505050f0f0f0fffffccccffffccccffff0000ffff0000ffccff00ffccff00ff00ff00ff00ff00fafa0000fafa00000000000000000000f0f0f0f0f0f0f0f0fffffffffffffffffffafffafffafffafffafffafffafffa
  | 1, 6 => 0xfafafafaf0f0f0f0fafafafa00000000fafafafaf0f0f0f0aaaaaaaa00000000cccccccccccccccccc00cc00cc00cc00fafafa00f0f0f000fafafa00f0f0f000fffa0000fafa0000fffa0000fafa0000ffffccccccccccccffffcccccccccccceeeeeeee00000000eeeeeeee00000000ffffffffffffffffffff0000ffff0000
  | 1, 7 => 0xfff0fff0f0f0f0f0ff00ff0000000000fafafafaf0f0f0f0fafaf0f0f0f0f0f0fefeccccfefeccccccccccccccccccccfffa0000fffa0000ff000000ff000000fefefefefcfcfcfcfefefefefcfcfcfcc8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0eeee0000eeee0000aaaa0000aaaa0000fafaaaaafafaaaaafafaaaaafafaaaaa
  | 1, 8 => 0x5050505ffffffff05050505fffffffffffeccccfffeccccfffeccccfffeccccfafafafaf0f0f0f0ffffffffffffffffff00ff00f000f000ff00ff00f000f000fffff0f0fffff0f0fffff0f0fffff0f0fafa0000f0f00000fafa0000f0f00000eeeecccceeeeccccccccccccccccccccffffffffff00ff00ffffffffff00ff00
  | 1, 9 => 0xff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffff00ffffff00ffffff00ffffff000005ffff0005ffff0005ffff0005ffffcc00cc00cc00cc00cc00cc00cc00cc00ffeeffeeffeeffee0000000000000000050505050f0f0f0f55555555ffffffffffffffffeeeeccccffffffffeeeecccc
  | 1, 10 => 0x1013333010133330101333301013333ffeeccccffeecccc000000000000000011113333111133330000000000000000ffffffffff00ff000000000000000000fcfcccccf0f0c0c0fcfcccccf0f0c0c0fefefefe00000000fefefefe00000000fafafafaaaaaaaaafafafafaaaaaaaaaffaaffaaffaaffaaff00ff00ff00ff00
  | 1, 11 => 0xfefeccccfefecccceeeecccceeeecccc0101010101010101ffffffffffffffffeeee0000eeee0000cccc0000cccc0000ffaaffaaff00ff00ffaaffaaff00ff00f0faf0faf0f0f0f0f0faf0faf0f0f0f0f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ffffffffffffffffeeeecccceeeeccccccccccccccccccccffffffffffffffff
  | 1, 12 => 0xfefefcfcf0f0f0f0fefefcfcf0f0f0f0aaaaaaaa55555555aaaaaaaa55555555eeeecccceaeac0c0eeeecccceaeac0c0fffa0000fffa0000ffaa0000ffaa000000000000ffffffffffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00fa00ff00f000ff00fa00ff00f000eeeecccceeeeccccffffccccffffcccc
  | 1, 13 => 0x50505050f0f0f0f0f0f0f0f0f0f0f0fcc88cc88cc88cc88cc88cc88cc88cc88fefefefef0f0f0f0eeeeeeee00000000ffffffffffffffffaaaaaaaa00000000feeeccccfeeeccccfeeeccccfeeecccca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0fafaf0f0f0f0f0f00000000000000000
  | 1, 14 => 0xff00ff00f000f000ff00ff0000000000eeeeccccffffcccceeeeccccffffccccaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaa0000aaaa0000aaaa0000aaaa0000ffeeffccffeeffccffeeffccffeeffccee00cc00ee00cc00ee00cc00ee00cc000000ffffffff00000000ffffffff0000ffffffffffff00000000000000000000
  | 1, 15 => 0x11113333333333331111333333333333aaaaaaaaaaaaaaaa8888888888888888ffff0000f0f00000ffff000000000000fffaf0f0f0f0f0f0fffaf0f0f0f0f0f0cccccccccccccccccccc0000cccc0000fffffffff000f000ffffffff00000000fff0fff0fff0fff0ff00ff00ff00ff00fffaff00fffaff000000000000000000
  | 2, 0 => 0xfefefefefefefefefefefefefefefefef0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555ffeeccccffccccccffeeccccffccccccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa
  | 2, 1 => 0xffeeffeeff00ff00ff00ff00ff00ff00050505050505050505050505050505055555555555555555ffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaffeeffcc00000000ffeeffcc00000000ccccccccc0c0c0c00000000000000000000000000f0f0f0fffffffffffffffff3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
  | 2, 2 => 0xffaaffaacc88cc88ffaaffaacc88cc88fafafafafafafafac8c8c8c8c8c8c8c8fafafafaf0f0f0f0faaafaaaf000f000fffafffa00000000fffafffa00000000fefefefef0f0f0f0fcfcfcfcf0f0f0f0eeeecccceeeecccceeeecccc00000000fffafffaf0f0f0f0ffaaffaa00000000fffafffaf0f0f0f0f0f0f0f0f0f0f0f0
  | 2, 3 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0eeeecccceeeecccceeeeccccaaaa0000cccccccccccccccc333333333333333333333333333333330000000000000000fefefefefefefefef0f0f0f0f0f0f0f0ff00ff00ee00ee00ff00ff00ee00ee00c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 2, 4 => 0xeeeeeeeecccccccc000000000000000000ffff0000ffff0000ffff0000ffff00ffaaffaaffaaffaa0000000000000000050505050f0f0f0fffffffffffffffffeeeeccccccccccccaaaa000000000000ffeeffeeff00ff00ffeeffeeff00ff00ff00ff00ff00ff0000ff00ff00ff00ff0055005500ff00ff00ff00ff00ff00ff
  | 2, 5 => 0xaaaaffff00000000aaaaffff00000000fffafffaf0f0f0f0fff0fff0f0f0f0f0eeeeeeeeee00ee000000000000000000fcfcfcfcfcfcfcfc0000000000000000aaaaaaaaaaaaaaaaaa00aa00aa00aa000f0f0f0f0f0f0f0f0000000000000000fafaf0f0fafaf0f0fafaf0f0fafaf0f0fffafffaff00ff00ff00ff00ff00ff00
  | 2, 6 => 0xff000000ff000000ff000000ff0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafefefcfcfefefcfcfefefcfcfefefcfcffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaffaaffaaffaaffaaffaaffaafffffffffffffffff0f0f0f0f0f0f0f0fefefefefefefefeeeeeeeeeeeeeeeeef0f0f0f0f0f0f0f0fff0fff0fff0fff0
  | 2, 7 => 0xcccccccccccccccccccccc00cccccc0000000000ffffffffffffffffffffffffffffffffccccccccffffffffccccccccfff0fff0f0f0f0f0fff0fff0f0f0f0f0cccc0000cccc0000cccc0000cccc0000fafafffffafafffffafafffffafaffffaaaaffffaaaaffffaaaaffffaaaaffffffff00ffffff00ffffff00ffffff00ff
  | 2, 8 => 0xffffcc00ffffcc00ffffcc00ffffcc00cccccccccccccccccccc000000000000fffffffffafafafafffffffffafafafa0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a32323232323232323232323232323232ff00ff00ff00ff00aa00aa00aa00aa00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a000aa00aa00aa00aa00aa00aa00aa00aa
  | 2, 9 => 0x55550000ffff000055550000ffff0000afaaafaaafaaafaaafaaafaaafaaafaaffffeeeeffffeeee0000000000000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaa0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fffffffff00000000f0f0f0f0000000005555ffff5555ffff5555ffff5555ffffaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee
  | 2, 10 => 0xfffff0f0fffff0f0ffff0000ffff0000f0f00000f0f00000000000000000000000ee00ee00ee00ee00ee00ee00ee00eeaaaa0000aaaa0000ffff0000ffff0000cccccccccc88cc88cccccccccc88cc88fafafafaaaaaaaaa0000000000000000333333333333333333ff33ff33ff33ffeeeeeeeeeeeeeeeecccccccccccccccc
  | 2, 11 => 0xffffffff00000000ffffffff0000ffffffaaffaafaaafaaaffaaffaafaaafaaafffffafafffffafafffffafafffffafafafa0000fafa0000fafa0000fafa0000aaaaaaaaaa00aa00aaaaaaaaaa00aa0055555555555555555555555555555555fafafafac8c8c8c8fafafafac8c8c8c8f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5
  | 2, 12 => 0xeeeeeeeeccccccccaaaaaaaa00000000ff55ff55ff55ff55ff55ff55ff55ff55eeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000eeeeeeaaeeeeeeaaeeeeeeaaeeeeeeaaeeeeeeeeaaaaaaaa0000000000000000faaafaaaf000f000faaafaaaf000f000
  | 2, 13 => 0xffeeffeeffeeffeeff00ff00ff00ff0088888888888888888888888888888888fffafffafffafffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaa0000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0fcfcccccfcfcccccccccccccccccccccaaaaaaaaafafafafaaaaaaaaafafafaff0f0f0f0f0f0f0f0f0f00000f0f00000
  | 2, 14 => 0xf0f0f0f0f0f0f0f0f000f000f000f0000000cccc0000cccc0000cccc0000ccccaaaaaaaaaaaa0000aaaaaaaaaaaa0000ccccccccccccccccffffffffccccccccfffafafafffafafafffafafafffafafa22220000222200002222000022220000aaaaaaaaffaaffaaaaaaaaaaffaaffaaf0f0f0f0f0f0f000f0f0f0f0f0f0f000
  | 2, 15 => 0xccccccccffffccccccccccccffffcccc11115555111155551111555511115555ccccccccccccccccccccccccffffffffaaaaffffaaaaffff0000ffff0000ffffcccccccccccccccc0000cccc0000ccccfcfcccccfcfccccc0000000000000000cccccccccccccccccc000000cc000000ffaaffaaffaaffaacc88cc88cc88cc88
  | 3, 0 => 0xaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0affeeffeeccccccccffeeffeecccccccceeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaafaaafaaafaaafaaafaaafaaafaaafaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffcccc00000000ffff000000000000fafafafafafafafafafafafa00000000ffffffffffffffffcccccccc00000000
  | 3, 1 => 0xffffcc00ffffcc00ffff0000ffff0000ff00cc00ff00cc00ff000000ff000000ffaaff00ffaaff00ffaaff00ffaaff00ff55ff5500000000ff55ff5500000000eeeeeeeeeeaaeeaaeeeeeeeeeeaaeeaafefeeeeefefeeeeefefeeeeefefeeeeefcfcccccfcfcccccfcfcccccfcfcccccffffffff00000000ffaaffaa00000000
  | 3, 2 => 0xffeeff00ffeeff00ffeeff00ffeeff00eeaaeeaaeeaaeeaa0000000000000000eeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaa55555555ffffffff55555555ffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaffffffffaaaaaaaaffffffffffccffccccccccccffccffccccccccccffffaaaaffffaaaaffffaaaaffffaaaa
  | 3, 3 => 0x550055005500550055005500550055faaaf000faaaf000faaaf000faaaf000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222ffaaffaaffaaffaaffa0ffa0ffa0ffa0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0333333333333333333333333ffffffff
  | 3, 4 => 0xccccffffccccffffccccffffccccffffffffffff0f0f0f0fffffffff0f0f0f0faaaaaaaa88888888aaaaaaaa8888888800ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000fafaaaaafafaaaaaaaaaaaaaaaaaaaaaf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0
  | 3, 5 => 0xffffffcc00000000ffffffcc00000000ffffffffffffffff0000ffff0000ffffffccffccffccffccffccffccffccffccbbbb3333bbbb3333bbbb3333bbbb3333aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeecccccccccccccccccccc8888cccc888805050f0f05050f0f05050f0f05050f0fffffffffaaaaaaaaffffffffaaaaaaaa
  | 3, 6 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c050505050505050500000000000000000f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ff0f0f0f0f0f0f0f0f0f0f0f0f0f0000001010101010101010101010101010101ffffffffffffffffffff000000000000fafafafafafa0000fafafafafafa0000ff00ff0fff00ff0fff00ff0fff00ff0f
  | 3, 7 => 0xff0aff0aff0aff0aff0aff0aff0aff0a00ff0fff00ff0fff00ff0fff00ff0fffeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafffffffffffff0f000000000000000002222222222222222000000000000000000ffffff00ffffff00ffffff00fffffffefefefeeeeeeeeefefefefeeeeeeeeecfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | 3, 8 => 0xff00ff00ffffff00ff00ff00ffffff00fffffafafffff0f0fffffafafffff0f00000000000000000fffffffff0f0f0f0dddddddddddddddd0000000000000000fafafafaeaeaeaeafafafafaeaeaeaea33333333333333333333ffff3333fffffafa0000fafa0000f0f00000f0f00000eeeeeeeeeeeeeeeeee00ee00ee00ee00
  | 3, 9 => 0xffffffff00000000ffffff000000000088888888888888880000000000000000fafafafafafafafafafaf0f0fafaf0f0ffff0000fafa0000ffff0000fafa0000eaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaeeeeeeeeccccccccccccccccccccccccff00ee00ff00ee00ff00ee00ff00ee00fafafaf0fafafaf0fafafaf0fafafaf0
  | 3, 10 => 0xffaaffaaffffffffffaaffaafffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f00000333300003333ffffffffffffffff55555555ffffffff0000000000000000ffaaffaaaaaaaaaaff00ff0000000000f0f0f0f0f0f0f0f0a000a000a000a000ff00ff00ff00ff00ff00cc00ff00cc00ffeeffeeffeeffeeffaaffaaffaaffaa
  | 3, 11 => 0xf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0aaaa888800000000aaaa8888000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aff00ff000000ff00ff00ff000000ff00eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaf0faf0faf0faf0faf0faf0faf0faf0faeaeaeaeac0c0c0c0eaeaeaeac0c0c0c0
  | 3, 12 => 0xaaaaaaaaaaaaaaaafafafafafafafafaffffffffffffffffc0c0c0c0c0c0c0c0aaaa8888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaaaaa2222222222222222aaaaaaaaaaaaaaaaffffffffaaaaaaaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0af0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f0f0f0f0f0f0f0a0a0a0a000000000
  | 3, 13 => 0x55554444555544445555444455554444aaaaaaaaffffffffffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffeeaaaaffeeaaaaffeeaaaaffeeaaaaccccccccc000c000ccccccccc000c000ffaaffaaffaaffaaffffffffffffffffff00ff00ff00ff00ff000000ff000000eeeeee00eeeeee00eeeeee00eeeeee00
  | 3, 14 => 0x30303030f0f0f0f030303030f0f0f0ffffffffff000f000fffffffff000f000ffaaaaaaff000000ffaaaaaaff0000005555555555555555000000000000000000050005000500050005000500050005fffafffafafafafafffafffafafafafaffffccccffffcccccccccccccccccccceeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 3, 15 => 0x33ff33ff33ff33ff33ff33ff33ff33ff0f0f0f0f0f0f0f0f0f0f00000f0f00000000000000000000aaaaaaaaaaaaaaaaffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff000000f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f155550000000000005555000000000000ffaaff88ffaaff88ffaaff88ffaaff88
  | 4, 0 => 0xfafafafafafafafaffffffffffffffffaa00aa00aa00aa00aa00aa00aa00aa00ffaaffaaeeaaeeaaffaaffaaeeaaeeaaeeeeeecceeeeeecceeeeeecceeeeeeccccccccccccccccccccc0ccc0ccc0ccc0eeeeeeeeeaeaeaeaeeeeeeeeeaeaeaeafcccccccfcccccccfcccccccfcccccccffeeffeeffeeffeeffeeffeeffeeffee
  | 4, 1 => 0xccccccccc0c0c0c0cccccccc00000000cccccccccccccccccc00cc0000000000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0000000000000000000ff00ff00ff00fffffffffffafafafa0000000000000000eeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaa33333333333333333030303030303030eeeeeeeeeeeeeeeeeeaaeeaaeeaaeeaa
  | 4, 2 => 0xffeeffeeffaaffaaffeeffeeffaaffaaffeeeeeeffeeeeeeffeeeeeeffeeeeeeaaaa8888aaaa88880000000000000000ccccccccccccccccccccccccc0c0c0c011111111111111115555555555555555fffafffafffafffafafafafafafafafafafaaaaafafaaaaaf0f00000f0f00000ccccccccccccccccffffccccffffcccc
  | 4, 3 => 0xf0f0f0f0f0f0f0f03030303030303030ffff8888ffff8888ffff8888ffff8888feeefeeefeeefeeefeeefeeefeeefeee00000000ffffffff0000fffffffffffffaaafaaafaaafaaaf000f000f000f00000005555000055550000555500005555f0f0f0f0f0f0f0f0fafafafafafafafafafa0000fafa0000aaaa0000aaaa0000
  | 4, 4 => 0x55555555555555555500550055005500fffcfffcf0f0f0f0fffcfffcf0f0f0f0ccddccddccddccddccddccddccddccdd332233223322332233223322332233225555000055550000000000000000000055555555550055005555555555005500faaaaaaafaaaaaaafaaaaaaafaaaaaaaaaaaffffffffffffaaaaffffffffffff
  | 4, 5 => 0xaaaaaaaaaaaaaaaa0000aaaa0000aaaaff55ff55ff55ff55000000000000000000333333003333330033333300333333fefeaaaafefeaaaafefeaaaafefeaaaaaaaa0000aaaa0000aa000000aa000000ff11ff11ff11ff11ff11ff11ff11ff11eaeaeaeaeaeaeaeac0c0c0c0c0c0c0c011551155115511551155115511551155
  | 4, 6 => 0xccccccccccccccccccccffffccccfffff0f0f0f0f0f0f0f00000f0f00000f0f0dddddddddddddddddddddddddddddddd00550055005500555555555555555555ccccccccccccccccfcfcfcfcfcfcfcfcff0fff0f0f0f0f0fff0fff0f0f0f0f0fffaaffaa00000000ff00ff0000000000ff00ff00cc00cc00ff00ff0000000000
  | 4, 7 => 0xffffffffcc00cc00ffffffffcc00cc000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00ff00f000ff00f000ff00f000ff00f0babababababababababababababababa03030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00ffaaffffffaaffffffaaffffffaafffffefef0f0fefef0f0fefef0f0fefef0f0
  | 4, 8 => 0xeeeeeeee00000000aaaaaaaa000000003333333333ff33ff3333333333ff33ffffaaffaaffaaffaaffaaffaaaaaaaaaafaeafaeafaeafaeafaeafaeafaeafaeaff00ff00aa00aa00ff00ff00aa00aa0000fa00fa00fa00fa00fa00fa00fa00faccccccccccccccccc8c8c8c8c8c8c8c8fffffcfc00000000fffffcfc00000000
  | 4, 9 => 0xaaaaffffaaaaffff0000000000000000c0c0c0c0c0c0c0c0000000000000000000ff00ff0fff0fff00ff00ff0fff0fff00000000ffffffff00000000ffff0000fafaaaaaf0f00000fafaaaaaf0f00000ffffeeee00000000ffffeeee00000000fafaf0f000000000fafaf0f000000000cececececececececececececececece
  | 4, 10 => 0xffff0000ffff0f0fffff0000ffff0f0fff000000ff00ff00ff000000ff00ff00eeeeeeeeeeeecccceeeeeeeeeeeeccccfafafafafafafafafafa0000fafa0000ffccffccffccffccff00ff00ff00ff00cc00cc00cc00cc000000000000000000f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2ffccffccff00ff00ff00ff00ff00ff00
  | 4, 11 => 0xaaaaaaaa00000000ffffffffffffffff05050505050505050f0f0f0f0f0f0f0feeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0aaaaaaaaaaaaaaaaaaffaaffaaffaaffffffaaaaffffaaaa0000000000000000eeee0000eeee00000000000000000000fffafffafff0fff0fffafffafff0fff000550055ffffffff00550055ffffffff
  | 4, 12 => 0xffeeffaaffeeffaaffeeffaaffeeffaaaaaa000000000000aaaa000000000000f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0ffaa0000ffaa00000000000000000000aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0affff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaa
  | 4, 13 => 0xf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0fcfcccccfcfcccccf0f00000f0f00000eeeeaaaacccc0000eeeeaaaacccc0000ccccccccccffccffccccccccccffccffeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaa00000000000000005555555555555555ffaaffaaff00ff00aaaaaaaa00000000ffff0000ffff0000ffff0000aaaa0000
  | 4, 14 => 0xff00ff00ff00f000ff00ff00ff00f000aaaa0000aaaa0000aaaa0000000000005555000055550000555500005555000000003333000033330000333300003333eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaa11111111111111111111111111111111aaaaaaaaaaaaaaaaffaaffaaffaaffaaffccffccff00ff00ffccffccff00ff00
  | 4, 15 => 0x555555005555550055555500555555fffffffff0f00000fffffffff0f00000fafafafafffffffffafafafaffffffffcccccccccccccccccc88cc88cc88cc88ccccccccccccccccc0c00000c0c0000055555555000000005555555500000000ffeeffeeffccffccffeeffeeffccffccffff0000ffff0000ffff0000f0f00000
  | 5, 0 => 0xfff00000fff00000ff000000ff000000cfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ff0f0c0c0f0f0c0c0f0f00000f0f000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a00aa00aa0000000000aa00aa00000000aaaa00aaaaaa00aaaaaa00aaaaaa00aaffffffffffffffffff00ff0000000000fcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0
  | 5, 1 => 0xcccccccc0000cccccccccccc0000cccc00000000ffffcccc00000000ffffccccfafafaaafafafaaafafafaaafafafaaaaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00fc00fc00ff00ff00fc00fc00ff00f000f000f000ff00f000f000f000cccccccccc00cc00cc00cc00cc00cc0000aa00aa00aa00aa0000000000000000
  | 5, 2 => 0xff55ff55ff55ff55ff00ff00ff00ff00aaaaaaaaaaaaaaaaffffaaaaffffaaaafcfcfcfcfcfcfcfcccccccccccccccccfafafafafafaaaaafafafafafafaaaaaffaaffaa00000000aaaaaaaa00000000ffff0000ffff0000ffff0000cccc0000f5f5f5f5f5f5f5f55555555555555555aaaaafafaaaaafafaaaaafafaaaaafaf
  | 5, 3 => 0xfafaeaeafafaeaeafafaeaeafafaeaeaeeeeeeeeee00ee00eeeeeeeeee00ee0000000000000000003333333333333333fafafafafafafafafafaaaaafafaaaaaeeaaeeaa00000000eeaaeeaa00000000ff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300eaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaa
  | 5, 4 => 0xeeaa0000eeaa0000eeaa0000eeaa0000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffeeffeeaaaaaaaaffeeffeeaaaaaaaafafafafaaaaaaaaaaaaaaaaaaaaaaaaaffffffaaffffffaaffffffaaffffffaa0000000000000000ffffffff00000000fafafafafafafafaeaeaeaeaeaeaeaeaaaaa8888aaaa8888aaaa0000aaaa0000
  | 5, 5 => 0xfafaf8f8fafaf8f8fafaf8f8fafaf8f8dddd0000dddd0000dddd0000dddd0000ffff3333ffff3333ffff3333ffff333333330000333300003333000033330000fff0ff00fff0ff00ff00ff00ff00ff00ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaffaaff00ffaaff0000000000000000008a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
  | 5, 6 => 0xeeeeeeeeeeeeeeeeffffffffffffffffffaaffaaff88ff88ffaaffaaff88ff88ffaaffaaffaa0000ffaaffaaffaa0000aaaaaaaa0000aaaaaaaaaaaa0000aaaaf0f0f0f0f0f0f0f0f0f0f000f0f0f000ccccccccc0c0c0c0c0c0c0c0c0c0c0c0aaaa0000aaaa0000ffffffffffffffff55555555555555554444444444444444
  | 5, 7 => 0xaaaaaaaaaaaaaaaa00aa00aa00aa00aafefefefefefefefefcfcfcfcfcfcfcfcfffffffffffffffff0f0f0f000000000ccccccccccccccccccffccffccffccffcccccccccccccccc00cc00cc00cc00ccccccccccccccccccc0c0c0c000000000ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00
  | 5, 8 => 0xf0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccfffff000fffff000fffff000fffff000
  | 5, 9 => 0x555555555555000055555555555500000a0a00000a0a00000a0a00000a0a0000fafafafafafafafafafafafaaaaaaaaa00000f0f00000f0f00000f0f00000f0ff0f0f000f0f0f000f0f00000f0f00000aaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffff00000000ffffffff0f0f0f000f0f0f000f0f0f000f0f0f00
  | 5, 10 => 0xffaaffaaffaaffaaffaaaaaaffaaaaaafff0f0f0f0f0f0f0fff0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0ffeeffeeffeeffeeffccffccffccffcc111111115555555511111111555555553f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3ffffffffff0f00000ffffffff0000000005050000050500000505000005050000
  | 5, 11 => 0xf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfc0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa00cccccc00cccccc00cccccc00ccccccf0f0f0f0f0f0f0f0c000c000c000c000ffaaffaaaaaaaaaa0000000000000000ffffffff33333333ffffffff3333333333333333000000003333333300000000aaaa0000ffffffffaaaa0000ffffffff
  | 5, 12 => 0x5500ff005500ff005500ff005500ffffffffccffffffcc0000000000000000ffffffffffffffffa0a0a0a0a0a0a0a0ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffaaffaaffaaffaafaaafaaafaaafaaaf0f0f000f0f0f0000000000000000000fffffffffffffffff000f000f000f000
  | 5, 13 => 0xf0f0f0f0f0f0f0f08080808080808080f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00fffffafffafffafffa000000000000000000ff00ff00ff00ffffffffffffffffffffffffffcccccccc0000000000000000ffffffffffff0000ffff0000ffff0000ff00ff00ff00ff00ff00000000000000
  | 5, 14 => 0x5050505000000000505050500000000fafafafaf8f8f8f8fafafafaf8f8f8f8ffaaff0000000000ffaaff0000000000ff00ffffff00ff00ff00ffffff00ff00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffff0000ffff0000ffaa0000ffaa00003333ffff3333ffff3333ffff3333ffffffffccccffff0000ffff0000ffff0000
  | 5, 15 => 0xfafafafa00000000f0f0f0f00000000000003333ffffffff00003333ffffffff005500550055005500ff00ff00ff00ffeeeeaaaa00000000eeeeaaaa0000000088aa88aa88aa88aa88aa88aa88aa88aaff00c000ff00c000ff00c000ff00c000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffffffffffffff000000000f0f0f0f
  | 6, 0 => 0xffaaffaaffaaff00ffaaffaaffaaff00aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00aaaaffffaaaaffffaaaaaaaaaaaaaaaa0055000000550000005500000055000000000000aaaaaaaa00000000aaaaaaaa00550055005500550000000000000000
  | 6, 1 => 0xeeeeeeeee0e0e0e0eeeeeeeee0e0e0e0cccccccccfcfcfcfcccccccccfcfcfcfffffffffc0c0c0c0ffffffffc0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0aaaa0000ffff0000aaaa0000ffff00000f0fffff0f0fffff0f0fffff0f0fffff00ff00ff00f000f000ff00ff00f000f0fffefffefffefffefffefffefffefffe
  | 6, 2 => 0xffaaff00ff00ff00ffaaff00ff00ff00000000ff000000ff000000ff000000ff00000000ffffffff0000000000000000dddddddd00000000dddddddd00000000ffaafaaaffaafaaaffaafaaaffaafaaaffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a00055005500550055fffffffffffffffffcfc0000fcfc0000fcfc0000fcfc0000
  | 6, 3 => 0xff00ff00ff00ff0000000000000000eeeeeeeeeeeeeeeeeeeecccceeeeccccffffcc00ffffcc000000000000000000ffffffffffffffffffaaffaaffaaffaafafaf0f0fafaf0f0aaaa0000aaaa0000ffeeffeeffeeffeeccccccccccccccccaaaaaaaafafafafaaaaaaaaafafafafa0c0ccccc0c0ccccc0c0ccccc0c0ccccc
  | 6, 4 => 0xaaaaaaaaffffffff0000000000000000eaeaeaeaeaeaeaea0000000000000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ffffffffffffffffeeeeeeeeeeeeeeeeff00ff00ff00ff00ff00ffffff00ffffffaa0000aaaa0000ffaa0000aaaa0000ffffffffffffffff00ff00ff00ff00ff
  | 6, 5 => 0xffaaffaaffaaffaaffaaffaa00000000ff00ff33ff00ff33ff00ff33ff00ff33fafafafafafafafafaf0faf0faf0faf0aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbeaeaeaea00000000eaeaeaea00000000ffffffffff00ff00ffffffff00000000ccccccccccccccccccccc0c0ccccc0c0eeeeeeeeeeeeeeeeecececececececec
  | 6, 6 => 0xffccccccffcccccc0000000000000000333333333f3f3f3f333333333f3f3f3f1515151515151515151515151515151555555555555555555555555500000000ff55ff00ff55ff00ff55ff00ff55ff00ffccccccffccccccccccccccccccccccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffff
  | 6, 7 => 0xeeee000000000000eeee00000000000055555555444444445555555544444444ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000aaaaa0a0aaaaa0a0aaaa0000aaaa0000fffffffffcfcfcfc0000000000000000ffffffffffffffffaaaa0000aaaa0000fafaaaaa00000000fafaaaaa00000000
  | 6, 8 => 0xffffffffffff0000ffffffffffffffaacc88ffaacc88ffaacc88ffaacc88f0f0f0f00000000000000000000000000000ffff0000ffff00ffffff00ffffffff00ff00ff00ff00ff00ff00ff0000005555000055550000ffff0000ffff0000ffffffffaaaa0000ffffffffaaaa0000ffffffffffffff000000000000000000
  | 6, 9 => 0xffffffffffffffff3333333333333333ddddccccddddccccddddccccddddcccceeeeaaaaeeeeaaaacccc0000cccc0000aaffaaffaaffaaffaaffaaffaaffaaff11111111ffffffff11111111fffffffffefefefefefefefeaaaaaaaaaaaaaaaaffaaffaaffaaaaaaffaaffaaffaaaaaafa00fa00fa00fa00fa00fa00fa00fa00
  | 6, 10 => 0xccccccccffffffffccccccccffffffffffffaa00ffffaa00ffffaa00ffffaa00ffeaffeaffeaffeaffeaffeaffeaffeafeaafeaafeaafeaafeaafeaafeaafeaa000000000000ffff000000000000ffffffffffffffffffffff00000000000000ffaa000000000000ffaa000000000000aaaa0000aaaa0000aaaaaaaaaaaaaaaa
  | 6, 11 => 0xfcccfcccfcccfcccfcccfcccfcccfccce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e000ff00ff0000000000ff00ff0000000000000000cccccccc00000000cccccccceecceecceecceecceecceecceecceeccccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffffffaaaaaaaa0000000000000000cccc000000000000cccc000000000000
  | 6, 12 => 0xcc00cc0000000000cc00cc000000000000000000000000000000ffff0000ffffffffffffeeeeeeeeffffffffeeeeeeee0000000000000000cccccccccccccccc0000aaaa0000aaaa0000aaaa0000aaaafffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000ffff0000ffff0000cccc0000cccc0000
  | 6, 13 => 0xf0f0f0f000000000f0f0f0f00000000000f000f000f000f000f000f000f000ff8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ff0fff0fff0fff0fff0fff0fff0fff0f00000000555555550000000055555555ffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0
  | 6, 14 => 0xffffffff00000000ffffffffffffffffff000000ff000000000000000000000000000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaaffffffffffff0000ffffffff00000000aaaa0000aaaa00000000000000000000ffffffffff000000ffffffffff000000ffffffffcccccccccccccccccccccccc
  | 6, 15 => 0xffff0000ff000000ffff0000ff000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc00f000f000f000f000f000f000f000f00cc000000cc000000cc000000cc00000000000000000000000f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffffffccccccccffffffff0000000044444444444444444444444444444444
  | 7, 0 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f000f000f000f0000000000000000000ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000
  | 7, 1 => 0xff00ff00ff00ff00cc00cc00cc00cc00fffff0f0ffff0000fffff0f0ffff0000ff88ff88ff88ff88ff88ff88ff88ff88ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cccc0000ffff0000cccc0000ccffccffccffccffccffccffccffccff
  | 7, 2 => 0xffffffffffffffffcccc0000cccc0000fff0fff000000000fff0fff000000000f0f0f0f0f0f00000f0f0f0f0f0f00000fffffcfcfffffcfcfffffcfcfffffcfcffffaaaa00000000ffffaaaa00000000ffff0f0fffff0f0fffff0f0fffff0f0fffffffffaaaaaaaaffffffff00000000ffffeeeeffffeeeeffffeeeeffffeeee
  | 7, 3 => 0x55005500550055005500550055005500ffccffccffccffccccccccccccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffaaaaffff0000ffffaaaaffff0000fffffffffffffffffafafafafafafafaffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfccccccc00cccccc00cccccc00cccccc00
  | 7, 4 => 0xffff0000000000000000000000000000ffffffff0000ffffffffffff0000ffffffffffffffffffffcc00cc00cc00cc00ffccff00ffccff00ffccff00ffccff00a0a0a0a0a0a0a0a00000000000000000ffffffffffffffffffccffccffccffcc50505050505050505050505050505050ffffffffffffff00ffffffffffffff00
  | 7, 5 => 0xffffffffffffffffffffffffffff0000c0c0c0c000000000c0c0c0c000000000c000c000c000c000c000c000c000c000fffffffffffffffffffff0f0fffff0f0ffff0000ffff0000aaaa0000aaaa0000ffffff00ff00ff00ffffff00ff00ff00ffffffffffffffffaa00aa00aa00aa00ffffffffffffffff8888888888888888
  | 7, 6 => 0xfc00fc00fc00fc00fc00fc00fc00fc00ff00ff00ff000000ff00ff00ff000000cccccccc0000000000000000000000000fff0fff0fff0fff0fff0fff0fff0fff00000000f0f0f0f000000000f0f0f0f0ffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc02004004
  | 5, 0, 0 => 0xc02004100894020842007c06500c0207816055402074100700650081b0401a0194030080106418500c0205c160354030080101015500c020041404d41200c0200411500c010400f015403008010380d500c020040c02d40300801028055024010200701940300801014045
  | 5, 0, 1 => 0xc0103c16055403008010d811500c0200435055403008010b80d500c0200410015403008010d00650cc03008010154020c83104006500c0200430045403008010bc2e500c2d0b00c019402004100ac05500c2a0a40c0194030a02706406500c020041609940309410090235
  | 5, 0, 2 => 0xc02004160554030c41001c3c500c020401e0154031180104045511003008010314030080110c3c50081d08042019402104010403c5008210401a0194030040f0440d500c40004100fd403008010f80d500c3d004100f143b00c0200416500c020043a04543900438030375
  | 6, 0, 0 => 0xc020042c0300615dc0000c020040c0440d600003008560040c01980000c02004550280660005414c1003024121800008520041010806600003008011440a01980000801040500ac0660000313c01040240f18001384d0044a03006600003008010404c0f1800008010e00c12c066000020044a0302b01980000c02004490440d600003008170304805980000c0200447030066
  | 6, 0, 1 => 0x3008011980c01980000c0200410194646000030040c03c1618d80000c590080110c06600003008011880c01980000c020042016806600002184010400c01980000c600045f030066000030a8010800c01980000c020040c178066000031742c0305c0198000e40116c2f090066000540041016824121800164021040104006600003008101602401980000c0214c20030066
  | 6, 0, 2 => 0x21c0010800c0198001b402104010400c600003008011bc1901980000c02004100306e60000300801080680198001b4030080106416600003008011b00c0dd8001ac020040c1a848600003008010803601980000c021a4101a00660004e134010401901980000801040190ac06600002104010300605980000c590041001c06600002004100906701980000c020040c038066
  | 6, 0, 3 => 0x214c78030241218001b403008170400c6000031c8010404503580000c021dc0101816600009008010800c01980000c5d1d81003006600003008310404c0f180000c010941009045600003008011d41001980000c020800c0780660006d00c020044303180000c02004101d006600003008170300605980000c0200410030736000390045b030240dd80000c721c410030066
  | 6, 0, 4 => 0x3008012180801980000c590041021406600003008012100c01980000c0220c1003082600003008010580d20580000c02004200e80660006d00c021dc0104180000c020041009005600003008800300a0198001b403008011fc0c600003008010407e0358000087d00410030066000030081e0580d1f180000c02030241ec06600009008011e80c0198001b403008011e40c6
  | 6, 0, 5 => 0x3008010800c1cd80024403008010347c60000316401040070f1803008010b00c018907000021041023c0c01980023802004790304860008e008170400c1218000088d230010400660008b00c020041003580000c020041618c0d600003200100300f019800008012281006406600003008012240c01980000c590c41001c0660000222010030240198000088700410030066
  | 6, 0, 6 => 0x300801264361f180000c590040801c06600002004101542b019800008010302b0586360006d00c020042003180000c01260100900d6000970040c0904505980000c020041025806600003008012540c01980000c020049403006600003008010400601580000c0224c0104006600003008010204c0f180015001030241201660000300801030921f180000c02004300587c6
  | 6, 0, 7 => 0x3008011bc0c28980000c020046f0903c60008e008010800c12180000c02004102840660000300410090a00198000cc02004381a006600003008100789003580000c0227c20030066000022280c0909e05980000c020040c274066000030042003c0603580000c0200410018156000020048a2700c019800008210401f124066000030e40126c2f01980000c020040c268636
  | 6, 0, 8 => 0x300801040aa0358002a4030080103090600003008010405001980000c020040c26463600003008a80040c0dd80000c400400c0780660000900801040a701980000c0220c100649e600003100a609c0c01980000c020041029415600003008010300a1918002900300801030066000030e40126c0c0dd8000cc020e00c0780660000300810030a301980000c40004101a0066
  | 6, 0, 9 => 0x3008011a00604580000c02004202d406600002200100302b01980000c020640a07806600003008012d00c01980000cb30041003006600003004100300f1918002c802004102c4066000032c0010800c11580000c010400c090af600003004ae04019019800004200300f0ac066000030080110c0c0b980000c01030ad03c066000032b0ab0402401980000c02004201140d6
  | 6, 0, 10 => 0x300801040c10f1800300022fc0c0900660000225c012f80c01980000c02004100f01560000300801040bd01980000c100641e03c066000030080c0780604580000c012f01003006600003008010400c0b9800008530302412016600003008012ecba01980000821040b1030066000032b001040b901980000c02004b803037600003008012dc0c01980000c02004b60180d6
  | 6, 0, 11 => 0x6d0cc020043803180000c3900420030066000330080116c1901980000870040cb1240660000300801030ca05980000801030b60ac0660000300801030c901980000c400040c018166000c8008010401a0198000cc020040c31c06600003008c6004100198003140300801030066000023105b030240dd80000cc3004c203006600003008012c40c0b98000089700420030066
  | 6, 0, 12 => 0x33008013480c01980000c02004360587c60000300801040b10f180000c020c41006406600003008860401e01980000c02004d103037600003008010406403580000c02340010580d6000030080108042019800008010802b0180d600003008cf0400c091800008013380c09006600003008012b40603580000ccd174100640660000300410030cc01980000c02004190d4066
  | 6, 0, 13 => 0x3008db0301e019800008770c801040066000030085600468019800104010400c03c066000030e4c426c0c01980000c0205c0c02806600003008013680c18d80000c02004103641560000300801040190f180036003008010800660000300801040d701980000c0200410018d660006d00c020041902980000c0200410018d56000020740c090d405980000c02004d3090066
  | 6, 0, 14 => 0x6d00ce00080104180000c011e40c03c066000030080137c0605980000c02004200bc06600003008560301e01980000c020049b040056000030049b0300f0dd80037803008010400c600003008101301e0f180000801030ad0ac06600003004430300f0198001b403004100640f60006d00c020040c04580000c5900410374066000023708a0400c0198000083200410030066
  | 6, 0, 15 => 0x32b8102d42427980000c020040c018e86000030080139c1901980000c0200410030a260000200410030e6019800164090041001c06600003008012180605980000003008010400550000300801040e5019800008100641e0ac066000031dc010400f01980000ce40040c018166000e3008010400c09180000c020040c05863600003008013880c24180000c0238420030066
  | 6, 1, 0 => 0x300801030ef01980000841004103b806600003008013b40c01980000c020040c2d8486000030088c0042001980000c02004790180d600003008170400603580300801040420189070000300801030ec04580000c02004eb04006600003008013a89003580000c72004e903006600003200ae0400c01980000c020044c0f0166000c00081d0401901980000cc30045f064066
  | 6, 1, 1 => 0x2004790302b0198000080126c0c0ac37600003008013d41603580000c5d0b00c3d006600002004430302b01980000c02004192680660006d00801040190ad80000c023cc103c8066000032b0010400701980000410030243c406600003370ae0400c01980013401030243c0166000030040f0580d1f180000c590040701816600003008011b01603580000c0208420030066
  | 6, 1, 2 => 0x3008103041e0198003f4010302412016600003008fc0040c01980025c01040fb090456000fa008f90302401980000c02004200180d600c0200410030063e1c001b403008200301e6000021dc010402b019800008f70302412016600003008102581e01980000cc6100010400660003300c020040c19180000c020047806406600002004103d82b01980000c0200419058156
  | 6, 1, 3 => 0x3009030041001980000c020050240464600003008010400c19180000c02004104003c600003008010401103580000c02004103fc06600002004200302b01980000c400040c02806600003008101401e01980000c021280c0780660000300801080a503580000c020041001c3c600003008010901605580000c0214c100640660000300801268fe03580000c020040a2400d6
  | 6, 1, 4 => 0x30040c03c0604580043403008010580d600003008010310c0458000090b0041003006600003004190280f01980000c020049b0dd0a60010900c020049b03180000c020042442006600003008010181605580000c0229827064066000030080141c100f18001b40300801040966000030050603024019800414010400c09006600033004380300f01980000c0200410031046
  | 6, 1, 5 => 0x30080110c0c01980000c0200515030066000032b0010404c1158000cc024500103006600002104010400c01980000c023402c03006600003008012180a0198000480300801080066000030080144c0c01980000c020041044806600003009110040c0198001b403008010405060006d00c020044a03180000c0200510030066000030090f0400c01980000c020040c438376
  | 6, 1, 6 => 0x3008014780c09180000c0200410474066000033342d0400c01980000c02004100911c600003008690400646d800008010640a0ac06600003008010403c18d80000c020051a03016600002464102c40c01980002402004101540660000300801460240198003146d00c020040c60000245c010401f01980000c020044c0283c600003008010411603580000801228240580d6
  | 6, 1, 7 => 0x225c01040190198004900300801030066000030080104123019800228ae0400c0909e600003008010580d1f1800009220741003006600003008011540605980000c021dc3104006600003008100302448580000c5900801058636000d81b4030080108180000c020400c480066000020040c0ac06045800244030080103063600003008010800646d80000c9f17c0c47c066
  | 6, 1, 8 => 0x3008010304804580000c020400c07864600003008013040a01980000c020040c2412a600003008200780603580000c02004200303c600003008014a40c0dd80000c02004e703006600003009280400c01980000c02004960280660000000c020041605540000c020c42003006600003008010301649d80000c100302449806600003008012d86801980000c02005250580d6
  | 6, 1, 9 => 0x30092e0040c019803008010400c0192d700003008014052c1f180000c020052b0580d6
  | 7, 0, 0 => 0x20046f030240ac06700003004104d80c03c06700c020045d040b103006800003008014c8241a016700003008010406801881700003008014d4100640670008e150010400c0904870006d00c02004100310e700003009340041003006700003009330053203016700003008010413103006700003004102c40c03c0670001200c0200410090457000030080110c4c03006700003009300040c09006700003008010400c4bc067
  | 7, 0, 1 => 0x30040c1a80f01816700003008010413f0900670013e00c020040c0901670013d008010401f3d00670000000c02158010300660006d00c024f00103024700003008010800c4ec0670000300801030490181170000300933004100d8067000030081016824078067000030053a0400c03c067000030080103139018167000034e010030244dc06700003004ae0404c03006700003008103d01e0180d70000000c02004101303c6
  | 7, 0, 2 => 0x20048a040240180d70000351c5d0400c0900670000300801041460900670006d00c020040c26824700145008010e0100300670000300801030245100670006d00c010400c3d00f700003008010400c50c0670000333402004100640670000300933004101a006700003009330400c5080670000300883030240289e7000030084c0300a078067000030081003141078067000030080c079400181670008e00c0200420030067
  | 7, 0, 3 => 0x3008010400c53c06700003008010400c53806700003009320302407816700003008100301e01881700003008010404c0314d700003004101306803c06700003008010800c02806700003008010300a0187c7000030094c004101a006700003008010302452c06700003008010900a0191b700003008015280c09016700003008010314901816700003004100640c03c067000d81b403008010404c700003008010400c520067
  | 7, 0, 4 => 0x3008010400c09037700003008a64cc2703006700003008100903607806700003008015641003006700002005580400c0ac0670000300801040680186370006d00c02004100313970000355c010302401956700003008100301e55406700003008010b00c1240670006d00c02550010400c700003009330041054c06700003008010400c01952700003008010304926406700003008010402454406700002004105400c0ac067
  | 7, 0, 5 => 0x3008100906807806700003008010e0101a006700003008015801003006700003004ae030240280670015f008010400c0900670000300801080a703006700003008014084c40406700003009330400c07806700002148010400c0ac06700003008010404c030067000030095e0041003006700003574015701003006700002004100315b0ac06700003008010315a0181670006d00c020400c07940700003008a609c241a0067
  | 7, 0, 6 => 0x3008015a04c030067000a900c020040c3d0067000030094c0400c07806700003008010400c59c0670000300966004101a006700002004103d0680ac067000330080116c2f0900670006d00c02004100314970000300801041650180d70006d00c020047803024700003008010401929406700003008010416403006700003008011e00c58c06700003008010416203006700003008010400c019617000030080104027064067
  | 7, 0, 7 => 0x2004101316e0ac06700003008010400c5b406700003008564cc0103006700003008010302401804700003008011b010030067000032c0010400c5b04570000900801040241a0067000030080126d6b03006700003008010416a0900670000300801041001140d70000000c590041001c06600009009330041003006700003008010400c5a40670000320c100302403c9e700002148010400c07c067000030404c0301e03c067
  | 7, 0, 8 => 0x3008010200c3d006700003004100300f0187c700003004241a00a03c0670017400c020041009006700003009730041003006700003004100900f0191b70000300801040685c806700003008100301e0186370000200410031710ac067000034cc010300a03c06700003008010400c4b07c7000d81b403008010900a700003008010304805881700003008015c00c0900670000000801040190ac066000030096f00410030067
  | 7, 0, 9 => 0x3008380400c0780670000300801040245ec0670000300801040240197a7000030088c004100187c70000300801041790900670000300801040303d00670004e134010400c5d406700003008dc0042003006700003008010400c5e006700003008015dc4c0300670006d00c02004100315a7000030080126c0c01816700003004101300f5d80670000200410031750ac0670000300801040190189e700003004200400c03c067
  | 7, 0, 10 => 0x3008010302402806700003004104e40f0180d700003009660400c078067000020400c3d01e0ac06700003008010906812016700003008530400c12406700003009330040c1201670000300801344100180d700003008010300a01925700002004105fc240ac0670000000c02004201a00660000300801041400180d700003008015680a0180d700003008010400c5f806700003008010417d09006700003004100317c03c067
  | 7, 0, 11 => 0x6d00c020042c0302470006d00c020049b0400c700003008010400c614067000030081d040420900670006d00c020040c09099700003030240281e03c06700003008014681003006700003008016100c0280670000300983004100180d70000260801040240180d70009100c020053203024700003008016041003006700003008210400c0187c700009008100302407806700003008010401932c0670000300801041800900d7
  | 7, 0, 12 => 0x3164020044c028067000030098e0400c0900670000300801040500180d70000000c020800c078066000030098d20c10030067000030098c00410030067000d81b403004100900f7000c000c0200410064067000030080126c0a0180d700003008010418b030067000030080162989040067000024cd880041003006700003008010318702806700003008010400c43125700003009860041003006700003008010405a124067
  | 7, 0, 13 => 0x300801041950300670000330c0117c0c3d00670000300801031940181670008e008011e00c090487000330080116c4c030067000d864c6d00c020041070000300801031920280670000300991040cb090067000030080103024058637000330080116c0c09037700003640010400703006700003008012195c040067000d800c02004100900d7000030080c0901e1201670000300801040fe0180d70000363c01040240180d7
  | 7, 0, 14 => 0x30080141c1019406700003005024042403c06700003008016640c090067000030089f0400c56806700003004100302403c06700003008010402466006700003008012181003006700003008830041003125700003009970041003006700003008014c80c12416700003008010400c01996700003004100300f01925700003008011a0060587c700003008ab040240180d700003004105680f0180d7000030085303024018167
  | 7, 0, 15 => 0x300801040491a00670000225c010400c5b006700003005680302403c06700003008011682401816700003008010419d67006700003005840400c03c0670008e008010400c568487000033345d0404c0300670019300c0200410030067000c00081d0400c3d006700003008013d0060580d70000300801040490d8067000030099b00410030067000030088c00410090067000031c8010400c01845700003008830400c6689e7
  | 7, 1, 0 => 0x21c0010400c124067000030080c078060587c7000030049b0400f0180d70006d00c0214c100302470000300801041360180d700003008210400c09006700003008530400c58c067000030080103141018167000a9360030080109006700003009a10302468006700003008010802903006700003008010406867c0670000300801040b10180d700003008a60040c0903770000300801570101a0067000030080167810030067
  | 7, 1, 1 => 0x1a600c020049b03006700003008310404c03006700003004100319203c06700003150010400c3d006700003008011a8060580d700003008010804c0300670000300801031a5028067000030089f26c1003006700003008100302469006700003008010302468c06700003005770302403c06700003008010401907806700003008010400c68806700003164010404c03c0670001200801040240ac0670006d00c02004101a07c7
  | 7, 1, 2 => 0x3009ad0404c32c06700003008a609c0c1240670000300801041ac3d00670006d00c02004103d00d700003008010400c6ac0670000300801041aa09006700003164020041001863700003008dc0741003006700002004d10400c0ac06700003008010400c6a40670000300801030060588170000300801040243c00d70000200410031400ac067000020040c5680a0ac067001a800c0200410064067000030041069c245d8067
  | 7, 1, 3 => 0x3008100301e67c067000036c8010400c09045700003008010903601816700003008016c41003006700003009b00400c090067001af008010400c0900670000300801040246b80d7000030095c0400c0780670000300810030490780670000300801040a53f80d70000300801040190180d70006d00c02004101682470000300801040b90180d70008e0080126c10030487000010400c4e40f0ac06700003008010405a58c067
  | 7, 1, 4 => 0x3008010400c019b6700009008010400c1240670000300801030246d40670000364001030f402806700003008016d00c09006700c02004101300c01823800003008010400c2d80670000300801030061f12a70006d00c020400c0787c7000030080109068018167000033345d0302402806700003008010400c6cc06700003009330040c0181670000260c010400c0ac0670006d00c020044c0300a70006d00c0200410031417
  | 7, 1, 5 => 0x3009bf0040c028067000030084d0042003006700003008010401901c0670000300810030246f806700003008016f40c02806700003008010415a1140d70000200410030fe0ac06700003008010400c091bc700003008010404c0303c70006d00c0200410030817000030044c0300f01816700003008010400646dbb70000333410030246e8067000c00081d0404209006700003008016e41003006700003008016e0246dc067
  | 7, 1, 6 => 0x13e23802004100302470000300883040242780d70000300801041c103006700003008101301e0180d7000010400c5680f0ac0670000300801040fb0187c7000330045b0302403c0670008b00c020041003006700003008310302402806700003008010400c6680670000300801030060586370000300410031a503c06700003009ad00410064067000032b0010400c090457000030085d040420900670000300801041c0030067
  | 7, 1, 7 => 0x13d00c02004200300670013d008010404c07c067001c500c02004100302470003300c390049b03006700003008010400c019c470006d00c0200410090687000030080c0901e01816700003008010e00c01816700003008014a4101a00670000300801030240f00470000300801041631a0067000030080170c100300670006d00c024cc010400c7000030080103049120167000030080104024708067000030080117c2f090067
  | 7, 1, 8 => 0x300801720100300670000300801040b55680670006d00c010404c0300f70006d00c02530010400c700003008010400c31c06700003009660040c018167000020040c3d02b0181670008e008530400c09048700003009c70400c0900670000300801080100180d700003008c40400c0187c70000300801040060347c70000371802004200300670009100c020040c0187c70000300801040490e806700003009330040a0180d7
  | 7, 1, 9 => 0x300801628100300670000200589040240ac06700002004104d80c0ac0670006d00c02004100306370003300c022a001030067000030080104100019ce7000033348c1741009006700002004102c40c0ac06700003008017341003006700003730010400c0900670000300801031cb018167000090080103024018167000030080126c101140d70000300801041ca03006700003009c90404c03006700003008210400c694067
  | 7, 1, 10 => 0x30093c0040c3d006700003009290400c0780670008e008010405a090487000030080174c10030067000032c00126c1003045700003004106f40c03c06700003008100316307806700003008010302474806700003009d10400c09006700003004ae040240180d70000300801030240283c700003009d0004100180d70006d00c0229827030247001cf008010400c0900670000126c100300f0ac06700003164010413b0187c7
  | 7, 1, 11 => 0x30088c0c41009006700003008010309a3d00670006d00c02598010400c70006d008010400c3d02b700003008240281e0180d70000275c010400c0ac067000030c4100302403c067000037580117c0c09006700003004200302403c067000020040c1a82b018167000030080104019050067001d500c020041003024700003008010400c019d470000300801030240192a70006d00c020400c0901e70006d00c02004380400c7
  | 7, 1, 12 => 0x200410130680ac067000034cc010400f0180d700003008011bd3603006700d47008010302401816800003005df0302477806700009008010400c77406700003008720040c0280670013d0080107c2402806700003008010300a77006700003009db0400c09006700003008017680c0280670006d0240200410030247000036b41032c2403c06700003009d90400c0780670000300801041d8030067000031640104007030067
  | 7, 1, 13 => 0x30089f040241a00670000300801040687900670000000c0200410258066000030080117c0c090377001e300c0200410030067000030093327c100300670000300801031e202806700003008dc1741003006700003008017840c0900670006d00c01030240280f70000300801040fb090067000030098d004100300670000300801030497800670008e008010400c120817000a900c020044c0300670000300801080491a0067
  | 7, 1, 14 => 0x3008c40400c0900670008e00933004100304870000300801040240180d700003008015a0fb09006700003008010404c0c00670009100c020040c090067000030080179c100300670000300801030ea438067000001b403008010800c600003008010204c0300670000300801040d9064067001931b403008010300a700003008010800c1a00670000300801040064940d70000300801041e60900d70000300801041e51a0067
  | 7, 1, 15 => 0xa91b403008010315a700003008013481003006700003008010305c02806700003008010400c7bc06700003004980400c090067001ee00c0200410030067000a900c02005ed03024700003008011e00c3d006700003009ec004100300670000300801041eb0900670008e00801040241a0487001ea00c02004100300670000300801040a50347c700003004100302403c3c700003009e90400c0187c70000300801041e8030067
  | 7, 2, 0 => 0x3009f50041003006700003008010400c019f4700003008010400c01927700003008010400c7cc06700003008010400c2b406700003009f20041003006700003334023401003006700003164010413b0900670000300801041f10900d70000225c010400c56806700003008107c00c07806700003040240780f0180d70003300c02004b8030067000030082003049078067000020404c0301e0ac0670000300801610100180d7
  | 7, 2, 1 => 0x8e00810030240784870000300410064f403c06700003008010304901816700003008017e81003006700003008010400c7e406700003008015dc240180d70004e134010400c0187c700003009f8004100300670000300801030247dc06700002004100902b0191b77d802134010400c0900680013d0041007c2403c0670000300410031dc03c067000024cc010300a0ac06700003009331c41003006700003008010312b028067
  | 7, 2, 2 => 0x225c0126c100300670019300c0200410031fd7000012b810030240ac0670013d008210401f09006700003008010c02402806700003009330408f0300670006d00c020040c0587c7000037f0010400c090067001931b403004100300f7001a8008100304907806700003008010800c4300670000300801040680189070000000c020041001815600003005fb0400c09045700009008010400c79406700003008010319f018167
  | 7, 2, 3 => 0x300801042020bc06700003008101a19c07806700003008010b00c3d00670000300801804100900670003300c020049b0bc06700002030240281e0ac067000020041d040b10300670000330c0117c0c47c06700003008011bc0c0187c700003008d0040270300670000330c0117c4c0300670000300a000040c028067000030e4010400c56806700003009190404c03006700003009ad040247fc0670000300801030247f8067
  | 7, 2, 4 => 0x133004100300f0ac0670000000c020041030406600003008170041003006700003004100312b03c0670000300801042040300670000300801040303d4067000c00081d0404c030067000d81b402004100902b70000300801130060580d70006d00c02004100319f70000300801040a50900d70006d00c020055c0400c70006d00c020041003049700003009e90400c090067000030088300420030067000030080104203090067
  | 7, 2, 5 => 0x30080104024824067000030e40126c1003006700033008c416c0c090067000330080116c240180d70000300801041a50180d700003008010420803006700003009e95a00c090067000030082809c0c090067000032c001040241a0457002071b403008010400c70000300933042061a006700003008d00400c0189e7000a900c010302403c06700001040241a00f0ac06700003008011240a0180d70000300a0500410030067
  | 7, 2, 6 => 0x6d00e100080104024700003008010420f0900670004e134010400c09006700003004100c02403c06700003008010420e09006700003008018344c0300670000300810030248309e700003004080302403c0670000300933004102d406700003008010400c0920b70000300801030242d8067000a964c030080103006700003008010420a03006700003008010404256806700003008010306a26406700002004105682b0180d7
  | 7, 2, 7 => 0x3008014a40c0181670000364001040f40180d700010030240780f0ac0670000200568030240ac06700003008010400c0f2157000030080103163018167000030080104214090067000033345d040240180d70000300801042130180d700003008018481003006700002005840400c0ac06700003008010421103006700003008010319c02806700003008a8004100300670006d00c02004101300d700003800010400c03c067
  | 7, 2, 8 => 0x200577030240ac0670000000c02004101400660000300801041bd0180d700003008011bc0c0900670006d00c02006190302470000000c020044a03006600059008010404c0ac06700003008010400c860067000030080126c10108067000c00081d030240280670000300a170041003006700003008a63100c0900670000300a162300104006700003008530400c3d006700003008013a40c0900670006d00c020040c090167
  | 7, 2, 9 => 0x3008018841003006700003008010400c88006700003164020042003006700003008010302487c067000038780200410130067000030080187410030067000030089f0400c1240670000300831040240180d70000200410030248700670000300801080240180d7000d800c02004105680670000200410031920ac06700003008010421b0300670003300c020049b03037700003008102d4240780670000300410030f4868067
  | 7, 2, 10 => 0x3008010800c01845700003008010400c8a406700003150010302402806700003008010400c8a006700003008010400c89c0670008e008010400c1244870000300a260040c09006700003008d0004101a00670006d00c02005290400c700003008010422503006700003008010406889006700003008010400c01a2370006d00c020041003163700003008010400c88806700003008010400c018aa700003008010405a3d0067
  | 7, 2, 11 => 0x30041001c0c03c06700003004100300f8bc06700003008010400c01a2e700003008014c80c3d01670000220c8a0400c0909e70000300801040248b406700003008018b01003006700003004ae0400c8ac06700003004100319c03c0670006d00c02004240280d70000300801031000280670000300801031dc0192a70003300c02004d10300670000300a2a0041003006700003008010800c2b40670000355c0117c0c090067
  | 7, 2, 12 => 0x3008010400c8d0067000030089f03024018167000020048a0400c0187c70000300852004100300670006d00c02006330402470000225d33004100300670000300a320040c09006700003008012e0100300670000300883004240580d7000020040c1240a0ac0670000300801040240f00d700003008018c4100300670000300a30040240180d7000c0074100302403c067000a91b403009330040c7000030042403c060580d7
  | 7, 2, 13 => 0x300801404248ec0670000300a3a0400c0900670000300a3900410030067000030093c0044c0300670008e008010302412016700003008018e01003006700003004100316c03c0670000300801040f41a006700003008010941009006700003008010402f5680670000300801042370900670000300801030248d806700003008018d40c02806700003008d00400c0780670000300801031e50181670000200410031a50ac067
  | 7, 2, 14 => 0x6d00c010402403c0d700003004100310003c067000030080141c0c0280670000300801030248f806700003008010400c5c40670006d00c020042003049700003008011300c2680670006d008010404c0302b70000300810030248f406700001228ae0400c0900670000000c02004100640660000300872004100180d70000300801041dc0180d700003008010423c1a006700003008014c80c1a81670000300801041da0180d7
  | 7, 2, 15 => 0x30080191010030067000030093390c1003006700003008a609c0c3d0067001931b403008010400d700003008010400c908067000030e401040241a00670006d00c0227c100302470000316401041da4ec0670000300801042410900670000225c10030240780670000300801040491140d700240008010400c0900670019000410030f40ac067000a91b4030080c0901e70006d00c02004107c00c70023f008010401f090067
  | 7, 3, 0 => 0x20c410030240ac0670000300801030062401670024a008010404c0300670000200420030240ac06700003008019241003006700003008010405c0180d7000032c0010400c12445700003008010300a4380670000300801042480300670000300801042470180d7000030080104024918067000010400c1240f0ac0670000300a45004100300670000300801030242b406700003008011a19c01816700003008010417f090067
  | 7, 3, 1 => 0x3008011e04c030067000030080195010030067000026b41032c240ac0670000300a530402401a5270000300801944101a006700009008010400c3d006700003008010400c0906470000300a50040240180d700003008010400c01a4f700003008014082401a4e70003300c02005890900670000313401570100300670000300810030249340670000200410030249300670006d6a00200410030497000030080192c10030067
  | 7, 3, 2 => 0x3008010400c96006700003005070400c03c0670006d00c02004101a19c70006d00801030240282b700003008100306a078067000a900c02004240180d7000030040c3d00a03c0670000395c010400c0900670000295810030240ac067000030080104019018167000030093300410108067000024cc010402b0180d7000020048a0400c09006700003008010412b0180d70000300801042550300670000300801040b5124067
  | 7, 3, 3 => 0x200410030240ac3c70025f1b403008010400c7000030081056868078067000010302403c2b0181670000300801020240180d700003008010400c97806700003008010425d03006700003008c417c0c09006700003008010400c01815700003008010400c56837700003008010400c97006700003008010402496c0d700003009330041006406700003008010400c01a5a70000300801090450580d70000300a5900410030067
  | 7, 3, 4 => 0x3008019941003006700003008101082407806700002040240782b0180d700003008010400c01a64700003008010400c594067000030080103263028067000c00085200410030067000020048a5dc0c090067000030080c0281e50006700003004100310e03c0670026200410030249840670000300a00004100180d7000032c00103024114167000030080104260030067000030093303206018167000030080103139028067
  | 7, 3, 5 => 0x3008010310c2647c70000200410064f40ac067000039a0010400c090067000030040c2682403c0670006d004100302403c2b70000300801040c103006700003008011300c264067000021c8010400c0ac0670000300810064240780670000300a67004100300670000300801040a71a0067000d800c024cc0104006700002004107680c0ac0670000300801042661a0067000034f0010302403c067000030080103149028067
  | 7, 3, 6 => 0x300801625010900670006d00c02004102d4247000a91b4030080103049700003008010426e09006700003008010426d0300670000300801344100300670003300c020042003006700003008010315a028067000030080116c0c09037700003008010426c09006700003008010402f50406700003640015701003006700003008010426b0180d700003008010400c9a87c70006d00c024cc1003206700003008010400c9a4067
  | 7, 3, 7 => 0x30081003272078067002072a46d00c020040c70000300a71004100300670000300a70040cb09006700003009830041003006700002608010400c09006700003008010419c0180d7000d800c0204024078067000030400c0794003c06700003009330066f03006700003008100326607806700002004100305c0ac06700003008dc004101a00670000330c0117c240180d700003009660400c67c0670013d008011bc1f090067
  | 7, 3, 8 => 0x3150010400c9d80670000300801042751a00670000300933004100bc067000a900801030240ac067000030080126c0c028067000c00081d040240180d700003008010800c03c067001a8008520041003006700003004100314903c06700003004104ec249d006700003008010400c0186470000300a00004103b806700003004780302403c06700003008010427303006700003008f70302401816700003008d00040c018167
  | 7, 3, 9 => 0x27e134010400c0900670000225c0103024018167000030088c00410568067000020067d0400c0ac06700003008010427c09006700003008ab0400c0900670000200408030240ac06700003004100315a03c06700003008010427b09006700003008010427a1a006700003008dc0400c0780670000300a790041003006700003008530404c030067000039e0010400c0900670000300a770400c0900670000363c010400c090067
  | 7, 3, 10 => 0x300801a14240180d700003008010400ca1006700003008010800c07c06700003008100327507806700003008100301ea0c06700003008010400c5043770000300801030f401816700003008100328207806700003008010404c1680670000300801041000180d70000300801a04100900d700002800010400c0ac0670006d00c02340010400c70000300801a000c09006700003008010400c9fc06700003008010800c0ac067
  | 7, 3, 11 => 0x6d008970041003024700003008010800c40406700003008014e810030067000030080104289090067000030042c0302403c067000030049b0400c03c06700003008010406850c06700003008100301e01a887000030040c0909903c06700002004101242b0180d700c02006870302401816800003008830400c2787c70000300a59004200300670000300801040b10300670000300801a180c09006700003008100bc24078067
  | 7, 3, 12 => 0x300410a3c2403c0670004e00c02004100640670003300c023109b0300670003300c020049b0180d700003008011a00a0187c7000020041003024a380670000213401030241201670000300801a342c0300670006d00c0200410a300c70000300801042350180d7000030e4010302401816700003008014c84c0301670000300853030240280670000300a8b0400c0900670000300801031940280670000300a8a0400c090067
  | 7, 3, 13 => 0x3164020041029c067000020041001c0c0ac06700003008010400ca4c06700003008010410c1a07c700003a48010400c090067000030080116824028067000030093304068078067000030080141c100180d700003008013d00a0180d7000030080104019030067000030082126c1003006700003008010400c2e406700003009330041003037700003008010329101816700003008010400ca4006700003008010404c0d8067
  | 7, 3, 14 => 0x3004100319403c06700003008010300a01881700003008a609c4c030067000d81b403008010407c70006d00e96008010400c700003008010410e0180d70000316402004109c80670000000c020040c05863600003008011b0101a00670000300801a542401a4e70000333583174100300670006d00c02004100306a7000032b00200410400067000030080c0281e0187c70000300801108240181670000300801a5010030067
  | 7, 3, 15 => 0x3008100311f07806700002104010400c090067000030093c004240180d70000300a9a04024a6406700003008830400c0909e700003008101300c07806700002004100316c0ac0670000300801040190680670006d00c0200410568687000030080126c68018167000030080c5681e01816700003004101a00f0187c70000300810030240783770000314c100302403c0670000300801042980300670000300a9700410030067
  | 7, 4, 0 => 0x300801042a00180d70000300801409010187c700003008010404c5d80670000300801090680280670000300801a7c1003006700003008010429e0300670000300801268240180d70006d00801040240ac0d70000200410031000ac067000030080104024a740d700003004103d00f0180d70000300801a716803006700003008100310c0787c700003008010429b0300670005400410030240ac067000030080109036028067
  | 7, 4, 1 => 0x20048a0400c4ac067000030400c0780f0187c700003008015a00c0187c70000300801042a1030067000030080110c0c090067000030044c0300a03c06700003008010742003006700003004100314103c067000030094c0040c028067000030088c040cb0900670006d00c0200410064247000030080129c0c01816700003008010400c5f0067000030080103266018167000030089f0400c3d0067000030086c0400c078067
  | 7, 4, 2 => 0x3005320302403c16700003004100300f01881700003a8c720041003006700002004108d40c0ac06700003a88020040c0901670000300801040f51a00670000330c012e05f03006700003008011e40c01848700003008014081006406700003008170400c018487000030080126c0c09037700003009d0004100300670000300801041390180d700003008835dc0c0909e700003008010315a0192a70006d00c020400c5681e7
  | 7, 4, 3 => 0x20040c3d00a0ac0670000300801040fb568067000c00081d0400c56c06700003008010400c01aa970006d00c020041003266700003004100903603c06700003008dc0040c0181670000300801040160347c70000300801032a802806700003008011e0240180d70000300801042a703006700003008010e00c028067000030080126ea603006700003008015dc0c0187c70000300aa5004100300670000300801032a4018167
  | 7, 4, 4 => 0x19300c02004101a006700003008c40400c56806700003164010404c01c0670000300810030f50780670009100c020040c568067000032c002004200300670000300aab0400c09006700003004ae5dc0c09006700003008010400caa8067000030088c4cc0104006700003008010400c430637000030080126c0c0192a70006d00c0226c100301e700003004100906803c067000034cc010400c03c067000d81b40300801040247
  | 7, 4, 5 => 0x300801042ae03006700003164010413b56806700003008010327a0181670006d00c02370010400c700003004100300f0186370000300821040241a00670000300801130da03006700002004100310e0ac06700003008014090109006700003008012949a0900d700003ab40104024ab00670000300801040f42580670000300801030240592a700003008010327501816700003008010400c019257000030087700410090067
  | 7, 4, 6 => 0x19300c020400c0780670000300801042b209006700003598010400c03c067000030080126c100180d70009100c020049b03006700003008010400c124377000030088c04024078067002b100c020041003006700003008014c40c01816700003008010400cac0067000024f001030240ac067000030400c0901e03c06700003008015a00c0900670000300801abc10030067000030080161010030067000032a04000410030067
  | 7, 4, 7 => 0x300801040b53d00670000300ab6004100300670000300801030ea0189070006d00c0200410064067000033345d0400c0187c700003008010400c6480670000300ab5004100300670000300410032b403c0670000300801acc0c09006700003008015dc0c0900670000300810124680780670006d00c02004100bc24700009004100302403c067000031644f004100900670006d00c0200410032757000031640200410130067
  | 7, 4, 8 => 0x3008010419a1a00670000300922004100300670000200478030240ac0670000300801042bc0900670000300801040a55680d700003009e90400c568067000030084100410030067000030080117420030067000030080104024aec0670000300810031ab0780670000300801042ba090067000030040c0900f12016700003ae41003024ae0067000030080126c0c0183770006d00c024c001030247002b73600300801040067
  | 7, 4, 9 => 0x4e134010400c5680670000300853040240180d700003008010310c0587c70000200410032c40ac0670000300ac30400c090067000020041003024b0848700002004100902bb0406700003008015700c02806700003009ad040cb0187c70006d00c024cc0104068700003009330301e0181670000000c022001003006600003b005d0400c09006700003008100301eafc0670000300801af8100300670000300801af40c090167
  | 7, 4, 10 => 0x3008010400c84c067000020040c092c90ac167000030080103024b200670006b0080116c0c09006700003009330040c0192a70006d00c024cc100301e7000030080103024b1c06700003008010400c0f07c70006d00c020040c568167000030040c03c060587c700003008100319a078067000030041003024b1806700003008010400cb1406700003008011b00c01816700003008010400c11463700003008015a824018167
  | 7, 4, 11 => 0x4e1340126c10030067000020042c030240ac06700003008010800c018487000030080104068019bb7000030080141c10030647000a91b40300801030f47000020049b0400c0ac0670000300801b2c0c09006700003008016240809006700003008011bc0c56806700003008010400cb2806700003008c40400c50406700003008014d4100300670006d00c02004100311f7000033345d0400c0900670006d00c02040241a01e7
  | 7, 4, 12 => 0x300801b34780300670006d5d003008010402470000300801040550300670000300933004103ec067000030045f03024b3006700003008014c8240580d700003008010400603481700003009bf004100300670013d008010401f0187c700003004100319f03c06700003008011a00a7700670000300801409bd40406700003004100304903c0670000300801041bd0300670006d00c020046c0400c70000225c010400c3d0067
  | 7, 4, 13 => 0x300801031630280670009100c02004241a006700003008011bc9b03006700003008010400cb4006700003009333101003006700003008010402408c0d700003008010400cb3c0670009100c024cc01030067000030080c0901e0192a700003008010300ab3806700003009ad040cb0900670000300801040a707c0670006d00c010400c03c7c70001200c02004104000670000300801040503d0067000030098d004101a0067
  | 7, 4, 14 => 0x3008a609c240180d70000300801b54100300670000300ad4004100300670000214c10030240ac06700003008010400cb4c067000030080140824b48067000030080104068019f47002d1008010400c0900670000300801090160347c70000300a300400c090067000030040c0900f01816700003008103ec240780670000316533004104ec06700003004101300f0180d7000030094c004100180d700003008830400c4ac9e7
  | 7, 4, 15 => 0x3008010805f0300670013d008010401f09006700002004103d02b0180d700003008010400c01adb7000030082103024018167002da0080104024b6406700003008771c8010400670000200410032d80ac0670000300ad77a41003006700003008010e0100180d70009100c0203024078067000a900c020040c0187c70019300c020040c01816700002004101a02b0187c70000300ad60040c0900670006d00c0200410030f57
  | 7, 5, 0 => 0x3008010306a3a8067001931b403008010400c7000030080104024b7406700003008017c00c02806700003004240280f0180d7000020044c0300a0ac0670000300801a55010900670000200410031410ac06700003008100301e019f4700003009c90400c0900670006d00c010400c0900f700003005290400c03c06700003164104ec240780670000300801032dc0900670000300801040300187c700003008010200c0187c7
  | 7, 5, 1 => 0xd800c02004103d0067001a80080103049028067000020048a0400c5680670000300801b7c0c0900670000200532030240ac16700002004100302b018817000a93606d00c020042470000000c02004200180d60000300801032de018167000030083d004100300670000300801031e50280670006d00c020041012468700054004100302401848700059024010413b09006700ccd008010400c01863800003009337a410030067
  | 7, 5, 2 => 0x6d00c024cc01030167000030080126c1003064700002530010400c0ac06700003008010319a0181670000300801b88100300670000300801030490192a70006d00c020400c1241e70004e13401040241a0067000a900c020040c0900670000200410090680ac06700003008010404c1140d700003008010302401ae170004e13533004100300670000300801408100903c700003008014082f0900670000300801b800c090167
  | 7, 5, 3 => 0x3008015dc0c4ac06700003008015600c438067000030080103024b9416700003009330046f0300670000300801018160347c700002004100302b0186370000327c100302403c0670010d00c02004101a006700003008010403009006700002105ad00410030067000030080126cea1a006700003008019f4100300670000300801040194ec06700003008010200c090067002e400ee3004100302470003300c0200507030067
  | 7, 5, 4 => 0x3008010402f3d00670009100c020040c12406700003008a80400c0780670000300ae80400c0900670006b008010302412016700003008010906887c0670006d00c02004100319a700003008a82982703006700003008010400cb9c0670000200410648680ac0670004e13410030240780670008e004100302403c48700003008010404c19406700003008010400c092e6700003008010404c2d406700003008011bc241a0067
  | 7, 5, 5 => 0x3164010413b124067000030086f030240780670000300801041501a006700003004101a19c03c06700003008310400c0903c70000300801080a503006700003758020049b0300670010d00c020400c078067002eb00c0220c10030247000030089b030ea07806700003150010400c0187c7000030080103024ba81670006d00c0203024078167002e9134010400c0900670000300801570100180d700003008c40400c124067
  | 7, 5, 6 => 0x6d00c020040c0912a70000222810030240189e70000000c02004100306460001200c020049b04006700003008012d424028067000030080103024bbc06700003008012e0101a00670000300801bb80c090067000030098d0040c01816730003008010400c018638000020040c0902b12016700003bb4010400c090067000030e4010402f09006700000008010800c0ac06600003008010400c01aec7000020400c6481e0ac067
  | 7, 5, 7 => 0x300801bcc0c090067000030080103006059f47000034cc100320603c06700003008520400c07806700003008100315b07806700003bc8010400c09006700003008b80400c0780670000225c010404c0300670000300801041751a0067000a91b403008011300c700003009580400c078067000031640104024bc406700003008010404c9d00670000300801090060580d700003008010400703006700003bc001040240180d7
  | 7, 5, 8 => 0x30e4010400c09037700003008210401f0900670000300801bd8100300670000300af500410030067001ea1b403008010400c70000300801041ac0900670006d00c023101003024700003008103d06807806700003008010400c400067000911b403008010302470000300801041630180d700003bd0100302403c067000020040c0ac060587c700003150010400c09006700003008010400c3d037700003008018340c090067
  | 7, 5, 9 => 0x3008011bc0c12406700003008016249b04006700003008010400c092f870000300801a840c268067000030084d0044a0300670000225c010302402806700003008310200c0900670006d00c0200410031f47000030e4010404c0300670004e134010400c12406700003008011e00c090487000024cc01228100300670000200410030490ac0670006d00c59004104ec24700003008100317507806700003008010400cbdc067
  | 7, 5, 10 => 0x20041003024bf80670000300801041f00180d700003008010404c1080670000222810030240780670000300801080490180d700002004101302b0180d700003008010400cbf40670000300801042fc03006700033008010e00c0900670006b00c020049b03006700003340010400c03c067000030080141d024040670000300810032fb0780670000300afa0400c090067000030080141c100300670000300801be40c090067
  | 7, 5, 11 => 0x30080156868028067001a800801040490180d700003164010413b7940670010d00c020040c0181670000316402004105400670000300801042ff03006700003008830400c5689e700003008010306a02806700003008010400c4380670001200c02004100911b700003008010404c064067000020041d030241201670004e134010302401816700003008010200c0903c7000020040c0902b018167001a800c0200420030067
  | 7, 5, 12 => 0x3004100330303c0670006d00c022a0010400c700003009ad0042003006700003008011082402806700002004240282b0180d700003008010400cc08067000d800c0200410130067000020041003192c04067000030088c004103d00670000214c10030240184870006d1384d0041003024700003004104e46803c06700002005290400c0ac06700003008010800c01811700003008010400c01b007000030080104068500067
  | 7, 5, 13 => 0x30081032c24c140670000300b040400c0900670000300801040fe1a00670006d00c020046f03024700003008015400c01816700003008d10400c07806700003008010b00c0187c700003008100301e500067000030080126c680280670000300801030990187c7000030080126c100191b70010d1b403008010400c70006d00c020049b030ea7000030080106424028067000030095400410030067000030088326c100309e7
  | 7, 5, 14 => 0x3008011316e0181670000227c10030240ac06700003008010302401811700003008014090156806700003008010404c0bc067000030089b0300a078067000030080103272028067000030081003024c24067000d800c020042402806700003008010400cb100670000300b080041003006700003004ae26c100300670000300b07004100300670006d008010400c6482b70000200410033060ac0670013d00c0200410064067
  | 7, 5, 15 => 0x30080126f0c03006700003008104001e0180d700003008011a8680181670000000841004100300660006d00c02148010400c70006d00c02004100315b70006d00c02004b80400c7000030080103175018167000030400c5681e03c06700003008015a00c5680670000300856004100300670000300801041361a00670006d00c02005580400c7000020048a0400c12406700002004100330b0ac0670000330c0103024c28067
  | 7, 6, 0 => 0x3008010428f0900670006d00c020041003175700003008010bc240280670000316401c401009006700002004101a19c0ac06700003008010430f0300670000000c020044303006600003008010430e09006700003004100326603c06700003008010b00c0900670003300c0200438030067000031c45d0400c0900670006d00c02004103d0687000030080c3d01e0181670000300801030242640670030d008010401f090067
  | 7, 6, 1 => 0x300801408100306470000300933004680280670006d0080122810030247000020741003024018d470000225c01040fb090067000030080104314030067000021053300410030067000030093320c100309e70000300b1327c1003006700003008100640c07806700003370010400c03c06700003008010404c0303770001200c02004101240670000300b12004100300670000300801030f40192a70031100c0200410030067
  | 7, 6, 2 => 0x3004ae040241a00670000300b17004100300670001200c0200424018167000033345d0400c56806700003004100327a03c06700003008c40400c3d006700003008010314e02806700003008010400cb60067000031741003024c580670000300801042082d4067000020041003024b271570000225c01040240180d700003004100327503c0670000300801080101a0067000a91b403008010900d70000300801040fb3d0067
  | 7, 6, 3 => 0x3009ad040cb56806700009008010400c0187c700003008010331b01816700003008010406a0180d7000030e4c40400c090067000030040c4e40f01816700003008010311f02806700003008100301e0187c700003008241a00a07806700003164010413b3d006700003008010431a03006700003008011300c028067000330080126c5b0300670000200410033190ac067000030080103024028377000030080104024c60067
  | 7, 6, 4 => 0x300801030480587c7000030083126c1003006700003008010431e0300670000225de90400c0900670000300933005024040670000300801624101240670000300801030fe0181670000300933004100300670006d00c02004d10400c700003008011300c05863700c02004100302401b1d80006d00c02004100314070000300801404240192c700003008010404c7c40670000300b1c004100312570003300c020055c030067
  | 7, 6, 5 => 0x3008014d80c01816700003008a6610270300670013d008010401f56806700003009024042407806700003008100302407806700c020049b0400c01823800003008100301e0192570006d00c020049b0300a700003008010400c01863700003004100310c03c7c70000300a53040cb090067000030081003024c831f7000030088c004101300670006d00c029c4010400c7000034cc100301e03c067000030093300568030067
  | 7, 6, 6 => 0x3164020404c07806700003008830400c1249e70006d00c020040c3d0167000030089b0401e0180d70006d00c02004104000d70000300801042720180d70000300801043230306377d8030085d0400c0900680000300b220400c09006700003008010400c72c06700009008010400c09006700003004100900f5ec0670000300b21004100300670000200410031921240670006d00c010400c5680f7000030080162424018167
  | 7, 6, 7 => 0x3008010403056806700003008010b00c1700670006d00c02004100640c700002004100302b01b27700003004ae0400c1240670000300801040a503063700003008010400c01b26700003008100901eaec0670000200410568680ac067000330080116c241a00670000300801040240e8067000030080112468028067000030080103024120167000030081003192078067000030088c004240280670032500c02c9010030247
  | 7, 6, 8 => 0x4e134010400c9980670000300b2f004100300670000300801409011240670000300b2e0400c0900670000300801cb41003006700003008010302478006700003008010400ccb00670000300831040241a006700003008010432b0300670032a0081d0400c0900670019300c010400c03c0670000300801090060591b70000300801043290900670000000c02004160347c6000030080104328030067000033353317410030067
  | 7, 6, 9 => 0x13d009330041007c06700003008010433209006700003008010411f0180d7000030095e310100300670000300801568060580d700003840020041009006700002370010400c0ac0670000300801040240dc0d700003008010404c3ec06700003008106f40c0780670020700c02004100300670006d00c02004100307c70006d00c02004241a00a700002cc4010400c09006700003008010400ccc006700003008010400c67c067
  | 7, 6, 10 => 0x30080104024cd80670006d00c02005024042470006d00c020041003024700003008014a41003006700003008010400ccd40670004d0041003024018f070006d00c020041003125700003008010400ccd006700003008013ec240280670000300b33004100300670000330c01570100300670006d00d33004100300f700003008010401a0300670000300872004101a00670000300801041da1a006700003004100319a03c067
  | 7, 6, 11 => 0x3008010400cc1806700003008010400c0933a7000030080104019ce40670000300801ce01003006700003008010404c2940d70006d00c59008010404c700003009e90404c030067001931b403008100301e70006d00c020049b0400d70006d00c10030240780f700003008017641003006700003008010402401b3770008e008010400c1207c70013d0081007c240780670000300810031dc07806700003008010405c1a0067
  | 7, 6, 12 => 0x300a810400c0909e700003004100300f019f4700003008100c0240780670008e008010400c09048700003009e903024028067000020046c0400c0ac0670034100c020041006406700003008010400c09340700003008100312b07806700003008010433f0300670000300a00004101a006700003008010400ccf80670000300b3d00410030067000030081003024cf006700003008010333b0181670000300933004100c0067
  | 7, 6, 13 => 0x10d00c010400c03c06700003008720040c018167000010400c0900f0ac0670000300824078060580d70003300c020040c1a80670000200410030f50ac0670006d00c02004106f40c70000300b430400c0900670000300933004060580d70006d00ccd174100302470009100c020040cb780670000300b420041003006700003008310302401816700003150010405a090067000031000126c10030067000010400c03c2b0187c7
  | 7, 6, 14 => 0x300a000040c01816700003008a8d201003006700003009070400c07806700003008d0004100300670004e0041003024d1c0670000300b460041003006700003008531e00c0900670006b008010302401b45700003008015dcb5090067000020400c1241e0ac0670006d4f4020041007c2470006d00c0200410031dc700003008010305c018167000030041003024d1006700003008010309956806700003008015600c028067
  | 7, 6, 15 => 0x3008100315a0780670006d00c02004240580d70000300801090990d806700003008010400c2400d70009100801030240ac06700003008100314907806700003008100320667c06700003008010400cd2c06700003008010400cd280670000300b490041003006700003008010400cc0c06700003008010400c8f0067000c00081d0400c12406700003004101316e03c067000030093c530010300670006d00c02004100312b7
  | 7, 7, 0 => 0x19300c02004100307c70006d00c02005070400c700003008010400c9d40670000300b55004100300670000300801d50100300670004d0041003024d4c0670000300801d48100302470000300b51004100300670006d00c020041003350700003008018d40c018167000030080104024d3d1b700003008010434e03006700003008010400cd3406700003008100334c500067
  | 8, 0, 0 => 0xc024cc0104068019c0000c0200410030249d0068000032c00200410030061f200000c02004100916e1a00680013d00c02004100315a01a00000c024cc010400c5b806800003008010400cd602401a00000c0200410d5c0c0900680000300410031390900f01a00000c02004d10400c09006800003008010400c092c901a000008010400c32c240ac0680000300801030245680a01a00000f56008010400c090068000030084d004100315a01a00000c020400c0900a078068
  | 8, 0, 1 => 0x3008010400c3b04901a00000c02004105a00c0900680000300801074100302401a00000c026b401040240180d800003008010400cd682401a00000c020049b030240280680000000c020040c028061f1c0000c02005020410109006800003008010404c23c0c01a00000c021340126c100300680004e00c0200410030f401a00000c0200410c300c090068000c0008010400c0902b01a00000c02006950302401816800003008010400c09006d6600000c0260c010400c090068
  | 8, 0, 2 => 0x300a9a004100906801a00000c0200410400240180d80000300801041770302401a00000003008010400c4307c700003008010435b0302401a00000c02004100319d0900680000000c02004100311f019c0000003008100906807806700003008014c810030061f200000003009330400c0780670000000c02004101300c019c0000c010400c0915a03c0680000300810030245b81e01a00000003008010315a0181670013d00c020049b0400c01a00000003008010400c090377
  | 8, 0, 3 => 0x3008010400c5686801a00000c02004104d80c0900680000300801041bd0310101a00000c02298010400c0187c80000200410030240782b01a00000c020075f0400c09006800003008010435e0302401a00000c02004102c40c09006800003008010400c0935d01a00000c020041016c240180d80000300801228100302401a00000003008011b0100300670000364002004100315a01a00000c020041003024d700680000300801030243d00605a00000cac00801040240180d8
  | 8, 0, 4 => 0xc020040c0900a019c0000cb0008015a00c09006800003008010400c1082401a000008010400c0902b0180d800003004100302403f6101a00023803008010400c124068000030080117410030061f20006a00200410030240ac0680000316402004104ec2401a00000c020041003360090068000030049b0400c0900f01a00000cb0008010400c09006800003008010400c4ec4901a0000006d00c02004100315a70000000c020049b03006059c0000003004100300f0187c7
  | 8, 0, 5 => 0x3008010400c092f101a00000c024cc01042a6030068000001b4030080126c10031c0000c020049b0400c1a006800033008010405b0302401a00000c02005020400c3d006800003008010400c6002401a00000c024cc010404c0300680000300801040190302401a00000c02004100304902806800003640020049b0400c01a00030003008010400c56c0680006d00c0200410030243d200000c02004101300c01816800003008014a410030f401a00000c02d88010400c090068
  | 8, 0, 6 => 0xd800c02004100302401a00000c020041003367090068000c000801074100302401a00000c020041003024d9806800003008010404c0300618e0000cc030080117c0c090068000026b4010400c0902b01a0002380300801030240181680036500c02004100302401a00000c020041003024b4806800003008010400c4315a01a00000cc300801040240180d800003008010400cd902401a00000003008010400c3d406700003004100302403f6301a00000c02005320400c090068
  | 8, 0, 7 => 0x64c03008010400c019c0000c024cc010302402806800003008dc004100304901a00000c0213401040241a00680000000c022300104024019c0000c0220c010400c568068000030084d4cc010400c01a00000c0200410030061207c80000000c010400c0900f019c0000c020040c0900a01816800003da402004100302401a00000c02004100934f1a006800003008a6004100302401a00000c020404c030240780680000300801da0100302401a00000c02005890405f090068
  | 8, 0, 8 => 0x30084d0400c0901e01a00000c0220c0126c100300680006d00c02004100302402a00000c02004100302401b6a80013d00c02004100906801a0004f40300933004100300680000000c020841003024019c00008010405b030240ac0680000000c020041012468019c001b48e00c02004100302480004e0084d004100302401a00000c0200410030249a8068000030080126c100310c01a00023803008010400c58c0680006d00c02004100313b09200000c020040c43024264068
  | 8, 0, 9 => 0x300801040245680603600000c020045f0310109006800003008010400c0900612200000c0177c100302403c06800003008010400c0936b01a00000c02005a10400c0900680000000c02004241a006059c004f40300810030240780680000300801040a5030fe01a00000d33004100302403c0680000000c024cc0103006059c0000c020040c0916e0181680006d00c0200410030f401a00000003008100304907806700003008010400c090063c200000c02004100302f090068
  | 8, 0, 10 => 0x3008010400c568067d200000c02005840400c090068000001b4030093300410031c0000c024cc010400c1a00680006d00c0200410030245ba00000c020076d0400c09006800003008010400c5680611600000003008010400c6680670000364002004100906801a00000c02db0010400c09006800003640024cc010400c01a00000c59008010400c5680680000300a70004100302401a00000c020041017c0c0187c800003008010400c0900649600030c0200410030240ac068
  | 8, 0, 11 => 0x30080126c100300611600000c02004100319209006800003640020400c0901e01a00000c02007240400c09006800003008010400c0936f01a00000c590080126c100300680004e00c02004101300c01a00000c59008010404c09006800003008010404c0304901a00000c020049b040240180d8001a600c020040c0900a01a0000000300801040060347c700003008830400c0900627a00000c020041003024db8068000001b40300801040241a1c00000030080c0901e018167
  | 8, 0, 12 => 0xc02634010400c019c000480300801040240180d8000030084d004100304901a00000c02004100301e5000680000000c020040c029dc019c0000ccd008010400c0187c800003008010405f0302401a00000003008010400c01b72700003008010410c0906801a00000c024cc010400c43006800003008010302401816d16000dc403008010400c09006800003008010400c092d901a0000000300801030240192a7000001b4030081003024079c0000c0200410dc00c090068
  | 8, 0, 13 => 0x30080104027030061f200000ec0008010400c09006800003008100310c0901e01a00000c0200410031e60900680006d00ea2008010400c0920004f403008010400c1240680000000c023101003024019c000000300801040240180d700000244030080103024019c0000c0220c01040241a0068000030093320c010400c01a000138030080103024028068000d81b403008010402401a00000c020040c090490280680000000c02004103ec24019c0000c020041003024c80068
  | 8, 0, 14 => 0x3008010400c0189e1f200000cb2008010400c0900680000300410030241240f01a00000c02004106f40c0900680000000c020040c12406059c0000eb9004100302403c0680000330c010405f0302401a0000080126c10030240ac06800003008830400c0901e01a00000c02004107c40c0900680000300801c40100302401a00000c02005020404c030068000030084d0040c0900605a00000003008010400c019f470000000c59004104ec24019c001b403008010404c030248
  | 8, 0, 15 => 0x3164024cc010400c01a00000c024cc01040240180d80006d00c02134010400c09200000d90008010400c124068000030088c004100302401a00000ea3008010400c09006800003008010400c09006dda00000c0200410090060580d8002e41b403008010400c09200000c020041003024dd406800003dd002004100302401a00000ccd008010400c09006800003008a80049b0400c01a00000c0200410c8c0c0900680037300c02004100302401a00013803004100302403c068
  | 8, 1, 0 => 0x3008016101009c0c01a0001b53d00c02004100302480000300801040270302401a00000c02004100906801845800003008014080c0900a01a00000c02004100315ade006800003009330041003006116000ddc03008010400c0900680000000c020041029424035c0000c020053204030090068000001b403008010400c125c0000003009e90400c0900670000316402004100906801a00000c0200410030491a006800003008010400c4e40f01a00000c02004d10405b030068
  | 8, 1, 1 => 0x3008010400c4304901a0000cc030080126c10030068000001b4030080103024059c0000c020040c090680181680008e00c0200410030f401a00000c020400c0901e01845800003008010400c5680f01a00000003008a80041003006700003008010400c4ecf401a00000c021c8010400c09006800003008010400c0900627a00000c590081003024078068000030080114c100302401a00000d900080103024018168000001384d0041003024019c00de403008010400c090068
  | 8, 1, 2 => 0x1a800c0200410030061f20001b40300801041ed030248000030080126c100300f01a00000c020077a0400c0900680000300883004100304901a00000c02004100301e0187c80006d00d90008010400c09200000c02004101300c3a806800000008010400c6482b019c0000003008011bc0c09006700003005020400c0900f01a00064c6d00c02004100302480005902402004100302401a0001b403008010404c0300680000043403008010400c019c00000030080126c0c3a8067
  | 8, 1, 3 => 0x30093c0041d0302401a0000000300852004100300670000000c02004100315b019c0000003008012e01003006700003008010400c0914201a000000030080156010030067000030080126c100302b01a00000c02004100310156806800003008a84cc010400c01a0001b403008010302402806800003008010310c0900605a00000c02004100337c09006800003008010400c0180d1f200000c020041003024dec06800003008010400c07d5a01a000008010400c0902b018168
  | 8, 1, 4 => 0x3008010400c0901e01a00000c02004100337e0900680003300c02004100314101a00000c020049b0400c40406800003008a6004270302401a0000000000c020041006406600003008010400c0937d01a0001b403008010400c430248000030080126c100306501a00000c020041003024c280680000000c02004103d068019c0000c02800010400c09006800003008830040c0900605a00000c0200410030240183c8000030080126c100301f01a00000c02004100309a090068
  | 8, 1, 5 => 0x300801040241a2ac01a00064c6d00c020041003006800003008010405b030061f200000c023e4010400c0900680000300b7f004100302401a00000c02004100304901845800003008010400c090060360001b403008830041003024800003008010400c09006c7e0001b403004100302403c0680000316402004100304901a0006a003008010400c0900680000300801030240181693a0001380300801040240180d80000000c020041003175019c0000c0200410030fb090068
  | 8, 1, 6 => 0x300801040241a00f01a00000c024cc010400c03c0680000300801030240184505a00000c59008010302401816800003009b2004100302401a00000c02004100302401b8280000300801074100315a01a00000c020041001c0c0900680038100c02004100302401a000000020048a0400c0900670000300801043800302401a0004f403008010401f0900680003300c02004100906801a00000c02005b8030240280680000300933148010400c01a00000c010400c090ea03c068
  | 8, 1, 7 => 0x300801040241a02b01a00000c020041016c0c09006800003008010400c0935301a00000c02004102940c0900d80006d00c59008010400c09200000c020040c0900a6dc068000032b002004100302401a00000c0294c01040240180d800003008010400c3b82401a00000c02004100310009006800003008010749b0400c01a00000c02e0c010400c0900680000333402074100302401a00000c02004101300c3d00680000330c0200410030061f200000c020041003024264068
  | 8, 1, 8 => 0x300801030243d00a01a00000c0200410404241a00680000300933004100310101a00000c020741009c0c0900680000300b84004100302401a0000000300801344100300670000000c020041003140019c0000003008010315a02806700003008010401f0906801a00000c024cc010400c07c0680000300810030240780f01a000008010400c090490ac0680032500c02004100302401a0001b403008010400c0904580000300801408100900603600000cb0008010400c568068
  | 8, 1, 9 => 0x3008a6004100315a01a000e1803008010400c09006800003008010400c0910e01a00000cc3008010400c0900680000300801e14100302401a000000030080126c0c028067000030081d0400c0900627a0004f403008010400c3d006800003008100301f0901e01a00000c020045f09c0c09006800003008010404c0313b01a00000c010400c0900f778068000030080141c100302401a00000c02005320400c5680680000000c0260c010400c019c0000cb00080126c10030068
  | 8, 1, 10 => 0x3008010313b0900a01a00000c02004101300c9c80680000300883004102d42401a000300030081d0400c0900680000000c02004102c40c019c001b40300801040240180d80003300c02004100304901a00000c01041a70302403c0680000300801a04100302401a0000000300801030f40181670000000c020041040006035c00e1c03008010400c090068000030081d0400c32c2401a00000c020049b4c8100300680000300810031010901e01a00000003004100315a03c067
  | 8, 1, 11 => 0x300801030240181655a00000c0253001074100300680000000c02004100640c019c0000c02004101300c5b80680004e00c02004100317501a00000c02004100304903c0680000300801074100906801a00000c024cc0107410030068000030080126c10030061f200000c020400c0901e500068000036400200410030f401a00000c020045d26c100300680000000c0126c100300f019c0000c022980126c100300680008e00c020040c0900a01a00000c020438803024078068
  | 8, 1, 12 => 0x30080127c100302401a00000003008830400c0909e700003008010302403c0605a00000003008101300c078067000032c0024cc010400c01a00000c02004100301f124068000030081d0400c0901e01a00023803004100302403c06800003008010400c1242b01a0000cc03008010302401816800003008010419d0906801a00000c022981009c0c090068000030080126c100320601a00000c02e24010400c09006800003008010400c0900635200000c02134010400c998068
  | 8, 1, 13 => 0x32c0020400c0901e01a000bac03008010400c09006800003008010400c0923b01a00000c020040c0902b01816800003008010400c0936101a00000c020400c0901ed7406800003e2802004100302401a00000c020041003024120168000030080126c100302401a00000003008010400c0187c70000000c02004241a00a019c0000c0200410031011240680000300801030245b80a01a00000c4d0041003024018458000030080126c100300612200000c010400c0900a03c068
  | 8, 1, 14 => 0x3008a6004100906801a000000034cc010400c03c06700003008010408f0302401a00000c0229933004100300680000300801031010900605a000000d81b403008010402470000355c020040c0900605a000e3003008010400c0900680013e00c02004100302401a000008010400c090ea0ac06800003008010301f0900605a00000c021c4010400c0900680038b00c02004100302401a00000c0200532040241a00680006d00c02004100302403e00000c024cc014c810030068
  | 8, 1, 15 => 0x6d00c02004100310109200000c0200410090f40180d800003e3802004100302401a0000000300801409010900670000300b8d004100302401a00000003008010400c090067000030080126c1017c0c01a00000003008010400c0192570000300801040241a0061f20001b403008010400c07c248000030093300410030061f200000c02801ad0041003006800003009320400c0901e01a00000c020045d040241a00680001200c02004100302401a00000003004100906803c067
  | 8, 2, 0 => 0x30081003024078061f2000000030080126c100180d700003008010400c3d00611600000c020041003024c5806800003008011300c0900a01a000008010400c0902b01b15800003e4002004101300c01a00000c02004100338f0900680000000c10030240780f019c0000003008015a00c0900670000300801074100304901a00000c0200410092061a006800003008a60400c0901e01a00000d38008010400c0900680000000c02005840400c019c0000c024cc010400c818068
  | 8, 2, 1 => 0x3008010400c4000603600000c024cc010400c01925800003004100302403eb801a00000c020041009068018488000030080103024028064aa00000c020400c0920607806800003e4c02004100302401a00000f9200801030240280680013d00c02004101300c01a000e4403008010400c0187c80000000c020041003192019c0000c02004105ac0c0900680000333402004100315a01a00000003008015dc0c0900670000000c59008010404c019c0000c020041003006120818
  | 8, 2, 2 => 0x3008014c8100304901a00000c02004100315a0189e80006d00c020041d0400c09200000d90008010404c0300680013d00c020040c0900a01a000ca803008010400c09006800003008010400c0900618e00000c02005890400c0900680008e00c02004100900603600000c02004104ec240180d80000300801040270315a01a00000ccd008010b00c09006800003334020049b0400c01a00000c020041d0302401816800003e5002004100302401a00000c024cc010400c090068
  | 8, 2, 3 => 0xc010400c1240f019c000000300801041bd03006700003008a6004100304901a00000c020041017c241a0068000000080126c100302b019c0000c02150010400c09006800003134010400c0900f01a00000003640010400c3d00670000300801040241a2d901a000000033345d0400c090067000030080126c102940c01a00000c02e58010400c0900680039100c02004100302401a00000c0200410e540c09006800003008010404c0306801a00000c020049b04027030068
  | 8, 2, 4 => 0x1a600c02004100302401a00000c020040c09068028068000030080126c10030cb01a00000c0200410030240191b8000030080190c100302401a00000c02004100916e0180d80000000c026b41032c24019c0000d90008010302402806800003008014c80c0900605a00013803008010400c0187c80000300801080100304901a0000cc03008014080c0900680000000c020042003024019c0000c0200410033970900680000300801174100304901a00000c020049b0400c0189e8
  | 8, 2, 5 => 0x333402004100906801a00000ccd00933004100300680000200410030240282b01a00000c020040c090060587c800003008010400c0934701a0001b403008014c81003024800003008011740c0900605a000300030080126c100300680000000c010302403c06059c002380200410030240ac068000030081003024c801e01a00051403008010400c09006800002004100313b0902b01a00000c0200410033980900680013d00c02084100302401a00000c02c70010400c090068
  | 8, 2, 6 => 0x6d00c0200410030241f2000001931b403008010400c700003008010400c5680603600000c021c0010400c0900680004e00c02004100302401a00000c02004100302467c0680000000c0200410064f4019c0000c02ae4010400c090068000001b403004100302403dc001b403008a6004100302480000300801030248180605a00000ea30093300410030068000d81b403008010400c0920000013d008010401f09006700003008010400c5681e01a00000003008010400c770067
  | 8, 2, 7 => 0x3004100310c0900f01a000000a900c020040c0900670000000801040241a02b019c0000c09008010400c0900680000000c02004100312b019c0000c0200410130240180d80000300801030240184805a0001b403008010400c0920680039a00c02004100302401a00000c0200410294241a00680000300801040270906801a00000c020049b0400c0780680000300801e64100302401a00000ccd0081003024078068000030080140810030061f200000c024cc0104027030068
  | 8, 2, 8 => 0x300810030240780627a00000c02004100302468006800003008010405b0315a01a00000c02005290400c0900680034100c0200410030f401a00000c026b40126c100300680000300801040cb0906801a00000c83004100302403c0680000000c02004100c024019c0000003008010200c090067000030081009c0c0901e01a00000c0200410090680189e800003008010400c07cf401a00000c0200410090060365280000300933004100300627a00000c010400c0900f5d8068
  | 8, 2, 9 => 0x30080141c9b0400c01a00000c02004100906807806800003004100302403c0611600000c024cc010400c07806800003164010400c0900f01a0000cc03008010402f0900680000000c020042401816035c000000300801040070300670000333402004100304901a0001b40300801c90100302480006d00c0200410030061f200000c020045f030240181680013d00c02004100900603600000c020079b26c10030068000c000c02004100906801a00000c02005020400c090068
  | 8, 2, 10 => 0x2134010400c07c2401a0000000200410030490ac067000b000897004100302401a00000c020041009068670068001f600c02004100302401a0001b403008010400c09006800003334020040c0900605a00000c02004102940c1240680000300801040270304901a00000003008010400c4000670000300933004100300603600000003150010400c09006700c0213401040270302401a40000d9000801040240180d800003e7002004100302401a00000003008010400c5b0067
  | 8, 2, 11 => 0x801030240ac06059c0000c020041003024e7c06800003008010400cd302401a000000030080141c1003006700003008010400c32c4901a00000c02004a503024018168000030080109c0c0900605a0000cc03008010400c0903780006d00ccd008010400c09200000c0200410e780c09006800003009ad004100906801a00000c020400c0901e0180d800003e7402004100302401a0004f40200410030240ac06800003008100302407806c7e00000c0200410030490189e8
  | 8, 2, 12 => 0x300ba2004100302401a00000c02298010400c3d00680000300801030cb0900605a00000c020041003024e84068000030080126c100315a01a00000c02004100302401b1580008e008010400c090061220006400200410030240ac0680000300801041b80302401a0001b40300801040270302480000000c02004100310e019c0000c020040c09006278168003a000c02004100302401a00030003008010400c12406800003009330041016c0c01a00000c02340010400c0187c8
  | 8, 2, 13 => 0xc02004100315a019c0000c02e90010400c0900680003300c010400c0900f01a00000c0200410030490180d800003008010400c091b701a00000003008010400c52406700003008d0004100302401a00000c020041003049078068002da00c02004100302401a00023803008010400c0904880000000c020400c07940019c0030003008010302401816800003008010302401816e8e0001b403008010400c0909e8000030081016c0c0901e01a0009f803008010400c090068
  | 8, 2, 14 => 0x3a600c010400c0900f01a00000c026b401030240181680006d00c0200410030240360001b403008010400c091fd80000300933004100315a01a00000c010400c07c2403c0680006d00c02004100302407a00000c010400c0900f0ac06800003008010400c090ec01a00000c0200410033a50900680000000c020042c03024019c0000c02004100300a0187c80000000c020040c09099019c0000c020041069c0c09006800003164026b4010402401a00000c020040c0901e018168
  | 8, 2, 15 => 0xc020044c0300a019c0000003008010400c504067000032c002004101300c01a00000c020041003024ea406800003008010400c0900a01a00000c0200410130b10300680000387802004100302401a00000c020400c0915a07806800003008010400c0920c01a000008010400c0902b0184580000300801310100302401a00000c020041003024ea0068000030080126c100300605a00000c01174100302401845800003008010400c09006e9e00000c010400c4042403c068
  | 8, 3, 0 => 0xc020400c0901e019c0000c0200507408100300680000000c02004100300618dc0000c020041003024eac06800003008010400c0927501a0000cc03008c40400c090068000030041d0400c0900f01a0000000300933004100300670000220c01228100302401a00000faa008010400c090068000032c0020040c0900a01a000d9403008010404c03006800003008dc004100302401a000c946d00c0200410030248000030080126c380400c01a00000003008100301e0187c7
  | 8, 3, 1 => 0x3009330400c0901e01a00000c014c8100302403c06800003a8802004100302401a00000c02004100302401b4580000000c020040c09048059c0000c0200410030246e806800003008010400c092b801a00000c02134010400c0187c80000300801040241a00605a00000009008010400c0900670004e00c02004100315a01a00000d38008100302407806800003008010400ceb42401a00000003009660041003006700003008011b010030061f200000fac008010400c090068
  | 8, 3, 2 => 0x2004100301f0902b01a0000006d00c02004100307c70000300b1c4cc010400c01a000ebc03008010400c0900680000000c02004100319f019c0000003008010400c1240670000300410030248180f01a00000c02004100300a7700680000300801408100315a01a00000c02134010400c09006800003008010400ceb82401a00000c020041003024d3c0680006d00c02004100302456a00000c010400c0900f0187c8000030045d0400c0900f01a00000c020046c0400c090068
  | 8, 3, 3 => 0x4e00c020400c0901e01a00000c020400c090490780680013d00c0200410031a501a00000c0220c010400c0187c80006d00c02004100315a01a0000006d00c02004100302470000000c02005290400c019c001380300933004100300680000300933004100319f01a00000c0200410033b00900680000300933004100304901a00000c02004100310c0187c80019300c02004100302401a00000cb000801040fb0900680000300410030246b80f01a00000c0200410030f40180d8
  | 8, 3, 4 => 0x2005320400c0902b01a00000c024081003024078068000030081003024079a001a00000c02004100302401a4e800000238020041003024121c0000c59008010400c0187c800003008010400c093b201a00000c024cc01408100300680000300883004100302401a00000c0200410030240192c8000032c0027a4100302401a0001b403009330041003024800003008010400c6682401a00000c02004100315ae7c06800003008010400c4302401a00000c020041003024ec4068
  | 8, 3, 5 => 0xc000c010400c0900f01a00000c020040c0900adf406800003008010400c09006baa0001b40300810030240780680000300801ed4100302401a00000c010400c32c2403c0680000300801ed0100302401a00000c0220c010400c0909e800003004100302403c0627a0001b403009330041003006800003008010400c090067d200000003009330400c81806700000004100302403c2b019c00008a600410030240ac0680000316402004100302401a00000c02004100302401bb38
  | 8, 3, 6 => 0xc020041003266019c0000c02004100302403c0680000000c020400c5681e019c0000c0200410031010187c800003008010400c56a7501a00000c0220c010400c4ac068000030080116c0c0900a01a0001b403008014081003024800003008010400c03c061f200000c020041016c4c03006800003008010400c6680627a00000c020400cd30240780680000300801041360301f01a00000003008d0004100300670000398802004100302401a0001b44e00c0200410030248
  | 8, 3, 7 => 0xc020049b0404c0300680000000c020041003275019c0000c020041003101090068
  | 9, 0, 0 => 0xc02004100302407806800c0200410030240189e800c020041009c0c09006800ccd008010400c0900680000300801040240180d700c020041017c0c09006800c02004100302401848800c02004100302481806800c0200410030240187c800003004100302403c06700c02298010400c09006800c02005320400c09006800003008010302402806700cb0008010400c09006800003008010404c03006700c020041d0400c090068
  | 9, 0, 1 => 0xc02004100302402806800003008010400c56806700c0200410030243a80681b403008010400c09006800c02005020400c09006813803008010400c09006800c02004100302412406800c024cc010400c09006800003008010400c09006700c020049b0400c09006800003008010400c0187c700c02004100302456806800cc3008010400c09006800c020041016c0c09006800c0200410030240180d86a003008010400c090068
  | 9, 0, 2 => 0xc02004100310109006800c02004100302403c06800c59008010400c09006800c0220c010400c09006800c02004100310c0900680006d00c020041003024700003008010400c12406700c02134010400c090068000030081003024078067000030093300410030067
  | 10, 0, 0 => 0x3008010400c090067
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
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
  | 0, 0 => 0x1f9f80000fcfc0001f9dc7ffffffffffff800000000000000007e7e0ffcc00000000000000000000007e0000000000000ffffe00000000fffffffe000078000fffe00007fff0000ffff03fc07f80ff0000007ff87ff8600000000007e0000000000000
  | 0, 1 => 0xfffe0003ffff0001fffe000187e7e0001e1fe7860f30ef00cc000078780ffcc00000000000000003c3c07fe7e1e3cf3fc3330fffc0003c3fc00000000000078787fffe1e01807f03f300f03c000000000003ffff9e78000000000000007e1fe03c033fc3f
  | 0, 2 => 0xffcdfe03fc000001ffe1ffe1878780001e1fe000000000000000007e7e0ffcc00000000000000000000007e1f803c033f03b0f0f1f9fbffff0000000000007ffff0f0fe0067fffffffffffc3f3f0000f0ff00000000000001e1e0000787f9fe03f033fc3f
  | 0, 3 => 0xf0f1e79e00007807f00fe01ffffff000f000f03fc00000000000007ff80000000003f0007801f9fbcf3ff3830ff01f8003c000001ffe1f9c180000000000007e7ef3cf0000000007e7e0ffcff3f79e7fe7761e1e0000787f8000000000000
  | 0, 4 => 0xf0000003c0000001f801fe0180000f0f01ff9800000000000000007ff80ffcc00000007ff801999b33366715999b2cab32aafff01fffffc0000000000000000000f0f01ff980000000000003fc078000f0000007ff8786061f9f8000787f9ff9bfcbbfc3f
  | 0, 5 => 0x3f0f0f1e79fe01987e7e0001e1fe000000000000000007fe60000000000007ff801e00000078001fe03f003fc3f00001ffffffff00000001ffff80000ff0000007fe60000ffff03f000000f00000007f907f80600003fc000001fe000003fffc
  | 0, 6 => 0xffffe0003c3fc00000000000000000f0f01ff9e060c30ac08883c3c0000f0ff3f0078067e07600000000007e1fffbcf3ffc3fffffe0003c3fcfffffffffe1f80000000000007e7ef3cf0000000007f800f00000079e07ff8600003c3c07fe7e003c033c033
  | 0, 7 => 0x1fff83ff300000000000007ffe0001e1fe000000000000000007ffe00003f3f00007fff1e0003fff87fe6000000000000ffffe0607c00cffffffffffff80000f0f01ff9e060c30a00003c000000000003fff80007f8781f9f800000001ff9bfcb80000
  | 0, 8 => 0xfcfc0003c3fcfccdf65de01980000fffc1ff9e6660000fffa3c0007fff00000000000000001e0607fff87807ffffffffffff0fcfc0003c3fcfffdffdffe1f80000f0001e007878f3cff0c0c3ff3000000003f3f7fff8000000003ff300001ff980003fffc
  | 0, 9 => 0x1ffe00000f0f00001fff87fffffffe00007fffffffffff3c000000000003fff8000000001999bf3f67ff7f9fbefbff3bb00001fffc3c030000000001e0078780001e1fe7fe6fc0cff0fc3333000000003333659500001ffffc00000000000000000000
  | 0, 10 => 0xfccd999bf38a00000000000007ffe0001e1fe7fe6fffeff0fc000078780ffcff3f79e7f8667e0003fff80001fffc000000000ff01fe03fc000001ffe0000007fe6000000006666fffa0000000007e7e0ffcfc3f79e7f876600003f3f07fe79998000332a8
  | 0, 11 => 0xff000001fe1e07e7e0001e1fe6666cb2acc0a800007f800000000000007ff801980333366001999b2c8332aa0f0f000000000ff01f818000000000f0f01ff9f878f3cf00003c0007fff0ffcfffff9e7fffffe01ffc03878181e1fcf03c30f
  | 0, 12 => 0xfffffe1e03ff30f0e1861e19987e7e0001e1fe0000ff20ff00c000060600cfcbc307987784661f9fbf3f7fffe0000000000000cccdf9fb3ffb00000000000007e7e0001e1fe7fe6ff2eff0fc3ff30000000033337ffd000001e1e3ff3787f9ff9bf033ffff
  | 0, 13 => 0xf0f00003c3fcfff1ff9ffe1f87ffefffdffff80000000000000000000000003fffffffffffe1f9fb3337e7fdfe03f033fc3fffffe0003c3fcfffffffe000007e7ecccdf9ff6666cb2accaa83ff37f86ff0200007ff87ff87ffffc3c3f80181e1c30c03ccc
  | 0, 14 => 0x1fff83ff3fcfde79ffffd87e00cccdf8007fe6ff20ffafc000078780ffcffff79e7f8667ffffc000f8018060430c000040fcfde1e3ffff00000000000000000ffcc000066660000fffa3ffc07fffff0000007ff87ff861fe0000000001e1e3fffc0000
  | 0, 15 => 0xfcfc0003c3fcffcdfe5dff5f86666cccd99c500000000000003ff3000000003c3c7fff800001999b3336671400000000000000ff1fe003ffcff0007f801fe078780001e1fe7fe6ff0eff0fc3f3f0000f0ff3fc07e067f87e1e1e0000787f9fe03f0300000
  | 1, 0 => 0xfffc00000000fffdfffe000000000fcfc1ff9fffef3cfffefc0000787800003f3f0000786601f99800078001ff9bfcabfc3ffffffffffffff0001ffe1ffe187fe6ff01fe00000000000000033330000000000000000000001fe03ff37f8000003ffc3ffc3
  | 1, 1 => 0xcc01f8033c000001f7c1f9c1fffffffffffffffffffff000003333000000003f3f7df78000000003ffc07fe7e1e3cf3ffff3f030266640c01fffffffffffffffff000000000000fff0000003f3f0000f0ff3fff7f977f87e1fe0003f807fe0003ffc0003c
  | 1, 2 => 0xffffe00000000fffe000000007ffff0303e00601810c30031103fff8000f0ff3ff37fffff87e00000000007e1ff9bcc3bfc3f00001f9f83ff3fcfde79ff9dd878780001e1fe0000000000003c3c3ffff0f00ffffffffffffe1f9fb3337e7fc000000000000
  | 1, 3 => 0xf001fe03c0000001f801ffe187f80ff01fe000000000000003f0f09999c3e2730ce46ce62d41f9f8000787f9fe03fcb3fc3f0fcfd999bf3feffcdfe5dff5f878780001e1fe7800f00cf00cc3c3c0000f0ff3300640466055e0003fff80000000000000000
  | 1, 4 => 0xcccde1e03ff3fcfdf7dfe19987ff8ff01fffe7f80fffcffffffffffffffffffc3c79e7f86661f9f8000787f9fffffffffc3ffcc33986730753333964b994b07e7ecccdf9ff000000000000000007ffe0ffcff3f79e7fe777e00003c387fe61e1fcf3c3ccf
  | 1, 5 => 0xf0001fffc00000001fffe0001f8000fffe000000000000fff03c0c0ffff0f00c00c806880781e0003fff87fe7fffc0003fffc0ff01ffe3fc000001ffe1ffe180000cccc000000000000000003c3c0000f0ff3fffffffffffe1fffbff37fffdff9bfffbffff
  | 1, 6 => 0xfcfc0003c3fcffcdfe5c000007e7e0001e1fe6666cb2a00000000078780ffcc00079e0786061f80000078001ff9bfc83fc3f0000199980000ffcc0001ff5e78000f0f01ff9fffff3cff0ccc3333000000003f3f7df780001ffffffffffffffffc0003fffc
  | 1, 7 => 0xfff00003c3fc0001ffe0000007e7e0001e1fe7fe6fc0cff0fc00007e7e0ffcfc3c79e7f866600003ff30000000000003ffc00fcfde1e3fffffffdffdfff9f80000000001f87860f30ef00cc00007e7e000033330000665501999b33366715ff9b2cabfebe
  | 1, 8 => 0xf0303ffffffff003201a3ffff80000fffc1ff9fffef3cfffffc3f3f0000f0ff3fffffffffffe1fe00000780000003ffc3fc03ff0f1ffffc3fcfffff819ffff80000000000007fe60000ff0f000007e7e0ffcfc3c79e7f8667ffffffc07f801ffffffffffc3
  | 1, 9 => 0xf00fe01fc03ff0001ffe1ffe187878fffe1e01ff80fc0c00f03ffc07fffff003ffffff87ffffffffc00cffffe0067fffc000300001e0003c000001e781e18187fe6fffdfffd8000000000003c0c0ffff0f00cccc9a6afffffffffff3f07fe7fffffffff3bb
  | 1, 10 => 0xffffe0607c00c00021860002000000fffc1ff98000000000003ffff8181f0030000000000001ffffffc07f80000000000000000000000003f0fff1e79ffe1f87e7e000000007ffeffef000003f3f6666cce2bff37f97665541ff9bff37ff140003ffc3ffc3
  | 1, 11 => 0x1f9f83ff3fcfde79ff9ddf8181030200007fffffffffffc00007e7e00003c3c0000786601ff9bfc07f801999bffebffc30f0fc0003c3fcffcdf81dfe1f878780001e1fe7e00f80cfc0efffffffffffffff3f79e7fe77600003c3c07fe7ffffffffffff
  | 1, 12 => 0xf0f00003c3fcfffdff9ffe1f866663332663ae666cb2a335540000666600fc3f3f79e7fe57600003ff30000199980003ffe800001fffffffffffffffe00007ffff0001e1fe7f80fc0cff0fc3f007f80f00000007f907ff8600003f3f07fe7ffffcf3fffff
  | 1, 13 => 0xf0303fffc3c0300fe07e601e000000f0c01fc16060f3caf0c8c3f3f0000f0ff3f3f7df780001fffffffffffff999b2ca8000000001f9f83ff3fcfde79fffdd86060000181c46600c808cc0a83c300000f0e23fc07e047f87e1e1e0000787f8000000000000
  | 1, 14 => 0xff000003c0000001ffe0000000000fffe1ff9fe7ef3cfffffc33336666cce2b30064046605400003333000019998000332a80ff01fffbfff3fcfdfffffffd80000fc001e000000f3c0fce0c3fffffff000000007fffffff9ffffffff80000000000000000
  | 1, 15 => 0xffffe1e1fc00c030218601e6606666cccd99c56060c30ac088bc000000000003fff8000000001e1e0000787f9ff9bf033fc3f00001e1e03ff3f0f00001e1987ffff0001e0007fffffff000003ffc7f80ffff00007ff87ff861fe03ff37f800000000000000
  | 2, 0 => 0xfcfdf9fbfffffffdffdfffdf8078700001e01ff8003f3ff0f3c0000000ffffffff8000000061999b333667146664d354cd5500001ffe03ff3fcfde79ffff987878f0f1fffffff8ffcfffcfc0000000000fc3c007806780661999bf3f67ff7999b2cab32aa
  | 2, 1 => 0xffcdfe03fc000001ffe1ffe1f818133320600801900d100503cccc9999331d7fffffffffffffffffffffffff999b2cab32aa0ff0000000000fcfdfffe000000000000001f8000000000000000007fff0f00ffffffffffffe1e1e3c3c7f81e1fe03f0c3f0c
  | 2, 2 => 0xffcde1803f82cccdfff5e19187e7ecccdf9ff7860f30ef08cc3f3f0000f0ff33337f957f8061fff800000001ff9bfff800000fcfc0003c3fcfff1ff9ffe1f80000fcfc1ff9fe7ef3cf000003fff0000f0ff33337ffd000001fff8000787f9fe03f033fc3f
  | 2, 3 => 0xc0c1999b0388cccd9011995578787fffe1e01ff80fc0cff0fc00007e7e0ffcff3f79e7e655000003c3c07fe61e1c30c03cccffffe1e1fc00c00000000000007e7efcfdffffff80fc0cff0fc3fc07e00cf0000007ff87e707e1e1c3c3807e1e01fc0f3c0f3
  | 2, 4 => 0xcccde1e03ff30000000000007ff8000fffe007ffffff0000fc3ff37fe6ffe28000000000001e0607fff87807ffffffffffff00001e1e03ff3cccc0000000007fe6ff01fe007e7efffffff0c3fc07f80ff003fff800780079e006403f807fffffc003c003c
  | 2, 5 => 0xfffe00000000cccdfffe000007ffe0001e1fe7f80fffcff0fc33337e00cf0000000000000001e1e3c3c7fffe0000000000000cccd999b338a00019641994178787fffe1e0180000000000003c3c6666f0ff3ff37e067fd7e1fffbfc07f8000003ffc3ffc3
  | 2, 6 => 0xf000001fc0000fffe0000001e06666cccd99c57e7efbefccaa83c3c7e7effffffff7fe7fff7e1ff9bff37ff15999bffebffc30ffcdff9bff8acccdfff5fff5fffffffffffffff80fc0cff0fc3f3f7e7effffff3f7df7fe7761e1e0000787f9fe03fff3ffff
  | 2, 7 => 0x1e1e03ff3f0f1e781e19980000ffffffffffffffffffffffffff8780ffcfffffffff86661ffe0000787f9fe03fff3fc3f00001e1e00000f0f00001e19807fffcccdffffffe6ffffffafc3fffe666fffff3337fffe6557e01fffff807fffffc003ffffc
  | 2, 8 => 0xf0001fffc3c00ffffe781ffff80000f0f01ff9f878000000003ffffe666fcffbfffffffffd7fe1e1ffff8780601980c8802800fcfc181bc00c0f0c18401e4607f80ff01fe000000cb20cca0833330000c0e233336595660540019803300715999800280028
  | 2, 9 => 0xf0001fffc000033320001fffe067e6ffcd9fc56666cbfaccfabf3337fffcffec0000000000001ff9b33366715999bffeb32aaf0f0ffffc3c0333fe6fee67eafffff000000007f80fc0c00003ffff9999ffffccccffff99aae1999b33367ff7999befbf32ab
  | 2, 10 => 0xff0f1ffffc3fcfffe0001fffe000000000000000000000000000033007e00feff3f0007800700000333300001fffc0003fffc00001e1803f82f0f1e79fe19187e7ecccd99c50000000000003ffff8787f0033fff861f879f81999bf3f67ff7e1e3cf3fc333
  | 2, 11 => 0xffffe00000000fffffffe000187fe6cccdf9c56666fffaffaafff3f7ffffcffbfffff977fffe0000333300001ff980003febc0cccd98033000cccd96559941799993332663a999934d5335543f3f60600cfcbff37f9778467fe7e4cccf9ffbfe67f377fd7f
  | 2, 12 => 0xcccde1e03ff3cccd965400007ff99ff33fe3a9999fff5fff5c33337e66cfe2b3336595665541999bf3f67ff7f9fb2cabf3ba0cccd999b338acccd9654000006666fcfd9fc57e7efbeafceec33336666cce280000000000001f99800078001999bfcabfc03
  | 2, 13 => 0xffcdfffbfffb0001ffe1ffe180000c0c019c16060c30ac08883fff7fe6ffffb3336595665541999b333667159998000332a80c0c000030388ff019011fe1f00000f0f01ff9f878f3cff0ccc33337fffcfe2f3336595667d41e1e0000787f9fe000003fc3c
  | 2, 14 => 0xf0f00003c3fc0001f801fe018000000001ff98000f3cf0000c333366660000333365956655000003c3c07fe7ffffffffc3330fcfdff9bf3feffcdfe5dffff800000c0c0000060600000c22033337fe6ffe2b33365957ffd61e1e000078001fe03f033fc3f
  | 2, 15 => 0x1fffc3ff3f0f1e79ffffff99990302663a818134d503114000078780ffcfc3c79e7ffffe1ffff3337fffe0003fffc000300001e1e03ff30001e79e000180000f0f01ff98000000000000000078780ffcc0000000786001ff9bff37ff158183cf2bc323
  | 3, 0 => 0xcccd99983002cccd9654014007fe6f0f01ff9fe7efffff0ccc33337e7ecce2b3336595665541f99b3337e715999bfcabfeab0cccdff9b338acccd9655fff578000000000007fff0000000003f3f6666fcffbff37f9700001fffffffffffffe1e3cf3c0000
  | 3, 1 => 0xf0001fffc3c00fffe0001fffe00000ff001e0000000000fff003fc07fe6ff0033337ff87ffd7ffe64000000006667ffd400000cccdf99b3f8afcfdf7dff9d586666fcfd9ffdfffefbefffefc000078780ffcfffc79e7ffe7fffffc00000001999bffe80000
  | 3, 2 => 0xff01fffbfc00fcfdffe1fffd86666fccd9fc5000000000000033337e66cce2b33365957e755e6667fffffffe6664d357ffff0cccd999b338affffffffffff86666ffffffffe666cb2affffc3fc078780ffcfc3c7ffff8667f999bfffe6715ffff2cabfffe
  | 3, 3 => 0xf0032006400753332000a000a07800cccde0006666fc00ffaafffffe7e7fce3b3f3e79d67ddc19998303600101818208030880ffcdff9bff8acc01fff1fff587fe6ffcdffc56666cb2accaa83c3c0000f0ff3fc064047f87dffffc3c3f80181e1c30c3ffff
  | 3, 4 => 0xffffe1e3fffff0f1ffffe199ffffffffe1e01ffffffff00f00333360600ce0b333659560445e01fc03f807fffffffffc003ff0f0ffffc3c0300fe07e6000006666cccd99c56666cb2accaabfc3f807ff0fffffffe07ff87e001e0000007f9fe000030003c
  | 3, 5 => 0xfff0000000000fffffffe00007ffffffffffff8000ffff0000c3fc07ff8fffcfc3c7ffffffe7fffff3f3f80199f9c30c33eec0cccd99fb33fbfcfd965f995d00000f0f01ff9f878c30af0ccbc3c399990f00c00c81f980281fffff33366715ffffffff32aa
  | 3, 6 => 0x1e1e03c0300f00786018078181333206008000000000003c3c3ffff0f00c3ff87f987f981e1e0000787f9fe03f033fc3cf0302060400000002002000207ffffffffffffffff0000000003f3f666600003ff37f977fd781fe1ffc07f8060003ffcfffc3
  | 3, 7 => 0xff0dff9bfc0200cdffe5ffe1f87ff00fe1fffffff03ff000f033336666ccfebf337d977e577fffffffff87f80000000000000cccc181b00080000000000007ffff00ffffffffffffff000fc3f3f7e7ecffeffff7ff7fe777e1e1ffff87fe7e1ffcfffc3f3
  | 3, 8 => 0xff01fffffc000001ffe1ffffffe7effffe1fe7fffff2effffc0000000000003fffffffff87fe6667cfc9ffee0000000000000fcfd999b33faffcdfe5df95dfffff0f0fe0060787ffff0f33c0000666600003fc000007f8781999bf3f67ff60003ef83f383
  | 3, 9 => 0xffffe00000000ffffffe0000000000c0c019c100000000000003f3f6666fcffbff37e067fd7fe000333300001fffc0003febc0cccd999b33facccd9655995506666f0f01ff9f878f3cff0ccc33007f80cf0000007df07ff861f9e33337e7f9ff9bfcb3febf
  | 3, 10 => 0xffcdffffffffcccdfff5ffffff8780001e1fe7ffffc0cff0fc3fff8000f0033ffffffffffffe6667fffffffe0000000000000ffcd999b338a0001ffe00000078780001e1fe0000c800cc0083fc07f80ff00000079e07ff861ff9bfff7fff7999bffebffeb
  | 3, 11 => 0xfffe0003ffffff01fffffe1f878780001e1fe0000fc0c0000c00000000000033336185000000181b3330600401980c8802800ff000003fc000001ffe0000186666fcfd99c57e7ecb2afcee83c3f0066f0ffbff37e077f87e19998000007e1f99becbbc033
  | 3, 12 => 0xcccd999b338affcdfe5dff5fffffffffffffff800f00cf00cc000066660ce0b3336185665541999b333667141818208030880cccd999b338affffffff995506606cccd98010066cb22cca083c3c000000fc3fc07e067f87e1e1e0000787f9980320200000
  | 3, 13 => 0xf000066640c713332618a66aa86666ffffffffffffffffffffc0000000000003fc07e067f87e1999bfff66715f9fb2cabfffa0000000000000f0f1e79fe00187fe6ffcdffc57fffffffffffc3fc07f80ff00000000007ff8019803f3f67801f9fbef83f3bb
  | 3, 14 => 0xf0f0ffffc3c03000e006001e07ffff0001e0007fffffffff00c33337f800000333365957ff81e6664ccc998ea000000000000f00020064000100320002000007ffecccdf9ff7fe6fffeffaffc0007fff0ffcfc3c79e7f86661999bf3367f15999befabf3ab
  | 3, 15 => 0xffffe1fffc3fffffe187e1e7e78787fffe1e01807f000000f000000000000003333659566555e0003fff80001fe000003fffcfffffffffffff00000001ffe07f9f90303e1fe7f81fc1cff1ffc000000000000ccc8000000001fe03ff37ff05999bffebffeb
  | 4, 0 => 0xfcfd999bf3feffffffffffff86600cc0198000000cb20cca083ff37e66cfe2b3337ffd7e75619803f3f67fe7f9fbefbff3bb00001e1e03ff3f001e799e19986666cccd99fd7e7efbeffcaec000078780ffcfc3c79e7ffe661ff9bfff7fff7f9fbfffffffb
  | 4, 1 => 0x3f0f0f1e79e000000000f0f01ff98000f3c00000030300000c0fe3fc07c067f87e0000000000001fffc003c003cfffff999bf3fe00000000000006666fcfd9ffdfe7efbefccaabffff8787f00303c00600078181999bf3f67ff7999befabf3ab
  | 4, 2 => 0xffcdff9bff8afcfdfffffff586666fffd9ffdfe7efbeffffec000066660ce0800000000000000003c3c07fe7e1e3cf3fc033f33320604c004333269aa66aa87ffeffcdffff7fe6ff2effafc33336666cce2bfc000007f87800003c3c07fe7ffffcf3fffff
  | 4, 3 => 0xf0f00003c3fc0f0018001e0678000fffe19c17fffc30affff83f337e7efffeff3f7ff7fff7600003fffffffe0003ffffffff0fccd999bf38a0001f801fe01819990000663a800034d5000043c3c0000f0ff3ff37f977fd7e00003333000019998000332a8
  | 4, 4 => 0xf33326664cc75000069a066a087ff80001e1fe7ff8ffffff0ffc00cf8790ffdfcfcf9e7f866e1ff983c378010181830c03cc8f0000666400000000000000007999933006600199934d53350433336666cce2b33365957fd541ffffffffffff999bffffffff
  | 4, 5 => 0xcccd999b338a0001965400017ff99ff33fe3a8000000000003ffff8007f00303c38618000181999bf3f66715fffb2cabffbe00001999800000000000199407ff99ff03fe020181fff0fff1c33336666ccfebc00780678067e66640cc980ea666410540c54
  | 4, 6 => 0x1e1e03ff3f0f1ffffe199878780001e1fe0000fc0c0000fccccf9f93ffdfcfcfbeff9eefe006400c800ea6664d354cd5500001e1e03ff3fff1ff9fff9ffff87fffe1e01807ffff300f003ff30000000000007ff8000001fe03c00078000003ffc00000
  | 4, 7 => 0xfffffe0003c00ffffffffe181f8000fffe1e01807f03c300f03c03c007f00ff3fff8006000781f9fb3337e71d9f9b3cab3eaef0f0e1e1c0000000e0060006007e00ff01f8000000ff20fff0c3fffffe6fffff3337ffffffd61e1e3f3f787f9fffbf033ffbf
  | 4, 8 => 0xcccc00000000cccd965400007ffff0fffe1ff87870c300f3f03ff37fe6ffe2b3337ffd665541f99b3337e7f5f99bfcbbfebb0ff01980330000001ffe199410007e00cc01ff7fe6000e000f0000078780ffcfc30798778467fe1e000000001ffffff3c0000
  | 4, 9 => 0xffff999bffff00000000000000000000001f80000000000003c03fffff0fffffff8007807f800003fffffffe00000003fffc0cccc00000000ffcd9655fe1e7e666000000007ffffbef000003c3c000000003ff37e06000000181bf3f07fe7e1fbcfbfc3b3
  | 4, 10 => 0xf0001fffc3c03fffe0001fffe00000ff01fe0000000000fff0c33337e7e0ffcff3f7df7fe7761f9fb3337e7fdff980003febc0ff01ffe3fff30001ffe1ffe180000f0001e0000000000000003f3f0606f0ff3fc37e167f97e1fe03fc07f8000003ffc3ffc3
  | 4, 11 => 0xcccc00000000fffffffffffff818133320600807f03f300f0033337e7ecffeff007c067e0761999b33366715ffff2cbf32befcccdffff338a00000000000000000fcfc000000000000000003fff7f80ffff3ff37fff7ffffe0067fffffffe66640017ffff
  | 4, 12 => 0xffcdfffbff8afcfdfff5fffd80000000000006666000000003fc3c1999f0ff3fccfe067fafe00003ff30000000000000000000c0d99983002cccc0645995478000ffffffffffff0000ffffc00007fff0000000000007fff81999b33366715f9fb2cab32aa
  | 4, 13 => 0xf0f00003c3fccc01f811fe1580000f0f01ff9ff800000ff0f03333787800003f3f65957866000003c3f87fffe1e3cf3fc33f0cccd999b338acccd965599550000000000000199934d5335543ff37f80ff003333659500001e0003fff80001fffc000332a8
  | 4, 14 => 0xff01fe03c0000001ffe1ffe180000cccc00006666000000003c000199900000ccc800019aa81fffc00078018000030c000000cccd999b338afccd9655f95d7999903026002018104100311033336666cce2b3337ffd7ffd61fe03fc07f801e1e3ffffffc3
  | 4, 15 => 0xf33320064cc75333269aa000afffff000000007fffffffff0f03f3f7ffffffffff37f977fffe00003c3c07fe78183cf2bc32300001e1e03ff3f0000001e0187999900000000199934d5000003ff37ff8fffcff3f7ffffffe7e0003fff80001fffc0003fc3c
  | 5, 0 => 0x1fe00000000000001ffe078787fffe1e01f87ff3ff00f000000000000fc3fc000007f87801e1bff30780401980fc803c0000cc00000000cccc0014000000066cccc01c56666000accaa3ffffffffffffc0007ff8000001e1e0000787f9ffe3f033fc3f
  | 5, 1 => 0x3ff3f0f1e79e000180000fffe1ff980000000ffffc3f336666fce2bff37f957fd7e1999b33366715f9fbefbff3bb0ff01e003fc000001ffe1ff81878000001e0000000fc00ff00c000078000f00000079e0786060019803300714000000000000
  | 5, 2 => 0xfff33fe67fc750001ffe1ffe186666cccd99c57fffcb2affff83c3c7878fffffc3c79e7f86661f9fb33366715ff9bfcbbfebe0ffcc00000000cccd9654000078000fffe00007fff0000f0cc3fcfc9999f3ff4ccc9a6a99aaa19f9f33367f17999b2fef32aa
  | 5, 3 => 0xcccd999b33faffcdf65dff5f86666fc019e007e7efbeffce0c00000000000003c38618079981f9fb3337e7fdff9b2cabfebe0cccc00000000cccdf7d400007ffffff0ffe060787fff0fff3c3fc00780f00000000618079801999b33366715999becabf2ab
  | 5, 4 => 0x1f9980000cccc0001f9d4078600001e1c46600fc08ff0ac3ff36666cce2bf3f7fffe65541f9fb33366715999b2cab32aafffcdffffff8afffffff5ffff80000000000007fffffff000003f3f6666fcffbf337d977e57600003333067059998000332a8
  | 5, 5 => 0xf0f1999bf3feffcdfe1dff5ff8000f3f2000079f90000f3dd3fffffffff0033fff86187fff9e00003c3800001e1c00003ccc0ff01fe03fc000001ffe1ffe187fe6cccd99c56666cb2accaa83fc07fe6ff0000000000000000181b33306705819b0cab02a2
  | 5, 6 => 0xcccdf9fb3ffbffffffffffff87fe6ffc1ffc16666fffafff8c3ff37fe6000033337ffd7ffd01999800066715999b2ca800020f0f00003c3fcff01f801fe1f80000000001f87800f00cf00cc0000666600003ffffffffffffe6664ccc998ea6060c314c111
  | 5, 7 => 0xcccd999b338acccc0014001407e7efcfdfffffff8ffcfffcffffffffffffffffc07e060000000003c3c07fe7ffffcf3fc33f00001e1e03ff3f0f0001e001800000f0f01ff9f800f00c000003fffff80ffffc0007ffffff861fe000007f8000003ffc00003
  | 5, 8 => 0xf0f0ffffc3c03000007e001e007fff0001ffff8000fff00000c33336666cce2b3337fffe65561999bf3f67ff7999b2cabf3bb0ff01fe03fc0000019641ffe1000000000000000000000ffffc000078780ffcc000000078667fe003ffff8001fffff003ffff
  | 5, 9 => 0xf333266640000333269aa66aa00000cccc00000066000000a003f3f6666fcffbff37f976655401e1c0000780600000fcc00000f0000003c000ff000001fe1e0667fcccd99ffe666cb2fccaabffffffffffffc00000007ffffe1e03fff8780001fc0fc003c0
  | 5, 10 => 0xffcdff9bff8acccd9655fff5078780001e1fe7f80fc0cff0fffcfc9999f3ff7fc07e067f87e1ff9bfff7fff7e1e3fffffff3f33326664cc750302082066aaffffffffffe0787ff0ff30ff33ffff800000003fffffff80001e0000ccc80000006400000140
  | 5, 11 => 0xf0f00003c3fcfff1ff9fff9f80606cccc18016666cb2accaa8000000780ffcfc3c79e7800661e1e0000787f80003c003c0030ffcd999b338a0000000000007ffff0f0fe0067fffffff0f333ffff8000000003c386180000000003ffffffff99980003ffff
  | 5, 12 => 0xf00fe006403ff3332001e000a7ff80fffffff98000000000003fffffffffffff300640466055e0003fff80001ffffffffffff0000000000000fffe0001fffe07fe6ffcdffc56666ff2affaac3c000000f0000000000000001ffffffffffffe0003f003fc03
  | 5, 13 => 0xf0f00003c3fcc00180118011078780001e1fe7f87fc3cff3ffc0007fff00003fff8007ffff81fffbff37fffc000000000000f00fe01fc03ffffffffffffffffffff0f01ff98000000000003ffffffff00003fff80007fff81fe03fc07f800000000000000
  | 5, 14 => 0xf030200000000003201a2000007e7ec0c1f9ff7fe6ff2eff8fc3fc00000000033337ff8000001fffffc07f8000003ffffffc30f0000003c3f0ff01f819fe1ff8000fffe000066660000fffa3ffff8787ffffc3c3ffff8799fe0003fff80001fffc0003fffc
  | 5, 15 => 0xfcfc00000000ff01f818000007fffffffffff80000c30fffffc00c8019001d7fff8007800781999800000001f9fb2ca80000000cd8198338acccd8615811500000ff0000000000f000fff0c3c3c0000f0ff3fccfe6effaffffffffffffffe0000000003c0
  | 6, 0 => 0xffcdff9bfc00cccdfff5fff586666ffff99c56666cb2affffbc03f8007000303c38000000181fe03fc07f8000003ffc3c3030ffff999bffffcccd965599557800000320000199900000005000006666cce28000000066555e006400c800ea000000000000
  | 6, 1 => 0xcccc000303f8fcfdf7dff81d80000fffe1ff9f878f3cff0fcfffff800000fc3ffffffff80661e1e000060711fe03f033302a00001fffc0000cccc0001fffe7ffffffffffff807fffff00f0fc03f800000ff3fff8007800781fffbfff7fffffffbffffffff
  | 6, 2 => 0xff01fe03fc00cccdffe1ffe18007f000001ff8000000f0000000007fffffffc000000000001e666400000001e7e7df7c00000fccdff9bf38acccdfe55fff587860ffcde1c46666fc08fffafc00c8019001d7fffffffffffe00003c3c00001ffe00003ff3c
  | 6, 3 => 0xf00fe01fc03ff00000000000006666fcfd9ffdfe7ef3cffceefc0007fff0f000000000000001fffffffffffff999bffebffeb0f0f1999bc3fccccc0001995407fe6fffdfffdf878f3cff0ccc33336666fcffb33365957fd7e00003c3c07fe601e3cf3c0303
  | 6, 4 => 0xcccdffffffff00000000000006666cccd99fd00000000000003fc07f80ff003fffffffffffe00000000000000003ffc3ffc3ffffffffffffffcfdf7dff9dd87f80ff01fe000000fffffff0c0000666600003333000066551ffffffffffffffffc003c003c
  | 6, 5 => 0xffcdff9bff8acccdfff4000007fffff01fe060000fff0fff0c3f3f6666fcffbfc07f967fd7e1999b333667159f9f3ceb3eee0cccc00000000fccdf65c00007ffffff01fe007fffffff00000000078780ffcfc3c7806786661999bf3f67ff7f9e3ef3ff33b
  | 6, 6 => 0x1ffe03ff30000000000007fffffffffe0787870c300ff33cccc9999330140cc826881a89e6664ccc998ea6664d3540000fff01fe67fc003333ffe1ffeb80000fff01ff9f878f3cff0ccfffff800000003fc07ffe000001999b3337ffff999b2cab32ab
  | 6, 7 => 0xfcfc000000007999930300638999934d53044433336666cce2b333659566555e01fc03f807fffffc0000003c0c0c1999b0388cccc000199547fffff0f1ffff8000000000003fffffffffffff3330000665501999800000001ff9b2ca80000
  | 6, 8 => 0xffffffffffff0001ffffffff80000ffcc1fc16666f3cafffac3c3c0000000000000000000001fffc0007fffffffffffc003f0ff01fe03fc000001ffe1ffe078000333200007fff0000ffff3ffffe66600003fffffffe6551ffffffffff800000000000000
  | 6, 9 => 0xfffffffffffff0f0e18601e6678000f3f21ff9f9f9f3cff3ddc33337e7ecce2bc3c000078661f99ff33fe67ffffff2cbf32bef3333ffffffff03020821ffff87e7efcfdffffe666cb2accaa83ff37fe6cce2b3337ffd7ffd41f8033007e0000003fc83fe83
  | 6, 10 => 0x1fffffffff0f1e79ffffffe600ffff98007fffcb20ffff83ff37fe6fffebf337fff7fff61f99bf337ff15999bffabffab000000003ffff000000000001fffffffffffff800000000000000000000000033330000000000000333300001999b2cab32aa
  | 6, 11 => 0xf001e1e3fff3f0f1ff9fff9986060000181fc7e00f80cfc0efc03f800000003fff80078000000003c3c07fe600000003c3330cc01f9e33ff3f0f1f7dff9d980000f0f001f87878f00cf0ccfffffe666cce280000000000000000000000001e1e000000000
  | 6, 12 => 0x1e780000000000000000000000ffff0000ffffffe7ecffefffffffffe7760000000000001e1e3cf3fc3330cccc0003338a00019654000107ff8fff1fffffff8ffffffffc3fff8000000000007fff80001e0003fff80001e1e00003c330
  | 6, 13 => 0xf0f0e0000000000fe07e600007800700fe0001807f0003000003c3c6060fcffbff07f877fc7fffe1ffffff80601ffffcfffc3000006664cc750000000066aa87f80fff1fff98000000000003ffc07ffffffcffffffffffffe1e1e3c3c7fffffe03f033fc3f
  | 6, 14 => 0xffffe00000000ffffffffffff80000ff000000000000000000000000787f0030000000007999fffffffffffffffff2cabfffeffffffffc0000fffffffe000000000cccc00000000000000003ffffff8000003ffffffffff81fffffc3c07fe7e1e3cf3fc333
  | 6, 15 => 0xf0001fe000000fffe0001ffe000000f0001ff87800f3ccf0ccc03c07f800f00000001f80078000003c000000000000003c300000000000000000fe07e601e007878f0f1e1fe7ff8fc0cffcfffffff8780ffcffffffff8000000000c0c018e26060c314c111
  | 7, 0 => 0xffffffffffffffffffffffe1fffffffffffffffffffffffff0c00000000000000000000000001fe03fc07ffe1e003fff3fff30f0f1fe03c3fcff01f819ffff878000001e0000000000000003fffffff8fffcfffffffffffe7e0003fff80001fe000003fc3c
  | 7, 1 => 0xff01fe03fc000001e781e181ff878fffe00007ffffc0cffff03fc07fe0ffe0b0307ffd7ffc7ffffffff87fe7fffffffffffffffffffff338affffffffffff7e666cccd99c57fffcb2accaabc000787800003fff800078661e01ffc3f87fffffffcf3fc33f
  | 7, 2 => 0xffffffffffffff0f00001e19807ff8000000007f80fffc000003c3c000000003fc07e067f879fe1e3ffffffffffffff3ffffffcccc00000000ffff9654000078787fffe1e01ffff03f3ffff3ffffe666cce2bfffffff80001f999bfffe7ff7ffffefbfffff
  | 7, 3 => 0x33006600cc00000069a066a087f80fff1fff9f878f3cff0ccfc0007fff00fc3ffff8067fffff999bfff80001ffff2cabfffcfffffffffffffffcdfe5dff5ffffffc0c019c17fffffffc088bfffffffffffffffc7fe7ffe7e00003c3c07801e1e3cf03c333
  | 7, 4 => 0xf0000000000000000000000007ffff0001ffffffffffff0000fffffffffffffc00079e0786061fe03ffc7f801e1e3ffc3fff30c0c0000303880000000000007fffffffffffff878fffffffcc0c0c0000301d0cc01a021982bffffffffff801ffffffffffff
  | 7, 5 => 0xffffffffffffffffffffffffe00000000000007800f00c000000000000000000000780078007ffffffffffffffffff033fffff0001fffc0000cccc000199547ff80ff01fe007ffffff0fff0fffffffffffffc000659066505fffffffffffff81830c2b0222
  | 7, 6 => 0x3c007800ff0000007fe07fe061fe03fc0000000003ffc3ffc00000000000000000000000000787fffffe1fffffff03ff00ff000000000f0ff000000007f87ffffff33366715999b2cab32aa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38889f9fa0128fcfcb2c1f9dc7ffffffffffffd554a28faa0fdff7ffeffffffeaaa5147d507e9e1e1555faff954028032a83ffffff55502a43fffffffeabe07d554ffff40967fff5d70ffff23fc07f80ff241555fff87ff86ffbfff7ffffff55528a3ea83f
  | 0, 1 => 0x555600017ed30001451e0001afe7edddffbff7d64f30efa8fc9555f8785ffce8285147d00664aaafc3c2ffe7e1e3cf3fc333fffffffffffffaaa9451f541fd8787aaa81401807f03f300f03ffffd5540a90ffffffffaaf809e1e1555faff9fe03f033fc3f
  | 0, 2 => 0x9ffcdff13fe92dddffff5ffe1a78785557ebfe5500a00caa0fcf777fe7edffeea2a5147d40761a1a15156aff1f803e033f03b7fdfffbffffffaaa9451f541fed5540f0f40062faf5d705ff317f3f6eeffdffaaa251075507e9e1e1555faff9fe03f033fc3f
  | 0, 3 => 0x2555741402a43f0f1e79ea1803807f00fe01b7d554000f000f23fc055000a001555fff82af807bbbff2a6fda7f9fbefbff3838ff01fc037c905557ffe1fbe19eeefa8a81521fe7efbef54e00f777fe7edffeff3f7df7fe776ffbfff7ffffff55528a3ea83f
  | 0, 4 => 0xf000aa03d4905501f801fe019eeeff8f8bff9d454a28fa00cebfd5fff8fffcfd7dfffffffe63999b33366715999b2cab32aafffa9fffffdbcaaa94501541fbfefffdffffffd554a28faa0fe3fc07d005f241555fff87af86bf9fb777feffdff9bfcbbfebf
  | 0, 5 => 0x25557e1e17ff3f0f1e79fe199bfefffdffffffd554a28faa0fe6aa27fe6a0423777aeb87ffd09e141555fab79fe03f003fc3f00000aaafd5bc00000001541fed554ffdf40967fef5d70ffff03f006e80fd2415517f907fd0795543fd5d0259fead75c3fffc
  | 0, 6 => 0xfffffffffffffaaa9451f541f92aabf0f0bff9f070e38fe08cd3c3c2aabf5ff3f807c067f07effbfff7fffffffffbffbfffbffffffffffffffffffffffffffdffefaaa81521feffffff55f023fc07f80ff241555fff87ff864aaafc3c2ffe7e143ca3fc033
  | 0, 7 => 0xfffffffffffffaaa9451f541fefffeffdfffff5544a28eaa0feeaa27ffea04a3f7faeb87fff1fffffffffffff55528a3ea83fc2220060480045756bae0afe212aabf0f0bff9f070e38fe08cfeaaa7fffa04b3fffaeb87fff8bf9fa22204485ff9bfcb95680
  | 0, 8 => 0x5fcfdbbbff7fefecdf65dfd5fdffeffffdfffdfefffffffffefeaaa7fffa04b2aaa0000550790040008000000aaad75c157c07fdfffbfffffffffdffdfffdf92aabf0a0bf69f878f3cff0c0efff7d5540a90ff7fffffaaf81b5553ff7d0259ffbd75c3fffc
  | 0, 9 => 0xaaa01ffe28120f5f6bae1fff87ffffffff55b7ffffffffffff3eaaa555400003fffaeb82af807bbbff3f6fff7f9fbefbff3bb00000000000000000000000002fc7cdddfebfe7fe6fd2cffafc733344440880b333659522501ffffeaaa0548755528a3c0000
  | 0, 10 => 0x5fcedbbbff7beaa894415541fefffeffdfffff7feffffeffffcf777fc7c5ffcff3f7df7fa767f5553fffd0259fffd75c3fffc8ff01fe03fc905557ffe1ffe1cffe6aa8815016eeffffa55f00d757fc7c5ffcfc3f79f7f87667bbbff3f6fff7d9dbaebfb2bb
  | 0, 11 => 0x4a0a0aaae812cff00b801fe1e2fe7edddffbff7766eb2eeeafe2a807f80a0001555aeb87ff803991333366311999b2c8332aa4f0f000000240ff01f818aa0012aabf0f0bff9f878f3cff0ccfffffffffffffffffffffffffeaab53c03af938b4b3cf03c30f
  | 0, 12 => 0xdaaa8b4b155b00f0e18614a79afe7edddffbff7fe6ff2effafc151568685dfcbc30798778466ffbfff7ffffff55528a3ea83f3dddff9fb7ffba8a9451f501dbfefffdfffffffff6ffafffafefff7d5540a90ff7fffffaaf81bf5f3ff7faff9ffbff5f3ffff
  | 0, 13 => 0x6f5f7ebeffffffff1ff9fff9ffffffffffffffd554a28faa0fc0000000000001555aeb82af80bf9fb777feffdff13f83bfc3ffffffffffffffffffffffffffafe7edddffbff7766eb2eeeafe7fe27f86ff261757fff87ff97b55503c3d00181e1c30c03ccc
  | 0, 14 => 0xbffdffffbfffbfdfffffffffdafe54dddffade7fe6ff20ffafdff7ffc7c5ffcffff7ff7faf6680040000800080400000000047fdfffbffffffaaa9451f541fcd544ffcd40846eef5d70fffa3ffea7fffff6f3ffffff87ffff5feaeaa805487ebeffffd57c0
  | 0, 15 => 0x5fcfdbbbff7feffcdfe5dff5faf676dddfd9d75544820aaa0fafff7d5540a90ff7fffffaaf803999b333667151112082a202ac0ff154ac2b6caa5607f801fe2fe7edddffbff7fe6ff2effafd7f3f6eeffdffbfe27f077f87e9e1e1555faff9fe03f033fc3f
  | 1, 0 => 0xfffff55502a43fffffffeabe03fefffdfffffffffeffefffefce2227c7c00483f3f2cb07a760bf9db777fef7dff9bfcabfebffffffffffffffffffffffffffcffe6ff89ff494444a28aaa00c733344440880a2224105000013ff13ff37fb31bbbfffc3ffeb
  | 1, 1 => 0xdd01f8037c905455f7c1f9c1fffffffffffffffffffffffffefff7d5540a90ff7fffffaaf815feafffc7ffe7ebeffffffff3a0302444008015576bbe2abe07ffffaaa81521ffffffff55f01ff3f7efffdffbfff7fb77ff7f1fe02a9585258aaafffc157fc
  | 1, 2 => 0xfffff55502a43fffffffeabe0611100302400201810410031117f7feeeffffffff37fd7ffd7ebf9fb777feffdff9bfcbbfebfbffdffdfb7ffbfdfffffffbfdb7afbf5f7ffffd550a28faa0fec3c3d5540a00d57faff9aaf80bf9fb777feffd5512883aa83f
  | 1, 3 => 0x8fa01fe03d4905557fae1ffe1c7f80ff01fe480000a280aa00eb0f0b332c6e2730ce46ce62d4bf9fb777feffdff9bfcbbfebf5fcfdbbbff7feffcdfe5dff5fa78785557ebfe7d00f00cfa0fd3c3c2aabf5ff3b8074067707ff5553fffd0259fffd75c3fffc
  | 1, 4 => 0x3dddff1f17ff3fcfdf7dfe9d9e7ff8ff57fffe7fabfffcffffffffffffffffffebe79e7fd67ebf9fb777feffdffbffdfbffff6cc33986730e56665964b994b3fefffdffffffd554a28faa0fefff7fffefffeff3f7df7ff777bfffc3c3ffdbe1e1ebafc3ccf
  | 1, 5 => 0xfaaa9fffe812caaa80001541e7d554ffff40967fff5d70ffff280c091100200400c806880281fffffffffffffffffffffffffaff01ffe3fdb0f5f7ffe1fff9ad454dddf409655440000aa0f13c3c2aabf5ff3fd5febe7ffffbfffbff7ffffdffbffffbffff
  | 1, 6 => 0x5fcfdbbbff7feffcdfe5dff5fafe7edddffbff7766eb2eeeafc9555f8785ffcfc3c79e7f8666bf953777feb79ff9bfc83febfdaaa9ffbe812cffdebae1fffe7fffffaf8bff9fffffffff5fccf777d4540a90ff3f7df7aa701fffffffffffffffffffffffff
  | 1, 7 => 0xcfff1feaffffcff57fff9ffffafe7edddffbff7fe6ff2effafdff7ffefffffffebe79e7fd67fb5553ff7d0259ffbd75c3fffc7fdfffbfffffffffdffdfffdf82a2ad0d0bbf97860f30ef08cce2227e7e804a3b3b249076570bd9db777f675dff9b7cabfebe
  | 1, 8 => 0xa0302eeefddbd003201a354bffffffffffffffffffffffffffd7f3f6eeffdffbff7ffbf7ffff1fe03fc07f920aaafffc3ffc3ffaf9ffffd7fcfffffaf9ffffad454dddf40967fe65d20ffaf0f777fe7edffefe3e79e7fc677ffffffea7fda7ffffffffffc3
  | 1, 9 => 0x700fe01fc036ffffebafeabfe27878000001207f80fc0c55003ffea7fffff6f3ffffff87fffe4aaac0082fda600428a3c000305501e0017c905051e781e181dffeffffdfffdd454a28faa0ee80c091100200444c8a6888a81ffffffbf6fff7fffffffff7fb
  | 1, 10 => 0x80200040000000002002000205ffeffffdfffdd454a28faa0ef0888018120010080000001009ffffffea7fda755528a3ea8036f5f7ebeffffffff1ff9fff9fbfeffa8a81521fffeffef55e017f3f6666ccf2bff37f976ed553ff9bff37ff35bbbfffebffeb
  | 1, 11 => 0x7fdfffbfffffffefdf7dffddfc0100020000002aab5d7055f00e2227e7e804a3e3e28a07c6713ff9bfe27fd25bbbfffebffc35f0fcabbfd7feff89f81dfe1fa78785557ebfe7f00f80cfe0ffffffffffffffffbf7df7ff77e4aaafc3c2ffe7ebefffffd7f3
  | 1, 12 => 0x7fdfffbfffffffffdffdfffdf8e666999a731b6666cb2a66a54f777fe7edffeff3f7df7fe777b5553ff7d0259ffbd75c3fffc00000aaafd5bc5556bae1fffffffffffffffffffd4fe8fff0fe3f807f80fd241555ffb87ff867bbbff3f6fff7fbfffffff7fb
  | 1, 13 => 0xa030244400801007603e201e002aa2f0c0bfc96868f3caf0c8dff7ffeffffffffbf7df7ff77ffffffffffffffdddbaebfbabf3fddffbfbfffbfdfdffdfffdd86060444589c46600c808cc0a93c382aabf5ef3fc07e047f87ebf1f3777faff955128032a83f
  | 1, 14 => 0x8ff01fe03fc905557ffe1ffe19eeeffdfffffffe7efbeffeefc73336666cce2b32265056605431113333402119999248332a8bffdffffbfffbfdfffffffffd86e80fc01be482a2afbe0fce0c1555aaabaadbc0005147d5079ffffffffd56df55528a3ea83c
  | 1, 15 => 0xc22200e0e800c0302082016260e666cccd99c56464c30ac88abeaaa7fffa04b3fffaeb87fff9bf5f3ff7faff9ffbff5f3ffff25557e1e17ff3f0f1e79fe199fffffffa9ff69fffffffffff0f3ffc7fabffff3fd5fffe7ffffbff53ff7ffb7955128a02a83f
  | 2, 0 => 0x7fdfffbfffffffffdffdfffdfa52d355575497ff805e83ff0f3eaaa555455243fffaeb82af863999b333667153336596a656abffdffff3fff3fdfffffffff9b7afbf5f7fffffff8ffcfffcfc1414282855fc3c007806780667bbbff3f6fff7d9dbaebfb2bb
  | 2, 1 => 0xbffdfff53fed3fdffffffffe1d018122200400801900d1005038ccc9999331d5dddbefabbfabfffffffffffffdddbaebfbabfbffdf55502a43fdfffffeabe012aabf0f0bff9d050a28fa00cc0000000000001555aeb82af80d4b4e969d501e1fe03f0c3f0c
  | 2, 2 => 0x9ffcdf5917f92dddffff5ebf1afe7edddffbff7d64f30efa8fd7f3f6eeffdffbff37f977fd7fbfffaaa205485ffbffff957c07fdfffbfffffffff9ff9fff9f9eeeffcfdbffdfe7efbeffceef7fff7fefffffbff7ffff7ffffbfffbff7ffffdff13fa3bfc3f
  | 2, 3 => 0x1c8c9999b1388cccd9251995558787aaa81401aad45e8355000f777fe7edffeff3f7df7fe7764aaafc3c2ffe74b4ebafe94f3daaa81e1e800c0a08000014063fefffdffffffffd4fe8fff0fe3fc07f00df241555fff87ef872b4b16962afe1e01fc0f3c0f3
  | 2, 4 => 0x3dddff1f17ff3a8a9451f4019baad400febede5554a280000fe7ff37fe6ffe6a2225145550574060488801002aaed77c557c03dddff1f17ff3ecedd75fc959dffefffa9ff69fefffffffff0e3fc07f80ff240000514055006c006401d802da44400014003c
  | 2, 5 => 0x1dddf11102a43cccdd75e89406fffeffdfffff7feffffeffffcf777fe54dfb4ea2a5147d4006debefd7dfffff55428a3ea83f1cccd999b338acccd9655995558787aaa8140180540283000017e3e6eeff5ff3ff37e967fd7fbfffbfe27fda5ffbffffbffc3
  | 2, 6 => 0x700a801fc012caaa80000001e1eeefeced9de5fe7efbefdcea9ff7ffeffffffffff7ff7fff7f3ff9bff37ff35bbbfffebffeb9ffcdff9bff9adddffff5fff5fffffffffffffffd4fe8fff0fdff7ffeffffffffbf7df7ff77e9e1e1555faff9feaff5f3ffff
  | 2, 7 => 0x25557e1e17ff3f0f1e79fe199800005557eade2aab5d70ffffffffffd7c5ffcfffffffffafe79ffe3fd5ffff9feaffff3ffff20001e1e00120f0f0a281e1982feffdddfffffffe6ffafffafc7777e666dff6f33375d7e6557f55fffffd06dffffd75fffffc
  | 2, 8 => 0xfffa9fffffdbcffffffe1ffff92aabf0f0bff9f878f3cff0ccffffffffffffffffffffffffff61e1eaaa0500601d80e8c02805a8a81a1e800c0f0c18401e4647f80ff01fe482222eba0eea0c73336666cce2b3336595665542019803300615111000280028
  | 2, 9 => 0xe2220eeee812c333228a176be4e7e6eecd9dc5666fcbfaccfabffffffffffffeaaa5147d507f3ff9bbb367715bbbfffeb77eab0f0f5550280311fe2fe623e07ffffaaa81521ffd4fe8f550039ddd99997fbdccccdb6f99aae3bbbf3336ffb7999baebf32ab
  | 2, 10 => 0xffaf9ffffd7fcfffffaf9ffffa50505557409655000000aa0f0c037807e00daea2a0007800703111333340211bbbd75c377e825557e1c17fd3f0f1e79fe191afe7ecccd99e55544a20e880ab6aaa0787a00303c38618079987bbbff3f6fff7f1f3cf3fe33b
  | 2, 11 => 0xfffff55502a43fffffffeabe04ffe6ffcdffcd6eeffffafffafffbf7ffffdffbfffffbf7fffeb5153777d0259ff997483febc1cccd99133282cccd96559941719993332663a999934d5335557f3f6c6c5dfcbff37f977ad67de7e5dddfbffbfe67f377fd7f
  | 2, 12 => 0x3dddff1f17ff3ecedd75fc959f7f99ff33fe7abbbbfff5fff5c77737e66dfe6b33375d5765567bbbff3f6fff7f9fbefbff3bb1cccd999b338acccd965599551eee6fcfdbfdd7e7efbeafceecf777f676cef2ea2a5147c40543f99b7627ed25bb9bfcabfe83
  | 2, 13 => 0xbffdffffbfffbfdfffffffffd82222c0c099c16060c30ac088b7fff7fefffffbbb375d77757e3999b33366715999b2cab32aa4e0e0aaaf93acff01b811fe1f37afbf5f7fffffd78f3cffacfc73336666cce2b3336595665549e1e1555faff9fe03f033fc3f
  | 2, 14 => 0x4f0f0aaafd7fcff01f819fe1f82aab0000bf698000a28f0000c7333666688c2b3336595665504aaafc3c2ffe7ebefffffd7f3dfefdffbff7feffdffefdffff8c4440c0d0004060608200c22073336ee6fde6b3336595775569e1e1555faff9fe03f033fc3f
  | 2, 15 => 0x25557ebeffffff0f1e79ff59fe19990302662a81812495031149555f8785ffcfc3c79e7f86663bbbf3336ffb711128a3e202b25557e1e17ff3a0a1451f4019b7afbf5f7ffffd550a28faa0fc9555f8785ffcfc3c79e7f86673ff9bff37ff35b1b3cf2beb2b
  | 3, 0 => 0x1cccd11102202cccd965489405ffeffaf8bff9fefffffff5fccf3337e7ecceabb3b6595765743f99b7737ef35bb9bfcabfeab9eecdff9bb38adddfbef5fff57ffffaaa81521ffffffff55f017f3f6eeffdffbff37f977fd7fffffffffffffff5f3cf3feb3f
  | 3, 1 => 0xfffa9fffffdbcffffffe1ffffc7f80ff01fe482aabfff0fff0e7fe27fe6ff663777fff87ffd7dfe66a8805082eeefffd557c03dddff9db7fdbfcfdf7dff9d5bfefffdfffffffffeffefffefdbd7dfafbfffffffc7fe7ffe7fffffeaaa05487fffffffd57c0
  | 3, 2 => 0xbff89fffbfdb8fdffffe1fffd8eee6fccdbfcd4444a28aa80ac73337e66cce2b7376db57e755c6665dddfbbfa6664d356ed7f1cccd999b338adddfbef5bbf50e666dddffbdf6666cb2aeeafebfd5fd785ffcfd7dfffffafe7fdddbffff675dffff7debfffe
  | 3, 3 => 0x60032006400652220000a000a0fc44ddcdeacc6ee6fd20ffaaf7bbb67e7ece3b3f3e79d67ddc31110303400101818208030889ffcdff9bff9adddffff5fff5cffe6ffcdffcd6666ebaaeeaad3c3c2aabf5ff3fc07e067f87fb55503c3d00181e1c30c03ccc
  | 3, 4 => 0x25557e1e17ff3f0f1e79fe199fffffaaa81521ffffffff55f00733364644ce0b333659562544e01fc03f806df5550003c003cb0f0f5550280300fe07e601e02f676dddfd9d77766cb2aeeaf9fc3faafff5ffffea7e07ff87e801e0015806d954000030003c
  | 3, 5 => 0xfffff55502a43fffffffeabe07ffffffffffffd554a28faa0febfd5fff8fffcfd7dfffffffe7b55533f3d02199f9d34c33eec3ccdf99fb33ebeced965f995d12aabf0f0bff9f878f3cff0cce81c191100a00c00c816980281fffffbbb67797ffffffff77ea
  | 3, 6 => 0x205074140280300f00786018050181222004008010008100002c3c3d5540a00c17f87f982f809e1e1555faff9fe03f033fc3f80200040000000002002000207ffffffffffffffffffffffffd7f3f6eefa8dbbff37f977fd791fe0ffc07f926aaafffcfffc3
  | 3, 7 => 0x9ff0dff13fc9255dfffe5ffe1b82ff00fe15b7d554028f000f077376e6eddfebf337d977e577fffffffffffff55528a3ea83f18888181a00080808000010043aaff00febfffd554a28f000fdff7ffe7edffeffff7ff7fef776bebfebe2ffe7e1ffcfffc3f3
  | 3, 8 => 0x8ff01feaffdbc5557ffe1fffffff7efffffbff7fffff7effffc0000000000001555aeb82af81ceeefcfcbffef45428a3e88375fcfdb9bb77faffcdfe5dfb5ded5540f0f400607870c300f3316a2a6eefa04b3fe22e007f8787bbbff3f6fff7f9fbefbff3bb
  | 3, 9 => 0xfffff55502a43fffffffeabe002222c0c099c14040820a800897f3f6eeffdffbff37f977fd7ff5553fffd0259fffd75c3fffc1dcddb9bb77faeccdd65dd95d9eeeff8f8bff9fc7cf3cff0cce3fc07f80ff241555fff87ff86bf9f3777feff9ff9bfcb3febf
  | 3, 10 => 0x9ffcdffbfffbedddffff5ffffffd7cffffebfe7ffffd7cffffc0000000000001555aeb82af81c6665dddfbbfa44408216a83f9ffcddd9b3b8adddffff5bbf5278785557ebfe7700e80cee0fe3fc07f80ff241555fff87ff877ffbffff7fff7fbfffffffffb
  | 3, 11 => 0x4f5f6aaafffffff01fd1ffe1f828280000ab680000a00c0000c733344440880b3336595225002181a2220400401980c8802808ff0154017c905557ffe0abe19e666fcfd99d57e7edb6afcee97c3f2aeff5ffbfe27e077f87e3b9bb6362efe5f99becbbd2b3
  | 3, 12 => 0x1cccd999b338addcdbe55bb557fffffffffffffd54f28ffa0fc73336666cce2b3336595665543999b33366715191a28aa30aa1cccd999b338adddfbef5bbf50e606cc8998412266cb22cca093c3c2aabf5ff3fc07e067f87e9e1e1555faff9dc03a033b83f
  | 3, 13 => 0xe33326664cc75333269aa66aa8e666dddffbdf6eefdf7affffc00000000000015402e002a8017dd9bfff76755fbff7debfffa25557e1417ed3f0f1e79fe181cffe6ffcdffcd6eeffffafffae3fc07f80ff241555fff87ff867bb13f3f6fb71f9fbef83f3bb
  | 3, 14 => 0x90a0814100000000e006000607ffffffa9ff69fffffffffff0e7bb37fc4a880b777efbd7ff81c6664ccc998ea44408214881520002004000010020000200006fffeffdfffff7feffffeffffffffffffffffffebe79e7fd67e3bb9bf336ff35b9bbefabf3ab
  | 3, 15 => 0xfaafe1ffe836fafae187e1e7e58787aaa81401807f03f300f000000000000001111249022501f5553fffd0259fffd75c3fffcfffffffffffffffffffffffffe79785757ebfe7f81fc1cff1ff8888111000000ccc8a2808a813ff9bff37ff35bbbfffebffeb
  | 4, 0 => 0x5fcfdbbbff7feffdffefdffff86600cc0198402222cb20cca0a7ff37f66dfe6b777fffd7efd67bbbff3f6fff7f9fbefbff3bb25557e1e17ff3f0f1e79fe1999eeeffcfdbffdfe7efbeffceecbd55faf8fffcfd7c7fe7ffe677ffbffff7fff7fbfffffffffb
  | 4, 1 => 0x25557e1e17ff3f0f1e79fe19992aabf0f0bff9f878f3cff0ccd3c3c2aabf5ff3fc07e067f87e0000000000000000000000000fffffffffffffaaa9451f541f9eeeffcfdbffdfe7efbeffceef6aaa0787a00303c20600078187bbbff3f6fff7f9fbefbff3bb
  | 4, 2 => 0xbffdfffdbffdbfdfffffffff5dffeffffdfffdfefffffffffec73336666cce2a2224105440544aaafc3c2ffe7e1e3cf3fc333c222006048004131228a026a26fffeffdfffff7fe6ffaeffafd7b3b6eefecebbfe26f057f87c4aaafc3c2ffe7ebefffffd7f3
  | 4, 3 => 0x4f0f0aaafd7fcaf0158195e1fff776ffffd9d77fffdf7affff8ff77fefefffeff7f7ff7fff7600001555fab7800000002a83f1fccdbb9bf79add89fc15fe15808890000262880002085000053c3c2aabf5ff3fd17e967fd7eb5153777d0259dd992483babc
  | 4, 4 => 0xe33326664cc75333269aa66aaf7ffbfff7fffffffbffffffffd955df8795ffdfcbc79e7f866f355103c3500101a1c30c03cc8e22206664802422200000440a7199933206628999934d5335047b336ee6ece2b7736f957fd543bbbf777fffff999baebfbabf
  | 4, 5 => 0x1cccd999b338a88890415101577f99ff33fe7a9110a285aa05d402a000700030282000000018fd9dbf7ff675dfffb7dabffbe18889999a0108cccc9241995467f90ff03fe4a2babfff0fff1c77376e6eddfebe2279077c077c44640cc900ca464410540c54
  | 4, 6 => 0x25557e1e17ff3f0f1e79fe199a78785557ebfe5500a00caa0ff9dddf9f97ffdfcfcfbeff9eeec006400c800ca66645154455425557e1e17ff3f5f1ff9feb99dff87aaa81401aafffff355f027ff355440a80b777fffd2af811fe03e802f920aaafffc3d7c3
  | 4, 7 => 0xffffff5517ed3ffffffffebe1d8787aaa81401807f03f300f01c03e007f00db2aaa000600078bd9db373f671d9f9b3cab3eae90a0814100000000e0060006047f00ff01fa482aabff70fff0e7ff7ffe6fff6f777fffffffd6ff1f3f7ffaff9fffbf5b3ffbf
  | 4, 8 => 0x3dddf51502a43ecedd75e89406d5540f5f409607870c300f3f27ff37fe6ffe6b777fffd7ffd63f9bb7777eff5fb9bfcbbfebb8ff01dc0338805557ffe1bbe12807e00de01b75544000e000f09555f8785ffcfc3879c7f8467ffffeaaa05487fffffffd57c0
  | 4, 9 => 0x1dddf999b7fdb8889451f1015828285050abf85000a00ca00cdc03f807f00dbeaaa00078007800001555fab7800000002a83f5ecedbbbea32effcdbe55ff5e7ffffaaa81521ffffffff55f017e3e444400903ff37e962ad006babfe3e2ffe7e1fbcfbfc3b3
  | 4, 10 => 0xfaaa9fffe812cfffebae1fffe45500ff01ea482aab5d70fff0cf777fe7edffeff3f7df7fe776bf9fb777feffdff9bfcbbfebfaff57ffe3fff3f5f7fffffff982a80f000be480000a280a000d7e3e2eaff5ff3fc37e167f97f5feaffe87fda7ebefffffffc3
  | 4, 11 => 0x1cccd11102202dddfbef4abe05018122200400803b01f100f00f777fe7edffeff2a7d47fe0763999b33366715999b2cab32aafeeedffffb3aeaaa90415541f1c444fcfd009454540000a80e37fff7fefffffbff7ffff7fffec006555dfabfa44400016a83f
  | 4, 12 => 0xbffcdfffbffbafdfffff5fffd8c444888800006666492044a03bcbc3bbbf5ff3fccfe2e7faff35513ff35021111100002a82818c8d999a210acccc964599547d554ffffeade7fff5d70ffffc00002aaba04b00000000550787999bb3b66715f9fb6dab73aa
  | 4, 13 => 0x4f0f0aaafd7fcff01f819fe1fb7afbf5f7ffffffd0fe8fff0fcf3337c7c08c8bf3f6db57a7604aaafc3daffffe1e3cf3fc33f3dddfd9db3bcbecedd75f9955000000000000008891450115027ff37fc4ffa4b33375d577507f5553fffd0259fffd75c3fffc
  | 4, 14 => 0x8ff01fe03fc905557ffe1ffe18c444cccd008466664920ccaa38888199920090ccc8a2819aa800000000000000000000000001cccdb9bb33aafccdb655f95d6111003024002018104100311073336666cce2b777efbd6efd55feaffe87fda7ebefffffffc3
  | 4, 15 => 0x6113200644c752220410a000afffffffff55b7ffffffffffff17f3f6eeffdffbff37f977fd7e4aaafc3c2ffe7e1e3cf3fc33325557e1e17ff3f0a1e51fe019f199922200420999934d511502fff7fffcfffcff7ffffffffe7f5553fffd0259fffd75c3fffc
  | 5, 0 => 0xcaaa1feae812cff56bae1fffe5afafaaa81521f87ff3ff50f013c3c2aabf5ff3fc07e067f87f21e1aaa20500401bc0fc803c0100cc011002028888001400000c466cccd01856666492accaa3ffffffffffffffffffffffffede1e3d7dfaff9ffe3f533ff3f
  | 5, 1 => 0x2555741417ed3f0f1e79ea181800005557eade00000000aa0fd7f3b6eeffdefbff37f957fd7e3999b33366715b9bb6dab73aa8ff01fe03fc905557ffe1ffe1c7d00ff01ea482aabfd70fff0c9555f8505fb4fc3c79e7f86062019803300615111000280028
  | 5, 2 => 0xeff33fe67fcf57777ffebffeb8e666cccd99c56eefdf7addfa9bd7dfafbfffffebc79e7fd67ebf9fb777f67ddff9bfcbbfebe9ffcd55102a02cccdd75489407d554ffff40967fff5d70ffff3bcfcbbbbf7ff6eccda6eddafe39b9f33367717999b2eaf32aa
  | 5, 3 => 0x5fcfdbbbff7feffcdfe5dff5f9eeeffca9bf69fe7efbeffce0c0000000000000141861802980bf9fb777feffdff9bfcbbfebf1ddcd51102a02dcddf7d4a9c06ffd4ff0ffe4e2faffff0fff3e2a800780a00001418618079803b99b7336ef35b99becabf2ab
  | 5, 4 => 0x18889f99a0108dcdcb2c1f9d4078605545ebcc6e80fc08ff0aefff7f776cef2ff7fffffeefd4bf9fb33366795dd9bacbb32aafffedffffffbefffffff5ffff80000000000002aab5d7055f017f3f6eeffdffbfb37d977f57e3999b33366715999b2cab32aa
  | 5, 5 => 0x5fcfdbbbff7feffcdfe5dff5ff1110f3f2409279f95550f3dd3eaaa7fffa04b3fffaeb87fff9b55503c3d00181e1c30c03ccccffa1feaffdbcff57ffe1ffffcffe6eecd9dc56666ebaaccaaa7fe27fe6ff6622225140550562989b23226705819b0cab02a2
  | 5, 6 => 0x3dddff9fb7ffbfdfffffffbfdcffe6ffc9ffc96eeffffafff8e7ff37fe6aac2b777fffd7ffd03999a22226505999b2ca912824f0f0aaafd7fcff01f819fe1f92aabf0f0bff9f850f28ff00cc6222666680423777aeb86efd1c6664ccc998ea6460c314c915
  | 5, 7 => 0x1cccd999b338a8889041510153fefffdfffffffffcffcfffcffffffffffffffffea7f47ff87e4aaafc3c2ffe7e1e3cf3fc33325557e1e17ff3a0a1451f401992aabf0f0bff9f850f28ff00ce3fd5ff80ffb4d555fffffff860aa000002f92000028a000003
  | 5, 8 => 0xb0f0f5550280300fe07e601e002aab0000bf698000a28f0000c73336666cce2b3336595665543999b7376ef75999b2cabb2bb8ff01fe03fc905557ffe1ffe1800000000000000000000000009555f8785ffce8285147d0067ff553ffffab79fffff5c3ffff
  | 5, 9 => 0xe333266648865333269aa66aa08404888800000066012000a017f3f6eeffdffbff37f977fd7e00a0c0000500600000a0c00004f0a0aaafd5bcff01f801fe1f8e66fcccd99e5e666cb2fccaabffffffffffffeaaa5147d507f61e12aaa0500001fc0fc003c0
  | 5, 10 => 0x9ffcdff9bff9adddffff5fff5e7d78ff57ebfe7fabfd7cfffffbcfcbbbbf7ff7fc87e46ff87f7ffbffff7fff7fbfffffffffbc22202624c43403020820462afd7d7afaf540787ff0ff30ff33ffffffffaadbffffffffffff94040088800000006401400140
  | 5, 11 => 0x4f0f0aaafd7fcff51fa99ff9f886068888100122664b2244a00955580785ffce8285147800669e1e1555faff9f403c033e83f9ffcddd9b3b8a8889451510157ffffafaf5527ffffffff5ff336aaa0504000003c386180298031113777fab7999992483babf
  | 5, 12 => 0x60076006402672220001e000a7ffffffffffffd554a28faa0fffffffffffffffbaa7547f707ff5553fffd0259fffd75c3fffc00000000000005556bae0abe04ffe6ffcdffcd6ee6ffaaffaad3c282aabf56f2a8050005507ffffffffffffffff53fa3ffc3f
  | 5, 13 => 0x4f0f0aaafd7fcea01c019d41fa78785557ebfe7f83fc3cff3ffeaaa7fffa04b3fffaeb87fff9bfffbff7ffffd55128a3aa83f700fe01fc036ffffebafeabfe7fffffaf8bff9d554a28fa00cfffffffffaadbffffffffffff91fe03fc07f920aaafffc3ffc3
  | 5, 14 => 0xa030244400801003201a200a02fe7edddffbff7fe6ff2effafe7fe255440a003777fff82af811feaffc07fda6aaafffffffc34f0f0aaafd7fcff01f819fe1ffd554ffff40967fff5d70ffff37fff8787ffb7c3c3d75f8799fffffffffd56dffffffffffffc
  | 5, 15 => 0x5fcfd11102242ff89fc1caa00000005557eade00000000aa0fd800c8019001948880002800287999aa2a04405f9fb6da95380144cd8199338ac8c98615811547d00ff01ea482aabfd70fff0d3c3c2aabf5ff3fc4fe2e7fafffffffffffffff55528a3ea83f
  | 6, 0 => 0x9ffcdff9bff9adddffff5fff58e666dddfd9d76666cb2aeeaf9402a0007000302820000000191fe03fc07f920aaafffc3ffc31dddf999b7fdbcccdd75f9955b001000320012111000000005000002222c4620000000044054c006400c800ca444000140014
  | 6, 1 => 0x3dddff9fb7ffbfcfdf7dff9dd92aabf0f0bff9f878f3cff0ccffffffd7c5ffcfffffffffafe69e1e111162791fe03f033742a18889bbbe812ccccc9241dd5e5afafaaa8bf69807fa3ff00f0dc03f807f00dbeaaa000780079fffffffffffffffffffffffff
  | 6, 2 => 0x9ff89ff13fc90dddfffe1ffe18002b000001218000000f0000000002aabf56f000000005507fceeee8a805487e7e7df7d47409fecdff9bf79adddffef5fff5cfd64ffcdebcc6eeffd78fffad800c801900195dddaebaaafa8d4143d7dd0259ffe17503ff3c
  | 6, 3 => 0x700fe01fc036faaa8001e001e1eeeffcfdbffdfe7efbeffceefffea7fffff6f2aaa51405507ffffffffffffffffffffffffff5f8f9bbbfd7fceecdd259dd5fdffeffffdfffdfc7cf3cffacec73336eeffdefb33365957757e4aaae8282fda601e28f3c0303
  | 6, 4 => 0x1cccdbbbff7be88890415541f8ee6edcddbbfd5444a20ea80ee3fc07f80ff241555fff87ff860000000000000aaad75c157c0ffffffffffffffefdf7dffddfc7f80ff01fe482aabfff0fff0e6aa2776680423777aeb86efd1fffffffffffff55528a3ea83f
  | 6, 5 => 0x9ffcdff9bff9adddffff5fff5c7f80ff01fe482aabfff0fff0d7f3f6eeffdffbff37f977fd7e3999b333667159b9f3ceb36ea1dcdd11102242fccdf65ca9407ffffffa9ff69fffffffffff0c9555f8785ffcfc3c79e7f86667bbbff3f6fff7f9f3ef3ff33b
  | 6, 6 => 0xaff57ffe3fff3a0a1451f5419ed5540f0f400607870c300f33388c89191220140cc826881a89c6664ccc998ea6664d354cd55eff21fe67fcb47777ffe1ffebd7fabfff1fff9f878f3cffaccfffffd5540a90ffffffffaaf803999b3336ef35999b2cab32ab
  | 6, 7 => 0x3888951500000fcfcb2c0a9c07199932302638999934d5315467bb37766cce2b777efbd6efd4e01fc03f806df5550003c003c1c8c9999b1388cccd925199557ffffffffffffd554a28faa0fffffffffffffffbbb75d7f757ebd9da22204405ff9b7ca95680
  | 6, 8 => 0x5556aaafffff0001451f541fcffe6ffcdffcd6eeffffafffad3c3c000000902a805006000000aaac0002fda600028a3c00038ff01fe03fc905557ffe1ffe1f1110333240123bbb5d7077f53fffff7768ad2ffffffffeefd1fffffffffffff55528a3ea83f
  | 6, 9 => 0xfffffffffffffafaf5d7f5e7ff3bbbf3f2fffbf9f9f7dff3ddcf3337e7ecceabe3e69a57c674f99ff33fe67dfdddb2cbf32bec2220aeafd5bc03020821563fbfefffdfffffff776ebafeeafe7ff37fe6eee2b777fffd7ffd41f8037407e920aa8bfc83fe83
  | 6, 10 => 0x25557ebeffffff0f1e79ff59fff754ffffd8d67fffdf70ffffa7ff77feefffebf77ffff7fff63fb9bf737ff35bbbbffabffab0000000015490000000000001fffffffffffffffffffffffffe6aa2554400003777aeb82af8031113333402119999248332a8
  | 6, 11 => 0x2f557ebe3fff3f5f1ff9fff99868685455abfc7e00f80cfc0edc03f80540090eaaa000780000000014142ab600000000280332dd57f9e37ff3f4f5f7dff9d992828f0f0abf87878f14cf0ccffffff776cef2eaaa5147c40544000282800001e1e145014300
  | 6, 12 => 0x5501400028005051e780a18000000000000000000000000003ffffff7edffefffffffffeff60000000000000a0a145014300044440001328200010414000177ffbfff7fffffffbffffffffc155580000a90c000514780001f5553fffd0259f5f14503eb3c
  | 6, 13 => 0xb0f0f5550280300fe07e601e01800700a8000180540003000013d3d6aebfdffbff07f877fc7f7fe1ffea7f926abffffcfffc3000002224c43400000000440ad7fabfff1fff9d050a28faa0cfffffffffffffffffffffffffedebefd7dfffffff43fa3ffc3f
  | 6, 14 => 0xfffff55502a43fffffffeabe045500ff01400000000000aa00000000283a0030000000005019fffffffffffffffffffffffffffffffffeab6ffffffffffffe0c444cccd008444440000880a3ffffffd4aa90fffffffffff81fffffebe2ffe7f5f3cf3fc333
  | 6, 15 => 0xfaaa9ff528000fffebae1ffe002aa8f050bff87828f3ccf0cce03c055000a00001581f80078000003c0000000a0a14503c3000000000000000005602e001e037878f5f7ebfe7ff8fd4cffcfffffffd7c5ffcfffffffffafe642224c0c098e26060c314c111
  | 7, 0 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffe2a80550000001555aeb82af811fea3fd47ffe1eaaffff3fff3cfaf1feafd7fcff57faf9ffff878005501ea480000a000aa00ffffffffcfffcfffffffffffe7f5553fffd0259ff517003fc3c
  | 7, 1 => 0x8ff01fe03fc905051e781f581ffd7cffff41b67ffffd7cffff23fd17fe0ffe4b575fffd7ffc7ffffffffffffffffffffffffffffffffffbbefffffffffffff7f776eeed99c57fffdf7addfabeaaa7d7c00483fffaeb87afe0eabffc3fafffff5f3cf3fc33f
  | 7, 2 => 0xffffffffffffffaf9e79ff59fe7ff8aa0015207fabfffc55f013c3c2aaba0db3fc07e067f879ffffffffffffffffffffffffffeeed55502202ffffbef4abe07d7d7ffff5497ffff5ff3ffff3fffff776cef2ffffffffeefd5fffffffffffffffffffffffff
  | 7, 3 => 0x833006600cc10111269a066a0d7fabfff1fff9f878f3cffaccffebe7ffff5ff3ffffebe7fffffdddbfffd465dffff7debfffcfffffffffffffffedff5fff5ffffffeae89de1ffffffffd5f8bfffffffffffffffe7fe7ffe7e4aa03c3c2fb61e1e3cf03c333
  | 7, 4 => 0xfaaa955500000aaa8000000007ffffaaa8bf69ffffffff55f0ffffffffffffffebe79e7fd67f5fe03ffc7fb61ebefffc3fff30c0c0888b13888801001110157ffffffffffffffffffffffffd0c0c0889311d0cc01a021982bfffffffffffffffffffffffff
  | 7, 5 => 0xfffffffffffffffffffffffff82828000001207800f00c500001400280055241400780078007ffffffffffffffffffffffffffaaa9fffe812ceeec9241dd5e7ffd4ffa9fe487ffffff0fff0ffffffffffffffbbb75d7f757ffffffffffffffd5d38e3faa3f
  | 7, 6 => 0x3d407a80ff2415547fe07fe071fe03fc055000aaafffc3ffc02555741402a43a0a1451e0000787ffaafe15b7d57f03ff00ff000002aabf56f000000005507ffffffbbb67797dddbaebf32aa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 101 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 101 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 950 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 950 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 950 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 950 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 4
  | 7 => 172
  | 8 => 65
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x6c3b3ed03c67366034194d792e4448f1
  | 7, 0 => 0x30f3381a2ff1a14d2fab20bf2e7522b12e51cea52dc2b55f2db8c1c32d2626e52bb7946e2aa9d01f2a52b62927531fb926cf67d326256a52249f76b323bd7fd62398168023622185228d49a22272cfa3221f48e1220049b521aab8b821811b9d20e552501e9c7e4d1dd37b561d9eec041d5ce7251a1cd7b018780cfb1838238b182774591677a17614cb53df13b00445130cb9c812ba189012344f221221086011cd52651002ae950fd0eae90f3ad1d20d16d6460b9cd77b0b9916730b20270b0af7df3e091783d60827b3a107c4f17b074f5184074862a906cad5cc060a6a3f04f27c6e04bc78390286d2bd0279fc3200fe0bba00ddacaa00a5aff2002bd691
  | 7, 1 => 0x84b352ac800163fe7efe815e7d6d98b07ba115fd7b3c6fc47a71e259787d4dbb749cf5a07340ec5072eed19172ba791d717cb6c070c409cc6e0e64b46dda5a656da735336c85ab036b7a051169ff3b9a6889e07367bc2ba964dca5dc64b2fce363e0daa360fd27c85fc444005e5e75555d2738d75c19f364588dd5fc548979ee541b6db253f4d428510572814ff74e764dcababa4c76b6584988038847b8accd449cab7f43bbe51b42281bed421dfd1941f4c3ec41ac3231414c2a243e29e5f33d8468aa3d79f0be3d53b7463d0d0d823b54e5a039b58883399a680e393070e136fff8463516d34034fd86f3348b8d2f343e2e1c330fd5ca32f7a626327e91ab
  | 7, 2 => 0xff5e4a71fcef2995f7eea49cf76ac41febc13645e6d02b6de270f368df752a01debad3e1db89aee9db640746ca82e4d1ca6dabcfc439c78cc3821d68bd0f724ab98de3f4b89f86c5b25475c9af18598aad081b71ab0356ffa8a488f4a890d603a5d11986a56db6dba431885aa11191f49e937c8b9d693aad9a3a2cdd97acbdb1973c9ebe91607a009114064c8eec82708eac1c1c8d6196138b7973b78b41cc588a6c67b389a81592882df267852c8648
  | 8, 0 => 0xecdca221ea6b2033ea52f08fe2a438f4def13f23cf539ec1ccf7257bc319c056bf203be4b8c5c946b1c03c6daec60e88ad2b887f96d0746a92e93b1e9222e7708a5c00317df89e587b9511f5762e800a75835276748f851c73ce2ab66ffad12e6dbc6b37687be4eb6673a3f364fe0ced61acaf4060b4fdac60800df65d931383586cdc5d55eec6f453064a7250a5f51e4999d4f84518904744bce07c40c7e7073ef803273ad1ad2e375cae6735758c3a353ad8eb32fc606631cd2cc22dbc729b298a64c9281f543524ebbc021aea0a4d166637bb15d5932113753dcd134c04e30f1efb710e0eabe20dd52f76060e4837053879fc0373a72900e490f200e34df1
  | 8, 1 => 0xf4d53b27
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | 7, 1 => 0x0
  | 7, 2 => 0x0
  | 7, 3 => 0x0
  | 7, 4 => 0x0
  | 7, 5 => 0x0
  | 8, 0 => 0x0
  | 8, 1 => 0x0
  | 8, 2 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 48 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_400 : ∀ i, 400 ≤ i → i < 404 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 400 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 404 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)))))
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
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1806 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 1792 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1806 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432))))) (range_split (range_split (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)))) (range_split (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))) (range_split (range_split z7_784 (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880)))))) (range_split (range_split (range_split (range_split (range_split z7_896 (range_split z7_912 z7_928)) (range_split (range_split z7_944 z7_960) (range_split z7_976 z7_992))) (range_split (range_split z7_1008 (range_split z7_1024 z7_1040)) (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 z7_1104)))) (range_split (range_split (range_split z7_1120 (range_split z7_1136 z7_1152)) (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 z7_1216))) (range_split (range_split z7_1232 (range_split z7_1248 z7_1264)) (range_split (range_split z7_1280 z7_1296) (range_split z7_1312 z7_1328))))) (range_split (range_split (range_split (range_split z7_1344 (range_split z7_1360 z7_1376)) (range_split (range_split z7_1392 z7_1408) (range_split z7_1424 z7_1440))) (range_split (range_split z7_1456 (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 z7_1552)))) (range_split (range_split (range_split z7_1568 (range_split z7_1584 z7_1600)) (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 z7_1664))) (range_split (range_split (range_split z7_1680 z7_1696) (range_split z7_1712 z7_1728)) (range_split (range_split z7_1744 z7_1760) (range_split z7_1776 z7_1792)))))))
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
private theorem z8_880 : ∀ i, 880 ≤ i → i < 883 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 880 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 883 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split z8_336 (range_split z8_352 z8_368)) (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432))))) (range_split (range_split (range_split (range_split z8_448 (range_split z8_464 z8_480)) (range_split (range_split z8_496 z8_512) (range_split z8_528 z8_544))) (range_split (range_split z8_560 (range_split z8_576 z8_592)) (range_split (range_split z8_608 z8_624) (range_split z8_640 z8_656)))) (range_split (range_split (range_split z8_672 (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768))) (range_split (range_split z8_784 (range_split z8_800 z8_816)) (range_split (range_split z8_832 z8_848) (range_split z8_864 z8_880))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 42 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 42 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340276136175893142925378625708767576064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101127__k11_aux

theorem PEqualNP.Outside.V_meta_101127__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340276136175893142925378625708767576064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340276136175893142925378625708767576064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101127__k11_aux.upper, PEqualNP.Outside.V_meta_101127__k11_aux.lower⟩
