import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101913__k11_aux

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

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffaaaaffff0000f0f0000000000000ffffaaaaffff0000f0f0000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffff00fffff000f0f0000000000000ffffff00fffff000f0f0000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffaaffaaf000f000cc00cc0000000000ffaaffaaf000f000cc00cc0000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffaaffff0000cc00cc0000000000ffffffaaffff0000cc00cc0000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffaafffff000f0f0000000000000ffffffaafffff000f0f0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffff00fffff000fcf0cc0000000000ffffff00fffff000fcf0cc0000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffaafffff000fcf0cc0000000000ffffffaafffff000fcf0cc0000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_117
def pairsG : List (Nat × Nat) := [(16, 80), (17, 81), (20, 52), (20, 84), (21, 53), (21, 85), (33, 97), (36, 52), (37, 53), (37, 101), (48, 52), (48, 112), (49, 53), (49, 113), (64, 80), (65, 81), (65, 97), (68, 84), (69, 85), (69, 101), (96, 97), (96, 112), (100, 101), (100, 116)]
def r1sG : List Nat := [16, 17, 20, 20, 21, 21, 33, 36, 37, 37, 48, 48, 49, 49, 64, 65, 65, 68, 69, 69, 96, 96, 100, 100]
def r2sG : List Nat := [80, 81, 52, 84, 53, 85, 97, 52, 53, 101, 52, 112, 53, 113, 80, 81, 97, 84, 85, 101, 97, 112, 101, 116]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [75957123757136, 40773288546356, 76025571856481]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330033000000000033003300000000cc000000cc000000cc000000cc00030003000300030003000300030003088008800880088008800880088008b30033003300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 118 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc0003c3fce03bc0db372ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf93fd4a6fdbfce17bc5db372ffea6b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_117 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_117 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_117 roots_117 goal_117 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_117 goal_117 := by
    have h0 : isConstB dom_117 goal_117 = false := by decide +kernel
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

end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 6 := S_117.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 76), (16, 80), (20, 52), (20, 84), (24, 88), (28, 60), (28, 92), (36, 52), (40, 104), (44, 60), (44, 108), (48, 52), (48, 112), (56, 60), (56, 120), (64, 80), (68, 76), (68, 84), (72, 76), (72, 88), (72, 104), (96, 104), (96, 112), (100, 108), (100, 116)]
def r1sG : List Nat := [12, 16, 20, 20, 24, 28, 28, 36, 40, 44, 44, 48, 48, 56, 56, 64, 68, 68, 72, 72, 72, 96, 96, 100, 100]
def r2sG : List Nat := [76, 80, 52, 84, 88, 60, 92, 52, 104, 60, 108, 52, 112, 60, 120, 80, 76, 84, 76, 88, 104, 104, 112, 108, 116]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [61694125034548, 22420471434320, 79354288951400, 79406098560080, 79286039236684]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbdab9f1e
  | 5, 0 => 0x966cf63a965ff8fb883076ed753f57386946ba641eb895280db77178
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88008800880088008800880088008c40044004400440000000000000000022002200220022002200220022002201111111111111111000000000000000088888888000000008888888800000004444000044440000444400004444000202020202020202020202020202020211111100111111000000000000000000
  | 0, 1 => 0x888888880000000088888888000444400004444000044440000444400000000000000022222222222222231111100111111001111110011111100
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x251b45351a45932515382145321745321465325145
  | 6, 0, 0 => 0x325145
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf1cc47070000038cee3ff8000f03fc0001e1fb060dda1c0000
  | 0, 1 => 0xfc03fffe1e0400fffe1c7f7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa14c472f515457acee3ffd55bf83fd252bebfb0e5ddbffd55b
  | 0, 1 => 0x7c02dad41404005549ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 7 := S_124.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(10, 42), (11, 43), (12, 76), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (33, 97), (34, 42), (35, 43), (35, 99), (37, 101), (38, 46), (39, 47), (39, 103), (40, 42), (40, 104), (41, 43), (41, 105), (44, 46), (44, 108), (45, 47), (45, 109), (65, 97), (67, 99), (68, 76), (69, 77), (69, 101), (70, 78), (71, 79), (71, 103), (72, 76), (72, 104), (73, 77), (73, 105), (74, 78), (74, 106), (75, 79), (75, 107), (96, 97), (96, 104), (98, 99), (98, 106), (100, 101), (100, 108), (102, 103), (102, 110)]
def r1sG : List Nat := [10, 11, 12, 13, 14, 14, 15, 15, 33, 34, 35, 35, 37, 38, 39, 39, 40, 40, 41, 41, 44, 44, 45, 45, 65, 67, 68, 69, 69, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 96, 96, 98, 98, 100, 100, 102, 102]
def r2sG : List Nat := [42, 43, 76, 77, 46, 78, 47, 79, 97, 42, 43, 99, 101, 46, 47, 103, 42, 104, 43, 105, 46, 108, 47, 109, 97, 99, 76, 77, 101, 78, 79, 103, 76, 104, 77, 105, 78, 106, 79, 107, 97, 104, 99, 106, 101, 108, 103, 110]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [78130410760780, 112473506139240, 82656902261352, 42946575683114, 112344120240744, 15832445706538, 38806227340330, 78233085946465]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x4709d5d
  | 6, 0 => 0x8166842f3cb3cd0b2c92a790277dd4931c7fdeee1a971b4c
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000cccc0000cccc0000cccc0000cccc0f0f00000f0f00000f0f00000f0fff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0ffff000000000000cccc00000000aaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | 0, 1 => 0xffaa0000ffaa0000ffaa0000ffaa00ff000000ff000000ff000000ffcccc000000000000cccc00000000ffff000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x743610607b4360607361a06074391067436108707461506
  | 7, 0, 0 => 0x7436106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 32
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0000ffff00ccf0e200eef30fff030f0f0300ff00ff00fff000fcf0f0fcff000000ee0000ccdbccddcaffffff000000
  | 0, 1 => 0xffdbffddffff00ff00ff00cc000000ee00ff0000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffaa93ffff53ccf0e255eef30faa030f0f03aaff6cff66fff055fcf0f0fcffaa93ffff5355ccdbccddcaffffffaa99ac
  | 0, 1 => 0xffffffffffff550093009900cca08255ee53ffaa93aa9900
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 8 := S_111.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(10, 42), (11, 43), (16, 80), (17, 81), (18, 82), (19, 83), (24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (33, 97), (34, 42), (35, 43), (35, 99), (40, 42), (40, 104), (41, 43), (41, 105), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (56, 58), (56, 120), (57, 59), (57, 121), (64, 80), (65, 81), (65, 97), (66, 82), (67, 83), (67, 99), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (96, 97), (96, 104), (96, 112), (98, 99), (98, 106), (98, 114)]
def r1sG : List Nat := [10, 11, 16, 17, 18, 19, 24, 25, 26, 26, 27, 27, 33, 34, 35, 35, 40, 40, 41, 41, 48, 49, 50, 50, 51, 51, 56, 56, 57, 57, 64, 65, 65, 66, 67, 67, 72, 72, 73, 73, 74, 74, 75, 75, 96, 96, 96, 98, 98, 98]
def r2sG : List Nat := [42, 43, 80, 81, 82, 83, 88, 89, 58, 90, 59, 91, 97, 42, 43, 99, 42, 104, 43, 105, 112, 113, 58, 114, 59, 115, 58, 120, 59, 121, 80, 81, 97, 82, 83, 99, 88, 104, 89, 105, 90, 106, 91, 107, 97, 104, 112, 99, 106, 114]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [82708640977000, 107997814663784, 82682871173217]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc000ffffc00000003ff00ffc03fc0f03c3f0f8f0e03c0ef3303336ccb372abffffc0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfeaa4ffffd40e4556fff00ffc4bfc0f53dbf0f8f0e17c5ef3327336ccb372abffffeaba9afc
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 7 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (16, 80), (17, 81), (20, 52), (20, 84), (21, 53), (21, 85), (24, 88), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (33, 97), (36, 52), (37, 53), (37, 101), (40, 104), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 52), (48, 112), (49, 53), (49, 113), (56, 60), (56, 120), (57, 61), (57, 121), (64, 80), (65, 81), (65, 97), (68, 76), (68, 84), (69, 77), (69, 85), (69, 101), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (96, 97), (96, 104), (96, 112), (100, 101), (100, 108), (100, 116)]
def r1sG : List Nat := [12, 13, 16, 17, 20, 20, 21, 21, 24, 25, 28, 28, 29, 29, 33, 36, 37, 37, 40, 41, 44, 44, 45, 45, 48, 48, 49, 49, 56, 56, 57, 57, 64, 65, 65, 68, 68, 69, 69, 69, 72, 72, 72, 73, 73, 73, 96, 96, 96, 100, 100, 100]
def r2sG : List Nat := [76, 77, 80, 81, 52, 84, 53, 85, 88, 89, 60, 92, 61, 93, 97, 52, 53, 101, 104, 105, 60, 108, 61, 109, 52, 112, 53, 113, 60, 120, 61, 121, 80, 81, 97, 76, 84, 77, 85, 101, 76, 88, 104, 77, 89, 105, 97, 104, 112, 101, 108, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [62866666049588, 110265859394664, 110072180334928, 80389862608972, 76060065812577, 62797948406836, 49603741306932, 80458112323688, 79285854757200, 75957255556176, 22420487752784]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 3
  | 5 => 10
  | 6 => 75
  | 7 => 29
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdce4075fd731f5c4b808dbeb
  | 5, 0 => 0xf45a44a5cf0a820cb8606bd68af273416d204b47541965004df7316e35aa77621b78221e16815d89
  | 6, 0 => 0xdad52ea2d7ca5fdad0bfe6c2cf57856ec57e3c9cc568cf9fbdc46414b786a194b5cae217b416dc2bb16677a19ff5a5989ed4e4ef9e9c4dd89d952cbd9cc79a979b8a75cc96a2cbdb959baac085f13fbb7df7bdbe7d9a8d1279f0a3bc78a78b39742122b7741ca8c2731587a76fd08d8f6f59a2026ea831c6663b838f5e1940595e11e71a5cd058f65cc76fa45b719aa55707d901563e298055f6a27b45881f9e3c4984693b42634e39ef598b37e3ce1d345f24ad3312b0312f95c9772c3845a72c07dfb32b58ffb52b192e3427d1060b251607301fd7840e1669a59a130b420c11d7dd6a0e70239d0a89ffb008930b1b062260c704958a0f026af8bf00cc62f9
  | 6, 1 => 0xfd5160f5fbe9fb57fa0c5bf1f23c4207f0dbaac3ebea0084e96af4dfe3b87cece04a872dde294ab9dd22299e
  | 7, 0 => 0xf36265a2f0d71c25f0619e8fd61221bdce189fc0cdd223a0bdf27411bcf88b7eab927ca7a916c3b2a3933c6a9b78a8688c6a666b8b6345508b1f343282fe925773bf584e7225d74b68cbee9b66f7d17c62c57de85d899d495588ceb14962669d2b929a8120e0c8c4159f1e9e13fcf8380437be2d
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc88cc8800000000cc88cc88000000030303030300030003030303030003000cccccccc00000000cccccccc000000033333322333333220000000000000000cccccc8800000000cccccc88000000033330000333300003333000033330000c0c0c000c0c0c000c0c0c000c0c0c0033333333333333330000000000000000
  | 0, 1 => 0xcc00cc00cc00cc0000000000000000033333322330033003333332233003300cc88cc88cc88cc88cc88cc88cc88cc8b3333333330033003333333333003300cc00cc00cc00cc00cc00cc00cc00cc033333322333333223333332233333322cccccc00cccccc00cccccc00cccccc030303030303030303030303030303030
  | 0, 2 => 0xccccccccccccccce222222233333333222222223333333300000000cccccccc00000000cccccccf3333333303030303333333330303030c0c0c0c000000000c0c0c0c00000000333300003333000033330000000000008888888888888888888888888888888b3332222333322220000000000000000
  | 0, 3 => 0xcccccccc0000000000000000000000033333333333333333030303030303030c0c0c0c0c0c0c0c0000000000000000333322223333222233332222333322220000cccc0000cccc0000cccc0000cccf3003300330033003333333333333333ccc0cc00ccc0cc00ccc0cc00ccc0cc022222222222222223333333333333333
  | 0, 4 => 0xc8c88888c8c88888c8c88888c8c88888303030303030303030303030303030300cc00cc00cc00cc00cc00cc00cc00cf3333333333300000000000000000000ccccc0c0ccccc0c0ccccc0c0ccccc0c3030000030300000303000003030000000cc00cc00cc00cc00000000000000033333333333333333333333300000000
  | 0, 5 => 0xcccccccccccc0000cccccccccccc00033330000000000003333000000000000cccccc00cccccc00cccc0000cccc000332233223322332200000000000000000000cc000000cc000000cc000000cc033333030333330303030303030303030cccccc00cc00cc00cccccc00cc00cc033333300333333003300330033003300
  | 0, 6 => 0xc0c0c0c0c0c0c0c0c0c00000c0c000000110011001100110011001100110011cccc0000cccc0000c0c00000c0c000030303030303030303030303000000000000044440000444400004444000044473333333000000003030303000000000cccccccc00000000cccc0000000000033332222333322222222222222222222
  | 0, 7 => 0xcccccc00cccccc0000000000000000000000033000000330000003300000033cccccccccccc0000cccccccc000000033333333303030303030303030303030cccccccccccccccccccc0000cccc00033330000333300000000000000000000cccc888888888888cccc88888888888b3332222000000003333222200000000
  | 0, 8 => 0xcccccccccccccccccc00cc00cc00cc033303330333033303330333033303330
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x41c30040a08084406080804
  | 5, 0, 0 => 0x28210407a851c0840050a0868600a1410d020142821620228c041c4005060858800a144821011428a0404028312084005
  | 6, 0, 0 => 0x8010b1044fb003414108220180021a2c41500c0029c1620d806001410b3c44eb0038085882a0180051044d801ec00d170a0841160014119104403000420895003d80180a0858800c00b850434588600085882c540300280859322018005041c58800c0029216208806
  | 6, 0, 1 => 0x1410b100163000a2089b56018005042d51100c00b85042c8a660015482104403000a094082201800538084001ec00282169c40060014482229803000a088a64a018282162088048e0028904048806001518b444403000a345883601800c0a0868800c0028210440216
  | 6, 0, 2 => 0x145886a44030012084112a018002104529500c0028b2298d80600085914c5403000a085b422018005142410800c00282162198060008588644403002e14482104580170a084114ac0013116208806001410b024403000a085886001802f5c2c41100c002ad04208806
  | 6, 0, 3 => 0x1410b784403000aec58822e9800504345a600c002b9042c40060014e02169803000a08588004180170a2c41136c002b8042c4006005c10b1044ab000a088a6003d8005140858800c0028216dc8806001410b10d803000a2441136018005104529b00c0028216188806
  | 6, 0, 4 => 0x2e14e0216218005042c41600c00282104403f60060b85042c43000a084117c0180170a084111ec002890434400600f410b10440300162089b2a018005127010800c0029c04212806
  | 7, 0, 0 => 0x1410822940305042c4112a01d785042c41100e0028216453006281410b10440385042c411007dc282802c41100e1410b1044d8070a08588264403a00a085882201c282162088074e1410b10888807001410d162003000a7010b10018605042c41100e00282104400f6
  | 7, 0, 1 => 0x14141162088070a0970b1044038576085882201c005162089b00c0010b1044a8060a2410b10440385042c4114c01cb85042c41100e00b85042c41160a0859e1044038546085882201c28216208803ae0028904208806
  | 8, 0, 0 => 0x28216208806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfcff4000e000000f3bc03fc000ffffc00003fe60000000000000ffff400000000ff003ffc0000000f03cf3fffff00000000
  | 0, 1 => 0x3f000000000003f00ffff7f0303fe6fcff7fcbfff00ffffff0303f00f0fc3f0303fe6ffff7fff03f00fffc3fffe00f800f3bcf3
  | 0, 2 => 0xffffffff03fffcccb7fff03fff00003ffffc0f8fffffcf3e000000f3800000000ff000000038e6cccb72ca038e600000000
  | 0, 3 => 0xfc00000000000fffff00f3bcf3e00f800000000038e6ffcb7ffefffff00ffc00303f00ffffffff03f00f0fc3ff3038e6ffffffff
  | 0, 4 => 0x38e6cccb7efa1ff07ff0c430cfc0ff0f03c0fcfc00000000000e00f8fff3bfff0000000003cf0fc0ff00000000fffffffffc000
  | 0, 5 => 0xfc000fffffffc00000ff00000003f00ff003ffc03fe60000000003f0000fc0003e00f800f3bcf303f00fffc3f0303f00f0fc3f03
  | 0, 6 => 0xe00f800003cf0fc019030080340000000003cf0e00f800f38000fc71900348001fc00000f38000fc000ff000000038e6cccb72ca
  | 0, 7 => 0x3f0000000000fc0ff0003c000fc000ffffc000fc0f800f3bcf3fffffff003ffc0000000000000038e6ffcb72ca00000ffcb4000
  | 0, 8 => 0xffffff0fc3f03e3ff8f0ffbff3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6e484fcff5440e09a855f3bc53fe484ffffd450fffffaaae6baffe484ffffd45091253ff51bffcc097855f1bcf3fffffaaae6baf
  | 0, 1 => 0x4bf28a0ac2b03fffacffffff536ffeefcff7fcbfffacffffff534bf28f0fc3f03fffffffffffffdbf7bfffdbfffe09f855f3bcf3
  | 0, 2 => 0x5551945027bffcccb7bef01b7b00002baffedfcfffffcf3e008055f3945091253ff51bffc278e6cccb72cab7af7aa8a6bae
  | 0, 3 => 0xfe484aaae4000fffffffffffffe09f800a228a3b7af7ffdbfffe6edac00ae40034bf28f5fdbf53cbf78f5fdbff3278e6dddbf6da
  | 0, 4 => 0xa78f6dddbfefa1f607aa0c430cb40d70f03c0fcff6d7aaae6bacf1bfbfff3bfff800505551bcf0b40d70a0240acfffffffffffff
  | 0, 5 => 0xff6d7fffffffc90000ff519450dbf7bfffdbfff6ffeea8ae6b8b4ad2800ac0003f1bfbfff3bfffdbf28fffdbf53dbf7bfafc3faf
  | 0, 6 => 0xe09f855f3bcf3900110300803491253ff51bffce09f855f3bcf34850800240001fe484ffffd450fe484ffffd450b7af7eecb7bee
  | 0, 7 => 0xdbf7baaac2baf2408400024000ff6d7fffffffcfedfcfffffcf3fffffffffffff91253aa002bacb78e6ffdbf6dab6084ffdbd450
  | 0, 8 => 0xffffffafe7fafebff8f5ffbff3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 66 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 66 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 66 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 66 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 48
  | 7 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc354a450811aa3dd
  | 6, 0 => 0xfb14f6b9fa0dd59ef43dc1dcef29c1afe9b1ff7ee863d3c4e6ec9396e269e89cdbd7da04d7801811cc8fa5d9c3e03a50c104253fbc077e59b90aa342b598b56bab6436289cac14f096848029954d4144878e24e381c11138775c69ed765548d2746d3b2272e24e7b6fc6b7e66e867880668cf68361384ca15eb15bd04a9e718946e1023444bcb20b4406d36a3cc3300e3595022834ca3c1f3178ef1d24debd2e23d79c1322abcf352253daa82034d4b71a3d0cf512a98a230c33af11083565f4
  | 7, 0 => 0xfe062aa8f2c48082d19c27b9cccb0285c3e03a50aed23dd290b8d5e99041d7e28bf79fb687b8ef6b7f48a6dc5c54911350560ced459f7b623979f2f7328aca9e3012a4f71a9e14f319fc30e90fb02c82
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x280800000a1000001c200002144000003080000000010002420000008400000000054085200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10
  | 6, 0 => 0x49314465195874241837444654413121
  | 6, 1 => 0x6549844211418471
  | 7, 0 => 0x11141141111114114141
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 1 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 75 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 75 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 29 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 29 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 9 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 9 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(10, 42), (12, 76), (14, 46), (14, 78), (16, 80), (18, 82), (20, 52), (20, 84), (22, 54), (22, 86), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 42), (36, 52), (38, 46), (38, 54), (40, 42), (40, 104), (44, 46), (44, 60), (44, 108), (48, 52), (48, 112), (50, 54), (50, 58), (50, 114), (56, 58), (56, 60), (56, 120), (64, 80), (66, 82), (68, 76), (68, 84), (70, 78), (70, 86), (72, 76), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (96, 104), (96, 112), (98, 106), (98, 114), (100, 108), (100, 116), (102, 110), (102, 118)]
def r1sG : List Nat := [10, 12, 14, 14, 16, 18, 20, 20, 22, 22, 24, 26, 26, 28, 28, 30, 30, 34, 36, 38, 38, 40, 40, 44, 44, 44, 48, 48, 50, 50, 50, 56, 56, 56, 64, 66, 68, 68, 70, 70, 72, 72, 72, 74, 74, 74, 96, 96, 98, 98, 100, 100, 102, 102]
def r2sG : List Nat := [42, 76, 46, 78, 80, 82, 52, 84, 54, 86, 88, 58, 90, 60, 92, 62, 94, 42, 52, 46, 54, 42, 104, 46, 60, 108, 52, 112, 54, 58, 114, 58, 60, 120, 80, 82, 76, 84, 78, 86, 76, 88, 104, 78, 90, 106, 104, 112, 106, 114, 108, 116, 110, 118]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [112280283402292, 112279876685900, 55414411244624, 81553347324520, 55414914568246, 55105676913204, 112279780078672, 112588510341712, 81493655827532, 81553345106024, 41911535161396]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 8
  | 6 => 58
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf57e441fef1957f4c6b798ff989420c06cd465a86089b81647939705319e726f
  | 6, 0 => 0xfdfd1678f77c9c79f76ec4ddf61df846f1baf8f2ed920626df64ab5bd7dcbb9cd53f521ecf097fc5c7524398c5920f95c47512ebb6213bcdaffe837bae5a0ed7abe7c392a44baa91a419e321a408a56095b1f3729297435890c14e078d5c9d228329b9df7e25c1557829dace7541fa407220ee19721a0e6b6806fd8b646b093c5eb6f9ee5de930955a484c8b5204903b4c14425a47d0e34d449e8a5c321fc6b12f2285752e716b0e2cc3c1982a39445f2743674325ff5e98233de51b20b6c2f51f376cbd1b5ec6e918d2a06410878fbf0f05e6d30bd32a63045555b702d62cac017a20cc0114de3f
  | 7, 0 => 0xffa47019fb022fceef1d8f74dd5a9d66ce630649caad8994c9dcc0d1c4b9451aafb03a38a95904f9a6db65159f0900429eb586be9ea5623e9629d1cc91edaff88a8e20287d93125077c76deb743552236b3ea21163fab46e635d6ed14900c2cb45cf79b54121a499407e183834e3af232cdfff612788069917d70c30
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa00000001540154015401540110011001100110002828282828282828282828282828282d5550000555500005555000055550000aa00aa00a000a000aa00aa00a000a00141414140000000014141414000000002222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0xaa00aa0000000000aa00aa0000000001414141414001400141414141400140000000000000000002aaaaaaaaaaaaaaad5505550000000005550555000000000a000a000a000a000a000a000a000a00000015554000155540001555400015556828282828282828282828282828282800550055005500551155115511551155
  | 0, 2 => 0xaaaa0000aaaa0000aaaa00000000000155555401555554000000000000000002aaaaaaaaaaaaaaaa82828280000000055555500000000005555550000000000aaaaaaaaaaaaaaaaaaaaaaaa0000000154015401540154015401540154015402aaaaaaa80000000000000000000000000000000555555550000000055555555
  | 0, 3 => 0xaaaaaaaaa0a0a0a0aaaaaaaa0000000155555555555555555554000155540002aaa80002aaa8000000000000000000055505550555055505550555055505550aaaaaaaaaaaaaaaa888888888888888955554141555541400000000000000002aaa80002aaa8000282800002828000055505500555055005550550055505500
  | 0, 4 => 0xaaaaaaaa00000000888888880000000151515151515151511111111111111112aaaaaaaaaaaaaaaaa802a802a802a8055005500550055000000000000000000aa00aa00aa00aa00aa00aa00000000015555540155555401540154015401540222222222aaaaaaaa22222222aaaaaaa80550055005500550055005500550055
  | 0, 5 => 0xa8a88888a8a88888a8a88888a8a8888955554141555541415555414155554142828000028280000282800002828000055445544554455444444444444444444aaaaaa00aaaaaa00aaaaaa00aaaaaa0154000001540000015400000154000002828282828282828282828280000000055555050555550505050505050505050
  | 0, 6 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa000155540000000000015554000000000002aaaaaaaaa802a802aaaaaaaaa802a8050505000505050005050500050505000aaaaaaaaaaaa0000aaaaaaaa0000000155555555414141414141414141414142828282828282828282800002828000055555555505050505555555550505050
  | 0, 7 => 0x2aaaaaaaa222222222222222222222225555444455554444444444444444444488aa88aa88aa88aa88aa88aa88aa88ab55555555555555554141414141414142828282828282828000000000000000000000000000000001111111111111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10919001443ce0405347109194430b04051c918a014710920051c418501440c20405
  | 6, 0, 0 => 0x4481150018011226140060071096e001807c4489040600d1d224129801de48905d600711c2c101801d225b28061c448904069c01d2259040600711824101801d748904060071122415987112255040701411224101804c44890516
  | 6, 0, 1 => 0x7b92b41018034711225b600711226c01801eba890406007112a4101801c44a8040600711226701801090604006007112266018048904a40060071096c601801c4949064600710324101801c48c9040600d1c424181801c48890406
  | 6, 0, 2 => 0x711226101801c4489e0060071122460180df648904060071011600180d443c9040600d11224141801c44b4040600748114a018011225b400603311224101800071091805007112c8101801c44b1040603011208101801c44af2406
  | 6, 0, 3 => 0xd1c448115801c4489f40600711227c01801c449b140600711227b018010c489040600711238101801c427b800600724180a01801c44ba0796
  | 7, 0, 0 => 0x1c4d9224101c711224204071c4489040e5c011224140061c471224101c711224102471de11224101c7ac4489040700d1c44890587b84489040700711225b018711224128074c711224101c711224180071c44892c101c7112e890407
  | 7, 0, 1 => 0x7112241140700710906001801d22412806dc711224101c711226d04071c448905001c01c4481140634711224101c711224101171c448f24101c7112a8904071c495224101c711224101d7d4711224101f01c44890407
  | 8, 0, 0 => 0x1c44890406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff000ffff8000003f000001980d0ffc3ff18870c400003fc01fff000000e0f87803bc0000039c0000cce321c06e6cb7ffffc00000000
  | 0, 1 => 0xe0f800003c0000039de00e00000fffffffffc000383fc00000000000e07803bffffc03fe000ff003c00e778f3bfc0fffffe67f2
  | 0, 2 => 0xff000000003f0000000000fffff00e70000000003ffe00000fffffffff8000003f0383e1fc0fff00000000000003ffc0001ffff
  | 0, 3 => 0xff03cffff80003ffffffc01fff000000000000003c3ff383fdffcffffff1c06e6cb7c00f00000000000000000078f0003f0383e1ffcf
  | 0, 4 => 0xff0001c0680003f38f8701b9b2dfffffe0f87f03c03f000000000000fc0e0f80000003f0383e1fc0fccfff1c06ffffffc0fc7c1e03f0
  | 0, 5 => 0xcce321c06fefb7c00f3ff9dfffe00000000078f0333fc8701b9b2d00fc0fff87fffc000038001fc00f003c00e700003c00f0039de3ce
  | 0, 6 => 0xff000fffffffc000003fc000000fffc0ffffff03c000000381e3ceff000ffff80003fc0f0039de3cef003c000078f03fc0f3ffffe3ce
  | 0, 7 => 0xffe321c06e6cb7338c8701b9b2dffe3f1f07e6ff7ffffc039de3cef003c000000000000038fe464d2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff900ffffaa51557f52a2ebdc0f0fd83ba18870c6a92affd15fff055b54e8fafa03fc0001179ca144cce323c2ee6cb7ffffe4a4156ba
  | 0, 1 => 0x55900e8faaa017c0951179de14e000006d6faa517d6403b7fea9455025440e27803956d5002ea000ff027c45e778f3aa80ad5d1423f0
  | 0, 2 => 0xaa4abff457ffc3ffffe4a4156bafffffd7f77dffbfe403fffea945fffffffffffffd57f53a3ebfc0fff90092900000001bfc000156ba
  | 0, 3 => 0xffb7cfffffaf3ffffffff55fffaaa4ab920055ac3d7ff3b7ffffcffffffbebef7effe9bfe4a0156baaa4abd7457dfc3d7ff3b7ffffcf
  | 0, 4 => 0xff900bebea2417f39f8f2bbdbafffffffafaffafd57f520241540a55fd4e8faff03ffffffebebfebfcceff3c2ef7efea80ac5c1403f0
  | 0, 5 => 0xece3a7d6ffefb7e9bffff9dfffea0028454578f0377fdaf2fbdf2ffffffffffffffc01203a101fc00f027c45e778f3be9bff5f9df7fe
  | 0, 6 => 0xffdabfffffffd6a8003fd14a940fffd4ffffff53fc09f1179de3ceffdabfffffffd7fedf35fdde3cef027c45c578f2bfedf3ffffebcf
  | 0, 7 => 0xfff32bebee6cb7bbaeef8bbdfbdeee3b3f2fe6ff7fffff5fddf7fef027c008050a280000105042040
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 62 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 62 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 62 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 62 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 28
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x92974358418810ea
  | 6, 0 => 0xe6d7f8b1d5a02b4fd3864eabb9965a73b8114d91b33c519dadb1ba19a8715d44a0902a048eac80a88870eb7687a198527bbcf7f878a8109f6a12ba9467d0031b672c3e165e2e1a3a567c295538ed4b97365b989033afad742c0bc92f29bc494728dd5a3c14e06d240794ed700466d66f
  | 7, 0 => 0xd37497c9ce5d6c26be7047f6a17fd5a88ed5037683f0f7ea60b05f565f44859744996c483b20f4e12faee1db2ebb9d35183a16db14e06d24112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x851000000c200000284000001080000000000002420000038400002808054085200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10
  | 6, 0 => 0x2347346184576473465524444432
  | 7, 0 => 0x444444444444444
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 58 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 58 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(10, 42), (11, 43), (12, 76), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 80), (17, 81), (18, 82), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (33, 97), (34, 42), (35, 43), (35, 99), (36, 52), (37, 53), (37, 101), (38, 46), (38, 54), (39, 47), (39, 55), (39, 103), (40, 42), (40, 104), (41, 43), (41, 105), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (48, 52), (48, 112), (49, 53), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 80), (65, 81), (65, 97), (66, 82), (67, 83), (67, 99), (68, 76), (68, 84), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (71, 79), (71, 87), (71, 103), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (96, 97), (96, 104), (96, 112), (98, 99), (98, 106), (98, 114), (100, 101), (100, 108), (100, 116), (102, 103), (102, 110), (102, 118)]
def r1sG : List Nat := [10, 11, 12, 13, 14, 14, 15, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 33, 34, 35, 35, 36, 37, 37, 38, 38, 39, 39, 39, 40, 40, 41, 41, 44, 44, 44, 45, 45, 45, 48, 48, 49, 49, 50, 50, 50, 51, 51, 51, 56, 56, 56, 57, 57, 57, 64, 65, 65, 66, 67, 67, 68, 68, 69, 69, 69, 70, 70, 71, 71, 71, 72, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 96, 96, 96, 98, 98, 98, 100, 100, 100, 102, 102, 102]
def r2sG : List Nat := [42, 43, 76, 77, 46, 78, 47, 79, 80, 81, 82, 83, 52, 84, 53, 85, 54, 86, 55, 87, 88, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 97, 42, 43, 99, 52, 53, 101, 46, 54, 47, 55, 103, 42, 104, 43, 105, 46, 60, 108, 47, 61, 109, 52, 112, 53, 113, 54, 58, 114, 55, 59, 115, 58, 60, 120, 59, 61, 121, 80, 81, 97, 82, 83, 99, 76, 84, 77, 85, 101, 78, 86, 79, 87, 103, 76, 88, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107, 97, 104, 112, 99, 106, 114, 101, 108, 116, 103, 110, 118]
def mpG : Nat := 0xffffffffffffffffffffffffffff
def pool6G : List Nat := [78285029586000, 56209500285492, 43015295159850, 82597375135820, 112279795086672, 112344120240744, 48508625310004, 82769173817933, 78233352163425, 49603840977460, 78199327969356, 55414325862736, 112473506139240, 82683175384144, 76111776265808, 112284527579188, 78199230903376, 112280231305514, 43015295290410, 77095320772944, 82597478741068, 78233352818785, 75991517178444, 82657168478312]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 3
  | 6 => 116
  | 7 => 544
  | 8 => 341
  | 9 => 28
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb0bae2226dc69bf32122a670
  | 6, 0 => 0x940fea7893bb635d8f5e5b8f8e0045088af7b1db80a7dcfe807b56be7f36199d7acf623675e12773749457da719bc2c26ffc3df36e0285ca6bd2b1e16786c2d561b6bd7661b3afdd60f35e2e5edfc95a5ecebcc05bee423e5a731fdc594311d4591270ca518cc2e74eebb4084e2c18c34c6a15604a219f004903434144ad84c243d3ab294179612f3bbe42da3ab204ad38db27a8384f8079319ed20f27c0e7b12713ebd6267b4c57265f2d6025b33653234094281f6738dd1e572e2b1da5d55e1d0ceee31d07eda61b09a15519d73bab186a9c5417f6bf5a143970d413ba53d51103f1250e1b980e0b37d294084cc21507a1e6ce076ca92e01c6b55200e63abe
  | 6, 1 => 0xffd5986afca9b1daf69d2f09f0e07929f066c5b9ef982b93ecf6a222e5ed4215e2b71ce9e2006013e052a7dddf4548b4df3dacb9ddf85de3dab18f2fd83d3f8ed6a9850bd29a0bffd12d4ba0d0e3481bd05875c8ca9fc1dbc82f3ad2c5be0614c405c8f2c2944a6ac260cca6c170798ec0023525be4aaa9dbdf42328bce1523bbc0e6a4eb96108cfb943e09ab3a8e8dab26cb754ae64cf96ad4b1556acde5b1da89f4905a3af78afa1c302ef9f42cf319f015d019df45a5a9d4553c19c8bdcb89b98ebb19987b0dc977d4a6d9615ad57
  | 7, 0 => 0x19a7c30b19178609174d79111749f11a17496375170455be163d2d1715e1007b15d9945715c1443514e9bf2214de0a0414d8bc5c14c0bcb213870ab213207f3a11fd0d521194913011925abc115b715011333a9710d0e74110c2f505108b2fd610820ec2106f59aa1066cc8610048b0e0fd288970f1f23940f03be340ef3b7fd0e6fa2b50e3a65150e150fb00d783e9d0d6560e50d1281590c18f2de0c0f1ef80bd989630ba052fb0b37d2940b37ca880aec1de609e8b8d709e815d9090bc326089a90f10891d3ec085e96e207bd204807b3f6a50752c67506da9beb067e8d7006477c68054191a104dec94f04c274a202d6b59700bd337000957acb003959e7
  | 7, 1 => 0x32385ea931d1d33131400f6730c187483058dfd1300cc5472fcc29482fc6405a2fa1bc442f6d5e252edc79862e5863012e5488252e0e63d32de1a7bd2d4018832d13142b2ce16d0d2cc663a72c8965cb2c4f33532c2992942bbf38c12bba257a2bb31bf82b895bc02b51879f2adb17f52a84f43529e34875289969d02831dca6282aaa3b2757f5d6274327e3273beb0a267858ab26653d7e265d76572634f4c425fe02b425c43b5325b64e9e251ff9a0246cacb823daaaca23d79136226f8be6221de1df21aef5ac2014f6c6200418631f732c101ed15e401e502afe1e22fe391df8bd821c8bd1f21c71e4881bf5e1041b072cbb1abfa9ea1a8af6b419ba7823
  | 7, 2 => 0x52f4068052bede4351f3d5ae5149e0dc50da0ef25000f1064f69438b4f2f8ef04eddeff44e91e46c4e2c18c34db334394c83a5fa4c76356f4c73c2354bc468224b526d134aa16710498c6bec496638ed48471d164800f8fb4729ca9d46eb99b446dbfe3245b5c21a449dfa5c4410d9a143947847434e2aa442eea78f428bfec14234e402420f8a1b41c1df4a417fc09440f8443e4058f17e3ffb2f713fb540213eb2e1db3e365d9a3cdabede3c2e3a943bb7bdcc3a67699539fa21cc39b6d151395d73d2380140bd37dc1a5137b0ce0736c2c61035fecd0835a094a8357a787a3511e8b534f2d6df34dbcbf633a2557d336560ba32988ce5328181fc327dfa05
  | 7, 3 => 0x721a85c371f0a60171bb6861714e02a170cca95270607915705a60a2703e3a6a6ee0ba486e93a4626e81ef256e6c0d696d71e4736d08985e6cf638bd6cf2899a6c27a52b6b34f9f16b12ba7568f762776884795d6861f12767f86621673ef01566e94840666ff89a6602d47965fb578f64e4a61b63a10d956354271c62f2ad8e62d50a1d6204a61d61b2090b5f8c3e265f57bf115e84028c5e6694185de5ef405dc52a045d378f395d36b9835c13b8715b2f385c5a9addfb5a75c1535a55f5c85a1bbdbb59e6eac659b96e7757e3f66c56bc9d1656875f76566de42456515fdf5596417f55645e6454f1538154d16d1a5442928e53fe5022530a146a52f90146
  | 7, 4 => 0x91d10b0191cd47c69162ab09913fc5b2910866ae90fc68cc90faa972909417778f5a87fa8f156fc48ebddac68e441ff08dc931fe8d93fd858d2195438d1a424e8be421fe8ad8f9228a3541e589ccbaf589b5f8108973e9a489717e8088de689b88b9864e88856b3a880948ff87f5ddf08775b44a875cc5a7875bae1686d2dcde852758b6847892e483ad5b258395fa12833473b682e3420f82c4879381a4018580b98857809451947f63ac617ebd748f7eb5b3787e8f65687e8830077e0913087c6800e47ba056887a33cbf279945916796f7775786ac26e76f6229776db9df9762ea21e7596029f74cdec9b749bd89d7481c6037321822a73199b9272b15712
  | 7, 5 => 0xb78a7264b77241e9b6c626e1b60de1c1b59682bdb54cfe78b54488cab530286ab50de9bfb50a61c8b48a66c7b2e2f42eb2b0923cb2789a5bb1ea7882b0d173beb0a89646b01a553bafae72acaf750a15af52cb6aaeb5fa57aeb1f0d4ae4ba084adecdff4ad5428b2ad3a037dac65e7a8ac564c50ac2d1129ac2c6002ab1e6490a9ec8547a92d2baba7beda6da5ecd2b1a500c3e0a4dddfcfa359989fa2ccd645a2c6791ca225a5faa0a7792fa08012299ef1b5419eddb0b79e4b06549cec36ec9c8f50789b11dea19950e782994f0535991dcefd97ec0a0897c0d07d97202e2096c385039659883f93ff3e4593fd4e3493e5cbe9934d2c9492f3344992ee6171
  | 7, 6 => 0xd3bf3db6d2ccfe06d27dc9bcd2606753d240b5b8d2306997d1e9c3d5d16d7dc2d15ac8aad0a2f2ecd045cd86cf007eb0cefcf6b9ceb75b5dce50cfe5ce2a00c4cd745317cd2dcdf1cc8bc1fbcc218056cc057ca9cbc5e90bcad384d9c9f7080bc945605bc8c84686c8a88f48c83e3575c7b1a5d8c55a2346c537b917c5186684c4fbddbbc465a25dc4552337c43be9b6c42598aac403ad38c2aac395c25696b2c1ef4465c17e92afc1609695c0c99b53c0aad342c09cab98bf87f530bf127549bd7c0a4ebd339cbebcb499b3bc464da1bc30021abbc3745abba7e2a8bb45ae94bae4bf4cbace1b3bbac357bebaa00935b9a4f6d3b9775bf1b9375b9fb88b34cb
  | 7, 7 => 0xf2967310f234ecb7f1ee5b8bf1b5788ff19ff405f1169a96edc8dd90edc280a3edc161b4edb1d2a7ecdf4bdaecc76e41ebfa5a3aeba69300eb477ce2eab89a10e9f0726be984d8d0e927ea22e8f75c4ae8a85c02e82947f4e7d97a98e7962871e7911db5e69800b5e603d098e5abbc3ae58f2ec2e5661d35e485ba91e3e115d3e35afae6e31ab5a9e26e299fe1e899f6e1db0a1ce0f2fbdbe0d2663fe0a04c60e02fe6a6dfc005fcdf0681a5dec6529ade75df9dde50faa1ddbba01fdd7740f2dd5f9754dd455094db4abb3ed9c529f5d8b84927d8b711f5d8034276d7626a25d72631afd63f6913d5fe0f03d43ee6d4d411b917d3e51f19d3e17c61d3d6489f
  | 7, 8 => 0xff6375c0fd7f85defd3d5f87fcc07c0cfc821ce0fc792c06fc6a6169fb3400ebfaebec65fae590ccfa663212f9573119f8aa079bf874c9fbf85763bff7dbd554f7c7322ff7bb82e7f7ae3510f7481018f71e18f8f665e77af5834414f4dc82a0f4ab13bdf48dc47df47d0dc4f447d024f40fc289f3e65ab9f3c3f0e4f2d34b1c
  | 8, 0 => 0x3e70b6583b6409d33accaced39fd135939a40a083969f3d6394f0793392c4c5d38bf936638b598033842a06a379bce513758d8c136703f89360b263134f2412834ee810e322fe9df2fed1c872de250752d9095e52b61d0852a65718628e43b1e263c19f42603f20d25b8ea7e24b7414724582c8420d53b2f20d44a151f1de2f31d6cc1251d29cf891ca7503e1bcad3701b3c369e1a69146e1a19358c198c70731884162217beeb92179e9253175364fb1634e8be15ecdf7b14e4c638143b447a13e03d4013525e1410cf47f70f4b63b70ea2ab780e6e27760c3965cf0a1fa6d609c00ece09362f25090539cd0703f3cf06e1b524039fa6b501203cb500274461
  | 8, 1 => 0x6810f87c67fe436466a00faf6633c4bb65a3f96a65a071736589e6d0655ad61764f44a9f648b31c7632f3cb56256236e619d587e6176ff93615cecf961437d3a5ffebdc45fe8db155f4c0a025e39d9dc5e2929975e10b92b5d220a4f5d16d8ca5ccd19515c2d37a15bbbe13e5b104e755b0a368f5ad63cb15abc8ed05a659f5159e3bf5458afec95582b812f56bc14ea52f4ce4052da94705259d3f651b693ab4fd860234ef8d9b44c39fd774b9cd3284b7de22048c49ed0485d33564750e8494747e7a8462a81b7454ab35b451c491b438943f441ee01644129e34b411db98440cb005240c24e1740bb73744005044c3fb6052e3f6bf1183ea9d6383e8e344a
  | 8, 2 => 0x9d74f3089cf57c319b2729919af4a6149a24df759a1ae87b99563c299953801d980b9786973ed5bb971b78fa96c7ac3d93ef512a92251e7691890b86913ca0a890ca03d590bb5efa9016997d8d0962348ca08ee28b313f378a59084f8a31c075887fc317873a781286f6d099862c0e7885d3cf87846c584a84554d618379858d8335bccb8028538a7f4e6f717ee6df907e29b6107dc3de7e7dbe67387caee35a7c9d6db97b6994847b4f81ea7adff66a79fe75a079fcbc39796de2c7781bbe887761408c7656ba3b75ae762f7432ac4a741abbac73d654456ffb47d66e9f6f316ddf391b6dc9ac696d7021b16bc50eb069f47773698745fb694327da69214476
  | 8, 3 => 0xc4852277c3b68ee5c39c7c4bc397ce49c2797b39c24a4dcbc2054b3fc1162fb5c068b8e9c01f313fbf45b7d7be9151c1bdfb7090bd29a123bcfc50b1bceb6dddbcd86f7ebca76cc7bc234ea6ba7e2584ba6412eab8fca74cb7f3667ab7304f88b6ec6992b6e81122b6b87180b6ad522db5c96880b574d8fab4c678f3b3a73663b38bd90ab36f1e86b2eae545b270e6dfb1b9b89cb1aaa775b1835a13b12b8a76b0ba412eaea6f46eadeac070adb40031aba938e9ab8d39dca990779ba86d7689a7451c10a69ea38aa6132c8fa5131d6fa4dddfcfa35d48d6a2dc573ea23a47c4a22ad984a1227608a0580e3aa01ea3699fdffdca9e7fde839e57715f9d7dd3be
  | 8, 4 => 0xeeeb9debedc89cd9ec06ed34eb6e52dfe8975068e86b9dcae7489cb8e6c9add1e6b6c017e5d309aae5b3348ae548998ee5439b84e4fa4eb6e4ee52bee48b24f7e3db6be9e37423f2e267e2dce25122e0e144e1cae05891e7dff6d8e6dfae7212df3590d5df333469deea97d0ded08536dd836026dcdb46dbdc3c4b8bdbfc84aadb9cc1d4db6181a4da67937eda3bba91d92f797bd8a058a1d8233b4ed7575791d64c5e49d4f48d21d303e22ad2ef3c3dd220727dd2093797d134612bcf7e006acdfdc547cb82b72ccb510693cb4a5d35caa8a944ca5fb61ac95ae30ec954b4f9c93813c2c8056c20c78ef939c74fc98cc66fa402c610d8dfc50d2899c4c3a943
  | 8, 5 => 0xff350b83ff27f417fea82cddfe1aa226fc53be82fc1715cdfbfa4a8afba678c4fb8c9ad2fb615ed6f9eda84ff9073b8ff7e43a7df7705476f5fca222f5d284e5f589f083f4eb2b32f43ab31cf2d80fa1f2301733
  | 9, 0 => 0xf7e6f7f4f1b3c92fd54d50f2cd3d5fe9b777c4cfb34acaf8ac905a35aa83b7fa904481bd7be7163e6992b6f74d8b8bdc475dbbe83d421e4436c21e2331caa44b30be63352eaf12402a92cbe419d93785158a5a4a14675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffffffff00000000ffffffaaffffffaa0000000000000000ffffffaa00000000ffffffaa00000000ffffffaa00000000ffffeeaa00000000ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00cc00cc00cc00cc00ffffffffffffffff0000000000000000
  | 0, 1 => 0xf0f0f000f0f0f000f0f0f000f0f0f000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ccccccccccccccccccccccccccccccccffffffff000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 2 => 0xfffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000005500000055ffffffffffffffffffaaffaa00000000ffaaffaa00000000f0f0f0f0f000f000f0f0f0f0f000f000ff00ff00ff00ff00ff00ff00ff00ff00ffffffaaffffffaaff00ff00ff00ff00ff00ff00ff00ff000000000000000000
  | 0, 3 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000ffff0000ffff0000ffff0000ffffffaaffaacc88cc88cc88cc88cc88cc8800000000ffffffff00000000ffffffff00550055005500551155115511551155f0f0f0f0f000f000f0f0f0f0c000c000ff00ff0000ff00ffff00ff0000ff00ffffffaaaa00000000ffffaaaa00000000
  | 0, 4 => 0xffffaaaaffffaaaacccc8888cccc8888ffffffaaff00ff00ff00ff00ff00ff00aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ffffffff00000000cccccccc00000000ffffaaaaffffaaaaffffaaaaffffaaaaffffffff00000000ffffcccc00000000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0
  | 0, 5 => 0xffaaffaaffaaffaacc88cc88cc88cc8800ff00ff00ff00ff00ff00ff00ff00ff00005555000055550000555500005555ffffffffffffffffffffffff00000000f0f0f000f0f0f000f0f0c000f0f0c000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffffffff00000000fcfcfcfc0000000000550055005500550055005500550055
  | 0, 6 => 0x55005500550055337733773377337700000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00f0000000000000000ffffffffffffffff00ff00ff00ff00ff33ff33ff33ff33fff0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffaaffaaffaaffaaffaaffaaffaaffaacc00cc00ff00ff00cc00cc00ff00ff00
  | 0, 7 => 0xf0f0f0f000000000f0f0f0f00000000000000055ffffffff00000055ffffffffffffffaaffffffaaffffeeaaffffeeaaffaaffaa00000000ffffffff00000000ffaaffaa00000000cc88cc8800000000ffff0000ffff0000f0f00000f0f00000fffffffff0f0f0f00000000000000000ffaaffaaffaaffaaeeaaeeaaeeaaeeaa
  | 0, 8 => 0xffff0000ffff0000ffff0000cccc0000ff00ff00ff00ff00cc00cc00ff00ff00ff00ff00f000f000ff00ff00f000f000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0aaaaaaaaaaaaaaaafffffffffffffffffffafffa00000000fffafffa00000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffaaffaaf0a0f0a0ffaaffaaf0a0f0a0
  | 0, 9 => 0xff00ff00ff00ff0000ff00ff00ff00ffffff0000ffff0000fcfc0000fcfc0000fffffffff0f0f0f0ccccccccc0c0c0c0ffffffaaffffffaacccccc88cccccc88ffffffaaff00ff00ffffffaaff00ff00ff00ff0000000000ff00ff0000000000aaaaaaaaffffffffaaaaaaaaffffffffffaaffaaaaaaaaaacc88cc8888888888
  | 0, 10 => 0xffffffaaffffffaaffffffaaffffffaaf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f00000ffaaffaaffaaffaa0000000000000000ffaaffaa00000000eeaaeeaa00000000ffffffffffffffffccccccccccccccccffffffff00000000f0f0f0f000000000
  | 0, 11 => 0xccccccccffffffffccccccccffffffffffffffffffffffffff00ff00ff00ff0000000055000000550000005500000055ffffffaaffff0000ffff0000ffff0000ffffaaaaffffaaaa0000000000000000ffffffeeffffffeeccccccccccccccccf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffffff0000000000000000ffffffff
  | 0, 12 => 0xffffffaaffffffaaffff0000ffff0000ff00aa00ff00aa00ff00aa00ff00aa00ffffffffffffffffccccccccffffffffccccccccccccccccccccccccffffffffaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaafafafafaaaaaaaaafafafafffffffffffffccccccccccccccccccccccffccffccffccffccffccffccffccff
  | 0, 13 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000ffffff00ffffff00ffffff00ffffff00fff0fff000000000fff0fff000000000f000f000f000f000f000f000f000f000faaafaaafaaafaaafaaafaaafaaafaaa00000000000000003333333333333333ffffffaaffffffaaaaaaaaaaaaaaaaaaffffffaaffffaaaaffffffaaffffaaaa
  | 0, 14 => 0xffccffccffccffcccccccccccccccccc03030303030303033333333333333333ffaaffaaffffffffffaaffaafffffffffff0fff0fff0fff0fff0fff0fff0fff0ffffffff00000000ffffff0000000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaa00000000fffffffffffffffffffffffffffffffffffff0f00000000000000000
  | 0, 15 => 0xfff0fff0fff0fff0fcf0fcf0fcf0fcf0ffffffffff00ff00ffffffffff00ff00aaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffaaffaaffaaffaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaaccddccddccddccddccddccddccddccdd
  | 1, 0 => 0xffffaaaaffffffffffffaaaafffffffffaaafaaafaaafaaa0000000000000000fffff0f0fffff0f00000000000000000f0fff0fff0fff0fff0f0f0f0f0f0f0f0aaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f0000ff00ff00ff00ff00fc00fc00fc00fc00cfcfcfcfcfcfcfcfcccccccccccccccc
  | 1, 1 => 0xfffffafafffffafafffffafafffffafaf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffeeeeffffeeeeccccccccccccccccfcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffffffffffffcccccccc000000000000000000ff00ff00ff00ffff00ff00ff00ff00ff33ff33ff33ff33ffffaaaaff00aa00ffffaaaaff00aa00
  | 1, 2 => 0x550055ffffffff00550055ffffffff000000000f0f0f0f0f0f0f0f0f0f0f0fffffaaaaffffaaaaffffffffffffffffffffffffffffffffff00ff000000000000ff00aa00ff00aa00ff00aa00ff00aa00550055005500555555555555555555ff00ff55ff00ff55ff00ff55ff00ff55ffffffaaffff0000ffffffaaffff0000
  | 1, 3 => 0xfcfcfcfc00000000cccccccc00000000ffeeffeeffeeffeeccccccccccccccccccffccffccffccffccccccccccccccccccccccccccffccffccccccccccffccffffffffffccccccccccccccccccccccccffffffaaaaaaaaaaffffffaaaaaaaaaaffffffaaffffffaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 1, 4 => 0xffffaaaaf0f0a0a0ffffaaaaf0f0a0a0ccffccff00000000ccffccff00000000ffaaffaa00000000aaaaaaaa00000000ccffccffccccccccccffccffccccccccfff0fff0fff0fff0ccc0ccc0ccc0ccc0ffffffffff00ff00cccccccccc00cc00ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00cc00cc00
  | 1, 5 => 0xaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffffffffffffffffffffff0000ffff0000000000000000000000000000ffffffffccccccccccccccccccffccffccffccffffaaffaaffaa0000ffaaffaaffaa0000ffffaaaa000000000000000000000000ffffff00ffffff00cccccc00cccccc00
  | 1, 6 => 0xccccccccfcfcfcfcccccccccfcfcfcfc0000555500005555ffffffffffffffffffaaffaaaaaaaaaa0000000000000000f0f0f0f0f0fff0fff0f0f0f0f0fff0ffccfcccfcccfcccfcccfcccfcccfcccfcffaaffaa00000000000000000000000000000000ffffffff33333333ffffffff0f0f0f000f0f0f000f0f0f000f0f0f00
  | 1, 7 => 0xffff0000ffff0000ffff0f0fffff0f0fffffffffffaaffaaffffffffffaaffaa00ff00ff00ff00ff00cc00cc00cc00ccffff0055ffff0055ffff0055ffff0055f0f0f0fff0f0f0fff0f0f0fff0f0f0ffffaaffaaffaaffaaaaaaaaaaaaaaaaaafffffcfcfffffcfcccccccccccccccccfffcfffcfffcfffccccccccccccccccc
  | 1, 8 => 0xffffaaaaffffaaaaff00aa00ff00aa00ffff0000ffff0000ffff0000ffffffff00005555000055550000000000000000ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0faaaaaaaaaaaaaaaafafafafafafafafa0f0f0f0f0f000f000f0f0f0f0f000f00f0f00000f0f0f0f0f0f00000f0f0f0f0
  | 1, 9 => 0xffffff00ffffff00ffffcc00ffffcc0000ff00ff00f000f000ff00ff00f000f0ffffff00ffffff000000000000000000ffffffffffff0000ffff0000ffff0000fffffffffffffffffcfcfcfcfcfcfcfc0055005500550055000000000000000000000000000000003333333300000000fffffffffffff0f0f0f0f0f0f0f0f0f0
  | 1, 10 => 0xaaaaaaaafafafafaaaaaaaaafafafafaafaaafaaafaaafaaafaaafaaafaaafaaffffffffffffffff00000000ffffffff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0ffaaffaaffaaffaaf0a0f0a0f0a0f0a00055005500550055ffffffffffffffffcccccccccfcfcfcfcccccccccfcfcfcf
  | 1, 11 => 0xff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ccccccccffffffffccccccccccccccccffffffffffccffccccccccccccccccccaaaaaaaaaaaaaaaaffaaffaaffaaffaaffffaaaaffffaaaaffffaaaa00000000ffffffffffffffffffaaffaaffaaffaafffff0f0fffff0f0fffff0f0fffff0f0
  | 1, 12 => 0x5550555055505550555055505550555f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0000f000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaffffffff0000000000000000ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffffccffffffcccccccccccccccccc00550055000000000055005500000000
  | 1, 13 => 0xccccccccccccffffccccccccccccffffff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00550055555555550055005555555555ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffaaffaaffaaffaaffaaffaa00000000aaaaaaaaffffffffaaaaaaaaaaaaaaaa
  | 1, 14 => 0xf0f0f0f000000000f0f0f0f0ffffffffffff0000cccccccccccc0000ffffffffffff0000ffffffffffff0000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff00000000000000000f0f0f0f0f0f0f0fffffffffffffff000000000000000000ffffffffffff00000000000000000000
  | 1, 15 => 0xffffffffffffffffffffccccffffccccfffffffffcfcfcfccccccccccccccccc00000000333333333333333333333333ffaaffaaffaaffaaffaa0000ffaa0000aaaaaaaaaaaaaaaaafafafafafafafafffffffffffffaaaaffffffffffffaaaa0000000000ff00ff0000000000ff00fff0f0f0f0fffffffff0f0f0f0ffffffff
  | 2, 0 => 0xfaaafaaa00000000faaafaaa00000000fffffaaafffffaaafffffaaafffffaaaff00ff00ff0fff0fff00ff00ff0fff0f00005555ffffffff00005555ffffffffcccfcccfcccfcccfcccfcccfcccfcccffffafffafffafffafffafffafffafffa0000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000
  | 2, 1 => 0xffffffffffffffffffccffccffccffccffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000ccccccccffccffccccccccccffccffcc00005555000000000000555500000000aaaaaaaaaaffaaffaaaaaaaaaaffaaffff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00
  | 2, 2 => 0xffff0000ffff0000fffffffffffffffffffff000fffff000fffff000fffff0000f0f0f0f000000000f0f0f0f0000000000000000000000000000ffff0000ffff00ff00ff0000000000ff00ff00000000ffffffff00000000ff00ff0000000000ffffffffff00ff00ffffffffcc00cc00f000f000f000f000f0f0f0f0f0f0f0f0
  | 2, 3 => 0xffffffffffffffffffffffffff00ff00000000000000ffff000000000000fffffffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff0000ff00ff00ff00ff0000000000000000ffffff00ffff0000ffffff00ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f000000f0f00000f0f00000f0f00000f0f
  | 2, 4 => 0xfffffffff000f000fffffffff000f000fffff0f000000000fffff0f000000000ffffffffff00ff00ffffffff000000000f0f0f0f0f0f0f0f0000000000000000000000ff000000ff000000ff000000fffffff0f0ffff0000fffff0f0ffff0000ffffffffff00ff000000000000000000fffffffffffffffffffffffff0f0f0f0
  | 2, 5 => 0xfff0fff0ff00ff00fff0fff0ff00ff00ffff0000ffffffffffff0000ffffffffffffffff00000000ffff000000000000fff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000ffffffffffffff00ffffffffffffff00ffffff00ffffff00ffff0000ffff0000
  | 2, 6 => 0xf000f000f000f000f000f000f000f00fffffffffffffffff000f000f000f00000f000f000f000f000f000f000f000f0fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0
  | 2, 7 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1c06020081940a030100400a040180802005
  | 6, 0, 0 => 0x3804101f0f00180e03090083a00601848040b0e01980e0301004360060380c340104001806190102c100060386006020080180e030b804101660a81c06120102d806140904c160060280c24020580180e0308808161060380c1e010400180e03070041000606830040b0402980e030480410006
  | 6, 0, 1 => 0x1100c04010e00180401040783800601804101f0e00180e03010045a0061600c04010402980e0315804100060380c5401040018062901004100060380c04011400180e030109c020060380c4c020580180e03010044a0060184848230400180e22018043e0061080c04010400180e030908016066
  | 6, 0, 2 => 0x380c26010400180e03090087600603848740b040e58680701808700160280c040b1700180e03090086e0061a01c0612010bd86c0309008160860380c6a0b0400180e0312004100061a01c0602040cd80e0309008160660280c240f05801806121902c10006018c404300e00180e03010bc5c006
  | 6, 0, 3 => 0x380c24022400180e02040cc3c0060380c240f0581980e03040cc3e0062384804230400180602230203800603914740b0400186807018c404016018502444058018860701808020061a01406120102d80642091041600601900243f05801806120102c7c006038f4060200801878030900816006
  | 6, 0, 4 => 0x180810330e00180e4e01004100060185024090580180a030900816066018487e4d0400180e021c0043c0060380c040b1701980e12010bc3c0060380c24022600180e031c0043e0060685024020580180e030a008020062580c94020580180e03090bc3e0060180802490e00180e220180866006
  | 6, 0, 5 => 0x2a80c7e010400180e0301004920060380ca8010400180e030100400536038c404010f00181a120108c100060180870010e00180e021d004100060380c04520080180e03188043e00601848042f0e00180a0309008a200601914a00b0400180e030102c104f60391c04010400180a030902c3e006
  | 6, 0, 6 => 0x397024020580180e0301004005b60380c24022d019830030900846006018c404010e0018061214964100061a01c440301005806120102c10586218d00e03010058680701004101e60280c2420058018680701804101f60395c060200801806120488c100060380c240b041598683c01848040b6
  | 6, 0, 7 => 0x380c2402288198680301004101c60380c240b0f81980e0d0100410006
  | 7, 0, 0 => 0x380c24020598800e072f00816080f041c0e4709008a20800381c0612118203e0071a01c06120482c10e07090e816080f801c061409008161c00381c0612011841000701808c0081707000e070c00c040b17001c063109008be1c00381c0617058205c1670380cbc0b0407c20e2c06848040b04029c0e03188482e0b0b381c06120102cba007
  | 7, 0, 1 => 0x1a01c06120782c10e340380c240e05821c0e0b0407c5c1e00381c2402118203c0070380c62122887c00e2c0380c040104001c0e5701998040b00381c065e01144101070380c24023282000e0701848161f0014dc000501848040b00301c0612011901000703888065e0102c20e030900816630e001c0e310902c3e1e00380c045f040b838007
  | 7, 0, 2 => 0x280c62120102c00e070197824020594dc0e03288203e2e00381c240205878005370380c2402058000ce07018482e0b040e5c580309024160805381c24021d144100070380c240b2487c00e071100c161f17001c061201020d41c00381c06120102cd20070388806120108c00e070180802080f801c0e6801848040b00381cce030900816007
  | 7, 0, 3 => 0x38880602288b800e030900802080e001c0e02288205c1e00381c06122a144100071600c240e0582014e0701848d60228801c0e120102c921e00381c061205820de0070001c06310100400c072b80c240205819c680701830040b04381cdc0309008160670380c240228800a6e07019b4d80b04001c0e1235808161e00381c6212011443c007
  | 7, 0, 4 => 0x380c2402041d800e033a848040b0e001c6807019d0d80b0439cc06120102c100072a80c243f2882000e3401848045f04071caa22018487e0b0038d00e0339048040b71600c18020582014e072b80c240b0f801ce22c01848040b043954243f058203c0071a01c30030900816e0701928260b04001c0e0309008160838381c06120114492007
  | 7, 0, 5 => 0x384804770407800e340380c24510407dc065e0102c101c08381c067f01004100073f00c94130582000e7d0380c240205801cf80701848f60b0438d00e2201848161f73d01c06120102c00e072b80c240228801c580318848040b05390c680701848161f73c81c06120102c00e340384816080f879c0e0318848047800381c06123b8203e007
  | 7, 0, 6 => 0x1a01c2402288203ce07018482e0b04215c060b0407c5c1c00381c061201134100070380d080b040b800e030900846080e001c24021d02c101c00381c0602058b85a0071a01d06030900816e0701848160841001c0e0340808a20800390c680709008161e7038880612011dc00e2c01808160817029c06310902c3e1c00381c06120120010007
  | 7, 0, 7 => 0x1848d6020587000e031884804510e001d160309008460800381c060205821141070380c8a170582000e0309008161c0014dc00340380c040104301c068901144100072a80c8a3f0582000e3403888061201145c0e8801848040b00390c6807018480451718848040b0f07000e074380c240205801c680701848040b14381c06120102c00867
  | 7, 0, 8 => 0x3f128040b0407800e07018c424022f801c0e032f008020800381d2003090081600703834240b0407c00e0301144102e0e001c0e8f018491c0b00381c06120587c005b70380c24023c0a000e071100c240246001c44030102c5c1c0039f8064a058203e0070380c240246800b6e070900918080f001c040b040b83c1c00380c24540582038007
  | 7, 0, 9 => 0x380c240b0425800e071100c045100801d2a0701848040b0038d00e0309008162d72b80c24020587000e0701849280228821c0e0d09008a20800381c0451008203c0070380c240228800b6e0701848040b49801cfc0325008a20800381c06022f8205c0073f088064a0102c00e0701848040b49001c0e0328804101f00381c06910900816007
  | 7, 0, 10 => 0x380c049d040b800e341100c240205871c863401848040b0e381c061201270100071a048040b0407838e07018481c9b04001c0e4b01848040b00381d340309008160070184804770407000e7e01850240205801c0e0309008705100381d320309008160070395c06121002c00e0701848040b4c001c0e030900816970038d00612058203e1c7
  | 7, 0, 11 => 0x380c24025102000e070184c160817001c680701848045f04380c240246020380070380c62a10102c00e0701848125104001c0e0350008a2080038d00e0309008c00870388806120482c00e07018c4241305801c000701848040b03301c06120127c1000703848120b0407800e5503848740b04001c0e03090093c0029b8d0061201144101c7
  | 7, 0, 12 => 0x386006120587c00e0309008161c0016dc0e0c0102c101e00381c06120102d4a0070380c240f2882000e07018481c5104001c0e0318848049b00380c2812010fc160070380c24025202000e071100c240e05801c0e0318848040b03381c067509008160072a81c06020082000e070183016080f801c0e120702c101e00381c06120128c10007
  | 7, 0, 13 => 0x380c2417288202ce070184804a804001c0e22018482e0b0b3a2c0e030100410007038482e0b040782ce075380c240205801c060228804101c00380c245f0407c380070380d1202041a800e07019c8240b0f801c0e0306008a20800381c4403060081600706848040b0407000e0701809360817001c0e0301004101c00381c06120129810007
  | 7, 0, 14 => 0x3848a2080f87800e030902416080e001c0e0309009560800381c06451f82c100071a01c06120982c10e07019d0d85104001c0e0355048040b00381c44033a1b0160072181c0602058b800e07019c8240228801c0e0309008160054b88806120117c38007039d0d80b0407800e120117c101e0e001c0e1801848045100381ce4120102c3c007
  | 7, 0, 15 => 0x380c24020580164e030903c16080e001c06120702c101c00381c061701004100070380c2402042c400e340380c24024d821c0e030902c10b00038d00e0318808162e70001c06010407c00c0701848040b57801c0e2201848a21f00381c0612012b8100071080c24022882000e075680c040104001c0e030902c3e2800380c240205821580a7
  | 7, 1, 0 => 0x380c04010400014e03090087e2304001c0e030900816005ab81c06125a02c100071600c24024d82014e030600816080e001c00071100c040100300c242901144100070380c2402288a000e0701848045113801c0e0309008a2250038000e02008203c0060380ce8020082000e0701809660817001c0a2201848040b00381c2402058a03c007
  | 7, 1, 1 => 0x1a01c06120102d74e2c0900816080f029c0e0309009720800380ce86c05820380070380c22120102c00e070184804b804001c0e0318848400b00380ce4120102c380070380c242a2882000e0701848161f16801c0612010c0101c0038b00612058203e0a70184804b70407000eb60380c240205801c300309008161c00380c24170582038167
  | 7, 1, 2 => 0xc00c244a0102c00e0309144101f0e001c06126002c101c00381c0612011445a0071100c240b0f87000e075f848040b04001c0e121d1b01608003af8061409008160070380c0451042f400e030102c922e0e001caa030914016080038b0061201144100a703af006120102c00e0701849760b04001c240b0407c3c1c0038b0440309008160a7
  | 7, 1, 3 => 0x3b1824020582000e0701808162e49801c06120102c501c00381c06120102c00c570380c245f0407c00e076200c24020596dc06121f82c10c3003848045104078380073d0d00e030900816e340380c8a0205821c680701849840205b81c0612300203e0071a1e40e030900816e0701850040b17001c0e6e01808020800381c06120582182007
  | 7, 1, 4 => 0x380c62120127800e0701849965904001cfc0701808020800381c06120102c00ca70388806120117c00e0701848040b2d841c0e030900810c900381c0602041a85c00703848045f0407800e071100c240230001c0e1201180101e00381c06126402c100070380c24c70102c00e000180802080e00180e0318848046a00388806120114438007
  | 7, 1, 5 => 0x380c043f0082000e0701809480817001da20701848040b00381c0612013401000701848040b1687000e07018481c0b04001c680701850240205b81c061201094d40071a01c0602300205ce076780c040104001c0e0309090a20800381c0602058219c0070380cbc02058219ae0711330240205801c68030900816490e381c06020096410007
  | 7, 1, 6 => 0x380c0451040cc00e076c00c040104001c0e2201848260b00381c06124d8203e0070380c620b0f8b800e07018c4240211801c06120102dae1c00381c6212010e8160070380c04a6040b800e070904c16080f001c0e030902dac1f00380c240205821aad4703848040b0434c00e070184804d205801c0e120b8e816080b3a54680701848040b7
  | 7, 1, 7 => 0x388806120126c00e070184804dc04001c0e030102c5c0029b81c440309008160671a01c06120100410e072b80c240f05801c680701b6c240205b81c24024d8203c007038c4040b1707800e07018c4245405801c0eda01848040b00381c0602118205c0070184804600407000e07010e8160817001c0e036c848040b29b81c06120994410007
  | 7, 1, 8 => 0x190862120102c00e55018c4243f05801c0e0309009c40b00381c061201384100070380c2402288bc00e430380c240b0f801c0e030102c922e00381c063109110160070380c240205b8000edf0380dbc0205821c0e2201848048d00380c24026e8203800701848045f2487000e2c01850240205801c0e032a02c102e00381c0631011445c007
  | 7, 1, 9 => 0x2181c06120114400e0701ba4240205801c0e121d02c10000b381c061205ae83e00701848040b7407000e0701848040b73801c0e2201849cc0b00381d060309008160070380cd80b0439400e4303848040b0f001caa031f82c102e00381c06e40102c100070380c940f0582000e0701808705100801c0e0301004106a00380c24020587000e37
  | 7, 1, 10 => 0x380c240228ae800e0701849da0b04001c680701848040b29b81c0602008200016701848260b0407000e0701848040b76001c680718848040b0f381c240205ae83c0071a01c060b0407c5ce0706848120b04001c68070184804230438d00e12010e8160870395c0602058b800e0375848040b04001c0e030900816ea0038d00e0318848161f7
  | 7, 1, 11 => 0x18c4040b1707000e570280c240205801c680701808a20817381c0a0309008160070380c24027782000e0701bb8045104001c0a6e01848040b0038d00e0309008164971a01c44030102c5ce070184900080f801c86340380c040b1738d00e02058205c1e71a01c06122a02c10e340380c246b0102dc6807018c4240228b81c0645058203e007
  | 7, 1, 12 => 0x184816490f87000e0701849e60b04001c0e030108c020800381c061205821e41670380c24840582000e0309008ca080e001c0e0301230102e00381c064501144100071a15406121f82c10e071100c8a0205801c0e0d06008160800381c06120102c10f171600c240205821e0e072280816080f001c06120126c101c00381c06310900918007
  | 7, 1, 13 => 0x1a01c0612011dc10e120102c921e0e001c0e030a048161f00381c1a02058205c0070380cc0080f8b800e07018c4045100801c0e0365808020800381c0602058b8005b72180c24020587000e03093e016087b801c0e0309009ec080038b006120108c100077a81c06020082000e0701848040b7a001c0e0d18848040b0038d00e5701848040b7
  | 7, 1, 14 => 0x38880602300b800e34018c4240205871c0eff01808020800381c0612013f81000701848040b5d07000e070a048040b0f001c0e030900810fd00381c0460040b83c0070380df8120102c00e0309008a2490e001c0e0306024160800381c06120102df60070001c0602040cc00cfa0c00c240205801c064a0102c10f900381c44030908016007
  | 7, 1, 15 => 0x1914040b0407000e0701848040b0038dc0e030482c102e00381c2402041a83c0070380c24028182000e000380c2402178018680701848048c04381c061201374100070380c62120482c00e3401808160817071c0e0381048820b00381c06120117c920070380c24083507c00e0701850240228801c0e120102c110100381c06020582200007
  | 7, 2, 0 => 0x380c25070102c00e0701848049d04001c680706848040b04381c06120102dd000703c1806120102c00e340380c24020596dc000701808700100301c07050102c100070380c24010407c00e343f00c940205821c0e03188481e0b00381c06310903816007038880612011a800e0701900240205801c0e030900817040038d00e030100410007
  | 7, 2, 1 => 0x8881c06020082000e0709138045104001c68070184a200b04381c440309008020070380e1e020082000f0e8680c240205821c061201430101c00381c06120102e160074380c24020587000e340380c045100821c0e1201004101e00381c06120102e140070380c1e0b040b800e0701838160817001c07090102c110800381c0631090085e007
  | 8, 0, 0 => 0x1a0b00e0309008160880010c0e0309008160070380c240205822280087d01c440309008160080380c240228820d40080380c6212011041600803ab406122a02c1000801848040b040b838008038482e021d02c100080380c240205822260080380c25120102c100080001c06120126c100070001c06310102c5c0073f00c240205820380080380c240205821aa0080380c040b0407c5c008
  | 8, 0, 1 => 0x380cbc0205820001080380c240205821ca008000d00e0318848040b70001c06120102d740070380c240228820001686c00c240205820380080388806120102c001680388830030900816008038880612012381600803848040b04078001680380c24020582000f080380c24022880410008039b8065e0102c100081a01c06120102c101f80380c2402058218600801848043f0582038008
  | 8, 0, 2 => 0xc2402059243800703888061233008160080380c24cb01144100088701c06120102c100087a81c061201144100088b8d00e0309008160880380c24022888c100080380cbc02058205c00803c5806120102c100081a01e1a0309008160880001c06450102c100070380c625e09008160087a81c0612058203e0083e01c06120102c10008000d00e030102c102e70380c2402058222a008
  | 8, 0, 3 => 0x1a01c2402058203c00803c6806120102c100080395cdc0309008160080001c0614090081600703a3c440309008160080001c0602300205c0070380c24173602c100080380e32120102c100080380e043109008160081a01c0612058203e00803bfc061201144100080380c240205822300080380c240205821e400801848040b04070001681a01c0612011ec160882a81c06121f82c10008
  | 8, 0, 4 => 0x380c2402058223c008039b8064a0102c100082a81c0602058205c0080380c240e0102c100080001c061201020d40071a01c061201144100080380c240205821580082a81c063109008160081a01c440309008160080380c621409008160088e81c06120102c100080388806120102c5a008218d00e0309008160080380e38120102c100081a01c065e09008160880380c240205820011b8
  | 8, 0, 5 => 0x3ab4063109008160081601c2402058203c00803b6006120b82c100080380c240205820012181601c0612058203e008039b806740102c100083f01c064a0102c100080380c24940102c100089001c06120102c100088f81c06120102c100080001c061201004100070380e1e1201144100080380c040b040b8380087a80c240205820380086f81c06120102c100080380c62120102c38008
  | 8, 0, 6 => 0x3881c06120102c100080001c060b0407c5c0070001c06120108c100070380c2402288203e0080380c62120b8081600803ab40602058205c0081a00c240205820380080388806120102c3e0080380c040b040ba260081601c061201144100080001c06310902c3e0071a1540e0309008160881601c440309008160080380c240e05820000a803848040b0407c3c0080001c065e0102c10107
  | 8, 0, 7 => 0x1c06120102c920070001c44030102c5c0070380c2402058224600801848040b0407000d480001c040b040b83c0070001c06122a02c100070380ce802058205c0080001c061235808160070001c063109008a200703c8806120102c100080001c06120102c005370380c2e02058205c0080380c24022802c100080001c62120102c3c0070380ce83109008160081a01c06120102c101c8
  | 8, 0, 8 => 0x1600c240205820380080380c24020582000cd8000d00e030902c101f70380c241705820001680001cae0309008160071a01d5a0309008160880380cda120102c100081a01c061225008160889281c06120102c100080015406121f82c100070380c040b040b8000a8039b806120782c100080380c62120102c005380380c240b0407c012480380c62120102c000a80001c0602288205c007
  | 8, 0, 9 => 0x1a01c06120102c100a80000c62120102c3800701c2424020582038008000d00e0309008a2087039b80602058205c008000d00e2201848040b70380cbc12058203e0080010c680701848040b70380c24022f82038008000d00e120102c101e71a01c067409008160880395c063109008160080001c0612011dc10007039b80631090081600801848040b0407c380081a01c06120b80816088
  | 8, 0, 10 => 0x3b6006121f82c100089381c06120102c100080380c240205821f20080001c06120102c005b703c9806120102c10008001f8064a0102c100073f01c0602058205c0083e0d00e0309008160881a01c06126f008160880380d42120102c100080380cbc1201144100083f01c0631090081600803888065e09008160080001c061201230100070000c040b040b838007039782402058203c008
  | 8, 0, 11 => 0x1601c06120102c100a803b60063109008160081a01c06120102c101080380c043f058205c0082a81c0612058203e008000d006120102c101c70380c24020582000d481600c240205820000a81a01c0612011b016088870d00e0309008160889481c06120102c100080380c6212010fc160081a01cdc0309008160880380c040b040b8011b80001c0602288041000703ca006120102c10008
  | 8, 0, 12 => 0x1849f00205820380081a01c06120102c102e803848040b04078380080001c06120782c100070001c06120702c100072a81c0612011441000803cac06120102c100082a81c44030900816008019782402058203800803b600602058205c0080380c240b0407c380081a1f80e0309008160882a81c2402058203c0080380c240205820012a80001c06120482c1000701848040b04071ee008
  | 8, 0, 13 => 0x2a81c06450102c10008038489402058203c00803ab40612058203e0080380e12120102c100086f8d00e0309008160880001c300309008160070380e5a120102c100080001c06120b82c101671a01c0612010fc160884581c061201144100080380c252c0102c100080380c244a058203e0080380c240205821140080001c060c0102c100070380c240228820380080388806120102c38008
  | 8, 0, 14 => 0x1c44030902c3e00703c3406120102c1000803ab4061201144100080001c240b0407c3c0070380ce812058203e0080380c62120102c0016803cc006120102c100080380c2417058203e0080380c244a01144100081a01db00309008160880001c06743602c100070380e5e120102c1000803888061225008160080000c24022f820380070001c067209008160079700c24020582038008
  | 8, 0, 15 => 0x1c06120102c500070001c2402288203c0070380ce812011441000801848040b040721000803888067409008160080380c240b0407c000a88b81c06120102c100080380c240205820012480380c24170114410008039d02402058203c0080388806120b808160082a80c240205820380080001c0612288203e0070380c040b040b8001680380c24024d820000a8038482e02058203c008
  | 8, 1, 0 => 0x1848040b04354380080380c240228820000a87a81c063109008160080380c62120102c500080380e68120102c100080388806120102c000a80380c24029982c100085f01c063109008160080380c2402058200039803848040b04078000a80380c240b0407e2a00803cc806120102c10008000000e0301004100060001c440309008a20070380db23109008160089881c06120102c10008
  | 8, 1, 1 => 0x18482e02058203800803b10440309008160080380c24f80102c100080380c240b0407c001080000c240b0407c380070380c040b040ba6a0080001c06120102c5a0075680c24020582038008000b006120102c100a71601c1a120102c10008039b80612058203e0081a01c06120102c1016801848940205820380083f01c06120982c1000803b3006120102c100087a81c0602058205c008
  | 8, 1, 2 => 0x1a01c0602058205c0080380c240228820001080000c240228820380070388806120102c001080008806120102c380070380c2402361441000803848040b04078001081a01c06310900816008038880612011b0160083f01c0612058203e00800048040b0407838007019d0240205820380080380c24029b02c1000803848046c058203c008039b8061201144100080395c44030900816008
  | 8, 1, 3 => 0x380c2402288205c0080388806120102c5c0080380c2402289641000803848040b040b83c0080001c06120117c100073f01c061201144100083f01c4403090081600803cb806120102c1000801848040b04070000a80001c061201180100070380c240b0407c5c0080380c240205820008581a3d40e0309008160881601c06120482c100083f01c2402058203c0080380c240b0407e6e008
  | 8, 1, 4 => 0x380c240205924380080380c62120102c3e00803cec06120102c1000801848046c05820380087a8b006120102c100081601c063109008160080380c24021f94410008038880612010fc160083700c2402058203800803b600612058203e00803ce806120102c1000803848043f058203c0080388806120102c005b89c81c06120102c100089c01c06120102c100081601c060c0102c10008
  | 8, 1, 5 => 0x3b60061201144100080001c06120982c1000701848040b04070001081601c0602058205c0082a81c06120b82c10008
  | 9, 0, 0 => 0x380c24021f82c100080380c2402058205c0083f01c06120102c100080380c240205820001080000c240205820380070380c24023602c10008039b806120102c100080380c240205820000a80001c061201144100070001c440309008160070001c2402058203c0070380ce8120102c100080380c24170102c100080001c0612058203e00703ab406120102c100080380c244a0102c10008
  | 9, 0, 1 => 0x380c240205820380082a81c06120102c100080380cbc120102c10008000d00e0309008160870001c0602058205c0070001c063109008160070380c2402058203e0081601c06120102c100081a01c06120102c100087a81c06120102c100080380c2402058200016803b6006120102c10008
  | 10, 0, 0 => 0x1c06120102c10007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000fffffffffc00000000000fffe7360000000000000000000000000000fffffff9b4000000000000000000ffffe339b4000000000000000000ffff000003ffffff00fc0000ffc00000fc3fc3fc0ff0fc000fff00000000000003c3c000f3ffffffffff000000000000000000
  | 0, 1 => 0xfc0003fc0ff0fcfff000ffc00000fc3fc3fc0ff0fc0000000000ffff00000000000000000fff0000fc00ffc00000000000e38fc0f83803f0003e3bc3cf0cf3fff0000000000000000000000000fc0000ffc00000fc3fc000000000000e38e736e38ce339b7332ccaca
  | 0, 2 => 0xffffffffff0000fc3fc3fc0ff0fcfc0000ffc0000000000000000000fff00018c9ffffffffffffffffff0000000000ff8cfff9b400000000fc000000000000fc3fc3fc0000fc000fff0000fc00ffc003fff000ff000fffe736fc00ffc003fff000ff000fff0000000000000000000000
  | 0, 3 => 0x3ffff003fffff03c03c03f00f03ffffffffff0000fffffc000000ff000fc0e0300380003833c3cc08f3000fffffff0000000003fffffffffff00018c91c731cc6480c133504fc000000000000fc3fc3c00000f0000000fffffc00ffc000000fff000000000000ffffe339b400000000
  | 0, 4 => 0xe38e73603f0003833c3cf0cc2000fff0000fc00ffc003fff000ff000e38e736ff8ffff9f73f3cfbcefc0000ffc00000fc3fc3c00f00f0fff000000003f0003e3800000000000e38e736ffffe339b7ffffffcafff0000000ffff003e3800000000000000e7000000fc3983fc0ff0fc
  | 0, 5 => 0xfffe7360380003833c3cc08f3fff000ffff03ff003ffc000fff00fff1c718c900001cc64800000035fffffffffffffffffffc0000000000000000000000000003fc0ff0f0fc0000ffc00000003e03fc0ff0f0fff000000003f0fc3ff800000000fff00018c9007300064800033500
  | 0, 6 => 0xfff00018c9fc7fffc7cc3c33f70c000ffffffffffffffffc0000000003f000003f03fffc003ffc000ffc0000000000fffffffffffffffffffff000fffffffffffffc3c3fff0cfc0fff003f0000fc3fc003f00f03000fffe736ff8cfff9b7fffccaff000fff00000000000003fff000ff
  | 0, 7 => 0xfc000000000000fc3fc000000000ffffffffff000000064bffffffff000fffe736ffffe339b7fffffffb0000000000fffffffffc00000000000000000003800038300000000000000000000000000003fc0ff000fff000ffc0000000000000000000000fffe736e38ce339b7f3eccafb
  | 0, 8 => 0xffff000003c3cf0c00000fff00000000000003fff000ff0000000000fc00ffc003fc0000fcfc0000e7000000fc3fc3fc0cc0fc000e38e736fffffffffffffffffffc00000000ff8cfffff400000000000000e7000000fc3983fc0cc0fc000000e700ff8cfff9b7fc0cc0fc
  | 0, 9 => 0xfff000003ff003ffc000fff00000000000003f0000003ffcffc00fff000ffc003f0003e3bc00f00f0000fffe73603f0003833c3cf0cf3000fff0000fffffff9b7fff000ff0000000000fc00ffc00000000000000fffffffe38ce339b7ffffffff000e38e7360380003833030c08c2
  | 0, 10 => 0xfffe736fffffff9b7fffffffffc0000ffc0ffff03c03c03f00f03fff000ffc0fffffffffffc0ff0fcfc0000ffc00000000003fc0ff000000fffe7360000000000000000000000000000e38ce339b400000000ffffffffff03f0003e3bc3cf0cf3fff00000000000fc3fc000000000
  | 0, 11 => 0xe38fffffff03f0003e3bfffffffffffffffffffc00ffc003fff000fffff00018c90000000648000000000000000000ffff000003ffffff00000e38e736000000000000000000e38fffff3e03f0003e3bc3cf0cf3fc0000ffc00000003e03c00f00f0fff00000000000000003ffffffff
  | 0, 12 => 0xfffe736ffff000003ffffff00000e380000fc00e30003fff000caffffffffff03f0003e3bffffffffe38fc0f83803f0003e3bffffffff000fffe736e38ce339b7fffccaff000fffe73fe38ce339b733fccfcbffffc0f83803f0003e3bc3cf0cf3ffffc0ffff03ff003fffc3cffff3
  | 0, 13 => 0x3ffff003fffff03c03c00000000000fff0000ffffffc003fffffffffc00000000fc00ffffc00000000000000000000000fc0003fc0000fc000e38e736e38cff39b7ff2ccafe0000000000fc0fffc1c43c30f30c000fffe736e38ce339b7332ccaca000e38e736fffffff9b7ffffffca
  | 0, 14 => 0xe38ffff83803f0003e3bc3cf0cf300703f0007fc0fffc1c43c30f30c000fffffffff8cfff9b7fffffffffc0fffffc0fc00ffffc3fffff0fffff0000000ffffffc00000000000000e38e736ff8cfff9b7332ccaca000ffffffffffffffffffffffffffff000ffc0000000000000000000
  | 0, 15 => 0xfc0fffffc00000fc3fc3ffcff0ffffffff0000fffffffffffff000ff000ffffffffffffffffffffffffffc0000ffc0ffffffffffffffffff00000000000000fc3fc3fc0ff0fc000fffe736ffffffffffffffffff000e38e736ffffffffff332ccacaffffc0f8f903f3003e7bc3cf3df3
  | 1, 0 => 0xfffffffffffe339b7ffffffff000e38e736000000000000000000fc0000ffc0000000000000000000fff000ffff0000fc3fc3fc0ff0fc0000000000fffffffffc0000000003ffff003fffff00000003f00f00000fff00000000fc0003ffc000ffe3fffff83f03f0003e3bc3cf0cf3
  | 1, 1 => 0xfc0e38fff6ffffff3ff7fffffffe000000e7000000e03983fc0ff0c8e38ff8ff3e03f0003e3bc3cf0cf3ff8fc0fff803f0003e3bc3cf0cf3ffffffffffffffffffffc3cf0cf3000000000003ff003ffc000fff00000fff0000fc0fffc1c7fff0f3ff000e380000ffffe339b7fff000ca
  | 1, 2 => 0xffffffffff007300064bffffffff000fff003fffff03c03c03f00f03000e38e736fffffffffffffffffffffffffffffc00ffc00000000000000000e73603ff0039b4000fff00fff00018c91c731cc648ccd33535ffffff18c9fc00ffc64bfff000ff0000000000fffffff9b7ffffff00
  | 1, 3 => 0xff8000000003f0003e3800000000e38fffff3e03f0003e3bc3cf0cf3ffffc0ffff03f0003e3bc3cf0cf3e38fc0ffff03f0003e3bc3cffff3ffffc0f83803f0003e3bc3cf0cf3000e38e736fffffff9b7332ccaca000fffe736ffffe339b7ffffffca000e38e736e3ffe33fff332fffca
  | 1, 4 => 0xe700ffffe339b7fc0ff0c8fff000000003ff003ffc000000000000000000e38ce339b400000000ffffc0f83803ff003fffc3cf0cf3fc0fffffc00000003e03c3cf00f3ffffff000003f0003e3bc3c000f3ffffff0000fc00ffc003fff000ff000fff0000fc00ffc003c3c000f3
  | 1, 5 => 0xe38e736e38cffffff332ccaffffffc0ffff03f0003fffc3cf0cf3ffffffffffffff000003ffffff0000000000000000000003ffffffffe38fc0f83803ff003fffc3cffff30000000000ff8cfff9b7fffcca000000000000000000000000000000000fff000003f0000003c3cf0cf3
  | 1, 6 => 0xe38fc0fff803f0003e3bffcffcfffff1c718c9ffffffffffffffffff000e38e736000000000000000000fc0000ffff0000fc3fc3fc0ffffcff8fc0fff803f0003ffbc3cffcf30000000000000000000000000000000ffffffffc0fffc1c7ffffffff000fff0000ffff03c00003f00f03
  | 1, 7 => 0xffff03c03fffffff03ffffffe736fffffffffffffccafffff000ffff03f0003e38000f0c00fff00018c9ffff00064bffffff00fff000ffff0000fc3ffffc0ff0fc000fffe736e38ce339b7332ccacaff8fc0fff803f0003e3bc3cf0cf3ff8ffffff803f0003e3bc3cf0cf3
  | 1, 8 => 0xe38e736fc00e30003fff000ca0000000000ffff000003fffffffffff1c718c9000000000000000000ffffffffffffffe339b7ffffffca000fff003f000000000003f00f03000e38e736e38cff3ff7ff2ffafe03ffff0000ffff03c03c03f00003000000ffc00000000003fc0ff0fc
  | 1, 9 => 0xfff0000ffff000003fffffff3fff000ffc003ff003ffc000ff000000fff0000000000000000000000fff0000000ffff000003ffffff00ffffffffff03f0fc3ffbffcffcfffff00018c90000000000000000000000000000fc0fffc1c400000000fff000ffc00000fc3fc3fc0ff0fc
  | 1, 10 => 0xe38fff6e38ce339b7ff2ffafe000fffe736ff8ce3f9b733fccacbffffffffff0000000003ffffffff000fffffff000000000000000000ffffffffff0000fc3fc0000000fc000fffe7360000fc3983fc0cc0fcfff00018c9ffffffffffffffffffe38ffff83f03f0003e3bc3ff0ff3
  | 1, 11 => 0xfff0000ffffffffffffffffff0000000000fc00ffc003fff000ffe38fffffff03f0003e3bc3cf0cf3fffffff83803f0003e3bc3cf0cf3000e38e736ff8cfff9b7fffccaff000e38e736ffffe339b400000000ffffffffffff8cfff9b7fffccafffc0000ffc0fffffc3fc3fffffffc
  | 1, 12 => 0xfff1c718c91c7300c64800d33501fc0000ffc00000e03983fc0ff0c803f000003f03ff00003c00000f00000fff0000fc00ffc003ffffffff000fffffff000000000000000000000e38e7360000e03983fc0ff0c8e38ffff83803f0003e3bc3cf0cf3fff0000000007300064800000000
  | 1, 13 => 0xe38fffffff03f0003e3bc3cf0cff000fff0000fc00000003fff000f3fc0000ffc00000fc3fc3fffffffffff1c718c90073000648ccd33535fff0000000fc00ffffc000000000000fffffffe38ce339b7332ccaff000fffe736ff8cfff9b400000000000fffffffe38ce339b7332ccaca
  | 1, 14 => 0xffc00000000003fc0ff0fcfff000000003f0003e3bc3cf0c00fff0000000ffffffffffffffff00000e38e736e38ce339b7fffffffffc0000ffc00000fffffffc0ff0ff0000000000ffff03c03c03f00f03ffffff0000000000000000000000fff0000000000000000000000000
  | 1, 15 => 0xffffffffffffff003e3bfffffff3ffffc0fff803f0003e3bc3cf0cf300003f07c7fc0fffc1c43c30f30c000fffe736ff8c000003fffcca00000e38e736ffffe3f9bf33fccfcbfffe38e736ffffffffffffffffca000000ffff0000000000000fff00fc0fffffff0000fc3fc3ffffffff
  | 2, 0 => 0xe38cff39b400000000000e38e736ffffff39b7fffffffe000fff003ffc00ffc003fff00fffffffffffff00001cc64bffffffffe3ffc0f83f03ff003e3fc3cf0ff3fc0ffffff6ff8cfffff7fffffaffffffffffff0000fffffc00000000fff000ffff03ff003ffc00000000
  | 2, 1 => 0xfffffffffffff0fffe3bffff0cfffff0000000ffffffffffffffffff0000000000fffffffffc00000000e38ffff83803f0003e3bffff0cfffff000000000001cc64800000000000e38ffffe38ce339b7332fffca000ffffffffc00ffc003ffffffff000fff00000000000003fff000ff
  | 2, 2 => 0xffffffffffffffffff0000000000fffffc0003fffffffc03f0000000ffff03c03c0000000000000000000000fffffc000000fffff000000003ff003ffc00000000fff0000000fc00ffc00000000000ffffff0000ffffffffffc3c000f300000000000000fc3fc3fc0ff0fc
  | 2, 3 => 0xfffffffffffffffffffffff000ff000fffffff0000000000000000ffffffffffc0fffffffffffffff0fffc0fffffc0fc00ffc003fff000fffff000ffff0000000000000000000000000000ffffffc003ffffff00fc0000ffc0fc00ffffc3fc0ff0fc03ffff003f000003c03c00000003
  | 2, 4 => 0xfff0000000fffffffffffc0000fcfc00000000fffffc3fc000000000ffffff0000fffffffffc0000000003ffff003f000000000000000000fff000ffff0000003ffc00000000fc00000000fffffc3fc3ffffff00ffffff0000000000000000000000fffffffffffffffffffffc0ff0fc
  | 2, 5 => 0xfc0fff0000fc00ffffc3fff000ff000fffffffffff000003fffffffffff0000000ffff00000000000000fc0fffffc00000fc3fc3fc0ff0fcfc0fffffc0ffffffffc3fffffffffc0fffffc0000000000000000000ffffff0000ffffffffffffffffff000fff0000ffff000003ffffff00
  | 2, 6 => 0xfff0000fc0003c00003f00003ffffffffff0000fc0003fc0000fcfc0000ffc00000003fc0000ff000fffffffffffc00ffffc3fffff0ffffffffffff0000fc3fc0000000000000000000ffffffc00000000000ffffffffffffffffffffffffff00fffffffffffffffc3fc3fffffffc
  | 2, 7 => 0xfc0000ffc0ffff000003ffffff00ffffffffffffffffc003fffffffffff000ffc0fffffffffc00000000fff000ffc0fffffffffffffffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff9248424fffffffffd55455053ffffffffff924a92a126aabaafacfff9248424fffffffffd55455053fff9248424fffffffffd55455053924492529bffff4814c3ffffff00fc0249ffc04895fc3fc3fc0ff0fc492fff2940b520b7ca1bebf000ffffffffffff924a92a126aabaafac
  | 0, 1 => 0xd802497bc04895fc1ec3fc0ff0fcfffb6dffe4dadffebfe7fc0ff0fc924492529bffff4814c3ffffff00492fff2940fd20ffca1bfff000ffe38fc0f83827f0257e3bc3cf0cf3fff9248424924a92a12400000000fc0249ffc04895fc3fc3fc0ff0fc249e38e736e38ce339b7332ccaca
  | 0, 2 => 0xffffffffffdadffebfe7febffffcfc0249ffc00000902102a80aa0ac00000000006db56d5ed9554550536db9248424ffacfffbbd55444053fc0249ad404895fc3fc3fc0550fc492fff2940fd20ffca1bfff000ffffffffffffff6affeb3ffffaafff492fff29409000928002aab000ac
  | 0, 3 => 0x3fdb6003fb76a03c03c03f00f036dbb6dad640000b7eb3c000000ff6dbfe4ec34b7a8b7fb3fc3cc08f30006db7bdb0000000002aabaafac9240001089085308044004033500fc0249ad404895fc3fc3fc0550fc492924529bfd20ffca19554aaf53b6d8208424ffffeb3df555455042
  | 0, 4 => 0xb6debaf7bfb7faa33d37ebffafcaffffffad64ff6affeb3ffff000ff249e38e736eb8deb39f7372cdacafc0249ffc04895fc3fc3fc0ff0fcfff9248424b7fab7ff3d41450053b6debaf7bfffffeb3df7ffffffcafff9248424fffffffffd55455053fc0249ffc04895fc3fc3fc0ff0fc
  | 0, 5 => 0x6dbfffef76b7a8b7fb3febfc8affb6d000d6bf02df0035e4000fff004921450840000014c20800000035ffffffffffffffffffffffffffffd802497bc04895fc1ec3fc0ff0fcfc0249ffc04895fc3fc3fc0ff0fcfff9248424fffffffffd554550539240001089005300044000033500
  | 0, 6 => 0x924000108948574804c0140375000006db7bdb6db56d5edbffffffff4ad249297f4a4afc0a27fc000ffc00000000006db56d5ed955455053b6d000d6bf4adf4835e4140fff00fc0492841b4895fc3fc156b55f506dbfffef76ffacfffbbffffccaff410fdb29402520254a1bebf000ff
  | 0, 7 => 0xfc000084004895fc3fc1540550500006db7bdb0000000002aabaafacffffffffffffffffffffffffffff6db9248424ffbdfffffd554550536db9248424b7a8b7fb3d41440053924492529bdadf4814c3febfff00fffb6dffe4924a92a126a80aa0ac6dbfffef76f7acf7fbbffbfccaff
  | 0, 8 => 0x924492529bffff4814c3ffffff00492fff2940b520b7ca1bebf000ff492b6d2940fd20ffca1bfd4000fffc0249ef404895fc3fc3fc0dd0fc249e38e736efbdef7fff776ddadbfdb9248424ffbdfffffd554550536c0249ef404884fc3b83fc0cc0fc6dbb6def64ffacfffbbffd4cc0ff
  | 0, 9 => 0x492fff294090959294c2aab550ac924492529bffff4814c3ffffff00fffb6dffe4b7fab7ff3fe94fa0ffffffffffffb7fab7ff3febffafffffffffad64fffffffffffff550ff4929240000fd20ffca1955400053249efbffffe38ce339b7bbbeefee6dbf3ce736b7a8b7fb3f636c8adb
  | 0, 10 => 0xfffffffffffffffffffffffffffffc0249ffc0252091611aa94aa0affffb6dffe4fffffffffffd4ff0fffc0249ffc04895d835c3fc0ff0ac6dbfffef76920892a126aab88aac6db9248424f7acf7fbbd51444053ffffffffffb7fab7ff3febffaffffff9248424dadffebfe554055050
  | 0, 11 => 0xe38fdbfbfb27f0257e3bebffafffffffffffffff6affeb3ffffaafff0000000000000000000000000000fffdb6d6bfffffdab5e7ffffff00b6debaf7bf924a822126aabaaf88ffffffffffb7fab7ff3febffaffffc0249ffc00090b43f03e80fa0fcfff9248424924a92a12400000000
  | 0, 12 => 0xffffffffffffffdab5e7ffffffac000eba2100fd20eb0813fff000caffffffffffb7fab7ff3febffafffe38fc0f83827f0257e3bc3cf0cf3249efbef76e38ce339b7bbbccaee249ebae73fe38ce339b733bccfcafffff6febfb7fab7ff3febffaff3f7dfc0febf27ff257fffc3cffff3
  | 0, 13 => 0x3fdb6003fb76a03c03c03f00f03db6fff7bdbffffffdedbfffffffffd29248400fdb5ffffd95545505348024929404800fc0a03fc0000fc6c9e79ef76eb8cff3bb7ff2ccafe000000000048054800c014005000fffffffffff3cef3b9b7bbbeefeeffffbef7bfffffffffffffffffdb
  | 0, 14 => 0xebaffff978b7f0b7fe3bebff0cff0070360007d80f4a80c4143053006dbfffffffffacfffbbffffeeffffd2fffffc0fdb5ffffdbfffff0fffff9248424fffffffffd554550536dbf3ce736ffacfffbbf776ccadb0006db7bdb6db56d5edbffffffffffffffffff924a92a126aabaafac
  | 0, 15 => 0xfd2fffffc0fdb5ffffdbfffff0ffffffffad64fffffffffffff550ff249efbffffefbdef7ffffffffffffc0249ffc06db5fd7fdbfd4ff0ff000000000048956c1ec1540550506dbfffef76ffbdfffffffffddaff249e38e736efbdef7fff776ddadbf3cfc0f8b927f3257e7bc3cf3df3
  | 1, 0 => 0xb6defbffffffffeb3df7ffffffee6c9e79ef768208922126aa288aacfe46dbffdb924a902102aabaafacfed249ffff4adffc3fe7fc0ffffc2498208424efbdef7ffd5545505303fdb6003fb76a02802403f00f00492fff2940fd20ffca1bfff000ffe3fff6f83fb7fa27fe3fc3ff0ff3
  | 1, 1 => 0xfedefbffffffffff3ff7fffffffeb40208f7804895e83dc3fc0ff0c8f7dffaffbfb7faa77f3febffaffbff8fc9fff827f0b57f3bebcfacffffffffffffffffffffffffffffff000000000000950014c000055000492fff2940fd25ffcadbfff050ffb6debaa524ffffeb3df7fff550ca
  | 1, 2 => 0x9246db7bdb0053000442aabbbfac000492001b252001401803f00f03b6debaf7bfffffef7fffffffffdbffffffffffff6affeb3ffffaafffb6d000d6bf02df0035e4000fff0092400010890c730c464844433511492fff2940fd20ffca1bfff000fffffdb6d6bfffffffffffffffff53
  | 1, 3 => 0xff8900842027f0b57f3941450053efbfffff7eb7f8b7ff3febff8efff7dfc0febf27fa257f3fc3cfaff3e38fc0fabb27f0257e3bc3cfaff3ffffe4fc3cb7fab7ff3fc3cf0cf3ffff3ce736ffffffffff776ddadbfffffffffffffffbbdf7ffffffee249e38e736e39de33df7332ddaca
  | 1, 4 => 0xb6da28f7a4ffffeb3df7fd4ff0caf7d900842427ff257ffd414550536db9248424f38cf3b9b511044042f7dfc0fc3c27ff257fffc3cf5cf3fd2fffffc0b5b0b7ff1bebffa0ffffffffad64b7fab7ff3febf500ffffffffad64ff6affeb3ffff000ff492fff2940fd20ffca1bfff000ff
  | 1, 5 => 0x249e38e736e38ce77bbf332ccadbe79fc0fc3c27f0257f3fc3cf0cf3ffffffffffffffdab5e7ffffffac0000000000000000000000000000e38fc0f83827f5257efbc3cf5cf36dbdb6c636ffacfffbbffffcca53b6d8208424924a82212400000000db6fff7bdbb7fab7de1bebffafff
  | 1, 6 => 0xe38fc9fbf827f0257e3bebcfacff49214508406db57dded9554550776dbf3ce736920892a12622288a88fc0249ffdb4895fc3fc3fc0ffffcf78fc0feb827f5257ffbc3cffcf36db9248424920892a124000000000006db7bdb48054800c2bebaffac036db6001bb76a03c01803f00f03
  | 1, 7 => 0x924492529bffff4954dbffffff03ffffffef76fffffffffffffddaffb6d000d6bf02da003524000faf00924492529bffff4814c3ffffff00fc9249ffe44895fc3fe7fc0ff0fc6dbfffef76f38cf3b9b7bbbccaeeffcfdbfffbb7fab57f3bebffafffffaffffff8b7f0b7ff3bebffacff
  | 1, 8 => 0xb6debaf7bfff6aeb2937fffaafca924492529bffff4814c3ffffff004921450840000010800000000024fffffffffffffffbbdf7ffffffee000492001b000000000002b00f00249e38e736eb9def3ff7772ddada03fdb60024b76a03c03c03f000039002497bc048954814c3fc0ff0ac
  | 1, 9 => 0xdb6fff7bdbffffffdedbffffffffb6d000d6a402df0035e4000ff000db6fff7bdb924a928002aabaafacfffdb6d6bfffffdab5e7ffffff00ffffffffffffffffffffffffffff9240001089004200000000022500000000000048054800c014005000ffffffffffdadffebfe7febffffc
  | 1, 10 => 0x249e79fff6e38ce339b7bb2eeaee25bfbee736f7ace3f9bf33fccacbffffffffff924a92a126aabaafac0006db7bdb0000000002aabaafac6dbb6dad640000b6ab24000000fc6dbfffef76da8cfebba7febccafc92400010896df76d5ed955477553e38fd2f83b27f0257e3bc3ff0ff3
  | 1, 11 => 0x492fff2940fdb5ffdedbfff550ff00000000006d206d4a1955400053e38fdbfbfb27f0257e3bebffaffffffffffd7cb7fab7ff3febff0cff249e38e736efacef7bbf776ccadbb6debaf7bfffffeb3df7ffffffcaffffffffffffeefffbbffffeeffffe46dbffdbfffffc3fc3fffffffc
  | 1, 12 => 0x9361861089147300c44800d33501fc0249ffc04895f83dc3fc0ff0ec02d000003f024a00002400000f00492fff2940fd20ffca1bfff000ff249efbffff8208822126aabaafacb6debaf7bfdadfea3de7febfffc8fbeffffbfbb7fab7fe3bebffafff9240000000005300044000011000
  | 1, 13 => 0xe38fc9f97827f0257e3bc3cf0cff492fff2940fd20ffca1bfff000fffc0249ffc04895fc3fc3fc0ff0fc9240c318c9005300044088933524fff9248424fffffffffd55455053249e79ef76e38ce339b7332ccaee6dbfffef76ffacfffbbffffccaff249efbffffe38ce339b7bbbeefee
  | 1, 14 => 0x2497bc00000000002a80aa0acfffdb6d6bfb7fab7ff3febffaf53fffdb6d6bfffffffffffffffff53249e38e736e38ce339b7332ccacafc0249ffc04895fd7fdbfc0ff0ff0000000000252001401801400003ffffffffff924a92a126aabaafacfffdb6d6bf924a92a126aabaaf00
  | 1, 15 => 0xffffffffffffffffffffffffffffffffedfffcb7fab7ff3febcfacff00001b03c348054800c03c30f30c6dbfffef76ffacdab1a7fffccaac249e38e736e7ace379bf336ccacbffffbef7bfffffffffffffffffdb000000529b0000000000000aaf00fc06dbffdb4895fc3fc3febffffc
  | 2, 0 => 0x6c98208424eb8cff3bb555044052fedefbffffffffff3ff7fffffffe492fff295bfd20ffca1bfff00fff4927df7bdb000014c20aaabaafbde3dfc0f83f27fa257e3fc3cf0ff3fdbffffff6ffbdfffffffffffaff6dbb6dad640000b7eb3c000000ffb6d000d6bf02df0035e4000fff00
  | 2, 1 => 0xfffffffffffffaffff3fffffaffffff9248424fffffffffd5545505300000000006db56d5ed955455053e38fdbf97827f0257e3bebff0cff4921040000000014c20800000011249e38f7bfe38ce339b7332eefca492fff7bdbfd20ffca1bfffaafff0006db29400000000002aab000ac
  | 2, 2 => 0x924492529bffff6d5edbffffff53da46db7bdbfffffc1ec3fffffffc03f9240024b76a03c03c0140000300000000000000254a1800000053b6d000842402df0035e400055000fff9248424ff6affeb3d55400053ffffffad64fffffffffffff550ff48024929404895fc1ec3fc0550fc
  | 2, 3 => 0xffffffffffffffffffffffffffff00024929400000000000000000acffffffffe4fffffffffffffff0fffd2fffffc0fd20ffeb1bfffaa0ffb6d000d6bf024a002124000aaf00db6db6529bffffffdedbffffff53fd2b6dffc0fdb5ffffdbfd4ff0ff01b9240024000003c03c00000003
  | 2, 4 => 0xfffb6dad64fffffffffffd4550fffe40008400fffffc3fc155455050ffffffad64fffffffffffff550ff03fdb6003f924a02802402b00f002490008424000000212400000000fe4492d69bfffffc3fc3ffffff50ffffffad64924a92a126aab000acffffffffffffffffffffffffffff
  | 2, 5 => 0xfd2fffad40fdb5ffffdbfff550ff9246db7bdbffff4814c3ffffffacfff9248424ffffdab5e555455000fd2fffffc0d895febfc3febff0fcff6fffffdbffffffffdbfffffffffd2fffffc0900092a102aabaa0acffffffffffffffffffffffffffffdb6fff7bdbffffda94c3ffffffac
  | 2, 6 => 0x12db60000b52003c01803f00003ffffffffffda4afeab27febaaffcb40000d68000950035c0000ff000ffffffffffffffffffffffffffffffffffffffdadffebfe7febffffcdb69240000ffffffded955455053fffffffffffffffffffffffffffffffffffffffffffebfe7fffffffc
  | 2, 7 => 0xfe46dbffdbffffd835c3ffffffacfffffffffffffffffffffffffffffffb6dffe4fffffffffffd4ff0ffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 112 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 112 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 316 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 316 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 316 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 316 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 3
  | 6 => 106
  | 7 => 791
  | 8 => 625
  | 9 => 36
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc080a0547d8c5a253f3ddcd3
  | 6, 0 => 0x938770c7934d2c94902516318b8645558b2422d187ede12b876f32f27febb0847fb429317e599ccf7d4981847c25baaf784c0f6276f6229776d806df75e68433749bd89d71c99b316ee0ba486df55bd16d154bd26cfce0996cd4f15e674b4198674139a96719d30966169b515f7df2f45e982d8d5aef8d5f5adb45d358dd0f38482fdca2476d901b46004ec945e81bab44dfdc1d446364a8420d139434f91f172fcc29482f84db58296bc30b28054209259f52892522573223980d4e22bfe61319e8657319c87e3817e6ffa417554252174c636315d9945714a2ced413af63e111a722e9114000a209cfad70066c56ba0518b6fd047949ec030c089a0227baa1
  | 6, 1 => 0xfde4b463fc584d5ef5834414f3a6197df13e3b36f1169a96eff05f72ed064c9fecc25f31eb973a3ae66f433de58f2ec2e3f83333e2902d5de21b8e5bddc84783d4f4c586d4581d34d07de3e5cf8b83b2cf39a731ca637921c90e4ecdc7e99f76c66fa402c22470cebfb60236bb69af3eba423703b964072fb498433eb3f00214b3ca546cb1cc8feeadf114dcac117199a86d1129a008ba1d9de3d38e9c4451e298e784b7941812cf
  | 7, 0 => 0x13cca60e137d159a137367a513525e141300b68012a87f78124f981e12344f22120d0f3e1184775f11191dab0fe8f2f00fb2c18e0f682ec40ed0b87e0e9dc66a0dcbec5d0d69f8b30d5877940cd142340c902a490c51f0e90be626c50b5dff560ae66ab50a5779500a3ba75e0a35e04f0975d7d2095ced4b0940c292092ba000085d631f0826637f080ed280079d593f07778738076ca8b507689f9506931115067b72fa06702c4b062261d505f4b6be05a9839f05936841056c0a580536ccb80531292b04b784ae047e33be042626ef03a05b53031d5df902af43b602884e510285c8da020c792f01d9bbc60162624000e7463600e34541008cadbf002483ea
  | 7, 1 => 0x25c807b925b8ea7e2586f8f424dc2bde24b64aa324a7126b2490f636240f7bce238c1e282378220f2303c0fb224850102246f0472239875a2202999221811b9d214a7dcd2115402d20c57e8d20ae5540208cfc251f989a2d1f13ed181f111cbb1efd96b61eeae19e1e545d791df2033f1c9097a41c8d0fad1c4774511c1b4f211bf684ce1b10e6f41ad7126d1acd78dd1a8ed1bd1a7d1fc81a1bdaef19edad7f1931313f190d62d619011df918fa936918c816841874ded018639dcd181c0ca3179f56e017115e6916d5794f16d5435716ac241d16658c1a166030cc165248d9162a77ff1626f00815cdc5e3158a5a4a14a27132146ac20b14675938143cdd42
  | 7, 2 => 0x398866643969f3d6390fcfdc38ab205037235dc33714f1c436b585e236a54b323652973f3636526735d2ac59353cf9ff3521c3ed34ee810e34b1ebf234b07cb8339b81943315346132efd1de32607e9c325632be31aae3a531a30c9730fdd95130fdb59830fc9c9530e7574830cc821c30be63353084f21b3065364c30166e862fca71a22ee83a8a2ea2529b2e51cea52e516d002e2d98992de207d32d8598e42d62ead42d3c4e342cdd6e902cb24ee02c9b14692c4f87552c09cb8b2bf013192b0759e62ae907422a974a3329ffda8d293a71f928e734462892993b28727a44283e128927daf61927c49a3a27b7cc6d26cf67d326c890eb2616ccf426041914
  | 7, 3 => 0x5517ad0b5476faa3545a9bac5443b3ae5432c21153877f18533f520a531d996652f5349d529eb8125283bea751bceae6517586c7515f6346510786b54edfaee24ec86d5b4e04f6154deb8f024d8ff10f4cdeec904c39fd774becba3f4b4b224f4ad4bf8d4a77870c4966a7df49489e2a49485ef2491384b748f03d514763d51246343317462bf693459003fa45553f884539ae08452fd3f8449610f0447316384434ab204412fe8643f6006e43c02be14386572442c0cfc54238d4a8420739404158701540bc82d5407c88213f61959f3f4384b93f0b15ba3ed82e5f3d6d90453d3b064c3c58ab683bc25cb53b41eb9b3b3596cf3ab1f08239fd1359399a680e
  | 7, 4 => 0x67d1b34a67c7435b679e9220678286006770f194675ce0b8669225b26602c52a65cee4de65a071736464774163e0daa3637fdd1c632f3cb5630a18df62fb681962e9a1cf62d1bbfe62ccf2c462ca1a29626fbeda61b8fef3615a5d3761200dca611354e86105ed1760c1d931608021b65fd6dc105fc444005f80e1005f4ccf1d5f4c0a025f4173ee5f2c42f95ec9502f5e0501665ddd122b5dd98a345d81b6995d7c42285d448e255c8581a55c6f06355c19f3645bffbba95bf9ce315bca7e095b72c7095b21f82e5a9e3d925a3f1ea55991b0c85821f3d657896fd0578522c3577907a65756bf3656b3e7e056996fef55e5f96d55999c045566d9d955440f99
  | 7, 5 => 0x7b8560767b71c0b17b5f54757b4d9d897b2246947b205a2c797f781b791792777897571878645c80771ff8517713c9a1769aab27768628ac765476527604072c7570a5497567283f7522dad37514684f746f70fc743d0d7a741abbac73fad5ba73c50db873a2ad457318b35072e6cfca72378e61719899b9716ac3be71258e1070f06965709b34bc708c04e070833a4e705096566fb0790f6f61bd9c6f4ed3d16e356e346df22b9e6de78ef06d5c33046d25bd346d0f56f16d0af16d6c5f0b096bfb4b7e6beef1b26bc734426bb3172d6b828e3b6b7f01cc6b5988376b04a4196a09992e69fc764669031bbb68e3348068d49d9f689745af681828b06810f87c
  | 7, 6 => 0x94596daa93e0da41928f37499254013c91a1805b919a97cf913ddb9f9127c9dc9117501e9110daea9085ce4d901c17b58faa386b8f89be728f7116658f4736618f43dacb8f212ce38f0fd9888de4625f8da56d178d6b0b468d4c72af8d38fc838cd964bb8cd24d598c27b2438bd8affb8ba4d5568a6c67b389c2244789b4ce2489a81592898c180c896ab4c888d3e42b87ef607b86c4cffe8698f625864f6fe98611d7678508215684a63bd9848f919483fff404836a57f88319158282649a2081c22b92812d36fe80c9e8bc80b9fb45806297bd8031dae57f16c98d7f0181c57ed6bbf57e9f91a07e36f1407dfe23147caee35a7ca5710b7c8e66227bf5e21c
  | 7, 7 => 0xab739c09ab4a57d0ab1f00feaafa63baaa7b3ef3aa1d5a1caa06e06ba9cf8fa6a964a337a8cdcb30a84df81ca84c7657a84a0719a7f7c580a778ff00a6d67604a6971700a6563c48a651fbc7a5efbd1fa5414124a5131d6fa3fbf24ea3e230dda3c6529da323c780a3120dc9a2d4b0bba2d128c4a1f04adca0c97d86a0649b20a0349eca9fd0e7a39f6208409ee8402f9ee33ce79e57715f9e5494c79e40d3f99d693aad9d4c36309d2c109c9d1eedb49d1992669d16f8909d0baa739ce753759c7cc1539ba3edcc9b875ffd9b69b2ca9b0e5f319a552cae99d39a8b99c2e0bf98deb09c98318004980233ce97c25474979656a296908a20960ed42695d7360a
  | 7, 8 => 0xbd343ab3bd0f724abc1796e1bbefa7a6bafba5bcbabe8c3aba28122bba1b9cc9b9012b50b8f1c043b89f86c5b89c9b0fb89a4bd5b8326cf4b7c8b347b7b5fe2fb7abe818b777c4cfb74e533db72f2cf1b71603e4b665f7e0b6348951b63473b7b6149251b5a4d64fb574d8fab55bb435b5582c3eb51290e2b3a760c3b363f10bb34acaf8b2e6f780b2e488ceb2df2d80b2c32d25b2b73e45b28623cfb1c24a7fb12eba5eb125e16cb112c5bab0e010e0b0b93c27b06bf8f2afa095e0aef18a41aeac7f4fae98a93cae96334eadf88a58adb2e3d5adadf1bbacf5c393ace5c93aacde8e7dac9d4b7eac92ea60ac8c4250ac5bd2c7ac523555ab8d39dcab88b128
  | 7, 9 => 0xd1b7081dd1a91410d168923cd001ffc4cfe00e55cfcce651cf47edd7cf0666ccceb9c2d7ce85770ace229952cd955fcccd88a925cd7b9949cd5ae5fbcd3d5fe9cd34dec0cc669e25cc6437cccc496e56cc493475cbedf5bbcb9fec7acb214f4fcb03894cca82e4d1ca3efc4ec97a315fc96865f5c952a32ec8975fb4c87f4718c861f688c67ed741c66fa402c5fce653c5f95e5cc57678aac56630fac51195efc4a11116c439c78cc3d27677c33e592bc2ad4645c25ee56dc24e5a2fc19d0f9bc18604b2c1816788c10ff2eac0e45179c0b3447cc041c7fec03691f8bffe1095bff9f808bfa4f6ebbf7ad17dbede166dbea8bcc3bd816734bd67066dbd57b953
  | 7, 10 => 0xe2e37376e2dbfd61e2a2270fe243d4c0e2269ec9e20e9720e1db59c8e1d7d1d1e1923675e13de105e0f8803fe0d06929e0a2eb0ae0183b01df6f9a27df669d13df3fcc79df2f56a6dedfcd84dedefa8ade23db54de0c226bddf1c139ddae5ff1dcc11cffdc9f5b07dc2f9540dc203b73dc1e7956dc185a64dc16dd87dbc2816ddb8828b0db640746db57c61adb126aabdae8fa02daa0fb9dda9b2f8cda576289d9ec8cf9d969bdaed90dbaecd8b3a6c1d8726130d7f3419cd7c0e84fd79fc674d74b9fccd723b091d6cee20ad69cffafd682427ad621e117d6076318d4fca1f7d4550fcad40d082cd4035e0ad39c40ead3984e2ad393ee78d2b771aad1ebd38c
  | 7, 11 => 0xf906bdb1f905cab7f8e643b8f7b43823f7aedcd5f7a0f4e2f766e720f7610cd8f73aca35f6be1b59f5fd26dcf5ef30d3f5cfbdb3f4cad83af4b1b0cff4959a9af43e127df3e928d1f2a5904bf264f621f21d9faef1f919cef1e5d68df1e1f86ff0e9b193f05a6807f0521c0af042d506ef237065ee9f484bee5ea42fee5c41c7ee587d50ee0f2c2aebdb1f48eb8a2c20eb5f082aeb5b6847eb1eb0d8eab87239ea010cc7e9d2a346e95de944e8bdf12de8b96856e8975068e88adf22e7e1bd1ee7583973e6e9c486e6e25abfe6d02b6de5eb0704e5d3c32de5d309aae5c79adee592816be56d3d5be52a800ee4c54533e4ae3a4ae44858dae435a3c2e3d1af63
  | 7, 12 => 0xffdf9f6affc9dad8ff6babe3ff5e4a71ff3d0c90ff27f417feb05e48fde20363fdde9c9bfdb3b671fdacc1effdac0e7dfca4dc33fc5fb3e8fc5978d2fb48ea22fb44f4a7fb31832ffb2c27e1fb28c0b0faf72a31fa73d564f9fb3edc
  | 8, 0 => 0x18d249fc17d0b1b81795e897168f19c1165c071914d8760713d5d6711398ef5013741cbf13172ba7127e084312621fea121250461203cd3d12034bf411aa665d1134d98b1133706110fb98ac100ddd37100673930f3fa5900f3ad1d20f0eb80d0e0815b50df8ccb50dc3730b0d82bce40ce9471e0c96cc030c7be21b0c773f860c5d09e50c0d30c80bfe0a830b0609310adca4e30ab35a530a7b81a90a6e173a0a4627ff0a2c15650a165c0409de22d1089092cb07db97c8072f7f9a06f85203069910f8068a022605dedabf04d9263804c06354048b09aa04782a16030285c302b2e7c00207384501dbcf08012c9525011ae94c00e490f200e34df100ddf2a3
  | 8, 1 => 0x33af252d3380ffa732d3b478326090e231cd2cc2316461b03157935130f8a76830290db42f822b562efb36e42ee480802ecb0af82e5ad0f42e33970b2d964cd22d3e919c2d3767d92c6d94d32c54b4db2b7606152b6edaf12adb030f2a709c152a134ad92a03bd0c29c14690299e18fb298a64c92946da27292cd5a028f77bf628c7ba932770017726e82b0126bb18582629e4ba254a64ef25050bbd247c3e7f2406283b23d4433c23c8f7f1237cdf7522e9472922cbe4a5223364cd209f6777207f55312073dbac1f6c42e51f598dcd1f233dd11dedaf2f1cf51ab41cb620801c726da01c4f9d401c4f95081b5837d81aea0a4d19cec221194af0fa19056fde
  | 8, 2 => 0x4d625a1e4d1f0d0a4d0926484c976bcf4beff0934b8bd0864b1a6c944a46c813498803884982a83a4974c04748f213334881287348729a8748262bfc47e83f4847aa8650479eb2bf47311ff74729fcca4719203d460f732745c4a49d455186bb44bce07c44542e9c43cc671743007ac44273a13c4210a9cf41bedf38416b83fa41579f7d40fbaa51404f1c0b3ff68f7c3f96d4a93f3c68383ef803273e95daab3d79f0be3d4653de3d421e443cecc7523ceb48163c82caf53c1a0eb13bef7fd43a93fdb639b58883394fb8b437839df3375cae6736749073367039433665029135a63ddb357b370535758c3a351f28e73517af453415ef49340a2dc333fa8a6f
  | 8, 3 => 0x687be4eb686b79bd67c383356718f764670c27f9668492776673a3f3661c891c659bd6d4657e3cb1650d0185641f140363e0daa3637cf86f62ece91062e4a82461ef8f4561cbcfb861c4ca0961aab76f61705634611f4c9560de9ed75f42f66a5f2c42f95f0070025ee1b02f5ec4e5225e76f40d5e46c38d5dfdfb1f5d9313835d2251fb5c09abb45bb510a95b642e405ab1743c5a9e160e5a3189ca58d9d417583fe4dd57b36da45709eed656f6dacc5628883b55802c5954faa4b654c439e754acda40547a381d536d36bc52d9dbb352c7434052bb119b5288adbf52877815520cb61851e8ca485184b1505169f3c24f47666b4f3dc68f4f23b3f54d654bd9
  | 8, 4 => 0x7c6b15987c5cd0ed7c35fc257be224367b34b1e67b0410d47a915ed17a73dcc57a72d5957a4a86af7a32246e79eac4a4789c2ad6775fe21d7703944876f5200b769239d87610422375f5044775e3473375a3384475835276757c98e9757993917524f88674a1af3c7433b9e774202eff741e585273f2d57473e2a59b73c806ee739aba4d737eae2a7265fc27724be98d71ed8a3971e3484c712eded3709007b36ff842d26fe334a96fdeeb236f18262b6efb5b9c6e6463096def1a866deb298d6ddf9bf86ce1db266caaddd26c7230226c3fb0cc6c21c35c6be59fe46bdfc9916b6945db6ad2bbe86aad1ab56a37693269a020e96990f250696c7d4d68cac957
  | 8, 5 => 0x9117501e909eb9969073265d904481bd8fd5b8278f50254b8f07ff298e8a72468e53f6198e51afca8e446f9c8e2a5d028d6196138cf9d90f8cac0e998c39ef2c8bf8ef468bd5dd3d8af699a08af104c38aebb8cd8abc432d8a80765f8a2c30a98a1e349e891d8b73890870db88895147887d9a7e87eccaff87d44ae6878f7c00878bfb77873abcfc86b12f5d869920c38679d8ee863e8dca85618e7785096e75848e733984515c62843c7a358429fe2383a7510f82912c538245fc6c81825f16817a4a49814eb243813494a080f8674380bf2f2980761e00800163fe7fd0a08c7f3218677e66cd0b7e64327c7e439ce07e1902957d8efbe07d6c23487cd1c313
  | 8, 6 => 0xade478c5acf5c393acd12ef0ac905a35ac857047ac36fad4ac03c689aba72f48ab8343f3aae6729eaaab0016aa8f5ebaaa0ea173a9dcb0daa9167427a8a06769a87d0737a854886da7b6a8d1a7b45779a787170ba7325707a6ca2c42a6c36e48a693bdeea641cd3da570bcdca4c972f6a4219285a2bcd0bba2856c09a1f939249f7083209f665d639ea809f79ddc40279d9b0b2d9d99e6009d5b548d9d4346a79d1eedb49c702a6a9c2db84899f3538199e605dd992597cc98a02c33988a940b9856c76d971b0b0c971576b396bfd52d961097e395f6170295dafd7595a5e4029575775e943c37c0936e5d7d92b76c1d9292db56924c0e4492239134916cbbed
  | 8, 7 => 0xcaada87dca247a61c9eba3e0c9c2ec3ac8f9ad78c8df9adec88e04d1c7b2b977c77f12c8c749d4ecc6961c3bc665ab70c5d12534c5abd77cc5abd254c57e8c6bc57678aac51ebd74c42f1e97c401c7bcc3c94e1ec3951c46c33e8f23c30c1d85c2938dd3c28895cfc25b793ec1c961a3c1c7c6d9c1a17268c1666d39bffa6377bf932072bf344d4bbeaa9bedbe46a967be3cff8dbc61b383bc493651bc2f8825bc25a7b5bbe65413bb004d94baf6b536bac7e909ba193071b9797ea2b94a71c2b917cd8fb91526ddb8d96746b8a6039ab873dd03b6e1f9a3b5f3d32ab359fd8cb2f97e81b1209a82afe6373aafb0dd90af18598aaed3962eae42d19aae0204a9
  | 8, 8 => 0xe9b49d18e98d012ee955a311e90c618ae8b74285e7b46f4be7ab016fe7919837e646e807e5ca1755e5b9d19ce59bb07ae4f1973be4c3df4fe2b31bb3e2699555e1b418c1e17f6a1ee11b01c6e052c65fe02ff8c6dffc3c88dfdc66f4df80c0bcdf7e4a35df632782df3041e7dd4e61d9dd2676c2dcae7700dc400327dbed03a1db22e5a3db194a79da3e4308d980a4dad8bf007fd85ec19bd76b586dd744e4e4d7202886d5785759d56e1b5dd553ab03d422d79ed4029aa7d3261dd9d2ffd68cd18f0176d170931fd0c5d5bfd0a04b2ccf2bfc21cee4c0d7ce88a557cd8669b3cd75390eccf611f9ccaea0ebcb9ed109cb56f0a8cb53f772cb0bf4d2caea6e3d
  | 8, 9 => 0xff86af3aff42f187ff1600c5fe4a5a22fe2600bafe120a71fdae81a5fd7c02acfcfd74c7fc481500fbd7cab9fbb7c077fb7f6cb6fa8ae9a3fa3b72c5f98187cef8213c27f81e769cf7e6f7f4f7c38884f6ba45b7f6b1a46cf65a6128f5cfbdb3f4ea3e47f4e5aef1f4d53b27f4a87c20f42ebc7ef3af6996f29d48ebf16dda4df1551f9cf110d2ecf0cb414af09d6ea6f02010b5efced22eefa70086ef7f5168ef56e089ef463ff4edaebc5ded4cb68cec49cb77ec02065ceb9a0147e9ece1f0e9c11186
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47e0183b01dec9a6b6ddcd7784d292fa8ecd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b398956eb2f317faaa179779a31aba40a11191f49222e77085e9baae7b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d4328eb013f2081f13dd5d1c1343d60ba2efa4227227957f71acd78dd15d5932113753dcd12859ef0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8a9284000036498054c040000000090820000046055203000b24c02a6020027015038c040000328609018009c0540630100000000000020047498054c04000002c4a100001152601530100210c22126020020584324c0000001b02a90180099260153010002c4c02a602000011830480c00ea1b240980000002601520100000000000040027015450c0400829300a980800002549420000000000000000007898054c0400ea302649800011c604c93000039082a08603847518132500240c0b0864a004808161109400
  | 1 => 0x6480c4000000118204800000020a051008000000100103000008a8144000000118304800000002a071008000015454200000000502440000000060388040000000000020000065081200001aa4c02a6020060584324c00004a9300a9808011c36481300003a8609286000046498054c04008e10a421808010d26015301002124c02a6020000012250800008c1300a9808008161109300000000c9284000027015048c0400e4a30609800000030494200002128c102600000000e250800002a9300a9808000001894200
  | 2 => 0x4080c400000000e04880400000aa2a10080000058c12000000000000006000011905480400003020b100000000580e200000006080c400000000604880400003108a9008000062016200000008682440200000d8154804000000c07100000000000000500000ca182400000011821480400000004a0800000041504200000000b00c40000001844548040000212841000000042412201000000b014402000008521080000000000708080000610c9201000002ca28402000011920480000000148a1008000060508200
  | 3 => 0x1282060000115450800000022a05100800000641220000000608144000000015018804000031082900800000280e20000000c21aa400000018121080000003088a900000000591420100000000142060000118054804000002c82900800002040e20000000000142020000016454800000010a42100800000180a200000000c81440200001181548000000014091008000005812200000000001c2060000019048804000002a0910080000068812000000000290206000011545080400000000b08080000000c1103
  | 4 => 0xa9aa402000000004840c00001b2409000000061109201000000002820600000004204040000192841000000020412200000000b22a40200000d5018804000000009080800002540a200000000a92a40200000c104880000001024a900000000000a1000000007024400000009503880400000340a900800000001610300000c099240000000060488000000192091000000025406201000000d1824000000188454800000021a03100000006141620000000000aa20600000c92548000000308649000000016514200
  | 5 => 0x2c20000000c145480000003086a900800004140e201000008a81c400000001642480000001aa091008000001914201000008280c4020000115018800000010205100000006148120000000001902060000194028804000012a4a100800004140a200000008c0144020000189304800000030884900000000540a2010000040a0a40000000950488040000014071008000005895200000000b014400000010d048800000021205100000000180a201000004082c40000000194508040000318849018000020509200
  | 6 => 0xc8a84020000105048804000022a07100800004541220000000c482c4000000016154804000010a051000000062105200000008a80c4020000000324404000002c071008000020485200000000c9284020000194028800000002c031008000005881200000004c8244000000099054804000002a0b1008000005905200000008c1aa40000001054108040000192429000000000094101000002a8144020000015450804000002c841000000042508201000000aa0a4020000118324804000001c8a1008000000114100
  | 7 => 0x60a0a4000000059054804000012a091000000000012100000008281c4000000194324804000010264900000003050820000000ca1924000000016434804000020a031000000030416200000008401c40000000c1424800000002c84900800004240e200000008400c40000001952048000000212031000000045412201000000d1924000000191058800000002c0910080000304952000000086814402000009503880000002322a100800004240a201000000b10a4000000095018800000002a8a9008000004914201
  | 8 => 0xb1aa4020000085048800000002a869008000065412201000000aa124020000190058800000002c4a900800004240e201000008680c4020000016434800000021203100800003540a201000002a824402000018c454800000031a0b1000000030485200000004a8144020000085038800000021a0510000000214062000000040a1a4000000105048800000002c649000000042012200000006c9284000000015154804000021209100000001540e201000002a80c40200000d9054804000023260900000003240a200
  | 9 => 0x21020000000003144040000000848800000000105100000000001c20000000004344000000000828808000000006100000000022a200000000025440000000006088000000000541000000000108202000000025440400000008a08080000000c9100000000021220600000004244040000000428800000000115101000000010a20200000000544040000000420800000000055101000000018a200000000020440000000006a8808000000104101000000000c202000008145480000003220b1008000063115201
  | 10 => 0x541010000000208200000000015440000000006a880000000010d101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x80200
  | 6, 0 => 0x20140a060b858220b0a850260f0904408060803c1c0b06830160a048200e06028100803
  | 6, 1 => 0x88a81e260282c08291409c4c0b12890461111084401f0603c341e0e860381b0d0103218
  | 6, 2 => 0x1902c32310581834301301830051782c4c041702c340e0584c161a168602e2c028ac161c
  | 6, 3 => 0x6a190609816341980c1c11
  | 7, 0 => 0x5934984b039289248239181645060fc884321104803f060f87a3c0382c763a1c8e06e36
  | 7, 1 => 0x3198848613017c16172f174440b2e16cb45928140b0502b958aa202a14ca451280e49e4e
  | 7, 2 => 0x200646c073a9d068492811ce650391c4e06f371b4d86b351a4ac683398ccc652a82c2e64
  | 7, 3 => 0x3302c225f26214bc3931210d6593020d041740a00fe7e3e994926b3e1ecf4793c1dcec5e
  | 7, 4 => 0x151811e1706238748d1c01ca007258d0d08c4596ce0890422912880ba1d0c070b8300e7e
  | 7, 5 => 0x2b1acae993fa60a2624b8312c0b06255285c2c99c8c072c24cd64003a4906072f2452007
  | 7, 6 => 0x529ad489e51940160c512849e07039942ea00899016622f27cb69e4ea711a374da0d3417
  | 7, 7 => 0x5a02d0ea22801d66ac592c4fcb057ab8d0ad5616c16ab5513418a937aa14e9839298cc5b
  | 7, 8 => 0x601817ebe23aa57a50492f0babb0ba0574802823cb6b95c2916e720881d6cb54f2cd1475
  | 7, 9 => 0x5830a0cc03a8996ca0b9fd921705b20b25b3cb1c2ec603acd58c505b1186c21e05d38c1
  | 7, 10 => 0x3ca6d4e0b28348164328141a28b0385c22d003a2ca0401396c1673679a59ccd2d8e87095
  | 7, 11 => 0x61915a0b6eb71b63e6d0319ad935ac48c0c6c35c161105a0dac502bb54e6d469940a217
  | 7, 12 => 0xbb88180b3982c16453c844f86705b116a8c0391cc08d3001c0e0708b84a0e030b7cd2de
  | 7, 13 => 0x26940a0e97418416834ab9c2e8a0b9653ce66c2f50ead32395c87e718300e072c85c183e
  | 7, 14 => 0x7782cb61777141024b0b9100e6f5210d4e813902c165076a31d86b682484eeb58929d48f
  | 7, 15 => 0x2faa5f2ca03821660b2e81cb6077c1e9eef67abd158f32caccb08d2abc9e2a95eb61e00c
  | 7, 16 => 0xb8d08ed1538d816b3381f1160780030d86d7fbf9a0fd1c999f8bf0619c18f94f3ec16fa
  | 7, 17 => 0xb85d9a39062c42e076502c2e956a940f87b819a540d37e408f43e5682ccc783b9d82f01
  | 7, 18 => 0x624249aa95e98497098405d166b3441c16df3485dab066da902ed8301ca0a0c061320850
  | 7, 19 => 0x28438acb54c434167206189940b28170a0e906164ca154ac3216588505cb2ac05940160b
  | 7, 20 => 0x2505c16172499416d3461ccb7123017d4e087497816088885da29c7e0de208687b404e0e
  | 7, 21 => 0x2836d06448a90cf0773b18e28665101d20346696ca0bf061ac16702799c0e6c0bc4c16d5
  | 7, 22 => 0x59d4f8c48d85e3407261a232553a998b7180582c2e178ba30d6d08b05c16df349f0f617
  | 7, 23 => 0x90940b2a91b162409c0e47c9a8603a041880039b4cc8c21a90960c1f479169d8e82e385d
  | 7, 24 => 0x1847c170ba88a04a0385c0f223182d309e0ba19587a0b82dd25c
  | 8, 0 => 0x9681df85b962548a6122cae5529039412128229bca00791c8e4f2692bf08b247e05c2f23
  | 8, 1 => 0x229bc0e672dc98b72c5fc8e646098942606f5f81c172f7e01c2e45284aa552391cb97e61
  | 8, 2 => 0x9c186673737a566d3591cc0160737b597e909a3012a6f059417f339318654500b96c1690
  | 8, 3 => 0x4823274670ba40165b2849a5d395fce0c06195498b68c6b16e4a952db208a5b0b96d2a95
  | 8, 4 => 0x2dce08a509216c2e500b81cde079c82c16619185d3c950b85e6abf991bc2e614acecc325
  | 8, 5 => 0x5a41665b9448e4c0b0bc8d7f2633a55180b92bf17ebf9c4a27c500b98254504d4f4b73c
  | 8, 6 => 0x3ce2612305cd6820b4a916625005d027f2a059bcb6907e4aa71369ccee6c5048116565b
  | 8, 7 => 0xb941ad3137c8c2e674d02d7f350bce09abf30512772d9b91675435fa54b740a12301617
  | 8, 8 => 0x9d96c8b2b28180b65b4a9402f28642412b3c9c02e465b22a68b73339c964f262db00de5b
  | 8, 9 => 0x931340e8c9dc8d7e5b37cc2632e5f82e72fc0399e6b2a9905ca1389820e47407e4ba6a73
  | 8, 10 => 0x39ce83419ece016509205e54bf93240164d9f980173b22bf02e9530ca64d4205cd65461
  | 8, 11 => 0x4acd506614f16e67269a96e772d0ba4017369e23284956b4f8b726284f8b738309fd212c
  | 8, 12 => 0x4a9400f3437afce7273796c0f367e4fd2b385fcba86906002e4c0737ce89a90933f1906f
  | 8, 13 => 0x9f3f0a1235fcd4de9e05ca5f85b9acecb73c5f986493b28186614441d10b7239c4b0b738
  | 8, 14 => 0x382c2f233799ca13f41c8cb67305ca12134a002c0e5b284aa460b9e85cde6f0bbf00e4d
  | 8, 15 => 0x3096e89279dcb5f8079516c2efc28508c33d30ca906452850e705b2d81cb6614f1168250
  | 8, 16 => 0x4816e46902d81e713c28141f92641985905b9696d805037bf017323085ca13a2dcd66273
  | 8, 17 => 0x582e566f26cb1f93891cd0df2930cd52b3b05cc00e9505afc17352da7a7e079dce2812a
  | 8, 18 => 0x9d2540e0b3796c0e459b85cde909a81e653b0b96cc295284d6549e5fcf6769522ce27323
  | 8, 19 => 0x12a4814286072da4135379c3f0b66103cde4c5b
  | 9, 0 => 0x2d81c2e070b81c2e5b0b81c2e070b85c2e070b85c2e170b85c0e070b81c0e5b0385c2e5b
  | 9, 1 => 0x381cb607
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 2 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 3 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 5 => checkCutEntry dom_123 roots_123 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 116 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 116 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 544 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))))))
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
private theorem z8_336 : ∀ i, 336 ≤ i → i < 341 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 336 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 341 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 28 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 28 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282360186544574211268478058549477376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101913__k11_aux

theorem PEqualNP.Outside.V_meta_101913__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282360186544574211268478058549477376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282360186544574211268478058549477376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101913__k11_aux.upper, PEqualNP.Outside.V_meta_101913__k11_aux.lower⟩
