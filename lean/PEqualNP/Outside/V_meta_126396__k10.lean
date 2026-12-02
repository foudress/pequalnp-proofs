import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126396__k10_aux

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

def dom_10 : Nat := 0x505
def goal_10 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc
def roots_10 : List Nat := [xs256.getD 1 0, xs256.getD 3 0]

def dom_34 : Nat := 0x500000005
def goal_34 : Nat := 0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc
def roots_34 : List Nat := [xs256.getD 1 0, xs256.getD 5 0]

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0x22cc22cc22cc22cc22cc22cc22cc22cc22cc22cc22cc22cc22cc22cc22cc22cc
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0xa000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a00
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0xc0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0xcc00cc0000000000cc00cc0000000000cc00cc0000000000cc00cc
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x2cc02cc02cc02cc02cc02cc02cc02cc02cc02cc02cc02cc02cc02cc02cc02cc
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x22ee22cc22ee22cc22ee22cc22ee22cc22ee22cc22ee22cc22ee22cc22ee22cc
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xaaa0a000aaa0a000aaa0a000aaa0a000aaa0a000aaa0a000aaa0a000aaa0a00
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xaa00aa0022cc22ccaa00aa0022cc22ccaa00aa0022cc22ccaa00aa0022cc22cc
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xc000c000cc00cc00c000c000cc00cc00c000c000cc00cc00c000c000cc00cc
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xaaaa0000eeeeccccaaaa0000eeeeccccaaaa0000eeeeccccaaaa0000eeeecccc
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x2ee02cc02ee02cc02ee02cc02ee02cc02ee02cc02ee02cc02ee02cc02ee02cc
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xac00ac002cc02cc0ac00ac002cc02cc0ac00ac002cc02cc0ac00ac002cc02cc
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xeaeac0c0eeeecccceaeac0c0eeeecccceaeac0c0eeeecccceaeac0c0eeeecccc
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaaaaaa0022ee22ccaaaaaa0022ee22ccaaaaaa0022ee22ccaaaaaa0022ee22cc
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xaea0ac002ee02cc0aea0ac002ee02cc0aea0ac002ee02cc0aea0ac002ee02cc
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_10 : Lower dom_10 roots_10 goal_10 1 := lower_base (by decide +kernel)

theorem low_34 : Lower dom_34 roots_34 goal_34 1 := lower_base (by decide +kernel)

namespace S_11
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 9), (8, 9)]
def r1sG : List Nat := [0, 1, 1, 8]
def r2sG : List Nat := [2, 3, 9, 9]
def mpG : Nat := 0xf
def pool6G : List Nat := [8830469669378]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 1 => 5
  | 2 => 6
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xcecf11f99d9f1ef92cb966931a96db1808de0432
  | 2, 0 => 0xe66cc931a27490097041ed5968659dd04c668af8183c7911
  | 3, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa00a0af00e00c0cf0ce0ee0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x2828c83244801
  | 2, 0, 0 => 0x29661f24f1d7cc2c55e3
  | 3, 0, 0 => 0x15e3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 10
  | 2 => 13
  | 3 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6800860
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcecc3fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 4 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 4 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 1 => 3
  | 2 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xa2749009877731da2cfb3444
  | 2, 0 => 0xd0e498f2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_10 roots_10 1 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_10 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 5 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 6 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 4 := S_11.noCircuit

namespace S_13
def pairsG : List (Nat × Nat) := [(1, 9), (8, 9)]
def r1sG : List Nat := [1, 8]
def r2sG : List Nat := [9, 9]
def mpG : Nat := 0x3
def pool6G : List Nat := []
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 1 => 2
  | 2 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xbc67cb1cafd705e0
  | 2, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300ccc2222c0c2200
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x68882
  | 2, 0, 0 => 0x10a3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 10
  | 2 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x290
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 2 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 2 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_13 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_13 == dom_13) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_13 goalM u ys) : RunD dom_13 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 2 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 2) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 2) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 3 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_13 goal_13 := by
    have h0 : isConstB dom_13 goal_13 = false := by decide +kernel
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

end S_13

theorem low_13 : Lower dom_13 roots_13 goal_13 3 := S_13.noCircuit

namespace S_38
def pairsG : List (Nat × Nat) := [(0, 2), (4, 6), (34, 38), (36, 38)]
def r1sG : List Nat := [0, 4, 34, 36]
def r2sG : List Nat := [2, 6, 38, 38]
def mpG : Nat := 0xf
def pool6G : List Nat := [37529994789378]
def xsM : List Nat := roots_38.map (· &&& dom_38)
def goalM : Nat := goal_38 &&& dom_38
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 1 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 1 0) :: stateWires n (ids >>> 1)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 1 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 1 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 0 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 0 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 0 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 0 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 1 0) :: stateWiresD n (ids >>> 1)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 1 0) :: stateWiresS n (ids >>> 1)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_38 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_38 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_38 goalM u ys) : RunD dom_38 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_38 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 2) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_38 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 2) (h : RunD dom_38 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_38 roots_38 goal_38 3 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_38 goal_38 := by
    have h0 : isConstB dom_38 goal_38 = false := by decide +kernel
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

end S_38

theorem low_38 : Lower dom_38 roots_38 goal_38 3 := S_38.noCircuit

namespace S_42
def pairsG : List (Nat × Nat) := [(0, 2)]
def r1sG : List Nat := [0]
def r2sG : List Nat := [2]
def mpG : Nat := 0x1
def pool6G : List Nat := []
def xsM : List Nat := roots_42.map (· &&& dom_42)
def goalM : Nat := goal_42 &&& dom_42
def NN : Nat → Nat
  | 1 => 2
  | 2 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0x45ee015b39501b08
  | 2, 0 => 0x47202343
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x50500000000a0a00000a0101000001012828000020250000000500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x68882
  | 2, 0, 0 => 0x1023
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 10
  | 2 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 43 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 1 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 1 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 1 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xef3b38b9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 1, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_34 roots_34 1 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_42 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_34 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_42 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_42 == dom_42) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_42 goalM u ys) : RunD dom_42 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_42 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 2 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 2) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_42 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 2) (h : RunD dom_42 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_42 roots_42 goal_42 3 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_42 goal_42 := by
    have h0 : isConstB dom_42 goal_42 = false := by decide +kernel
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

end S_42

theorem low_42 : Lower dom_42 roots_42 goal_42 3 := S_42.noCircuit

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0, 9, 13)] (by decide +kernel) (by decide +kernel) low_11

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 9), (1, 17), (8, 9), (16, 17), (16, 18), (24, 25)]
def r1sG : List Nat := [0, 1, 1, 1, 8, 16, 16, 24]
def r2sG : List Nat := [2, 3, 9, 17, 9, 17, 18, 25]
def mpG : Nat := 0xff
def pool6G : List Nat := [8830856598018, 1104209379842, 26491762053378, 1202860392969]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 1 => 24
  | 2 => 68
  | 3 => 60
  | 4 => 20
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xfd9b4724fa1e5dc7f3723d93e75773aecabca61fb83bc969a58b1f1da40ee351a0d044e7915e6a458ef079cb7d7b2e967d02f6cb7ca826825c28b9884927b011435056cd349ed5e22d6cf0311c49aa1c166b9aab15e0162a14b643c304f0a215
  | 2, 0 => 0xeeb67e60ec58b7ebe8a9a5e3e1347844dfbab6cdd6bc22e3d661529ad40cfcbdc275b88cc1c4a974c1a25ab4c0261ee8bce7807ebc1e6c86b61f5c2db1148ddfaa30e986a9d6193da5fccdc4a39db31299bfe16199926a2d957ae66193e1d1f0926718f78ef079cb8e5801fa880e584a8697b410813994088112a4f67ca82682783ff51f75c6050169478009636ae11161ccc89d61662d0e5e4fdf405cd61dc95b881d9d5754733c55fa3c0c53d789df50b6117949842bc849779cd73f4e93463f3ae0b939bc14eb2e91fd6528b3edf4274c50822107ddac1c752de81c49aa1c19b282bb19816595166b9aab1567889b129c8bc90c66b110036eaf45003ba391
  | 2, 1 => 0xfa1e5dc7f9f0e693f33c3c46eef29c2f
  | 3, 0 => 0xfd6e029bf0243854ea7cb964ea507ac6e3275e73e0f00da4dddbe50bdb279fc7da243d1ed7cef024cce38afdcc174ec9cb5d8de4cadceed9c3fcc401c365c24bba9ad9bab1b470b8ab07b5629d0f863599431f2098bf621997c95da992b6692091f3db1b8b17366c899afaa086facbd7865c5c3685810a6080a29f1f7e0652f47a89699777f97a77660bf77765b1272e630745e55b521c50584306c35055ced24e4226e84d8fcba945fab37a41b4d0d73b861c2d37f3d1dc2f6cfdb82b509323287deca7274bf7cb269c4f7125228dfa24171a101da7d68e1a2aed311635995e12f9078011a548be08e624f107dd8fb9
  | 4, 0 => 0xfe59022bf7612a1ef4087a7bc60a764cb57ca977a334562e9dfa85c580edf35a7ca810b7747c911a6a603d986a5fbd6e62343dd1551e2d114dec476042d5d9c8256ff9442543baa60650cdc405d02eb9
  | 5, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0c0f0cc000c00e0e0e00c0c0c0ce000e001010103f0a0f0ae0e0e0c
  | 0, 1 => 0xff000f003030303f0f0c0c00f000fa0a0a0000c000cf0e0f0c
  | 0, 2 => 0xf0f0e00f0f0f0cf0f0f00f0f0f0af0f0e0ce0a0e00e0e0e0ec0c0c00
  | 0, 3 => 0xf0f0000505050fe0c0e0ce0e0e0aa0a0a08f0f0300f0a0f08a0a0a0a
  | 0, 4 => 0xf0f0c002020202a0a0a0fe0a0e0a3030300f0f0a00a000a00f0f0f08
  | 0, 5 => 0xf0f08088080808a0a0808f080f0800300033000300f0f05055050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0xf20022380200d23002000100b2289220021c02006200421442003200210402
  | 1, 0, 1 => 0x58025402005250024d12484244020102
  | 2, 0, 0 => 0x54060da118338010ce144359544c110a35c460c0004258428d91183005108010a355824d5380350428d74443
  | 2, 0, 1 => 0x10a2cc000a27d174c011e258744c0118354744d5758314460d611b355c10d511b31c428c418a359110d11443
  | 2, 0, 2 => 0x58c44c0591256410c4623354010c428d389110d5144331184c038021c46cce00a34c460d3758380460c00001
  | 2, 0, 3 => 0x76c9512633846ccc1d1331d60cc11b30046c8e01833110cc0018244428c440a310a3cd6391354494c01ca2
  | 2, 0, 4 => 0x15008028d254028d64583
  | 3, 0, 0 => 0xc3913a4e1184544628401f1e8354e10a47ce12647c744447dd11847c311845871184547118401510a354419849ce118400460f37d10c44
  | 3, 0, 1 => 0x54460f401f758330e45840161d830151d8358e118458c1184016118354460d454460a454e44447c462a430462147ce6094015444354460b4
  | 3, 0, 2 => 0x544621454462e488e118401560d338462d4022118300e10a330711847c7391400010a27ce75847ec118401f62b35511184544418401f1d13
  | 3, 0, 3 => 0xc1d8338460a45411184015128359511847ce904400460a330e4444bce11847d1121451511847c74584
  | 4, 0, 0 => 0x1f1ce610001f1d837ce11835407ce44447ce1182d4054e11847ce118a1407c460b400054460df1ce11857ce10661407c711847c138461407ce12847ce118855f38462e5
  | 4, 0, 1 => 0x1f398350030e118401f118851f3911185
  | 5, 0, 0 => 0x7ce1184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 16
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x9000000000ff9e00
  | 0, 1 => 0xf90ffe06f000090
  | 0, 2 => 0xe0f0f0fee0000e00
  | 0, 3 => 0xe0ff000e00f0900e
  | 0, 4 => 0xe00e0f0ef0e000f0
  | 0, 5 => 0xe00000906f90f1f1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd700fc439400beff
  | 0, 1 => 0x394bceb6bbc43ff
  | 0, 2 => 0xfcfffcfeffbcff40
  | 0, 3 => 0xe843d7febefcbebe
  | 0, 4 => 0xe8bcbfbebcfc94fe
  | 0, 5 => 0xea02aa962894e941
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 48 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 48 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 48 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 48 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 1 => 21
  | 2 => 31
  | 3 => 22
  | 4 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xe5d17695e550d78ad661529ad1033292c1c4a974b367f582a9d6193da81d194c98bf62199361421175c605015dd7e37757710f5c55a4dbef49e0e66947d4a74e43307ec4407183f93f87257a27626fc7150d160a
  | 2, 0 => 0xf9646b98e1c68e74dddbe50bcc5f5392c43454e3c0965b29bf1c99b2bae287f3b1b7eedfab07b56298bf62198c486a0989c6c32d85810a607e1dcc007a0016c071bc178665f8220065b5cc4565b1272e62343dd15c88bf904ff73d1920213a9c1b7dd58c19a19a5a18962670159df5ef1032f95601e8b22c01681321
  | 3, 0 => 0xfacfda24eeaa5a73ec1bd756e88786dbe1a74009dccfe580ba8982ac9ff375079d277db18ea8aab783b9eab07c71691a57d59494430cd5224070fc653fad39b234b932c72da409cd223e96a7205d852e1addc0cb0bd24b0a
  | 4, 0 => 0xe0c836d4dfc18511de06fcd5d6c30d039d824dfa9d277db17ce430df5ca6efbe39a061351a9db4f6085561ad
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x104404002090a4020000085101000000000080000200404004288240200134802010011820900c044d200c0400209004020000000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 1, 0 => 0x400000540440300020110
  | 2, 0 => 0xa360694016645004006870540437760
  | 3, 0 => 0x60a6a8a776a86708067708
  | 4, 0 => 0x77777777777
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_10 roots_10 1 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1_0 : ∀ i, 0 ≤ i → i < 16 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1_16 : ∀ i, 16 ≤ i → i < 24 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 8 16 = true)
private theorem z1 : ∀ i, 0 ≤ i → i < 24 → Z 1 i = true := (range_split z1_0 z1_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 16 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_16 : ∀ i, 16 ≤ i → i < 32 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_32 : ∀ i, 32 ≤ i → i < 48 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_48 : ∀ i, 48 ≤ i → i < 64 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_64 : ∀ i, 64 ≤ i → i < 68 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 4 64 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 68 → Z 2 i = true := (range_split (range_split z2_0 z2_16) (range_split z2_32 (range_split z2_48 z2_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_32 : ∀ i, 32 ≤ i → i < 48 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_48 : ∀ i, 48 ≤ i → i < 60 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 12 48 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 60 → Z 3 i = true := (range_split (range_split z3_0 z3_16) (range_split z3_32 z3_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := (range_split z4_0 z4_16)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 6 := S_27.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(1, 9), (1, 17), (5, 21), (8, 9), (16, 17), (20, 21), (24, 25)]
def r1sG : List Nat := [1, 1, 5, 8, 16, 20, 24]
def r2sG : List Nat := [9, 17, 21, 9, 17, 21, 25]
def mpG : Nat := 0x7f
def pool6G : List Nat := [5519117453577]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 1 => 14
  | 2 => 16
  | 3 => 9
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xcab15009c902f08aa97100d99ee46d208bcd4561890de56287129c767e59eaf358fc73753657e46b2f83646d2f11d158291e953720596b6b
  | 2, 0 => 0xe5e1e42ee3941092df0d6430de9bd11bd8a894fad00fadcdcfe36b2ecd1552e6a203f56a87c0fc957212fa7f58fb009c580c7c7647c479b73b5745240d166187
  | 3, 0 => 0xd1d5c62ca2c3109a931e105564a36d5b5dceed5d5d5d5a48576a1e274ea4f45b07967c39
  | 4, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888b2323230c000c0020202020ccc0ccc32323232888888003030303
  | 0, 1 => 0xc888c88b0303000808080033333330cccccc022222220ccccc8033330300
  | 0, 2 => 0xcccc88033333000c800c8003000300cccc00033003300c0c0c0c32323200
  | 0, 3 => 0x22002200
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x81c96f270482d260496a249c90723048a1209086121048202
  | 2, 0, 0 => 0x594e72884d6721ac673588e7789cd6701da4739d4e733d0d7109adc7304425393cd8b39c4e13
  | 3, 0, 0 => 0x4c6739c4f845ca2749c8a749c8e4498e4749c84749c8e0402e273
  | 4, 0, 0 => 0x9ca274
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 14
  | 2 => 19
  | 3 => 24
  | 4 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe90004d89c05b
  | 0, 1 => 0xe8007cf013878
  | 0, 2 => 0xe1c0048e121220
  | 0, 3 => 0x0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffc024dbfffdb
  | 0, 1 => 0xfe9127ffffffff
  | 0, 2 => 0xffda4c9ed2527f
  | 0, 3 => 0x49
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 25 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 25 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 25 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 25 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 1 => 3
  | 2 => 3
  | 3 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xcf10631a580c7c7638666dbb
  | 2, 0 => 0xedcc96787e74075e392588eb
  | 3, 0 => 0xd1c462c8865805663c36270714d6ef530b4ff38e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1044000000000002004023041200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 1, 0 => 0x24
  | 2, 0 => 0x39
  | 3, 0 => 0x2aa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 3 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 14 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 16 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 5 := S_29.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 9), (8, 9), (11, 43), (33, 41), (35, 43), (40, 41), (42, 43)]
def r1sG : List Nat := [0, 1, 1, 8, 11, 33, 35, 40, 42]
def r2sG : List Nat := [2, 3, 9, 9, 43, 41, 43, 41, 43]
def mpG : Nat := 0x1ff
def pool6G : List Nat := [38633415969026]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5654ea0f
  | 3, 0 => 0xe628761a8b43ec0188b13b38
  | 4, 0 => 0xbda03d2a4d45e48736835fef2139d2cd1b17780c037a93ad
  | 5, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0cf0c00000f0cf0000000f00a0a00000a0af0f0000000030300000303f0f00000303a0000000a00
  | 0, 1 => 0x5050000050500f0000000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x360315433023
  | 4, 0, 0 => 0x354243579437484357043654403703
  | 5, 0, 0 => 0x35744
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa87633076f02bfde10
  | 0, 1 => 0x31267
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa9ffff9fef82b3f9fc
  | 0, 1 => 0x203
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 9 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 9 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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
  | 3 => 8
  | 4 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xea2941c2cc10577394dbf1ad8da2f04f871f0f895892979552703cd41e6605e7
  | 4, 0 => 0xe9397943c291f241bc0e117b8d81998767d9f5dd3869959f1f1843b4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x18510080100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x2804
  | 4, 0 => 0x3fef
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 1 => checkCutEntry dom_42 roots_42 3 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 6 := S_43.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(0, 2), (4, 6), (34, 38), (36, 38)]
def r1sG : List Nat := [0, 4, 34, 36]
def r2sG : List Nat := [2, 6, 38, 38]
def mpG : Nat := 0xf
def pool6G : List Nat := [37529994789378]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 1 => 3
  | 2 => 5
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xcea8783075fb79254bf4636b
  | 2, 0 => 0xf2208304aa033f88a73bd4b49996394a1e7b4100
  | 3, 0 => 0x61629132528307631d1bb38e0caead50
  | 4, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaa00000aaa00000000155568280000282ac44400004444aa880000aa89414000015556a8000002a80404000004444
  | 0, 1 => 0x555500005500aaaa0000000000000000015682800002828555000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x542322102
  | 2, 0, 0 => 0x94a33963084274631243
  | 3, 0, 0 => 0xc943194640b3930b743
  | 4, 0, 0 => 0xb1944
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 12
  | 2 => 16
  | 3 => 20
  | 4 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa3b44b00
  | 0, 1 => 0xcc3a8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe3ffff0f
  | 0, 1 => 0xcc3ec
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 4 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 4 (i % 8)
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
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0x658b2913
  | 2, 0 => 0x9ae54cd9918602fd047a9192
  | 3, 0 => 0x9cf4e510436514b4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x504404000080000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 1, 0 => 0x0
  | 2, 0 => 0x24
  | 3, 0 => 0xd
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_10 roots_10 1 s ws hint
  | 1 => checkCutEntry dom_42 roots_42 3 s ws hint
  | 2 => checkCutEntry dom_38 roots_38 3 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 3 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 5 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 5 := S_46.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 17), (16, 17), (16, 18), (33, 49), (35, 51), (48, 49), (50, 51)]
def r1sG : List Nat := [0, 1, 1, 16, 16, 33, 35, 48, 50]
def r2sG : List Nat := [2, 3, 17, 17, 18, 49, 51, 49, 51]
def mpG : Nat := 0x1ff
def pool6G : List Nat := [38633818161666]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 1 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 1 0) :: stateWires n (ids >>> 1)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 1 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 1 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 0 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 0 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 0 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 0 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 1 0) :: stateWiresD n (ids >>> 1)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 1 0) :: stateWiresS n (ids >>> 1)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_51 == dom_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 4 := S_51.noCircuit

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0, 9, 13)] (by decide +kernel) (by decide +kernel) low_27

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 9), (4, 6), (5, 7), (8, 9), (11, 43), (33, 41), (34, 38), (35, 39), (35, 43), (36, 38), (37, 39), (40, 41), (42, 43)]
def r1sG : List Nat := [0, 1, 1, 4, 5, 8, 11, 33, 34, 35, 35, 36, 37, 40, 42]
def r2sG : List Nat := [2, 3, 9, 6, 7, 9, 43, 41, 38, 39, 43, 38, 39, 41, 43]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [38633415969026, 12142057226754]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 2 => 2
  | 3 => 38
  | 4 => 111
  | 5 => 83
  | 6 => 20
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe5c8be60698daa6a
  | 3, 0 => 0xf836c4c6f816ec15f4dd0facedfcff79e54dae31db3b2eedd59e8c03bf734a55bc396decb5fe9915ac8e29369d4f18c294a762107a2e344f714ce8fa6c43ed0f5191c17e4c597ae8491f9e7f4544387f43fdcad640ad392940540d603d1a30f7358417962f3729262bbcbdd61f8806f81d0a5a271c4e2a8f1bb9cb1715189fc114446eae0aea37340aa4c31705d773bd03769b9d00fbf183
  | 4, 0 => 0x975dcffb95dd8f1495175cca9460b5689126d8ff90c863f28d8e87898d7cada38b739b1285d85dce85532fd683b87e498150a873811ffa02801ae9407eec1b1c7ce10cd77905a6d773c3312c739926ce72548aee6fcb4e756bde9c3d6053f39a5f7e2c2e5f2a5b9d5b053bf059f8ad0a582215f856bed0a15041f5de4f7b396f4ef0003f4e586b744ca9a46848da0e1948d7f28948ad06b34805dd0642a2029740b1c148375db4c935a4f97d34bd5fdb30fc70862f75ef762c850cfb2bdd9e002bd85a6d289e7e0427e2260f23b998a1207fbc381f3d77e81e11fc1b1d5cbbe41a87affb1a79aaa51a22df7b120252c60bd24baf0a72acdf088db66206210a3f
  | 4, 1 => 0xffccde27fdba7739fca375b9f8c94567f6c84653f2aae60cf2672dc4f1331fb4ef7109a3ee73373aee5f73c4eddb8ad1eca781ebe8a3443be7daf042e56967d2e18e01d2e04f978edf00d7bfdb329bded5933746d1e3a25ed1dedfa4cea5033bc98dc9bec8068729c7616da5c53eb98cc3ce2aa0c3c30e53c204dd23c07aec49bd410fe0ba2c552db803946ab7ff6990b78fbcdcb6a9957cb1626914ae22011eaa8d9d72a8c1c356a48484b1a0a6f7d4a0055b679d45bad697a5e27f
  | 5, 0 => 0xbcc9858bb9a68537b999cc26b6d1794eb66ca8ceb51216cbb223b6d3b0114fe5a835d8cba81c1502a3ae23709157b06b8e29ddb78dba1b628a803ef984b78a53833bdf1a7ff3bd107c1ba1ea7be4a26a777c65317377b22671dd009970a4f3bf6e3f6b906d7717976b058f27696667d5672a292763ab36f85f426ea65b189c02577b06f954412a9053d9862f511e2a3c504134b94e7875ea4e491e534de44dd34da2ae7e49b4a8a7496a51f5463cb7eb4617139e42dd37353f93ba073d9fbbbf3b9441a836fe90693409029922e1e22b222227211e8492181d9a71c61b4ab5af1a02205019fcdcbd19717dd116c300541318d4f80ef40a360954a59e0420dc52
  | 5, 1 => 0xfbb5cd69fb22dbfdf7f0b243f642765df30899f4ec10465beb512b34e62e079be3326968e185751bdacc043bd9a484cfd1eec2d0d1945094d05e30bdce7419decb17515ec4efad0fc00361f4
  | 6, 0 => 0xfd188c86e9475e4dddfd62dfd975ad84b5bb4724a7be4e768151f4be7f7c32bb7bde9db278a4c1496bca2ef067219c70578aea254d32ec293f42ac8c3c6da0a33c08d0232db83c5716f3d7c0058fe465
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000ccccaaaa0000aaaaffff00000000ff330000ff33faf000003230333300003333ff3300003333faf00000faf0
  | 0, 1 => 0xffcc00000000fff000000000ffcc0000ffcc555500005555f0f00000fcfcaa000000aa00fff00000fff0fff000003330
  | 0, 2 => 0xaaa00000aaa0aa880000aa88003300000033ffff00003333050f0000050f00000000ffffff000000000000cc000000cc
  | 0, 3 => 0xccc000000000fff00000f0f0fefc0000000000000000ccccf0f00000f0f0fff00000f3f0aaa80000aaa8cccc00000000
  | 0, 4 => 0xcc000000cc00eee00000eee0f5f00000f5f0ffff0000cccc000f0000000fff000000ff00aaaf0000aaafaaaa00002222
  | 0, 5 => 0x550000005500fff00000faf000ff000000ffaaaa0000aaa0ff0000003300fefc0000fefcfcf00000fcf0ffff0000000f
  | 0, 6 => 0xfffc0000fffc00000000fff0ffff0000ff00aaff0000aaffffff0000faf0fef00000fef0555000005550ccc00000ccc0
  | 0, 7 => 0xffff0000aaaaffaa0000ffaaee000000ee00ffff0000fff0ff000000aa00fffa0000fffaaaaa0000aa00fff00000aaa0
  | 0, 8 => 0xeeee0000eeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x60880802
  | 3, 0, 0 => 0x1c5c118e1a5cc70d2c63831532800398e1408c3932463868a3220011850040c7800e63868c3161c51890218c4070c6142003
  | 3, 0, 1 => 0x3c281185044cc28d266740073001ce1813628cd060463839930e6099940008c68f00600c0231a00c1850054c406046443933
  | 3, 0, 2 => 0x7072c60011231a0091894008cf062a61cf973
  | 4, 0, 0 => 0x362811241a6c51240a8928740a8800240a3510041c1c3234121c61240a003824481400740a1c62340a340074221c3234000039831c351064282430240a243a14
  | 4, 0, 1 => 0x123838c40a3548640a1cba340a6c5104121c31c40a8839341e6c38a40e60323400386863502438640a003a740a10d8a40a983864121c51240a2439940a1c5234
  | 4, 0, 2 => 0x1a6cc0a40a6c51540ab83864446d0024121cc0c41c1c32d40a243ac4123838a4286c38a4226c3154566c3024001400230aa8007400146803121cb924226c5024
  | 4, 0, 3 => 0x1c8838c40a1d80a4007838a312181124123431240a1812340a3432340a243af40288d8640a003ad41a3cd8a4121cc0a444003924123839743660502400143933
  | 4, 0, 4 => 0xa2460240a2468c43c3438641244302466140074000039230a1d81740a2431040ac838640a2439641c8838a4121cc1740a1d0a34286c50240a2420640a243b14
  | 4, 0, 5 => 0x1234c0640a243154361c51c4003838a30044007344003984501c32340a2450240a2468a41c883974282438646a140074123830240a243b443c88302412386864
  | 4, 0, 6 => 0x3839736e3838640a243b94442c3864007868630a24b8240ae038640add80640a246974121c33640e191924123478640aa438a4126030240a246964
  | 5, 0, 0 => 0xa243b00ca1511b0c414691361c32850888d8650a243865aa14d8604b544a20e1892851a6c32d50a8838646a88d86044940000a00398d446c31250a88d875ea0089b0e29111b0e60528574243865
  | 5, 0, 1 => 0xa88d8a04a146a2362940090e189205361c50250014386468247220e195205361c52851a6c38a52888d870ca144a20e3142a2361da285766c38650a88d8c04a146a23631401b0e605222226c3025
  | 5, 0, 2 => 0x791070c8002890e310d870cb492851288397500248870c8347a2361944a20e6032801a44d864446cc0604a146a2365946a236603285361d38a50a88d862aad42890e195e05121c3285128838a5
  | 5, 0, 3 => 0xa246a20ca144870c09429b0e296aa40a2438650a246870ca88d8714494005121cba056e2438650a6c38c5aa004873019111b0e3092800a2438a42888d8604a0029b140900051a6c520012383864
  | 5, 0, 4 => 0x14486048002891a19029b0ed16a80361c51247e144870ca002a2001d02897c1c328544a438650a6c32d20a144874e1942890e191a9b0e6032d5446c38638a1469b4e19429b7a1c328512883025
  | 5, 0, 5 => 0x144c00e195a85361c52a2361cc0c5
  | 6, 0, 0 => 0x2890e1902a2361c32d60a88dc00e19800512883865001511b0c0940051a88d8657e1511b0e1982be446c38660a88d874e1980000a6c38a40a88d870c099205446c38660a3511b0e198022361cc065001511b0e294005446c38c5
  | 6, 0, 1 => 0x8889b0e195a85446c38660014d870cb54022361c3125
  | 7, 0, 0 => 0x5446c3865
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 18
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x8e805b5bfc078ff3030e2ffc5f9858
  | 0, 1 => 0xce01e0033b0692930b00103c3c7838
  | 0, 2 => 0x20a01900c4fffbfcf4e01ff0000700
  | 0, 3 => 0x8001e062f8000403031e0e0b284700
  | 0, 4 => 0x80814143c1c7fc00f0f8180beb9696
  | 0, 5 => 0xc041e160fcf96d0c0417d62c2c7f87
  | 0, 6 => 0xfef001e3ff01fdfffb161634144040
  | 0, 7 => 0xffaddbda0207ff8c081fbf8b607850
  | 0, 8 => 0x57d6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbeb7dbdbfe064e4ffc882932727ffc
  | 0, 1 => 0xff81ff03fff890936379393ffe7fe4
  | 0, 2 => 0xede9dbd80007fe4000600ff2601b1b
  | 0, 3 => 0xbe81ff63fe0001b3631fff3b7b5f40
  | 0, 4 => 0x8881fff0d8c7fdb00079393b7bf6e4
  | 0, 5 => 0x1fff0d8df6f4c9c9fffefac7fc3
  | 0, 6 => 0xfffe00f3ff27ffffff9fff04845f58
  | 0, 7 => 0xffeddbdb2727ffcc9c9fffbb727ff4
  | 0, 8 => 0x7fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 15 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 15 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 65 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 65 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 65 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 65 then wireAt i else 0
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
  | 2 => 2
  | 3 => 58
  | 4 => 159
  | 5 => 144
  | 6 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xa5418f2732d69d78
  | 3, 0 => 0xec1b7380eb9a9ca1e8de95a0df00d7bfdc7e6114dc614060dbd957dad41d4b3fd37edc28d375ba52ce2d92e4ca2343a8c100bc3fba6f2885b987c391b90dc37eb66aa269ae4d49d1adeb7abead75d040ad618c7ca8576667a79f4d8b999a7fba92c8a3e7907f6f3e89956133879d5f17747a2c6471c4d0c969d53de1692e661c683c424261e4dc655b053cf859c0aa76575cd9f55686ce0d54b9b8e0525a7ac24a4c9d0d49846eff3fd8553a3bfbb00d372cd9942fd879552c9e9cec22a7206420fb1fc81c20120e19717dd1187feeae17fb617016c0105215ab8a1e0fae03de0f127605077ca123
  | 4, 0 => 0x5ed848615ed2569e5ea660975e6d99745e4c0d7e5d5265fa56688ebc54453df95318ce7853183f105304af1f4ecc16cf4d7455064d32ec294c415d064c024d804900a348469749c945815c4542de3b3041b4db1d41b0f092419b33913e6157283add69ab3ace0f5e37043f673411be7033f69dec333232453311f79530330b6a2f36e0f52dcb14572d8dbc432c7fa1b52a21f8e2289045ea2829f73d26e81c7925e1d38023e7286a226f7a0121248ebe1dfcfba51deab2551ac31f3c1a7e0cb719397b3d1860f377143bb51113ca483d103fcf6c0dac89480be6a06507deb99705782f6f0415d022040f671b03de95ad03720e9f02428436014e01ec00d689a2
  | 4, 1 => 0xb8749cc9b8197845b6d6c702b679fceab5bb4724b4c9b801b327a091b2b02847b20170e8b194f4cdb1545e4cb08e3801aedac71faec7947faceb95faa893aad5a84f61b5a7ae4258a58f8745a4f38775a25e7d929cefd4749b563ab29ac499ac972704a393ed283a91d80edc9157b06b8e3030868a803ef989f83bc685d5b4d48555c74684c380dd8420b73e8287f0c082381fcb8210787680f544fc801bc0d27f3630267efe43627ebb9e907ea3f18e7d45dd577b2749f97a2d5f7278c82a67777c653175f2cdb173e4d4e070a4f3bf706714926fbd1e656e352fda6d873ce5698fa32065dd98ba65774a0d6453dc9d6058d01b6025db195fe953195ee511be
  | 4, 2 => 0xfe78f603fe142583fdd2862efd9cad39fd07243bfc9b23f5fa044d1ef78e789df66cbccdf4be1475ef514a1cebcdf7d6e6746a66e5ce3852e438da49e2fa66d4dfcf2f9ddf7afef4dbdd69ebd8a38d82d8457960d2fe2d63d245b463cb0e5178c7c6e073c277beadc08931eabefc245bbef0e9b7bb5ecd6fb91235b3
  | 5, 0 => 0x70ac73106f9af3566ce020e06b6a5fa76b133dfb65a59d676517264964175001610028c55de1a0b55c9923bc58fb8eb3569fd56a55c1b24a54021b0a51914969506e7f2e4e451a5a4ddebe204d09940e4cf6d8ee4c2944254b353061448d110c41b0f092413d50c84129316f4118e3d03e425bf13b576e793b3b2d463a65df56362a5f563370cdf63036f18d3029c4c72fbfb5e12deb890a2c85d9782a7a337129d739eb246b0ba32156b4952060c1011dcbb71e1dc192ce1d3f0e4f1aa424051763c57c173ceacd16b4c83a16679cdd11dce5641093fc510f49110e0e0202b80d7c2e290c0f34a50b71dc290af1ee9b0ad52d580a4251c00244b86501140458
  | 5, 1 => 0xe14790c3e09d5f85dd75cc6cdd3272b6da357d87d9f27a26d9e1654ed8b4f5cdd4683e24d016f0cfce860804cd255a0fcc33711ecad4efefc7510272c122afb3c0c6d2b3c06a36b3c04f5a69bf55cccebd2214a9b970fc94b6929e85b4b6b354b4aabccab3673bacb35bb540afbe2037ac8443ceaa5e4b1ca9834fbfa49e7f3aa14c22e1a025f3389fbe80ec9cec16cf9b563ab299d7dc6698fa57c1937affa9932d726e91de7b0e9113d4529107ddc89082ffe28f5d72c78f4245af8eb61cfd8e15b7238b1456c48a87be4a8a311ee88a104600897abd0284021164823f9d0e7da5aca07d652a247c986e8c7923caef78fd1a2072e8032d717a41af7167d63b
  | 5, 2 => 0xffc986c7fe6451bcfdf52a4cfd7db202fa0b22b5f99c2f4df6033be7ef72843cec9d7853ec38a7d3eabfa645e9f003f2e99ac9a9e88ecd2ae5566325e54a6c9b
  | 6, 0 => 0xf2e99ebdef3886a8ec19ac9ce2354b11db303c9fd37ae575d0d157b6cec1e1d5ccf4fef0cb56f506bcaa8a54aeeb5503a2db35a4983672417f3856a26f36f0fe5f9ec3ff3b576e792c66de4118745f7a14f99a1c14de6d040bf0396e058847cc05616d1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2104003440220400200c820100324c020300400c920300000851060000000005003248020100000000040040085204502000e30100320852010034085204000000210000000801060000041100000008010500214c820100300c92030021480201003000620300314c0203001400e2010020006201000000000200414c82040014480204803440630100314c920300244c02030000000000801400e301
  | 1 => 0x6101000000a101003440620100204c8204002000a201000008510100000021030004885204000000e10300000811040000000001002140e2040000080101000000e10400000c9103000000000300000c8101000000000600000c010400300852040000080104002000e2010021402204002048520400200c4201000000610300000c51030000085104003148020100000c010300214c820400000c8104
  | 2 => 0xc51010000002101000000e101000000a10400000c4101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 2, 0 => 0x80
  | 3, 0 => 0xc1c611021ca1326488901e38682020860b1408483101c3050410182
  | 3, 1 => 0x873c74106260899a360839c3668c8730046970258095
  | 4, 0 => 0x2b15aa52303a80e1d3884c31287027521744651a20e64721403841f
  | 4, 1 => 0xe617324a091240ec53a40e2038e4e917300e5c40c0ebd72d1c88b97
  | 4, 2 => 0x5c35c1d3e8013748d950944d5a315e3c3a55c899334a303a40cc572a
  | 4, 3 => 0x7495a8f6a1d3ad100982e40318b05ce4d873a1cbb3103103348d8fa4
  | 4, 4 => 0x8c63d6cf11133291522760d88e02c921f6cc539d260568704c43a2
  | 5, 0 => 0x60fdd177ec1d3186d583366f98c266cdaa58301f977ee8bb05ae9f33
  | 5, 1 => 0x5efa130850cb992ec121f66d9d3e6a5d8c26a1d2302e1e01766d5987
  | 5, 2 => 0x80fc3ba2e5e1972ef91425e9122f661d9972e5cc972e91f432ec19be
  | 5, 3 => 0x60cd83340d4b872e5d9b02ecc3c066bcbc0870d9225e5d21f6ccc399
  | 5, 4 => 0x2ec19b36ac583f88e9817485d140
  | 6, 0 => 0x356ad4bb5605dab56ad5ab06ac0bb56ad4b972ed5ab5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_42 roots_42 3 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 2 => checkCutEntry dom_38 roots_38 3 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 4 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 5 => checkCutEntry dom_13 roots_13 3 s ws hint
  | 6 => checkCutEntry dom_11 roots_11 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_32 : ∀ i, 32 ≤ i → i < 38 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 32 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 38 → Z 3 i = true := (range_split z3_0 (range_split z3_16 z3_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 111 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 111 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 83 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 83 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 20 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 20 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 8 := S_47.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 16, 17), (0xff000000ff0000, 1, 17)] (by decide +kernel) (by decide +kernel) low_38

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 9), (1, 17), (8, 9), (11, 43), (16, 17), (16, 18), (24, 25), (27, 59), (33, 41), (33, 49), (35, 43), (35, 51), (40, 41), (42, 43), (48, 49), (50, 51), (56, 57), (58, 59)]
def r1sG : List Nat := [0, 1, 1, 1, 8, 11, 16, 16, 24, 27, 33, 33, 35, 35, 40, 42, 48, 50, 56, 58]
def r2sG : List Nat := [2, 3, 9, 17, 9, 43, 17, 18, 25, 59, 41, 49, 43, 51, 41, 43, 49, 51, 57, 59]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [38633684404482, 64021235696386]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 2 => 7
  | 3 => 26
  | 4 => 62
  | 5 => 52
  | 6 => 16
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf0c98ce2f09be29395fe6ff4942e25fb808be132624e20254afb4563
  | 3, 0 => 0xf1534a4be5cc6c86e311ac84e19f14fcdf545b02d9a99285b8e73ccab716f2d1b0b61591ab735984a2f7eace85195b2674a4292570f8bfdf6dc68064618519555808db4f564a9efc4e60960b2950b190211934921a08f1ca1a052b2015076cbb0c491d3b02b2505e
  | 4, 0 => 0xf9bcd17cf3c55eb0e8407fc0e67d6cdee4de3017e269f6badfb5dbf6d8901839d822a201d5219fb9d2764d1ed1bc83eac90e331fc5e0b7a4be853c8bbcefc05dbb1f7664ad58f822a9caf468a32bdf829a39e85299c3c583978cf5fb93e18cb590bdaa4c8eff6df9871565088249628b7f4dc99579336bd27558dc9b71a53d9f683d23a06408c9bf61f192685e35914f5c115ee257c9c43e5331bf3b4dbc3bb84da2747746721a723d30faed3cf1bea034be5c232bab7d8226208716219f4c531e0daeb31da6fe171bc67b8118230e4d1664d1fa151ade28125e61820e7ac90908b5395c06bad3f105fa795a03ea19c10337ba40023d27d8
  | 5, 0 => 0xfb78e50ffb0b6ed7f6e1d746ec490353e8111051ddc13115d88f1b14d83b7632d4f20081d0fd7416d041c4f8cb75c27bc9e93b37c614ac58c1cd7d37bb83fd10b85b893ab856b2abb1e83acf9b95798e9aa6616597ea104894c62ddf8e23c449887453e77d3bef657ab29114761a8c11708b414d57a728f9567e93b0565bcd14518fca974d1679b1435f83e03fc379603eaf485739f769e139e345da394d9ed0303b00962873652326d2e697220bc5661c2b91e019fb94d1192361bb17bf90de0cbdbcef096639b40645ab6b029ea8cc
  | 6, 0 => 0xff8168a2ff13f26ad55e7994d44a488bcf7e460ebc640ccdbc5f363eb5f0be629113e5437a230fa4796760865bafac8c43cbfcf33d5622630d6ebd470af9dd27
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505050f0505050ff0f0f0f00030003f0f0f0f000c000ca0a0a000a0a0a00a0a0a000a0a0200f0f0f0f03030303a0a0a0002020200303030303030303
  | 0, 1 => 0xc0c0c0c0c0c0c0cf0f0a000f0f0a00a0a0a0a0a0a0a0af0f0f0f00000000101010301010103f0f0f000f0f0f00a0a0a0a02020202f0f0f0f01010103
  | 0, 2 => 0xf030f030f030f03b0b0b030b0b0b0300c000c000c000c505050505050505000000f0000000ff0c0f0c0f0c0f0cf0f0f0003030300f0f0f0f0000000f
  | 0, 3 => 0xf000f000f000fe0c0e0c0e0c0e0cf0f00000f0f0000e0e0e0c0e0e0e0cf0f0f000f0f0300003000300030003f000f000f000f00f0e0f0c0f0e0f0c
  | 0, 4 => 0xa0a0a0f0a0a0a0fa000a000a000a00a0a0a080a0a0a08c000c000c000c00f0f0f0a0f0f0f0a505050005050500f0f0f0c0f0f0f0cc0c0c000c0c0c00
  | 0, 5 => 0xf0f05050f0f0505808080808080808e0e0e0e0e0e0e0ef000f0003000300f0a0f0a0f0a0f0af0f0e000f0f0e00e0e0e000e0e0e00f0f0c000f0f0c00
  | 0, 6 => 0xe000e000e000e00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2042087218421442083208120402
  | 3, 0, 0 => 0x8400c244d3002108c115344d00c2344308a50c23c4308d4ccc487344f34d03c4308a24c238d33042cca2403
  | 3, 0, 1 => 0x9b34cc11a309910cc604331710c2284318a34c528d330700cc5843
  | 4, 0, 0 => 0x30a70d430d100409d649409d35f4312644430a500430f100430a78d430a484430d013430a35a4759240408a64d430f113400c704330a5cd4
  | 4, 0, 1 => 0x30f9d34319704430a704400c3c7309d366430a3e5409d654430f804430f904430e48d43233c4430a3e2415d35f440a3cd400c100332180d4
  | 4, 0, 2 => 0x30a3e7419d64d415d64d400c48433293cd43191004312344430a100400228d330a355430a49443123c44312353430f513432848d408a3cd4
  | 4, 0, 3 => 0x9db0d440f353430ab6e432d3c4431c3c4476c34043213c4430f11f432b3c4430e34043193c7432a3cd430a3c7408a3404
  | 5, 0, 0 => 0x30a499354c28f344530a64f514c28f34053193cd4d4ca193cd530a3cd4d4c74d980531d654014c74d7d5531d65e354cbd93cd531d64d694c2ad3cd531d5d9354c84a3cd5
  | 5, 0, 1 => 0x31d48d994c759355531d499514c7703cd500c38f35027593cd530a3e0354c28f90d532328f354030a340400c64f110c75235f531d3d47d4030a3c443193cd114c28f3665
  | 5, 0, 2 => 0x30f10cc74d01f531dacf994cbd93d4500c3cd110c75290d500c292350030a3d4409d64d014c299340500c3cd4d0c2993c4530a3cdb94c28f354530a48f354009d64d4
  | 5, 0, 3 => 0x30a3cd7d4c2ab3cd530e64f354c759b6e5
  | 6, 0, 0 => 0x31d64f35f631dad93cd600c74f366500c75264d500c7593d4531d64f36e631d64f354631d4993cd600c74f35f531d64f90d600c2993cd500c759340531d64f366631d64f340631d66d3cd600030a3cd4
  | 7, 0, 0 => 0xc7593cd5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffddfffccfffc000022000200ffddf0000054ddf
  | 0, 1 => 0xab220f03e003e2effc0054ddffc3f003c0effddf
  | 0, 2 => 0xdcfff54fff23000fc1d103c0fef330fc1d0ffc0f
  | 0, 3 => 0x33ccfab220f03c0ab220fc3d010ccfcc330ef330
  | 0, 4 => 0x3e2f002200322088220ffffefc1d0ff3f0a8220
  | 0, 5 => 0xfc3d103220abe2ecc110cff3ef83e0a8220f83e0
  | 0, 6 => 0x88220
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x83ffe68ffea3fff7cfff7cfff7cfff7c54d5c
  | 0, 1 => 0xab2a3ffffcfff7effe2000000ffffcfff7cffe20
  | 0, 2 => 0xddf7cfff7c220830008100003ef7b7fff7cffe23
  | 0, 3 => 0x328cbef7b7f2bc8fffffffffc10848cd734fffff
  | 0, 4 => 0xfff7fcd734fff7e89220ffffe00080fffffab2a0
  | 0, 5 => 0xf2bc9ab222fffffcd734fff7effffcffffcfbbe8
  | 0, 6 => 0xcd734
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 49 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 49 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 49 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 49 then wireAt i else 0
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
  | 2 => 4
  | 3 => 58
  | 4 => 119
  | 5 => 92
  | 6 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xfe4df991ebc03a7dce9f105474a42925
  | 3, 0 => 0xfcce330cf2321152f187dd2aebfb6e6eea4c378de8111051e2aed782e124dd23e0ee624bdc7a042cd7f8c969d6e6cffacdb78bb3c4554d59c3d21748befb9239bccc9031bbcda21ebb01c9f1ba1be542b605048cb1da6f87ad58f822a83aed929ed1c5c19d58bda199db5af19487a9ac8f0cf8848d1443a38b0fa02d89f27cca897b280e8053cda47f2f73ae6408c9bf630107c96024717e511c5ae1509365684dcdc8254c1136e54b548d4c48a0751b47b440e24333061f41bf71ca3b4de0aa34be5c23339c65f02a750b86265f2c4f1315aff61275042e11ac643c10b440b70d2245ab0337ba40
  | 4, 0 => 0x841b609b819d7779815544187b4fe777782c6dc7782139737662fd20737c323e718ddaef70b694fb6f254c716efa03bb6eb02fc16e78f42f6e547e1f6c835849652d23b56507ea7d64f33dac62b88b575e36ad805b8b23ad5b356e4f568532c6567e93b05563f71b520e13e551b9304950e9b9ef4d5dd85c4947f92548f0393b4891d5df4810eb0547da5dda45c18bdf3ee9909b3c9a31753a98450c3a007f1a35fe7ccc355dd104351fcadf34bb4e0a34353bbb30f94c2a300b12812baec12d2b3f10042acd21bc2493a75e2196cac01fb6ffe21f476b9a1cdaac8a196e872313fa3c4c0eb7c1b50af9dd2708baa8190590674b058190be032a0aa800bf9572
  | 4, 1 => 0xfae1963ff9c1f0a9f9b900f6f685ba4df59060bdf0a05889f050e6f7f018aa70efde1378eca16acfe83da170e8111051e366aa7de1e45f0fdfb55d07ddea96c7ddcd197ddcc2017ed4f20081d4c33c5dd39aa714d359e77fd1dd9fc2cdf2c80dca90f071ca328d15c5c7b85cc4c02caac39f7b47c13b7ac6bfbfb6cabcc427c7bbb9d6ebba0d881fb7707682b647e139b2a8a88cb046df20adf86d03acdfc73aacdb49a0ac9c184ea92c6a86a3446134a2e3db4f9f8425429d34c61c95bcaae89572bc64956de5d594bc874993065679922d5f8f8b4b7d9785b59e5a
  | 5, 0 => 0xae344a6dab56daf5aa42a9eca8ee4c77a7da1b6ea74ce4c7a576a76fa30e18f199fe81f0994bc9f695da5ee8913d4af58f6c251f8823e42e8815f08b85a1582d8314bd7b826ea7448209f08c7c29bd067898e6da7784b5d174bf188e7302874e72b8b3546ac32ab068aa58b56872c81b670c46a464a3b826623f3113608556705f82fe4b5ba1e7625a8db659596c7aae571e089155c1b3dc527a8cf85247928d51665bef4d507cb84c9a5972480b13b7423038703dbf5c3b3a07005f3527c71d344e52893413961432f551bc31a80ded2f4793972f3f7f6f2a7adfa6286a5d942612d77e1fc893881f37eee91ca1cdcc17ecfd67175753110f0260ba0e2ff8a7
  | 5, 1 => 0xffaace54feea19d2f68373eaf0dd32ccec2032faea9ba96de8b08532e7a8f980e5ece2a2e3bde09ae1f31a5adf7f7a95d930ae0fd8cbbff0cdc6a8d1cae22e8cc7a7fedac6162c0fc3c83a5dc38d40bac1f2c1f0c01d92f2bd3df020bc0d5c47bb78fa15b7a5541fb6adc5dbb0e3cd33
  | 6, 0 => 0xebb17d13e4fac21be292339ddf9b2bafdd329d31bbadd7b2bb341e12b23cce00a967b5099d544d899545ce889374a8b28c1e741e89a9dbc07d6da21878f12a1a771306257407ca1a6ecbae436cb2dc48638b81de4638bc03104786800f0260ba059a46bb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x289004020000c9214804000192011008000048852010000091924020001043248040000004008100000000000200006890040200010032480408220064980800032406201028082992602040101324c04080102649808084400c930102000319260200008520080808020a64980800000080103022820992602000006200808020a00649808006400c930100aa80192602005900324c04042a0064980800014480202000000000001a155003250040a01920318080d501880302
  | 1 => 0x1044040000004288100000000210200000000c2020000000284080000004288080000000210100000000c2040000002004040000006488080000000a101000000000002000101324804000102649008000210c920100004010a4020000022148040001922010080000000000300004010a4040001053248040001a2031010000200c9201000020992402000084214804000100409010000018c9201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 47 (i % 32)
def CV : Nat → Nat → Nat
  | 2, 0 => 0xc2040
  | 3, 0 => 0x3480c714c1c70c31cb1c51481c01c81852851491481c6144
  | 3, 1 => 0x5445031831c61c72134871914053c70c13871c3
  | 4, 0 => 0x75b5966d68a17a05d659f79775671b69665665760a5d6583
  | 4, 1 => 0xd69e659d59e95e96075b59659b59679659e66459d0de8c3
  | 4, 2 => 0x5995965830e39830e0596ade5a8a9da436d6a030d60e5596
  | 4, 3 => 0x205965afb960d70d7656b6c825599516598
  | 5, 0 => 0xc72d6fc74cb3d6fd18c70d72c35a33d33671c720f1630630
  | 5, 1 => 0xc59e59e6fe38db10f1c43c71643cb4cb5bf7d31c76db6d58
  | 5, 2 => 0xc77c70d43c71befdc3c77d790f8eb50f10d9df1668
  | 6, 0 => 0x2f618618bd8bd8befbefbd861862fbefbd8618
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_42 roots_42 3 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 3 => checkCutEntry dom_51 roots_51 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 7 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 26 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 10 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 26 → Z 3 i = true := (range_split z3_0 z3_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 62 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 62 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 52 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 52 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 9), (1, 17), (4, 6), (5, 7), (5, 21), (8, 9), (11, 43), (16, 17), (16, 18), (20, 21), (20, 22), (24, 25), (27, 59), (33, 41), (33, 49), (34, 38), (35, 39), (35, 43), (35, 51), (36, 38), (37, 39), (37, 53), (40, 41), (42, 43), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59)]
def r1sG : List Nat := [0, 1, 1, 1, 4, 5, 5, 8, 11, 16, 16, 20, 20, 24, 27, 33, 33, 34, 35, 35, 35, 36, 37, 37, 40, 42, 48, 50, 50, 52, 52, 56, 58]
def r2sG : List Nat := [2, 3, 9, 17, 6, 7, 21, 9, 43, 17, 18, 21, 22, 25, 59, 41, 49, 38, 39, 43, 51, 38, 39, 53, 41, 43, 49, 51, 54, 53, 54, 57, 59]
def mpG : Nat := 0x1ffffffff
def pool6G : List Nat := [38633684404482, 29803231249155, 46360331096322, 5519486552323, 29803231643906]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 12
  | 3 => 93
  | 4 => 407
  | 5 => 1060
  | 6 => 935
  | 7 => 267
  | 8 => 25
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xfa629dc1cf44aec66ae75f475ef7f0ca5cd27eaa5b24e18d4a292acc47f2bf543728b69236f7089327bf99f21accc562
  | 3, 0 => 0xacd90cf3a8dd98e0a56695dea3800bd7a19b9ef39cdcd77198aec23a94f922339338d3bf907d1bc390725d828dde58e28d1324af8ce5c7298aa5eee98a6b166a8a1361f786a19b6c84c7d54083d333db83cfe0c27debe6d67d2f8c6e7bf10a8f7b5211f978ea2086774f488b7658772169a70fa2666bdd36661b28b85d470dbc55836de9532dde3c5108127f509b7e9a4f06d1b54e8c3dc54e2969384a56827343b947ca438fa05741f8fc2b3c7a74cc395fd95232c11cfc2d3beabd2c804d7925f3b29620f170751f1173511ceb9dbf197721081740200114f7fbd51479f29f10a1dbb70c63b8e80acb48e20a1f869808f90f6e08f5c32f089d690604fc041d
  | 3, 1 => 0xfdcc3e14fbc7939ef9199ebbf779e617f6971f21f2cd9b8eea7a8da6e9bb0aeee4ea906fe4c9eeece1d1e4cde0ec51dfde235c03dc65aee8da06738cda04d033d556a318d38ad43ad2f250aad1d0c181cd6d5ce4cbf192efc2f06c7dc2601af4c09704eebe12f438bd421b4eb0dc74eeae0e0d5d
  | 4, 0 => 0x2ee5b2352de2ed662d20e5c72cb42c982c0275ab2b3451872a5446ec2a37048829b2e61e2864229128416d0e2783e7c62780c2eb277638db270af8f326b0683625946182257cca71253d5b77247676232330ccf32329cb722036d4792036a3ff1fc47cb01ec3df4e1e4578c91c46313b199789621948650d18ef82f818093d0a18082871172bcfed151c2de514f3331314bb4522134d34b212d3a49412c833f1128c8a8f120f1afb10fb8a20101b3f870f7d44980f4544be0dbd93f20da07bd10c2523ec0befe6fe0a87222e09fdc83109d584e609559cc908193188078178f0072c93af06af874306615f7c060e2bde04bec3f7039203b103075c9a02e60c45
  | 4, 1 => 0x54b4be4953db5c74534cf72952b4739951c14195512512a85061001e4fd2d33e4f6f0d644f6c5eb94f51f5434f215b144ec62ff34ebcc4e04e68e7ad4e4974634d82b4634d3247044d2f7fd34cdbab104cb2d0374c408b774b7525074b2f13b54b1efc4e4af53bf94a3e6b7949ecd7f648fd772d476273884682de6545ba22c8452dd45343de4f9f43acad94431f9dfe417246d140634704405927dd4021a2fd3fa9e4263dc10e1f3cf7335f3b437bf63a84e5ea3a7f367e39f8e3f039e061a539868c273837f11337f5bec9370e4eff36f7f277369fa54a3691873d35607c7034aa17b634628988345a0e6431a089a5316a95733145aa5e30695ac12efaa169
  | 4, 2 => 0x7917ab3678dbc1aa77c0ae56773c090675c4c6bd7526c92974606af0740d8613734de7c372db8ffa728fbe7d7267d98871c9b0de718ae9de7168b3f67089429c703271ba70014e336e1157fc6e04467c6d7f91606d5a77806d5564d66cd064156c94bab36c33d5ad6c23e6e46b8d1efd6b1ec9456a4e855869cc560a6950708b68c4e73767ee69c567805adf669e4d47662688d8648fe4ac640ae3eb63cf3a8963692386633b4e6362f719f862cc75fa62bfacba619407bc6093a62d60165c025f4af5f95ed4f4905dd4c5c85d9a33d55d8b09dd5cc32f20598dee87591c778a5911342658aa1fc1588f2c69573fc9fe573f4abe563f19c75558057d55199a91
  | 4, 3 => 0xa3663d87a281612ca248a6afa154054aa0b393649fc674ef9f992bba9f0172d59e6cad2a9e5fb9609e4b8b599e478a969da2e3639d27ce229be56fd59bd604449b55e42a97f7f1ba965ec0669639d88c95c7f87f952a5ae7937cb2e792f6c3fd90be63788f73dd258f6d88bf8e6cffb98e45bd6d8d987dcc8d1e49258c3df8238af0cfdd8ace7faf89cd76c6898b7b8b88e6967687fe12c287e992dd87011e6b85b1f3b584c907cf83b7bbe7838c2e17833de8dc82639df780be1fb480b8af8d80200ba480027d097fe478b57f989fbb7f241bb47e8967787e028ba17d5fcf337d38fd177ce2a2217cbb56467c6b2dce7c176dee7b4e79507a43fb907a10aeed
  | 4, 4 => 0xc731c044c6c06c5ec40aa08dc34203dfc1f699e9c0d50ac0c0c92e07bf2d2000be9d277abdf3510dbd15f023bcd4a61ebc499016bb53aee9bb3917a1bb13fdc1baeb349ebad41e2eb917662bb8914169b88175dcb82cf725b7e27d46b7e127efb74eb1ebb6aa6555b67ff91bb649716db62e718bb5fead99b511f54fb4b0c517b4788192b4085048b3dfb3d8b3d2a70cb3aaa29db3216ff8b2b327c0b27000f9b22a82ddb16c0c74b1646433afaa0d30aeeac2c1aea9cc95ae0e0d5dacd042b7ab7dcf7cab26b53daaac352baa57f828a99e97e3a937161ba8c4be52a89e911da826c058a6fab1bfa6c6cd14a5aa6e13a54672dda516f996a4a8936aa45ba93b
  | 4, 5 => 0xee974ec2ed02621deadf57d0eac4d19fe99ef616e8a104c4e89e58a6e898cb12e89065c0e81de7fae7d1ff24e780ea26e7267949e62e0025e629852ce5104be6e42abd1ae3cef7ede3a685bfe383e418e2fbf42fe2b9b7bfe1f7012be1572025dfe54408dfc2eeafdfaabbacde49ff76dcdb9e16dc84446fdc1df8e9dbff43aedbe6fcb1dbc39a4cd8f6e1f5d8de82c0d80abbc5d7614098d749b605d6dd23c9d5b311d9d560bce4d48ac83bd47566a9d44c2bb4d3d515a8d3c2ed7ed334b657d32a9c8bd2d96a9fd10dc142d0d721e9d008361dcd415498cd3241b1cd02c8cfcc3cd9e2cbb47ca7ca6dda11ca18a562c84b6919c762a7a4c760be7cc7324a2c
  | 4, 6 => 0xfe3209d6fdf5f4f4fca9fe21fc9bb8b4fc899150fb8887c2fb680227fb1434e8fa6a06f9fa3057aff9cf9221f92ce0a3f8ac4375f7ed8b99f71ce284f7116b7af48f1785f467aa02f45f8d91f34ec6faf25a2595f23a55a5f2385b53
  | 5, 0 => 0xf72d1660f66baa30f3b34d60ec374730eb8c8dc0e018adf0df05a460db551d00db427d80d95de860d3ab4160d39183e0d21404c0ced4dff0c5cd3bc0bff3a5a0bb84dfe0baebfdc0baddf150b602de40b5626ae0b3064ff0a63be420a377bbf09ea976709ea962e09cf2d7509ab616f09a94cc5099417d60985a5e60905dc83089bd2a1083b2a0007e2341a0712f08806e2347506dca6d406b788350621d6330611e79f052b074f0427904303e2cebc03d8c26703c2b5790391472c03458f44033a7e1302fb334c02df818502a779dd0277e6ae01f59f0b019ea927016b25e9013dfc3b010d78a800c4bd1f00b259f3006e848900598d8a00479e4f000f5d9d
  | 5, 1 => 0x1f4862291eced84f1e9fe1671e8d17881e0acdec1dfeeaa81df936ed1dc7e88d1d9876231d679fc01ca63e031c94ff171be2d29b1b5d23111b2375cc1b1c32b31ab6e68e1ab11e031a380cec1a11a8a519e7543c19ada6f7199faf831914afbc18dcf6dd18dc0357189c38771874d5ee182d6ed91829e0ae181a751d177dae3d172582d7163c741815fe986815ae3eba1581c822150fc34a14f8499614a7667914938950145d58ec143c62931413f14c140967e91406b09313bdd23213b78440138148f3136d8f16133ed5d61327c6971317447112bf3ab4127ec121120c695811e0f952117d5a6e11466f9f111b6e4f10845cc30fd1839c0f95dc090f92d6ad
  | 5, 2 => 0x2ee14b7f2ec524c82eb804f12ea097bd2e8124732e6ef3b62e6bef842ddccf2e2d16c5af2d0d914d2cea80472cd54b582cabd7592c4650a52baf26d02bacd5172b85eedd2b3472222afb1ba62aed33752ad081d02a84f2a42a6e581a2a3883982a30fb16299aef7b29854cd12980ce8a29114f3c28f847fd289cdaae2878d44028650cde281ca59a281bfef326e548af26e196ad26b569ed2694f30e263c9c2f26265d432622ca1a261e0e34259edfad251ee6fd24c4163924ae5347246b313123e6572f2300b28b228a16e2226136b52252f9fe2243841b21eedeec218ae3b6215b6a6f20f986ba20f372b620c345eb207997ac20118e52200096de1f8897de
  | 5, 3 => 0x3a6537be3a37c1e63a2e445839cc882e395a60fc3948b19f3947982a3919fc9d391916f738fd3fc638c4af5638b0c8ad388e5ddc38698ef33827a74037f86d7437a3d4fa37a34ade378ae6d0377d887a377c4b0137797a5737758d9837565fe837410dba3738631e37188f073691873d365ffd6e35fba0b3359acb82353e163e34e99b6934d5195c34a2fac53473334c343aa48134130c8433db75e9339a1968336cc58c334efb213336eb9232c469f432a5d2d0329cff543272e264322211c3318d92bb310aaacb30f535f030a05f42306312a0305ec9d030585c5430547c73304cc121304905602fe4c28b2fa648f22fa40ec92f7e2b9f2f6c301f2f501fc1
  | 5, 4 => 0x4a1557524a0d215c49e034b44988209b4972c710495d266c494c773949085b4b488dcce74884d8e648814abb4880524b485d18a448548124479b88a0477dd3af4748b86a46549cce463e017e462187af461a71fc4602fdfe45e6081645c8183f459398b24573a50345556fa3453d3dbc44f62660448fd9f2447fb82544463c69443139a5434c42fb432eca08430780654304dd374298be7e426c0cb741d4c47b41b8bcd84176196a41605c5940b38671400466a63ff0f3a53f9d2b463ed4993c3e8f27d73e563e823e5594ff3e49b53b3deeb3de3d343ef73cce18883c63213c3c226d7a3c18db563bd9d65b3bcf0b6c3bb797f13b7190d93b53340f3ad02fd1
  | 5, 5 => 0x5a90c2085a8e704f5a423e1a59dcb6de59ce9b7f59b0a7c059ad94515981545158c44d65587a62ee586269c25827eaa1580f275858080b255764e7b05746ed8e570b4bd1569f46b85679d1b95668831255995814557e8ae3555e7939553ee0f954c18467549bbab6548f206e544f2c9e53a5b171538e26de532f530552e5ca085269da7b51f782b2517e96f6514a5910514190dd5134953650e7c00550d2b21050cf391450a6e3254ff541de4fb06ab54f881e854f7f16bb4f5c75b14f27bdb64f215b144db194844d914a8c4d52321b4d096b404cfe27e44cee696f4cd248684c574a924c435ecd4b7525074b5c79934b371f584ad0b9ee4a9a44a54a863568
  | 5, 6 => 0x698e3e956946d2f6692ece7669213c8f69208f3668eb020668c672da68c0f900689134d267e00ae967c4bcd467bd81f4679e0eaa67094278666503e0665bdc436655beb866471be266076a7e65e366ef65c29def656e01fe65685e08654c17e36537347e64f9a17f64dd3beb64c76b4463f4fd8d63d6490e63b024ec62435a2461e86a7e616a5cc06145cf106139c9676103ba7260a06f6d606f2df36042580460367a35601368c65feb82fa5fc138405fb2bcd15f8bdc255f6df0e15f6119b15f4065085ef801ca5ee595dd5ecc44fb5d9f83b65d9b90fe5d99a0295cef4d865ca2ddde5c9c0caa5c46675e5c29b4e15bef2c855bc219935b735b0a5b2a922e
  | 5, 7 => 0x78ba615f78b482b17897ff387844e4a7783f5064782446a77803bd6077d98a6b77ccf89b77c5c48277b16efd7720cf9b7715513776bfe01b76ae77d2764b4c9d75eb02bf759d897f7594a7c975535039751e8542751e3efe7437bbfb7429ccf173fd2f3a73d794757361535d72f0288b72bfb268729a6c007253cb297205f5e571d717f5717e2d79714da7ef7145e02771247ea4710af07e70f2f4d570d3885e703dd7806f9049256ef11e476edc9e626e7ec67e6e63d3266e11980d6e09fdfd6dc42dc16db5e4cf6d5a77806d2ff6bb6c4542a56c295ee96c0f9dfd6bea56576b9296936adbfcc76a85ae656a7358b36a5c7c7f6a03651c69fbf26769e20073
  | 5, 8 => 0x873261cf872bbce686d141fa86cb930786ad289f8683cd78866e00b085c1262185b756f485b5e346856e8ac4852d780184e0437a845ac81883e9e9da83a31f9f831349b28304ed1182ca8aad82c4f48082a50ad282529cb7824eafdc8248efaf81b82247818bb55a8161c5ba814f25ab80e9c6d18007d4c27fd431967fd0dbca7fba0c5b7f9f87d07f70fa637f045db67eeb53217ed2107a7ec7b5e47ec4310c7dda93737cd31d2d7c72e5c47c5ddba37c4eaa3a7c4bb43f7b8c21887b7c07f57b24fa057ae8d2787acb760f7ac6fd907ac66f137aacbd967a767aaf7a4b26dd7a3a65cd79ecc50a79df8aa879a7383b79654b4c795619a77954c45078c89592
  | 5, 9 => 0x98b1a5e7988aa21497e437ce97a1411a979e76ea974fad97967136d99628a81595bfc815958cd5e6953759f094e8752794bef11394a1a9db944dade3944c994a93d7325e93b3831e935744cc933dab7a930f57a192529b9f92061e2591f6366b91f1356b91e7515c90fce7cf90be4fc19046ca3d900e05b48fb883be8fb7c9d78f4353318f2217d58f18156d8ed0fb688ecabe2e8e7b63708e45bd6d8e0a140b8e04d54c8dc55cbb8cdb2ddf8c633e8b8c6258e58c5e422f8c2eb88f8b261a068af10d5f8a5135848a3511ad89d647f389b4527b89a8ca638970357b8954aa548913680288cd54ec88ca448d886aa83587e2baf487da5d3887439bdf873dead0
  | 5, 10 => 0xa7ed6ee7a7d9224ea7a53247a7a1435fa7986e8ca72cb04ca70b0f8ea6da788ca6a60750a698b7c5a5a3166ca59540b9a564a9b7a4ef73e6a4dee00aa4c9ab1ba4b0828fa4900cd3a47ed512a43ab068a4389912a3e864d8a3d96d45a3c8589fa3c533c4a3beaf30a328d1e5a2f2efe2a2b6f425a25f2029a1bdff5aa181cc50a17fb8f0a15ce3ada1368b10a1204ff9a068714ea0277b5fa01895949f37bf649eae566f9ea58b0d9e9e35ca9e8c38519e8952d19e87e8499e74951c9e72957d9e53e2d29e3ef1239de386939d4da0339c9f298d9c8430b59c4596c49c048a609bdab6f29ba160fb9b3366d49b22e4ae9abbb6959a9999f19a3c27b5998c62a4
  | 5, 11 => 0xb9c9243eb9adfc01b9a28494b986bc85b9730d6eb96e8f13b96127fab9589df6b8edc601b8a7d93bb789cbdcb786f848b77e6903b6f77daab63b06c5b631bd74b5eb78f6b4e18a09b4c2784bb498f22cb47c61ecb43a2fa2b434601db41c3153b3fa9d8eb3abf7b4b33c6350b3216ff8b2513b87b1beea03b1bc8625b1ba1692b1a68fb8b1195aa2b10ed1f9b103e83ab0ee888fb082bd9fb0788395b02f4b9bb02845d7aff0bcc8af24cecbaebcc458ae862093ae31fd80adaf064cada51055ad2d6367ad2a873aacc7bb0aabec2cb7abbcfb60ab9c9f3caaf67476aaa6a8c6aa42ae44aa3a469ea9ca6db0a8cb6abaa848dc36a846e684a81d2e8fa8038ffd
  | 5, 12 => 0xc8a786acc8a03010c89d0b72c8122e21c762a7a4c739acd2c6f5003cc6e03979c694707dc682dc52c661353cc63148cfc61f628cc61791a9c606d892c56a6aa4c5640335c53fdf34c505b473c4ffe0a7c4e42cebc4c6a82bc4c4c324c40da81cc3de35cfc3a08c4bc32d36c3c2f3322ac18d04fec1643961c15451dcc07938a9c050dad0c04f4c06c048049ebffd41a1bff11e6dbfc82179bf61446bbf4cadf7bf195e7ebe9d277abe407381be04063bbdfd2db1bdf458d4bdd6df22bd6423d4bcd86b9fbc92e856bc756815bc6613d6bc60acc8bc1eacc1bbf66844bbee54ffbb742d9dbb629ccabab1c06dbaa89f91ba62ca46ba4708d9b9e48f4db9c96864
  | 5, 13 => 0xd7d76245d78aabe3d7304c67d6ec618dd6ccee43d6ab4f2ad69781c7d689e39dd6496c17d593e379d5793195d555a4ffd545f50bd5364a17d51a286cd4fa09acd4d39d42d4cf1f1cd4973da1d47566a9d3f692a0d3843ad7d2df93edd2a3a735d291d5a5d22bdd70d18edbe8d112a6c6d0e166fad0c187ccd0b7c445cfb7f390cfa5b9a3cf94f62dcf8f2971cf26b566cefa30cccef2ae7fce14b7fdce055f5ece019de2cd698381cd47682ccc991672cc806fa1cc02de54cba6c1dccba49ca0cb8edecccb716492cb65cbedcb56e622cb1320a2cb0aa0cccad1a0bbca8de53cca7bd871c9e28285c9c624f3c96998d9c95db595c8f74110c8d8b4d4c8bf9a1c
  | 5, 14 => 0xe6689380e660043be62e2812e5e8abc7e5c5cb41e55b5b95e55ac75be53eb87be4686d97e452079be36bf341e2c7cac8e2a98c5fe27a0e28e1f0522ae138feb7e13069c2e1236334e0fe7eb0e0cfeda2e0b558c3e086032be05017e7e02cf2b6e01fec28e013ab62dff06d31dfad945fdf7fbf3cdf11cc79df10e6d3df103456df041d93de615ecfde49ff76dd849c4add4077a6dce1ae31dcd81706dccd24a4dc8c1509dc5accdbdc493184dbf95fdddbdd6c75db929b5edb91de22db848cc2db5755cfdb3b95b2db196569dae0d56adacdc7efdaafe34ada631f59da41d27fd9cf7ab6d9ca6185d9c47121d94d311ad9414dd6d91207bdd8d1e88ad894cf30
  | 5, 15 => 0xf6d3eff4f677b364f63d8901f603a2b1f5d02869f5c5bd5cf5c1850cf58f9bf3f586e9acf53b96f8f4051f2ff38eed22f36190d9f33ad0a2f335ac66f32e4bd6f30d43b4f2570ffff2499314f227098af1d3ea6bf1a2609cf108ecdff0921481f086d3baf06e3dcaf05a3c0ef018a66aefdde225ef45116eeededcd9eeb48087eddf6282edb4675fedaec873eda292c8ed89f5b5ed89078ced681045ed1787c5ec45bf0ceb8b688eeb424800eb300d6deabed23eea55c8d5ea4efa61ea42c2baea2f7be3e9fa681fe9fa55a8e9d917cae9c40239e9b75beae9b5096fe94b8355e938d9e5e8ff5041e8d92b8ce86af09fe86857bde843e79fe7d18fd6e7b08cb4
  | 5, 16 => 0xfffc2cc0ffc49ff8ff739cd3ff46a216fea80ed0fe89d88cfe870536fdb3b684fdaa4309fd65760dfd52e3cdfd39b483fcfb2006fca4c510fc8a7316fc7de14bfb688c8dfb540ccbfb53fe06fae4798cfadd0815fab95443fa46fc7afa38815af980151df9301ee1f921f670f8d9ce25f8adeba5f860ebbbf85f70b4f7fc3485f7ac279bf77f06fcf74228ecf7412ee2
  | 6, 0 => 0x1088d95110785856101ba3370fdba4aa0f54bbda0eefda9f0e8ce11d0e35a6440e3592780d7065e70ceaff780c76b2fc0c14feca0c122fbe0bc453b90b8a1e830b6b43440b5e3cb60b572e750b0ac7240ac0dcad0a4e84e40a3484040a09cd94096393df08e5813108e1ea7108aefcd108a2b308087def3b08732968083b41b808211e3b081331d2080b753207c59fe70707fe260695a65d0684843b0670e89405ed3b3c0598b7e205810d2f0580230d05287e49050eb566048b81a8047bd803045a534b039ddc660394931503880a9c0369fa930315b2d30306092e02e36c2002d09d97022ab21b01fe62e101a429880104b42a00da5fc100a0b27c002e5ab3
  | 6, 1 => 0x1fbf3ceb1fa3d4321f7df3821f76707a1e8e0e9f1e70795e1e0b9a8c1cf1ff121c579cc51c2ec0801bee88061be875f31bdc203c1bbfed211b7c303d1b7548351b07dfe11ae9fbe61acdc3aa1a8361fc1a2bcba21a0468d519ffd67219b775791992110c18fc5f6618e2a52918b4284218917f94188a079d181f27cb181bbe8b17fa59e217734fe41768ed6f173fcca6173661f21728fa941716916116b0f0501680988e16432b4615f69eab15d1b92315d0d37d15214b79151b48d314f616c014daf7b01489d3e3144b32651382382d131da2b012ffce6912b5a7b21252880811f8582311c38d55112ce6001100c1e210fa36b410b1aed210900c64108dfb00
  | 6, 2 => 0x3106e9243071e0f53020be7a2f7456402f65e0d12f2981302f177e692ec86d042ea84b212e70df342e32c3432e0215962dfe876b2d4f517e2d2f4c372d2419342cbcf46e2be6f5142bc3fabc2bacd5172b82e5772b1a71c82a766e592a4a371f2a0db01d29f7e8bc29d5bdaf2972f74d29705dc3296ef8132938593528f570ff28ebeb2e286b8107285367de27e1101527d9abbb27863e922752012b263aae0e262222c525f7a4d1250fdb9324619f6823cd600b236af863235e285c22c5569c22991fb8225a76ca2207edaa21b44af32195a8ac216e814a2134d4a1212acd6b212350e3210e1bf420921ed5204d6c812039fdd7200c227c20067cd61ffc5e8e
  | 6, 3 => 0x42f3339742e2380a42bf27044263d36542201a8e41a8740e4184500d4183cd8d41817bd4417d64c2417c5d42417ae7e740e28a1e40cfc2634080d90140599961404b4f0b404431a73f71a79c3f59f38e3f5575473efb16aa3eded28a3dd175d73d01a58b3cbda9823bc2ad513b4238233acae5e63ab121f43a5309ac3a4877143a38c9ad3a041b0039aa4f6c38f3a25e38ea8e373888ed983827a0bb372bc171371992e836f6314636ed106a36a73b1f36a03322364fd84c35e9995e35e23bea35bd9f7035951d45345cfa5a3401ea3d33eeb11b335d733b333c3b12333bee83331d7a18327f779e32762e4d324f8518324e7a73319852ab317940ed31238218
  | 6, 4 => 0x54417485542a3bbc541258ac53d37f4c53cf1cbc53a35d6c53115f1c528b7b39520ec805517abaf0514e0643513b98085107b5a250cfcc90507743e450758790505de6e35039de7b500af5445002eb154f7192484f5a6fd74ee8180e4e3e35b04e2130b14dfc4dfd4de7daba4dd6daec4d9f87434cd672744bd39a4a4bd047704bb8b3c14ba6ad644ad0233e4ac954934ab5b96e4a49d03749f4ae1c49e7b34149a39e0f4987522149491e7a491fd8844881c4db47d34fa54726c68146c30bc04661c65a4633708d461dac1d460a95cc45f82c99459dbe8b4578b58644ebf785448e9c83448cabae44753e7a4455cb30444c97e443da8905433fa33f431cc066
  | 6, 5 => 0x67759ae0672321196708f20a67034317667b89e265f2717365cd16386585117264dd2e86647cd9bd644a03d0643b9054642ae92c642a90866402ffe46365f149632e163062c9375e6293ec5a626f137a6218058a61c34a4261698634613a4da1612d715260d728f160b9bca8605adc255fb4db715e8bb1c25e31bf615dcecf725da183575d86b6445d71c5145d145e7b5c30ecb65c10e76f5bef18b95ba3a5f25b11e4795a8f55f55a8e704f5a19f3f559dee84b59620ffb5910b4b6590370c558d7e684586d653b5840b37457d70c3757c693e35784a13357833295571024da56882d2e56812a27560ed25e556f4ba45544eb915535f528551c494654d94009
  | 6, 6 => 0x7c101dce7bb80dac7b3fa4cf7b3d04c57b16f7d27ae6a9cf7a9a4ef97a666c3c7a3820f97a0eacfa799754a6794cb8037934a9ed78c252247773731b773f037d770d21ea7636ddbf760b20f275c485f675c406ed74f7709d74867f4573f7c8af73ae9cd173ab0617738932e4738699c5737c5ca473468c0c72f451a372bfb26872bc243d7281f9da7277849b71d4cecf71d40ccc715fd83d71492cd0713e92167045b5c46fd444ac6fd35dfb6faa90ba6df384186ddc46256dbe9e8c6d7463f36d6923656ccb44936c9eace76c5e9d666c0f9dfd6b5c0c8e6b331ff66a962b246a23d35b69cd786569bc789769ac811e6945a83c6842313067cfd96767b86005
  | 6, 7 => 0x8d9a6b3f8d8bc34a8d5fdf288d181fe48cf65d098c9621f18c884c3e8c57b53c8c203ca48c15f4758b80a8928b62c3f78b2bb23c8b07e54c8af32bff8af10d5f8adb48ef8ad151f68abb64248a3652588a0f04e989f99f2b89da4f5f8932db4c8913680288b428188843ab338816f68687f24fee87da5d388786e0c9877cc3d6871a86e486ddb76086b67faa86a82f1b8685307185efd248857dba2b8539cec78417906083b8b37c8392351282fda12382663212821c663d816d167180b0a38480a0215e8099c1338076276080706180802fa17b801d33407fffd4f57f964a277f6febe07f23f25e7e78e3fe7e0684b77da82b097d1bb39a7cc86c177c2a6575
  | 6, 8 => 0x9faaeeb09f2750fc9ece87bb9e8c2bf29dc10d979d9312259d76872c9d47d3639d3df7939d37e38f9d07088c9c8430b59c55ff2b9c40cf679b8bfdb19b6f6d719b52b2589b45ca009ae8e1489ab4ea379a3da7c69a2f6ed599fc4d6d98999b3d98338f8f982743749804bc7b97e744e797e194149765e02797605c179723cc68967c7dc59615dff195a58287959f5b0194c087e7948253399471dfb293af3a30930c846492fc3fa492fbd28292f6b09392b8454492a7c3ea91f4363591c638fb91a9120a91a31c4191940f469150aeb29131fc0c90bd7935904b216c90017cc38fb8c4298f9b57e08f86f1658f6c35538f39f2098ed3837f8ea550138e8f081c
  | 6, 9 => 0xad897d08ad75e7d7ad52a9cfacffce02acd0c682ac8d7639ac69ef90ac637b96ac5d7629abde71ecabc68edcab0950cbaac5954caabd1be4aab0605daa9397d0aa661707aa522327aa42ae44aa214007a9a148e9a9629ffba92ef120a924ef34a919bc31a8f04832a88d67cfa8164525a7e25c62a7cadd28a77c9a84a72cb04ca6d18e8ca68ea7f8a6554860a63d7091a6272306a5ebe901a5eb0e24a58ac042a51878f7a4c9eaa7a4bc745ba41a642aa3dad1bda2ef5c33a2e16084a2dee76ea2d963e7a26ace1ca25f2029a255a84fa1f07500a1e35086a1d5ecdba19be971a16357d6a09d1fd1a08d52a0a08568daa02ac808a025dc419fcf814b9fb17db3
  | 6, 10 => 0xbffaa197bf33c7bebf16ce55bee1031abeabd35fbe49cd71be2adb4fbd6d1549bd36048abcf31ec6bcdbcde2bc48d77fbc310fedbbfca04fbb4c5642bb01d7dcbae7935abab386c7ba81a3bfba77465cb9bd0b95b984e12ab978afd0b9232093b9128961b864fe22b80f1255b7df31a1b7d4727fb792a617b78e6104b735216db7231ea6b6f891beb629487bb5ed3c51b5dcda02b58c0903b55af1bbb50c6621b4a23ec9b43a73b1b42690ddb3e522e6b36a401fb27c8940b27c3b5eb1fdac51b1df3c5bb1cfb381b1c1ba4bb1438ca5b104fd24b0f78b6bb0905d52b0167aacaff0bcc8afedb434af7b5c6baee1702dae77e55fae651889ae03450eadc5e519
  | 6, 11 => 0xd0d39147d014d325cfcc3711cfa9f353cf7900f6cf5b6342cec49b5bce0776eccde390e7cd8ec9e9cd5b9f05cd530fc0cd394b54cd2c30decd029b64cc0130d3cbdb705fcb65cbedcb3418d4cb2a3210ca672bf3ca266a61c9cf444bc9ca7c80c9c52fe7c8bd2678c85246a6c84fd1e4c7715389c71eb80ec7152ac7c706b6e7c6e378b6c6da030fc6ada672c64d2a52c603f258c6033fdbc5f72918c5a7ba48c590e812c576664ec56e4056c55dbe30c4c949bfc4a1897dc45ac750c3cb228bc3c5d2b3c3ae223ec3a65f69c34dd860c24a6154c20fbb3dc1d9506cc1d8098bc1c0d374c199e07cc181ae95c170aec7c0b7be17c08aad42c075aa7ebffd41a1
  | 6, 12 => 0xe43c8cf3e3e27f83e31c0ee9e275e454e24bdb57e21f26aae1d78511e1c4a55ee13a07ffe12b8cdfe06d71afe017b384dfe388f4df728709df540b0cdead5b91de9f3320de29ad41dd82539add580b4fdce4e046dc35dbf9dc1df8e9dbe75620dbe1693adbb261badb3ec1bcdb215bc5dab8d3a8da884c1dda631f59da6278b2da19884dd9918e30d97c5941d959a680d933be5fd891afa7d882e421d86cd702d85bd01cd8068a6cd7e3d7abd7e0bdc6d76f0307d76560bcd70ba004d62d1a2ed60e4b84d5c5c52ad508be3ed4e12b77d4885f5bd46c5b7ad3a95889d338ca91d276cd24d25eb99ad2580811d249601cd2355385d1f3537ed1c2fbbcd115520e
  | 6, 13 => 0xf4fbad49f4f8f38af4dc7011f4895580f47c8d24f436058cf40a355bf4047d91f3f57c7ef3167298f2ab5983f2a1cb61f28fbd76f22f7398f22c80bcf1d918a2f1c818d4f1b0839df12bfc8cf11b12fbf0d5a196f09c0ebef041a013ef7ab8b6eededcd9ee05fc0dedc29e52ed04f324ec8879faec1e12d4ec0860aeebec2872ebd4b9feeba2fc94eb8f2b5eeb1a9bc8eaa843ffea6be45ee9c92e92e9878779e93d8c93e8d800fce891b4ace8667c62e83107c0e79efd56e6ef3845e6da59fae6a0ed58e6598643e647d5f5e6352adae626714ce621efa8e5fbdbeee5d80531e59b1a55e58c9a4de53aa980e50ae3b3e4fb5c23e4ec4c8fe4e37913e4688b82
  | 6, 14 => 0xffe60102ffc6afe9ffc21017ff712399ff5695b4ff34e32eff1cec33ff0d80a2fefd12e6fee825fffec4a47ffe427dfcfe188e5cfdd02633fda63693fcccaf27fc02cecffb94d321fb8694d5fb2f6e18fafa00b3fa915c15fa8d98fefa5a91d5fa1f044cf9ca02f3f9178e06f8f81083f79096fdf73ca01ff705107ff68f97b6f6523ee6f63135e3f6019973f5ff2455f5800430f54ec7daf54dfa24
  | 7, 0 => 0x31c32ec33150d6fa30bf5dbd2eb6b1852cfda1512ceb381e2bdf030a2980ce8a2956deea287d577e28707047280affb527018cbd2664b32125cfaca324c4815c213fea01212bd532208d18682039fdd71fbaddb21f33cd0c1ed943511de01bef1d9a46a41cdca4e31c6a4d1a1c13f2241c02f2561a507ec01a2efa08196939d218daafeb16c3537c1579d6e9141724b913affff313a4ccf012a155e412374acd116979de106602d20ff3ab090f88aeee0eec34c30eccb7400e7766750db6ae630b54aaed0a5133e109dedc1808165c680801277907852a5a071fb9c80670b57b0658d26b0557d8db03c134af03948002026f3bc201dd076b01c0cf2f00851c91
  | 7, 1 => 0x70f150466fb38f086f36b6b86ee55b736d2e0d196bbf298f6b0a9be5686021f66722ad0067103ec56616fde36608c4136257e376618d5a7e6127e9ec608a602b5fb55da95d984cbd5cb7917b59af2fc25975055f58c7da545883ea50586d9cc5586269c2575ef2b657520b7f56c6698054b147db53a9d195509f8ca34e9c78ea4df64e9c4d2f3c8a4cd3f93a4c42c72c48e4421347e56217472cd89446cd9c504542b963443aaff444076a0043cfd0224323f83b4303f2f442919b2b41817bd440ebc9d2408d44063eca17bc3d01dde33c0f54cb3bcc4b8e3ac22841386dc675376a4f6936f7f7a035ff2d3b35db23933423d1bf32c6a5cf32761b3a32464eb4
  | 7, 2 => 0xbd015709bbfbc9c3bb5f66ffbb318130b7c69cccb4712bdab258d772b14a7c74b0bd8805ae08364cadcd0e94aad49ab5aa46866fa88cec01a77db8c7a768b603a64af750a5ef21d7a472fa7ba429100fa1f4e361a1752e4d9e32a2319deb9d439d8577269cb25e1d9c0fa8519b8406529ad82e6b98d247e0966e67f095d47bb2956af0e494f8991b938081be92b3eb6e9021fca5900cc7b68fe353b78f0950aa8e96f8e18c0b847c8b992cb389cc6f6c895dd9a188c8f86088c506d28856a097874f37fd871dd38d861a5c8185a804b8857f377783490ab081f06d1281bf7ab57f7fc5137bb594727a98c06579ff8fe9773a3b4c76abcfae768e6365760e73cc
  | 7, 3 => 0xef6634edef2e9b0fef2e4d3def042341edb87e68ed88b1e2ece046c1ec01c0ebea5d0618e9f914b3e9877a69e8e6ace1e4c331b8e3bfbaace34d62e3e16ffaefe1120fd1df95cb3ddbcf7b96db7c6105db3264eddb2c04c2dafd40e0da76303ad9b635edd982c8fbd83e1e90d7565552d7455584d5d1e85ed4df9977d4b5a9d7d4a0f089d35495b3d2c7c583d205b6aad111535ad0bc3a17d056c985cd143d69cc724561cbfdef38cbdb705fcb2f9878cad7f953ca65a18ac9b9c9a3c93ee6dcc82a4e78c3d7ebcbc2d474bfc2a56d3fc2621cf6c2157f87c19b3599c0d8a1d6c09a3c09c026c9e4bf75efa6bf0397ddbef995f1bed6e330bebd2cbbbe620e8c
  | 7, 4 => 0xff7d1322ff123350fd73a413fcbe9363fc2e2d00fac83e9af7f3cd67f528b1c9f46969daf28aab66f1419069
  | 8, 0 => 0xf61649e1f56a71faee12c54deab44034c7c050a8c0a94172ba47a138b749d50ab40748eeb158ad0f8302b3d6829d43446e42438262a89ff75d017f5153bba80c481af571448b58423f5575473e51fe3b3ddfa6723ba45360358f846f196926bf0efe0b3a
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1111113311111133ffffffff00330033fbfbfbf3f0f0f0f0eeeeeecceeeeeeccfafafaf000000000aaeeaaccaaeeaaccffffffff33333333faeafac0faeafac0
  | 0, 1 => 0xeaeaeac0eaeeeaccff11ff3311111133fafafaf0fafafaf0ffffffff00000000eaeaeac0eeeeeeccffffffff11111133eaeaeac0eaeaeac0fbfbfbf311111133
  | 0, 2 => 0xc0c0c0c0c4c4c4cce0e0e0c0e0e0e0c0aaaaaa002222220033333333333333330f0f0f0f0f0f0f0f00ff00ff00ff00fff0f0f0f0fcfcfcfcaaaaaa00aaaaaa00
  | 0, 3 => 0x555555ff555555fff0f0f0f0f0f0f0f0bbbbbb3300000000f0f0f0f0fff0fff0ff00ff00000000000505050f0505050fffffff00ffffff00c8c8c8c0c8c8c8c0
  | 0, 4 => 0xee00ee00ee00ee00000000ff000000fffff0fff0f0f0f0f0003300330033003300000000eeeeeeccf0f0f0f0fefefefeccccccccccccccccff33ff3333333333
  | 0, 5 => 0x33333333ff33ff330f0f0f0f0000000ffff0fff0fff0fff0ffffffccffffffccffccffccffccffccfaf0faf0faf0faf0aaaa0000aaaa0000fff0fff000000000
  | 0, 6 => 0xfafafaf03232323000cc00cc00cc00ccff11ff33ff11ff33fef0fef000000000c0c0c0c0c0ccc0cceee0eee000000000eeeeee00eeeeee00fffafff000000000
  | 0, 7 => 0xf0f0f0f03030303eeeeeecc00000000f0f0f0f0fffcfffcffeeffccffeeffcc0404040c0404040cffffffcc0000000000000000ffffffff00000000cccccccc
  | 0, 8 => 0xfff0fff033303330faf0faf032303230f0f0f0f0fffffff0f0f0f0f0fffffffcf0c0f0c0f0c0f0c0ffffff0000000000ff00ff00ff00ff00f0f0f0f0fefefefc
  | 0, 9 => 0xaaaaaa00aaaa2200aaafaa0f00000000cccccccc00000000ffccffcc00000000c0c0c0c0c0c0c0c0ffeeffcc000000000f0f0f0f000f000ffff0fff0f3f0f3f0
  | 0, 10 => 0xeee0eec0eee0eec0fffcfffcfffcfffcfffffffffafafaf0000c000c000c000caaaaaaaa22222222aaaaaaaaaaaaaaaaff33ff330033003300ee00cc00ee00cc
  | 0, 11 => 0x5555555555555555ffc8ffc0ffc8ffc0fcf0fcf0f0f0f0f0eeeeeeeeeeeeeeeeffffffff00000033000f000fcccfcccfffff0000ffff0000000f000f000f000f
  | 0, 12 => 0xfffafff0fffafff0ffffffffff00ff00aaaaaa55aaaaaa55cccccccc00cc00ccf0f3f0f3f0f3f0f3ffffaa00ffffaa00fcf0fcf0fcf0fcf0f0f0f0f0f0f0f0ff
  | 0, 13 => 0xaa88aa88aa88aa88f0f0f0f0f5f5f5f5ccc3ccc3ccc3ccc3f3f0f3f0f3f0f3f0ff33ff33ff33ff33f3f3f3f0f3f3f3f0555555005555550055555555dddddddd
  | 0, 14 => 0xffffffff33003300ffffffff00cc00ccffffffffeeeeeeccaaffaaff00000000ccc0ccc0ccc0ccc0bbbbbb33bbbbbb3300000000fff0fff0cc00cc00cc00cc00
  | 0, 15 => 0xf0f0f0f3f0f0f0f3eeeeeeee00000000fff0fff0aaa0aaa0fef0fef0fef0fef01133113311331133cccccc33cccccc33030f030f030f030ff1f1f1f3f1f1f1f3
  | 1, 0 => 0x88cc88cc88cc88ccaaafaa0faaafaa0fffffffff33333300ffeeffee00000000eeeaeec0eeeaeec0ffffffee00000000ffffffaa00000000ffffffff000000ff
  | 1, 1 => 0xcccccc00cccccc00000000ffccccccfffac8fac0fac8fac0fefafef0fefafef0aaaaaaffaaaaaaffffffff0033333300fff3fff3f0f0f0f0fff0fff0aaa0aa00
  | 1, 2 => 0xf000f0c0f0c0ff1f1f1f1f1f1f1f1aaaaaaaa2222220000000000ffccffccccccccff00000000f0f0f0f0fafafafa00000000ffffff00faf0faf000000000
  | 1, 3 => 0xaaaaaa88aaaaaa88ff00ff0033003300cccccccc000000ccfff0fff0f2f0f2f0aaaaaaff000000009999999999999999ffaaffaaffaaffaa00000000eeeeeeee
  | 1, 4 => 0xeeaaee00eeaaee00ffffffff00ff00ffffffff0000330000ffffffaaffffffaaffffffffffffff00fff3fff300330033fffafffa00000000fefefefc00000000
  | 1, 5 => 0xffeeffeeffeeffeefff0fff02220222000000000ffffffccffffffff11111111fffafffafffafffaffff5555ffff5555fff0fff0faf0faf0ffffff00ffff3300
  | 1, 6 => 0xffaaffaa00000000ffffffff000000ccf0f0f0f0f0fff0ffeee0eee0eee0eee000000000ff00ff00ffffffffccccccccffffff0022222200fff3fff3f0f3f0f3
  | 1, 7 => 0xffffffffaaaaaa00000000aa000000aafffcfffc00000000aaa5aaa5aaa5aaa5ffccffcceecceeccccffccff00000000f0f0f0f0f5f5f5ffaabbaa33aabbaa33
  | 1, 8 => 0x3333330033333300eecceecceecceecccccccccc000c000cffffffffffaaff00aaaaaaaa00000000f2f2f2f2f2f2f2f2aaaaaaaaaaaaaaffffffffff55555500
  | 1, 9 => 0x50f050f050f050fffff0005ffff0005111111ff111111ffffffcc00ffffcc00ffffffff33303330000000ee000000ee3300330033003300ffffff00ffffaa00
  | 1, 10 => 0xfffafffaffffffff00030003ffffffff55505550000000550000005500000000aaaaaaaa88888888888888881111111111111111bb33bb33bb33bb33
  | 1, 11 => 0xffffee00ffffee00ffff5500ffff55000000003300000033ffffffff000f000f00000000555555ffffffffff44444444ddccddccddccddccffffffffaaaaaaaa
  | 1, 12 => 0xaaaaaaaaaaaaaa00aaaaaaaa000a000affffff00aaaaaa00cc33cc33cc33cc33ffffff11ffffff11ff00ff0022002200aaaa8880aaaa8880aaaaaaeeaaaaaaee
  | 1, 13 => 0xffff3300ffff3300eec0eec0eec0eec0ffffffffffccffcc000033ff000033ffffffffffffffffcceeeaeeeaeeeaeeeaaaa0aaa0aaa0aaa0ffffffff00aa00aa
  | 1, 14 => 0xfffcfffcffffffff22222222ffffffffffaaffaa000e000e000e000efefcfefc00000000fff0fff0fef0fef0cc00cc00000000000003000300030003
  | 1, 15 => 0xfff0fff0eee0eee0ccffccffccffccffffffff00eeeeee00ffffff44ffffff44cccccc88cccccc88ffff1111ffff1111ffff5550ffff5550000f000f555f555f
  | 2, 0 => 0xccccccffccccccfffff1fff1fff1fff1fff0fff0fff5fff5aa00aa00aa00aa00ffffccc0ffffccc0fff0fff0fffcfffcaaaa8800aaaa88000055005500550055
  | 2, 1 => 0x5555554455555544eeeeeeaaeeeeeeaaaaafaaaf00000000ffff0000ffff55550005000500050005aaffaaffaaffaaff00aa00aa00aa00aa00ff00ffccffccff
  | 2, 2 => 0xf000f000a000a111f111f111f111fffffffff00050005cccfcccfcccfcccfffffffeeffffffeeff00ff00aa00aa00000011ff000011ffcccfcccf00000000
  | 2, 3 => 0xffff4444ffff4444ffffff00ffffff55f5f0f5f0f5f0f5f0000000ff555555ffffff0055ffff0055ffffffff550055000000000055555555ff33ff3300000000
  | 2, 4 => 0xeeeceeeceeeceeecffffffffffffffaa000f000f050f050f00000000000000ffeecceecc00000000cc88cc88cc88cc880000000000ff00ffffffff00ffffee00
  | 2, 5 => 0xfefefefcfefefefcffffffff000c000c000000ff000055ffaa55aa55aa55aa55eeaaeeaaeeaaeeaaaaaaaabbaaaaaabbffffffff000a000a000000cc000000cc
  | 2, 6 => 0xaaa8aaa8aaa8aaa8ffffffff000000aa010f010f010f010faaafaaafaaafaaaf000a000a000a000a5555555555555500ccc0ccc000000000fffffffffff0fff0
  | 2, 7 => 0xff44ff44ff44ff442222222222222222fffffffffffcfffc4444444444444444ffffffffeeeeeeee000000ff000000aa33303330333033300000333f0000333f
  | 2, 8 => 0x550055005500550000ff00ff55ff55ffff00ff00ff55ff5500000000000f000ffefcfefcfefcfefcfffffffffffafffaff00ff00ee00ee00ff88ff88ff88ff88
  | 2, 9 => 0xfff8fff8fff8fff8ffffff88ffffff88ffffffffaaa0aaa0ffffffffaa00aa00aaaaaaaaaa00aa00ff11ff11ff11ff115550555055505550aaaaaaaaaaa0aaa0
  | 2, 10 => 0xff00ff00aa00aafffffffffaf0faf0ccc8ccc8ccc8ccc8fffefffefffefffe11ff11ff11ff11ff00ee00ee00ee00ee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x603c81c0d2030248180b2050248100720401080a0720300080a04201808802002
  | 3, 0, 0 => 0xf0740e60d0208cc44210818300e1a3100783e60a0b040c3c040e9870201430d810346190181cc18180398302e10300858206150a04cc060409184408103
  | 3, 0, 1 => 0x1908420603020c4c600d0218801a103070782061e080bcc42101718301a023168542862c01810c560302188054293140400e6030209cc060413189420243
  | 3, 0, 2 => 0x68f80e62b1e840c4a1f0a18a0561f31e0347262b08840c0621039830083b31d0340860d038e4c1a041c18dc20143018406c60c1a834c682108183066103
  | 3, 0, 3 => 0x310c2064710840c84040d18a020243020f83464614850c8a100a18f01a3e3220842060121840c081a1c99081a0732080c0e64010840c22210f9884203f3
  | 3, 0, 4 => 0x168802060625840c060403980c20243008340860d2681cc00030391301a0430512c2063402040c4a100399281a043108409264808050c7a210818a0421f3
  | 3, 0, 5 => 0x1443c1031407c2861b0681cc180d28191c20143050340e60426868c80040818f0060432413c2860a06810c602b0818849c103
  | 4, 0, 0 => 0x60ac3010400030081a32b0a04210426034421040f0f8200742a8301a0440608420544060f01a04421034201440c884a43f42080c20144168ac2039405078421041e078203940c8b4a61440c8ac7a524
  | 4, 0, 1 => 0x60b4203642c948285a40f1343e1440c914a41441e0787c10406810423940307842104168843e39410840b039410078a41042c94c2858400834421040c9104252406010ae1040c8ac061042107820074
  | 4, 0, 2 => 0x2c91c425f406184081040618042104068107c21420834083942c880545242c8a0be24406178421040c8a0a42440017442103060ac201a41417042104060b420074000a02014306034622142d87842104
  | 4, 0, 3 => 0x619c56104330301a0440c8f442524060784265400078c8103060340812400094561032c944c6524310a0a4144000a0081032103408214168a02014421084205842080c0821410934201a4008783e144
  | 4, 0, 4 => 0xc920a4144061b842104140842026400094421f3000803c103168a008104060783e14406164da524061b042104060640818420834083e4061ac3c1f4061a8421040c8a0426942c8b4d0144060641a074
  | 4, 0, 5 => 0x1884201240f084202341d0b442104158783e394168f8421040f084e81042507808104060ace61041688420384060780872416884207140d8783e14406034087042c8a0b86f42c920be14406064780d4
  | 4, 0, 6 => 0x61e0421040d884201a4260780810406084e61f4140ac4210406934201442c8a0a42442c8b4a25240000c2014300114421033b878421043b078421043a8301a044310803c52406064081a40c8c042104
  | 4, 0, 7 => 0x2c894a47b40c8a02014400878081040f1342007406078f45240f13420364129482826406034082640c8ac06524140aca426421078a4074061ac3c104060842079406078e407414084be264160a042104
  | 4, 0, 8 => 0xc878d0144400782014400834201441e0789a10412904201441281042104208782a1442c8b4405f4061fc421040c8b440524169f842104061f442104061f00810408884a42640603408274060783e364
  | 4, 0, 9 => 0x61ac1a104000340839341078421042c880a4584060b01a044060ac1a044060b4561f4060ac20584208444210440878201440c8a0081040f040483940618c202440507808104060acc6104168ac9a104
  | 4, 0, 10 => 0x62204210415878203840607820874060850c10442878421040f0843e39406810424d4168849a1f410934205840000c08213420ac3c104168ac981040620c421040c8a0be144018842026414104421f4
  | 4, 0, 11 => 0x34083e30d878200742107820244060782050406034083140c8a0428b4060b4e4104450782a1442c91cbe1440c91ca414405078200740d83420144158787c1040c8803c1042ca24a4244060843e584
  | 4, 0, 12 => 0x1600c4210406034088f40f148288e4060ad1a104061a8201441580c421041684028394129482014420834084d4001081a0430f0843e384140aca41040010406043062304210415834203940c9443c524
  | 4, 0, 13 => 0xc8792a1440618c4210415878209440f24c4210415878fc1040c8803c5f40ca48a41440f040289140c80c2014406078c8104060b4202442c918a414408884a4104061b0201441d078421f42ca40a4244
  | 4, 0, 14 => 0xc888425243b87820144420784210406040281a416930421042c948289740d83408214210b4201440c870a414406258421040f14c282641590406104060b4421f4180344210416810203940603420364
  | 4, 0, 15 => 0xf085361040c834083940009420143000a0561030f010202340603442074140c4425240619c1a044060acc2104061645a9a4000782a143168107c1041426442104158789a1f4008b4421040f08420984
  | 4, 1, 0 => 0x1884a426406184421f4060f01a214061e0081040c8a0429f42c894be2440c894a4244159303c1f4000444210314085162640c80c082144f0782014412970421040f0853a1040c8a0085242ca70a4144
  | 4, 1, 1 => 0x518301a0440f0842094406884203842ca88565240c834083e40f1f84210431094a41440615c42104508b44210450034421040009408103061041a07448084a4264060b01a5c4000a0421f30620c42524
  | 4, 1, 2 => 0x550a0565f4062a44210454120a4144310444252406084203b4450b4a41441d03442104060354e21406010421a40c90406044530782014452878a42443b078203642ca88a42440610408184520a042104
  | 4, 1, 3 => 0x6010e610400070421032cab8a41442c884a658400034084d30000006042060783e2440f08420ad4060ac3c1f45607842104558a0421040f13420244168a0421f4061e02007442878201440f07c28394
  | 4, 1, 4 => 0xac0610326078421f445078201442c8a15e6f4210783e144060643c9a44f0789e1441084034394008ac3c1042c8a0a47b40c884a42e4060780410426078202440f0849a1f4141482826406104081a4
  | 4, 1, 5 => 0xc8a056104060402858400878421f40c8782a14416934201440f084c81041609442104590301a044128ac421042cac0a424414104201442c894a4244158349a10458878a414414010421042cac056524
  | 4, 1, 6 => 0x5b878201445b07842104141040810425078421040d878202440c8444210421084201a4062d442104062d042104159301a1040f04028b3406078202440c894201440603408144060ac3c104060b43e144
  | 4, 1, 7 => 0x616442bc4062ec3c10406010205840307820244008b4201440c8a0421f40f2e842104030ac3c104062e4421040006c1a043060797010445078be144168109a104060d43c104550a05652410078a4264
  | 4, 1, 8 => 0x1d07808104061f0421040c8ac2252400030081830c844425f40f0400e39406034202440f0406c3940f01020384060b4d6104000301a07314148201440c894be1440c8a0565f4101043c1040684028394
  | 4, 1, 9 => 0x1686c2014406158e610414084a4be406034080740c834084d45e8b4421040006406043
  | 5, 0, 0 => 0x6064c2210829645a21629494182d109c020a0012884a4264620303c210828643c212687d4322d2930c28a5916884a49450606584520a2830321e321494c44c0f084a4a19159303c105061645a5f122830321e10b05580190f084beabf060ac3c105
  | 5, 0, 1 => 0x305a04082164a4142c0e54181e631484ca0c0c98c42525009883c2129286c3c520a0994b2282094848a000c8a0421040c8ac3c524a2864561e3f1494321e3f084beaa62c8b4a41450f170fc210828308221080694ec59169486ca190f14828915
  | 5, 0, 2 => 0x60652c21292864561e2697d4181e0805192a2d1094820395561645a21292964361e291ed4186b2087820a5916934a4245063215221292830c42d290514b22d2914c28a0c0f08420c75161085a212928b0841e2e149418190f1c820a591414828125
  | 5, 0, 3 => 0x2c86c425f2c2964366329091432421694828a0c0f0851610515878a4261cab2cb22d290514185929090b0a1e1097c4c3950f134a4100a28b03c21080e54b22b0d98ca4a0c15878a4be5060784252652a003c520a0994b2b41094872a2b0f08420395
  | 5, 0, 4 => 0x6078425266aac8180d108414361e0208420a190f04028395062a85a5f0a2801141e290510b22d26084bea191693042525060641a5c10a830322d109a54181e021484ca00400784210406330561e2fa8004a41108410b2484f14828a592930c28585
  | 5, 0, 5 => 0xc8ac981e2fa8303c214f89943c21269497ca5916930a4245002043c21082030321e69345580190f084d2a0c0c879a05250606454520a28645a28108414ee190f14828a59208f4425252c884a4cf1ca904361e08051418c80f08420a0c670b442525
  | 5, 0, 6 => 0x61645a5c37a830322b309494181e10841a8a190f14828d350c8a1322129283032611097d40259168aca4a0c0688420145060643c10122864821e298514025916884bea0c109cca4265060b44210132804322d109494321e1094930a002c92042524
  | 5, 0, 7 => 0x878a4100a2964544d290515542d14084a4a000c894a414400164502b2fa0001819068110181e108406ca0c160791e9f500064502b2921645a212935d5ac5916884a4a000c8a0425f4159043c101ca964502b4c9494185915984bead52c8b442525
  | 5, 0, 8 => 0x60ac3c100929644a2b2e149458420f08420a594f078be145061645ad92fa8643c04080e54329e0f14828a1912970425250c878429d2928b0741e108414842b0f08420a1906884a43952c92082520a2b60181e080514b24c10948b0a0c0f08420075
  | 5, 0, 9 => 0x6e164425f2c28303c3129051432420f04028a59159443c5252c9f042521ca964401e290494cc0c1587820a0c0f08420db5062643c100a2b68321e109494025910948b0a0c20884e6105518303c100a29645a21321494001b06884208000c84442524
  | 5, 0, 10 => 0x600643c21292831902b0f1494b22d1597186a1926078421050c8b450212fa831bc2d109494183c0f08420a0c35878a4105063203c212fa8643c5f0a0e54322d2e08586a0c2c8b4565252c9443c52122830820d080514821e1087c72a0c0f23ca4dd5
  | 5, 0, 11 => 0x2ca845a212fab7c3c21290e5400591694c2880c16884be265060b05a21082865422d109494182c0f17020a0c208782036506164b8b46929645a520a2cd4182d1588420a0c15878b81050f0849a100929645a281597d4b22d6314872a0c2c8b4a4245
  | 5, 0, 12 => 0x2c8b56e520a2804321e108415481914084a4a0c0f0843e1250096454520a29645a1b290914b228578aca4a0c0c8ac1a1050c87842524a28005a21080e50b2a1168aca4a0012884a4104060b456521328303c8b0a099418410f0400ea0c0c878be245
  | 5, 0, 13 => 0x1410442521328305a21293854b27e5a084a4a190f08516395518303c04082830322d080514361e2904028a0c0c87842e050c878083e082998181e1087d4182b0f1c020aa60c878a41452c8b4a41438a8003c4d080510ec190f1486ca0c0c8793e145
  | 5, 0, 14 => 0xf24c42521328303ca7108414185954884bea850c878a4145061643ce4292964b821619614b21b31884a4a0c718784252506165322a0a28303c04189494181954884a4a00060783e144000304218082018b22d1594943c5c1093420a5971078a4145
  | 5, 0, 15 => 0x61645abb292ab0321e109494181916885cea5910949cc5850caac5021292831ca1e290514001e1084122819068849a1050c8789a521228b0841e1097d4b2281097cb0a190f148a614506165522b2928b4424d2909940c591694848a000c80c42104
  | 5, 1, 0 => 0xc9083c5f0a2800841e02149018aa1694828a590f1485e125063303c52122831481e080514182d1590420a5950884a458506084a45813283190bb0f1494185975085d2ae82c8b44252515878a4101ca8643c21292b541859358a8a4a59558a056525
  | 5, 1, 1 => 0x43c100a2000841e10a7d018191681020a620f134a41450006438212920305a21293b14b22d10b0da2a0c0c8ac3c69500078084d0820303c04479494324c0f084bea6216884a4395758303c210828303c213807d4b22d10104a4a0c2caadd2145
  | 5, 1, 2 => 0x7842f1082030b273293c14b2410f1a028adc2c8b4425f5063bc5a520a2964502b291bd4aa0c0688420a0c2cb19dc52516904424d0828304273290415da0c1587820a00210b4421042c86c54520a2864981e290914b22d290d872a0c0f08420d15
  | 5, 1, 3 => 0x616442527a2830820d020855542d1097c72a0c16904421f50616552bb292965e62a109494184110840b0a0c2cbc84252506164c252122830561e080994021915878a4a0006084201a4060b4428f0828784252130e1418593e171a4a010c878425f5
  | 5, 1, 4 => 0x30d61e0820303c52080d94185916b64a4a1945078a41452c8b442527ba8643c2145a6d418593e94828a59158a8a43951d0784252132bd8b22d2905140059141484881915084a4395060643c72292bd4181e108414321e10934d2a0c0c8b4be145
  | 5, 1, 5 => 0x2c89456212fa8644a2b1094943c214d9484ca1e10934202652c8a0825f0a2830321e6c97d4181e10bec20a002c91c425240c8a082520a2831f42d109494005912b18a480c6f8b442525063e45a212fa831be1e2e3494185910949f0a593e1f842525
  | 5, 1, 6 => 0x6f878fc21292ac8181e02041418fc0f084bea5914149d21452c89456521229043c21080e1418191688516a0c0f0843e2652c8b49a5f0a2804c41e2905140000128842061916934a41450c87842642928b032251094943c214e9484ca5914084a4f05
  | 5, 1, 7 => 0xc8798c521ca830321e29091418597f884a4a1915878b8c352c91c82520a29645a28290914181e2e3484ca3a20878421050006c3c100a2030b25f0a1614181915878a4a0c0f3f842105063f43c2129283032520a1614181e080518ea410f0f842105
  | 5, 1, 8 => 0xc86c3c52122830561e2f89943c311094872a0c2c8a8a43650616456b429283032b510949400190f14c288990f08420395060b45652082830b2b41097d4181e0204028a0c0cad0425250c878a41459a86c3c5c10841458190f17186a0c0f08421005
  | 5, 1, 9 => 0x141044252082830582d4794941903168aca4a1e3f084a42652c944821e292800561e080e5032b70f14828a0c818b4425f5031645a21292ad8321e109494b30208884a4a4106884203952c86c3c5f122830c46b0f1494182b0f04048a0c16884a5015
  | 5, 1, 10 => 0x9645a5f0a2878428b130e54561e1093420a010c8b4a4145061658c732928303c217009945a212694820a0c2c8aca4cf50016490520a2000c4251094900c1915878a4a0c0f08516be50c87808521ca83032212933d4b2252941028a592694828585
  | 5, 1, 11 => 0x2c844425282283032bb0f1494c41b0f14828a0c1094820585061660c212928643c214f8e5400a60f0842082b0f134a42650637c3c21082800361e020410180d1084024a1e10934be26516078424d082818321e290914b2b410934a4a0c2cc1442525
  | 5, 1, 12 => 0x640c42522c2800180d080510001e1087c728190f134201450616454218029643c520a421418190f084d2a750607842105060b03c210fa8645a21080e54181915879cea6606034421050003042730820303d07108414182b0f0843ea800607842105
  | 5, 1, 13 => 0x2c8a0425284a8ac981e108414321e10b0da2a0c2c8b4d65f5060643c1f0a2988561e290e5418191086020a0c0c8b4d65252c8a0425237abb4181e108414b22020878bea5920a48a41450c880821e2929043c7e108414b221269499ea594c8a842395
  | 5, 1, 14 => 0x159043c4d0829655621748e540042158782081e1094820385550b442521ca8643c041f1494564c0f1484ca0006078200745207842101ca804b2520a1614321e290d872a0c15878a4ec5060784210132800181e080d90b22863084a4a0c0c8ac1a525
  | 5, 1, 15 => 0x64305a21292830561e478414182d109cc20a0c0f09c421052caf45a212fa830b22b3e14957e0c0f04028a0c2c885d30b50caf45a21292b60182d108414b2410e14828a0c2c9f0425f5060344270082830c22129099418193e084a4a0c0f08614105
  | 5, 2, 0 => 0x7b0643c520a29645a1b2f8514320d10934a4a0c31084e6525063e45a21292830b2563997d4322d0d94828a0c160791e10506064ac732928303d0e108414182b208783ea0014084a4264001645a642920e83c21290414181e53884a4a5910c34a4585
  | 5, 2, 1 => 0x2c884a45869a8303c5c18b494b31010948b0a0c6f878425f5060643c2187a878428b4d8994185935948b0a010c87820145060b53221082a8c182d10841418190f364a4a0c0f010200751d0643c214fa8643c0426841418593598ca4a0c0c8b58c525
  | 5, 2, 2 => 0x606442100d2830c41e290d94181e1094a22a59168acbe39520878424d0fa8645a2b290e5400420f0843e8592088842525063f03c21292800182d158410564c2087820a1916884be3952c9f0424d292831be2b0f1494b2251094848a0c168c442525
  | 5, 2, 3 => 0x60b4428b132878fc31109494002820884208192b0a0425250f14828261ca830b29910b3d4b22a1094870a595e884a45852c8b58c4d292830322b0f22d4181e10a3c3ea0c0f14828be5060645a04292800b22d10149018413088420a190f134be145
  | 5, 2, 4 => 0x2c86c3c521228005a2126841018410f1c820a0c0c8b4429f506064d61e0828303c21080914185963148b0a592e2d042c35060b03c21082b7c3c2126949419120f08420a590d94828585168a04252132830b2b4109494183c0f01020a592b0a0425f5
  | 5, 2, 5 => 0x2c884be581ca80032251084100c190f084a4a1910948b0395000301a0410a0643c2126a2d4000c168843e80006084205840f14986141328b0361e10841418598a148a8a0c068842026506078a424132832261e108414561b0f08420a000f0c442c34
  | 5, 2, 6 => 0x2087820141ca8303267108414321b0f04028a0c0ca641a2150f01042101cac54b22d109494b2252905024a0c310b45652500078421059a2d83c2129099418e516884a4a0c160791e5f52c8aca4581ca96450212f8494182b0f14a02a5912904a4245
  | 5, 2, 7 => 0x60786221082864505c109494b2111094824a772c8b4425252c8aca4c32c29d8b22d10949400b70f084208191094986585158789a52082800322829051002190f17c28a0c520b442105061645a5f1b2830b221294594b6190f084a4a0c0c8b4a4365
  | 5, 2, 8 => 0x637cf821292800741e108410181e109a44ca0c558b44210506064562a292830b22d359494182d10840b0a000f0f8421040607820140929083c520a0994322b0f04072a0c550b4565f5310b4424d292830b2212945d4001e108407080c2087820245
  | 5, 2, 9 => 0x542783c520a2b70b2520a1614564c0f14820a0c1583442105550a082212fa830326b0f17d6345916884beab2060b44210500030820d0220303c21084654b3180f14848a002c91ca4144330303c100a29645a4d290d94186210948b0a4c0f084a4265
  | 5, 2, 10 => 0x607842528e28043c21290994000d1084072859168a0be1450f0107c21082aa85a212697d4b27c2e08586a19168a0a41450c90842522c2830c22129041418c80f14828a410f01020395060b01a21082830b27c109494191b16884a4a0c0c98042525
  | 5, 2, 11 => 0xc878421f1ca965422d290514191e0f084a4a0c55084be585060b4a414132830b22d6314940059128acbe859158a89a525000a04252082000322515949018198e884bea000c894425f40c8a8424d2928303221398414182d1084028a0c0f17020145
  | 5, 2, 12 => 0x60643c101b2a8c182b0f0414b22d2394828a0c2c8b4a47b56f878b82161a930821e108414181e0204024a620f084a43850637c3c21292831982a109494321b0f17c28a422087820145060641a100a2800321e321491b00c1587820a420f01042105
  | 5, 2, 13 => 0xc8ac3c5f1ca832401e109494185916abcdea0c159041a10506064d821292830b2a9290514002d0d884208591694848395060ac3c31292830321e10a2d4181e18884bea0c0c878200750647c5a212fa83056990f0414181935084a4a660607808105
  | 5, 2, 14 => 0xf17042c31328b45021290414182d2084028a190f3189a52506064dc21292864502129099418592087934a410f0107c105060b40821082878a4100a0e54001910078a48000f1f8421042c8ac982a292830581e189494b22829050b0a012087842105
  | 5, 2, 15 => 0x60643c690a29645a212f9c5418191e07820a5916a1056525001081a21082031981e631494181e2904048a5912abc565250f0c4424d2928008203108410182b0f22c4ca5916949862452c8b58d23292a643c21268414181e10c8820a0c0f08421215
  | 5, 3, 0 => 0x616456732fa8301a2147841418591094a4aa0c0c8ace65252c8b4425f1c2830322d1584143c21292f872a1916884a4385061645a5243a83032213997d4181e1084248a00158789a1040607820121b28303c04380415460c0f0843ea41068849a105
  | 5, 3, 1 => 0x63943c212fa878424d458995965916884a4a0c2c8b4a43651d0645a21292ca4b221291614181e8394a50a0c2c8ad322a56e1645a520a2800182b0f07d01859939cca4b2606078421050c878084d2928303c2108325418194c8a842a59168aca4385
  | 5, 3, 2 => 0x60784210942831482b0f0414008a0f084a480c0c878432a50c8b4424d08296454520a0e5418191094834a0c2c9858c525060b48204082830321e2f8d9418af1587820a190f0849a9f5530303c21082864504110841418e515878a4a0c0f04028265
  | 5, 3, 3 => 0x30c2210821083c52080514181910840b0a594c8a8424d500078424d0fa0003245109490005914318a480c2caac56e950607842e71329dc321e10949418aa168aca4a760c87842525000ac981e0821656e2129161458420f0853ea0c0caac42e95
  | 5, 3, 4 => 0x50210819303c21290414181935878a4b1a2c8b442525310ac3c4d2928303221291e54b22893884a4a2c0c8a04252506164545212296442522c0e14181e9588420a59140ac425f5060641a0410a864502b1094941819168843ea750607808105
  | 5, 3, 5 => 0x2caac424d74a8303c04080995640c1587820aaa168849a5258d0643c212fa800181e390410180d109484caa40f0849a105451043c520a28643c4d290d94181916971a4a59140aca42450616456523cab68b22d1097d5542820884a4a0c2c878432c5
  | 5, 3, 6 => 0xc8b4fc212928643c21080e14182d2904028a002c894a424406164fa212fa830327d10949418aa10948b0a1e1084024395060645a2b2fa830b22d321494021e1094820a590f14c28125060663a212928303c21294b54841e10949baabf060b442105
  | 5, 3, 7 => 0xc8a082212facc0182d108414b22d1594928a0c0f17c28265060b03c100a28325e0d108414321e1f08420a62159303c5252c8b4567e292830b2b42905165c5910948b0a0c0c9fc425252c8b4fc212fa830561e080514181e0209c20a0c2c9f456525
  | 5, 3, 8 => 0xc8b4424d2fa830b25c69161500190f14828a0c2c8aa56215060643c523da9645052820514181e18884a4a5912904be1450c89482520a28005a28108410191f16884a4a59140ac825f506064820d022830c46110949474190f08420a000f04028394
  | 5, 3, 9 => 0x6064c6521228b44252130e54000c0f040489292c8b44252506164a41467a8305a21292f9418191598ca4a59168ac9a5f52c93054212928645a2b269495640c0f0843ea00310a0425240f170622161a878b821080e5418670688420a5916886625f5
  | 5, 3, 10 => 0x63305a2b2929645641089494005916884a68001586c3c1040f134a414132830b22b2f961418190f08664a0c660b4425f52c90422212fa830322b291614181957878dea192084442525408643c520a28641a21080e54321e2909072a0c0c884be585
  | 5, 3, 11 => 0xc878a4c31228643cc6919494185916b49a2a0c1607808105061645ad0292830b2219a4cd4ee591694828a5910b14a4585060b01a21292830561e020414000006034086593f084a4585009645421292830321e738514181e1087c28a1914084a4105
  | 5, 3, 12 => 0x2c8a042529ba9645a4129851418190694828a59159047a525428643c21292cd83c21290994841e02084a4a5910934be5852c8b442524c29883c520a0e54322126948b0a0c2c884a53550ca10561e2929645a2b2617d4322d15930a4a000f01020394
  | 5, 3, 13 => 0x208789a100a28643c7e10841418cc10948b0a5920884a43f50006c3c210fa000841e08051018af0f08420a1e020849a1050c8ac3c521c28b48221080e54321e1097c70a591694828d35061585a21082830321e2921d4b22b26948b0a0c2c9cca4245
  | 5, 3, 14 => 0x2c8b53c520a2830b2ee109494021e290504ca5914084a5335061043c1f0a283082210c0415460c0688420a190f084d239521078b821082830321e2901d4004c0f0842080c2c9f0a41456a9645a212fa8e8321e1097d418190f1486ca0c31078a4245
  | 5, 3, 15 => 0x2c8a04252122800021e108410cc0c1688420a012c8b4a539506164f8c6292964564c291614000c158342080c0f08420dd5060780831082864561e26841432420f14848a0c1688420125550b450212fa86482031084165c5916884a4a0c16884a5385
  | 5, 4, 0 => 0x63205a212929645a5f0a0e54322d2905072b1a0c87842525000305a100a2030322b0f07d4b22815948bea000f0107c104060a84252132831de2d109494b2200f14a08a0c6f878a41450c8a042522fa96556a110ba543c210809872ada2c8b442525
  | 5, 4, 1 => 0x6064d8520a2bd8b22d109494000d109342080c6f8798c525060643c8b0a2800000310840e760c0f08420a0c35878a426520878084d082800841e020410181e1094a74a0c169704210506064d4520a29644ac610949418191e078a4ada0c878425f5
  | 5, 4, 2 => 0x60645a521228303c0447841402410f04028a0c6f0b4425f5
  | 6, 0, 0 => 0x2c8b5322126949818591688644526061645a21294858005914104425f5060643c212fcf1800191410442525060645a21293498b22d140ac42526061644273291618000c0f148282656c030b221291618185915904c25262c9043c520a34d8b2284c904425260616482611097d818192098442526
  | 6, 0, 1 => 0x9e830b22d10949818594c884a4586001645a2b26949418591694824366001645a212697d40019168849a5250616457120f149800590d8798c525060643c2129091802590f14a0814606166241e1097d8005912904a414506078b8212909981819890784252600164502b2094941859168aca4d26
  | 6, 0, 2 => 0x31982d10949400592084442525061645a2129325800000d8784210400030b2212f9614000c0c884a458559030c41e10949858190d87842526061043c21080498b22b0d878425f62c9053c1e290518005914084a4e950644c321e109498b22520970425260c8ac361e109498181915878a45f6
  | 6, 0, 3 => 0x6164d61e294118b22d2097042c360c9043c520a0e5818620f084a414600030821e0805154c0c2c8b442526000303c0410841400190f084a4b35063bc821e1094981859169f4425266c030321e10841818594c87a081462c8ac361e290918cc0c208784210600030b22b291614181e109c0a4266
  | 6, 0, 4 => 0x61667e1e1097d8005910934a458506164f8271094980059168ac98525061645a21294f9818194c87842106000656e1e10949418410f1704210651830321e108418b22d14104425f606290322d109498321e10934a45f606164425269161818c82087842526061645aaf159498b2410f17c28396
  | 6, 0, 5 => 0x400303c2129099832410f149861460616577120f1498b2410f084a49462c9585a21290e58185916cac42526061645b40109498000c0c8ac3c105000643c21290e14185920878be246001644a212941141819208344210606064821e290918182d20884a426606378821e1097d818190f0c442526
  | 6, 0, 6 => 0x6165562d15949818190f084a519633030321e290518003a0c878425252c86c3c528205181859558b4425f6061645a2b2916194c5920878a414606065562d109498185916884be586061643c521b425818410f084e0106061643c5f0a0498181916884a4586060643c520a0498181e83884a4266
  | 6, 0, 7 => 0x6188821e290518b2410f148a614616108821e10949800190f0849a1052c9585a212930d8000c2087808105061655241109499640c2c8b456526060643c2145899818df0f09c4252659030b22d1097d818190f084be69606166821e10949800590f190a412559030322d10949800620d87842525
  | 6, 0, 8 => 0x61645a2b290518b21e26948281262c8ac3c52820e58b21e2e09c42c36061645a212f8519b00c6407842526208784252080e5958592087842526060645a2129051818190f170a41460c8784252820e58b2ab1410442526061643c27109498b2410f134a42462c8b44252090e5800000603442104
  | 6, 0, 9 => 0x62a8821e2f8519460c0c878425f62c930821e1097d8324c208784252600030321e2e3494185955884a458606064821e109a581859168aca46f606065ca1e109498005916948283950c908821e290519b00c0c8ac3c5262caac5a21269498000c0c878421f56c030321e1097d8b22d10934a4586
  | 6, 0, 10 => 0x645a1b109494cc0c0f084a4106061644273294118000c2c8b4a42452c930821e290918181e2e0c4425260606456990f149800bf060784210506290321e10841800592087042525a1030b22d10949818194c878425f659030b221291619460c0c8ac3c526060784252080498b22d2e084a4396
  | 6, 0, 11 => 0x60645a412905181859a18a8425262c87842742904980259159043c526000643c7e109494000c0f148201450616442520a1619b00c2caa442526060643c21294f18025920878425f6001645a2b0d949418410f0842026600864821e10949800591694986145001645a1b1097d4000c0c8ac3c5f5
  | 6, 0, 12 => 0x61668a1e109498182b0f084a426659030321e10841818590f14a08366009643c520a0498181915878a4d26061645a2129511832990f0849a526061645a21293c1818190f08644526060643c21294858b24115084a4396061644334291618b22d14084a45f6061645a412f8518b21e1094a12396
  | 6, 0, 13 => 0x60643c2129325818190f084201463b1643c21290498001e109484c3952c8945641109498181e109c0a410606164821e6c97d8182c0f084a4266061643c5f090d9818190f084a524600064561e26949418190f14824366061645a52748518b21b0f084a4246000643c212697d418590f084a5466
  | 6, 0, 14 => 0x784252618994000c2c8a8a4145060655e2b0f149832410f17042c360616456410f14981859209482858606164d61e2904994c0c0c8784252633030b22a10949818190f1482826600031982b0f1494b22d20934a4146061645aaf10949800590d884a458506164542129049a4c0c0c87842526
  | 6, 0, 15 => 0x61645a2b294118b2410f14828b36060ac821e1084180019159303c525060b4822129041818190f084a528606290322b0f1498b2410f318a439606164821e290918181916884a5046061643c2185425818590f086090062c8789a52090d98b22b20878b8c3606290321e1097d818de2087842526
  | 6, 1, 0 => 0x30b22b309494b2410d878a4246001043c21080e5418190f4ac4252606066801e10949800190d87842105060ac821e290998000c0c984425250616482b5109498005920878a6145061043c212f8998182c2087842106001644a2129049400012c8b4425252ca643c21820e58185920ad042526
  | 6, 1, 1 => 0x2c8b4424d294118b2ab508b44252659030321e1097d8185920884a4cf69d830b22d10949948190f0849a5262caac5a1b1094981819208782014606164542138149818590f318a412600000b22815949018190f010421062c86c3c520a049800000c8a042524060643c21291a5819031690442526
  | 6, 1, 2 => 0x2c8ac3c52090e5818595d9043c526061645a219a149818192087842e76061644252821618b21e1097c243960c8784252090e58821e10934a4266000303c210804940c5920878a4246001083c21290994181e1094820266001653c1e290514025916904a414659030322b0f14980c59159043c526
  | 6, 1, 3 => 0x98030b22d1097d818aa20878a414600000181e080510b22d142644252698030322d10949800dc2c884a4585060b0321e290518185916b1842526061645a21294258181915878a4146061645a522f8518b22d2e1f84252606078428f29099800660607842105060643c212f8518185916884a46f6
  | 6, 1, 4 => 0x61643cc638149818410f084a4ec62c9043c2161b458321e2e084a4396061645a6b2094980059168a05652506064820d109498000c0f17042105311043c21290e580059168a0425f5000645a28109494000c640784252598030b22d15949800591697042c3506064561e291bd800190f14828395
  | 6, 1, 5 => 0x6164827c10949800591586c3c5f5000303c2138041400191586c3c525000643c5261851400190d878425f5063bc821e290518b21e1094a0838600108821e108414000c0c8344210500030321e2909141859109cca4126000305a21290994b22d15884a4396061645a520a325818192087808106
  | 6, 1, 6 => 0x181e020410000c2caa442525060ac3c212904181859169058c5267b164821e29051a600c2c884a45862c8b4821b290518cc0c310784252606164ac41399498185916948293e62c8b456212930d8181920878be146551043c212f8e5818620f084a4126061043c2147841818590f1490e126
  | 6, 1, 7 => 0x6164ac2d1097d8182c0c878429f6000305a4110841418192b0b442526063e8821e109498001e109482039551830321e10b9d818df20878425265f830321e108418000c31078a41450607842522f8998002c2107842525061645a9910c118182c0f084a4106001645021291614185920879b2526
  | 6, 1, 8 => 0x2c8b44252748e5832420f1704252600064981e10949418590f3f8a436600030321e109a54185916884a436606064821e10a2d8b2410f134be1460c9043c4d290518001921078a4145060643c52080518181957878425262c8b45641290e58b22d20884be3960c8b48221290e5818aa0f084be126
  | 6, 1, 9 => 0x4321e109494cc0c0c8b442526060ac821e290418181915878a5046060643c2129375800dc2c8b442525061645a2b290498b256168849a526061645a212f8498b2af1586c3c526060645a21290498185916884bf476061643c2729051818620f084e05262c9585041109499b00c2c8b4a4146
  | 6, 1, 10 => 0x1645421290e54000c2c8b4be14503164821e109498000c0c8b4a41452c90442522c0e5818592b084a4586061643c64290498cc0c2c8b45652606164562a10949818590f3184e526061645a99290518321e109484c396060784252134a18b2ab168a04252633030b22d1097d8000c0f08420265
  | 6, 1, 11 => 0x2c8ac3c4d294118021920878a4146061645a41290d98821e10934a4106061645a212fd25800420f084a41050c878424d294118185935878a4246061645a2b2e1498b22d10934a41269d830321e109498185916884a5486061645a5c1097d818191697042526061885a41109498182c208791e526
  | 6, 1, 12 => 0x62a85a411097d81859168ace052633030b221291619b00c0f084a4266060643c522f8518321e2e1f842526001645a4d290514185916884e05f6063303c21294118181916884e052606166241e290518181e10a3ca4106001644a2b109494b241109498658606166941e109498025920878be146
  | 6, 1, 13 => 0x6164d6410f17d8000c16884a410506164b8212916181819359043c526062643c2129099818190f084a4c76518303c21290998185916884a54b6000643c5c10b0d4000c2c94828585061645641151498b22d2e0849a52606164561e2942581819208a842526060643cc610949832410f08420396
  | 6, 1, 14 => 0x3c21080e5018190f010425262c8b45041290518000c15878a426506164c221294118b21e1094824386160643c21290e58000c0f084be26500030581e10841418190f084201260c8ac3c21290e58b22d10948be396060643c520a3258000c2cad0425252c8ac981e294118000c1587842105
  | 6, 1, 15 => 0x6c030821e1084180059128ac8252500200321e1094941859109c0a4586001645021294114185920c74425f6001644a411097d4b241150849a526a6030b22d1094980019129044252500032062d109494cc0c0c878421062c878424d29425818190f08516526551043c21290e5800590d878a4245
  | 6, 2, 0 => 0x61645a2129345818190f1704210600004b22d2905141819208798c526160643c212930d8b2410d878be1460c904361e290518185916ba842526060643c520a4f98322b0f084a4c3600030b2212933d4181e10949a426600164821e3214969a0c2c8b44252600030321e080514190c2087842526
  | 6, 2, 1 => 0x60643c21293518185916ad042526061043c31109498194e0c8784252600030321e10b9d4185915a643d046060645a212909981899208784210606065321e10c1181859558b4a414600078424d29099418aa0f084a412676830b22d159499460c2087842106061645a520a161800810c87842525
  | 6, 2, 2 => 0x61643c5c69049800620f084a4395061645a212951d818192087808526060643c21290d980059101043c5252c878a5040a0e58b22b20878be3967a830b22d109498322b20878a4396060643c213804181862158784252606164826c109498b2561686c425260003056410f041432410f084be396
  | 6, 2, 3 => 0x6064821e10a7d818190f084be12616064841e10949818190f084bf47600030321e02041418a40f084a4266001645a212934d4b2990f0849b046160e8321e10949832421587842526061043c21458998000c2c8b4d65256c030321e290518000c0c834425252c9043cc62694981859209b842526
  | 6, 2, 4 => 0x33030322b0f149818194c878a414600030b27c109494185920884e65f6061669e2d109498181920884e652633030321e1097d81819169044210651830321e290518185915878be1260616442522c1518321e109482039606064561e29049800410f0849a10500000841e10841018590f14a08246
  | 6, 2, 5 => 0x6394821e1094997e0c0c87842526061645a212952594c590f14828126001645a1b290514ec590f1482436600030b256399494185916bf84252600030321e2f851418594c904542162c8784e21290e58000c20878421f5060784252132f98000c0f0851e1052c8b48221290e18b21e3f084a4126
  | 6, 2, 6 => 0x2c8ac3c4d290498b22d4c884a439600031be1e109494181920878a4366061645a2b1097d8b21e10934be126060645a2b109498b22d0d9704252606064561e2e1498321e10934a4126061645a2129401818190f170425f6590303c212909981862159043c526061644273293a58000c2c8b58c525
  | 6, 2, 7 => 0x607842520a0998ee592087842526060643c21080998005916884be395061645a2b290918001916884a43956e030b22129161818590f084a550606165564110ba5818aa169044252600000182d108410185916c9c42526060b0322d10949818a42087842106060b0321e2e1498185920878be366
  | 6, 2, 8 => 0xc878b821269498b21b0f318425262c9303c21294118185916884a539606166a42d10949818aa159043c5f6311043c2126949818590f4ac4304600030321e10a2d4185915878e05f606064561e38149800190f134a4145060643c213817d818590f084a5516001645a2b290e5418cc0f084a4126
  | 6, 2, 9 => 0x61645621291618321e10948be39600298b22d109496345920878425f62c8ac981e29049800190f084a4915001645a2b2930d5640c20878421060616442522c4cd8185916904b8d2606164ac2d399498001916884a4c352c8b45621269499460c0f084a410600164ac28109494185920884a4796
  | 6, 2, 10 => 0x61645a5282051818410f084201460016442522c0e5418593e90442526551043c212697d81859168ac825f606290321e290518001b0f084a4265060645a2b209498185930884a4126060645a411097d802590f084a504606164831d109498191b20878425266c031ca1e109498000c15878a4105
  | 6, 2, 11 => 0x78424d29041400800f084a4265061645a21a99498b22d1593042526061645a2b293a58185916884a454606166282129161818410f14828266060645a21293a59da0c2c8b44252606078428b290999d60c0c8784252600030c42d109494000c160791e525001645021290496980c0c87842526
  | 6, 2, 12 => 0x60643c212f899818591688614526060b0321e108418b22d159049a5262c8b482212697d818191587842106001644252619614322d208849a52606164821e291ed9da0c0c8ac3c52600064842d109494181916884a41062c9585a2810949818190f084a4d1600004321e290514000c2c8b4a4365
  | 6, 2, 13 => 0x61655e410f1bd8000c0c8a842525063305a4110949800410d878421052c9043c52120e58185920884be58606164826329091818591689c4252606064822129161818590f1704ed26000643c21080e54000c550b4425f506064561e2909981819168851e5260647c821e1097d8185915904c6526
  | 6, 2, 14 => 0x6164561e290498000c0c9ac3c5256c030b27d109498185910949d2586061645a21294dd9b80c2c8b442526061043c0410841818190f084a54762caac5a21290e58b22d10948b03962c878a414090e58000c2c8ac545252c8b4424d293a58b21e10990a41267a830321e109498185915904a4586
  | 6, 2, 15 => 0x3225109490b22d10949865862c904424d291618b21e2930c28126001645a28290514b284159043c5262c8b4564c20949818590f14824246060784252820998321e10934a42662c9043c52618918b2410f31a4652698030b22d29051818190f085f65262c878fc27109498185916884a50b6
  | 6, 3, 0 => 0x30321e6314947419208784252600064361e290515640c0f084a4106061645a212fcf1818190f3f842526060643c520a31d8b22b20878a43862c8b4505c109498185916884a533600360181e10841400002c894565242c9043c212f8e181819159043c1060c9043c21290e180059150849a525
  | 6, 3, 1 => 0x60b0321e1097d8b22d1586c425262c8ac361e2e14981859168aca45f60ca643c21290e5818592e2d04252606064561e1097d8000c4c878421052c8797421290498321b0f17042526060645a212917d818c88907842526060643c2129401800a30607842105061645a21290918185916c4842526
  | 6, 3, 2 => 0x2c8a082212917d9d0590f084a4126060643c2147841818590f1c0a424600064561e290e5418aa159043c52600000182b0f0410185916c5042526000643c212f8e54181915878a424600030820d108416a80c2c8a8425260c9043c21268418181e1094820146000303c3110949400192107842105
  | 6, 3, 3 => 0x64561e2930d458190f0849a52606064821e2e3498b2565e8b4425260c8ac3c21269498b22d10934a45f66d164821e1097d8000c0f085162652c8b482520a0e5a3459208784252606164ac2d290518b24c0f084a4126061645a9910ba58000c0c87808525001645a21292cd4181920878421f6
  | 6, 3, 4 => 0x303221399494000c0c8b442105060643d0710949802590f084a412640030321e109498001b0f084a410559030b22a109498185910948be58606164826c2905197e0c208784210606165531210949800a60c87842525551043c21269498005916884a4715000003c21268410000c0c878429f5
  | 6, 3, 5 => 0x76830321e109498185915084a414600031ca1e109494b2410f1f8425f60c9043c7e10949818410f14820146060643c52820518000c2ca6454215061645a520a0498000006078421f42c8b482526185181819159043c5f60616482c2290518005916884a4385061645a41290918b21e290486c396
  | 6, 3, 6 => 0x6064561e290418b22d1094a083960c9043c212697d8000c2caac42e9500064841e1097d4000c550b442525520643c21290e58000c520784210500030321e290d9418592098c425260c8ac981e109498b22b20878a494600030c42b0f1494b22b20878fc526061645a21294658cc0c2c8b4a4146
  | 6, 3, 7 => 0x61643c271097d81819158791e526060645a2139949818190f09c425266c030b22d1097d8821e109484c3966c030322d109498b21e2694a08146060643c214797d818593e17042526061648296109498b22b208789a5f6060643c21851498322b208789a526061645a5c2905180019210ac3c525
  | 6, 3, 8 => 0x61643c520a4258181916a6442526002c8181e108415460c0c8b44252600030b22d2e3494b21e2e0858612600164362a10949418cc159043c526060b0321e4794981859168ace6526060643d0e10949818cc20878425f606164561e139499b00c2c8b456526061645a213997d800620f0849a525
  | 6, 3, 9 => 0x2c9043c2129261818591694829396330303c21290998b21e138849a52600030b22d1597d4b22b261043c5f600030322d159494322b261043c52600030322d1097d4185920879a4d16061645a2b4c94981859208a8a41463b964821e29051818df0f17042526061645a991097d8321e10934a4106
  | 6, 3, 10 => 0x594f07842525061645a21294f1818590f084a5556000303c210805141859558b442e9600030b27d10949402591690442526
  | 7, 0, 0 => 0x6c030b22b20878a4ed806164821e1097ddb00c0c9043c21293830b22d20884a414706164821e2e14828e59208784252820e5c00000c87842521ca80018aa208784252600000000c0f08420800060b0321e109498000c0c8ac3c21293000185916884a45f659030b22d20884a4e0c2c9043c2129465ccc0c2c9043c520a3830b2ab1690442527
  | 7, 0, 1 => 0x6064821e10949a4e0000030c41e109494000c2c878a5040a30001859159043c5f6001645a410d884a4c000606456410f1498000c0c9043c212fb19818590f084a504706164569920878a4e0c2ca64821e1097dc18194c9043c21293830b21e1094a081275183032410f084a4e0006164821e2e349800000c878425261a830b21e1094824367
  | 7, 0, 2 => 0x3198410f084a4c0c2c9043c2129325c000c2c8b4427329300018590f09c4252600360185916884a4c00060643c2147949818590f084e052823800b22b208789a52606164821e290486ce002c9043c212697d8001920878424d2930000019210784252500030321e1094820c0c2c8ac821e29349cb29920878424d293830b2410f084a5217
  | 7, 0, 3 => 0x59030b2410f084beeb206064821e10949c000c2cc483c21293000185916884a4d2606164821e95884a4e0c2cd00821e10949c000c2c904c221293000000c2c8b45652500164564c20878a4c0000030b22d1097d41859169044252823800000c0c8b4425250629032410f084a4e0c2cabc56410f149c000c2c8b5322129329818592087842527
  | 7, 0, 4 => 0x18190f08420a66061643c2129049cb2410f17042521cb800b22d14104425260616456410f148dee002c9043c520a0e5a600c2c8b48221293830b22b20878a414706164821e1097c28e0c0c9043c2129051c00000616442522c2964821e109482439700164561b0f084a4cb20616456410f149c000c0c87842522fb0000059168849a525
  | 7, 0, 5 => 0x6164ac2d20884a4e0c2c878427029049c000c2c8b442520a3000b21e1094a0839606164561e1094a08e0c2c879fc2129049c00b2061645a21293030b21e2e084a412700030b2ab16884a4c00061645a21291618005915904361e29300018590f1482812600164821e2930c28c002c904361e1097d800192086c3c21293000185920878a4246
  | 7, 0, 6 => 0x61645a412e084a4e00060643c21293498000c2c8b482520a30000259208784252633030b22d20884a4e0c2c8ac821e29411c00a62c878425209300000591686c4252500000181915878a4a0000030321e1097d41819208784252823830b22d20884a41270003032990f084a4c0051830321e1094981859579043c21293801b00c0c87842526
  | 7, 0, 7 => 0x61643c5c13884a4e00061043c21290998b22b2087842521cb830b2410f14828c9700030b22d1094a08c0006290321e109498005920878b82161b030b2410f3184252706164821e2917c28e5920878b87e10949c1859169044270293830b21e10c28a412700030b21e290486cc5920878424d29411c00000c878424d292cec18592087842527
  | 7, 0, 8 => 0x321b0f084a4a0c2c8ac821e29049c185920878425f09383032410f084a412706164821e1097e8eed806164821e29051c00590f084a4c30930000059168a042525004c0185916884a4c00060643c2129051800590f084a4121cb030b299208784304706164561e1094824e0c2c9043c520a4f9cb22b20878425261b801640c0c87842526
  | 7, 0, 9 => 0x6164821e109c0bee0c0c9043c2138149c00591690442521cb00018592b0b442526061645a2b20884a4e0c2c8ac821e2e149cb2410f0849a52093830b2410f170425f706064821e2e084a4e0006164821e2f8518000c0c9043c520a31981859159043c5270616532410f14828e6606164821e1097dc00002c8ac361e29299818192087842527
  | 7, 0, 10 => 0x1643c212694a08c0c2c87842522f849c000c2c8b4b821293030b22d20884a4e97a6030b2410f084a4e0000030b22d2905140066061645a21293164821e10948be39700030b22b0f14a08c00061043c21290418000c0c8784252823000185916884a4126001645a411094986c5920878b82126949c1859159043c70293800b2410f134a4146
  | 7, 0, 11 => 0x30b2410f318a4c002c904361e290518185920879fc21293ac818590f084a504700000b22520884a4a00000303c21290994000c2c9ac821e29329818590f084a412706164821e1094a8eef506164821e10949c000c2c9045421293000185916884e052606064821e109484ceed0616456410f149c185920878425268b800025920878a4146
  | 7, 0, 12 => 0x6165321e1094824e002c8ac821e290e58005920878425f1cb030b22b20878a424700064821e1094872cd8061643c2129049c0000061043c21082830b21e1094a08147060b032410f084a4e594c9043c21290e5c1859159043c212fb830322b20878425272c904361e2e084a4e0c2c8b482212917dc000c2ca643c21823030b2410f084a5007
  | 7, 0, 13 => 0x1643c212694824c00060643c5c109499da0c2c9043c2129380018622087842526061643c212934824e0c2c9043c5282051c0000060643c520a2800cc0c0c8784252600164361e1094a08c0053164821e109498000c2c8ac3c52093000b22b20878a4c3600030b21e1097c24c00060643c21290498001920878425261b16456410f0849a527
  | 7, 0, 14 => 0x61645a9920884a4e00001645a212930d41859169044273293830b2410f09c425270003154410f084bec0006164561e381499b00c2c8b4822129383032410f0851e52700030321e109c0a4c0c2c9043c2185149c00002c8b442521ca8003242208784252606064821e1094820e0006164821e290d98000c2c8b45621293164564c2087842527
  | 7, 0, 15 => 0x2c8ac821b0f084a4e0c2c87842520a049c1859159043c522fb80018190f084a426606064821e10948bee002c8b482212694981859208784252123830b241890784252706164821e1097e78e0c2c8b4822129349d640c2c8784252093800185916884a4e9600030b22d15904a4c00061645a411097d8000c0c8b48221293000000c0f084a4105
  | 7, 1, 0 => 0xc2c8b4822129161c185920878a414093800b2410f084a43866c030b3120f084a4e0006064821e10841800590d8784252093164821e10934a45f700164821e1094966c0c2c878425209425c0000061645421292800185920884a4586
  | 8, 0, 0 => 0x6164821e1094824e0c2c9043c2129411c0000060643c21292800b2410d8784252606164821e1094828eb206164821e10949c0000061645a21292800b2410f0849a52606164821e10949a4e000616456410f1498000c2c9043c212fb000181920878425260616532410f084a4ed806164821e10949c18592087842522fb80018591690442526
  | 8, 0, 1 => 0x18590f084a412600164821e1094986c002c9043c21290e581859159043c2129380018590f084a504606164821e109c0a4e0c2c9043c5c10949c000c2c9043c520a319818592087842527
  | 9, 0, 0 => 0x18592087842526
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 22
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x72f0df7fffffe79fdcbc330e11a1e410030700000060790403ffff7dfe00004100
  | 0, 1 => 0x208079f86fbfcc1c0b2e1ffff8000000020807fffefbfc00008200e5e1beff
  | 0, 2 => 0xe5e1beffcf8ff3c79f3fe79fcc1c0b2e000004100
  | 0, 3 => 0xffffdf7f9838061c1cbc3000060e079f0c180000067c7e9a3ffe00ff0000004100
  | 0, 4 => 0x81002080003fe01ffc7c030e064e19e7f000020801838165fa343c8201e7e1beff
  | 0, 5 => 0x72f0ffffe7c7e003fc7c0f3e1ff1e7f80cd8f30c01838165c000008001e3e00000
  | 0, 6 => 0x30700c38060780003cfc3ffff62e000000000000040b00000234008201e3e00000
  | 0, 7 => 0xcf8fd347c68780000c1c0f3e19b1e61808d0f00007fc7800000000fffe00004100
  | 0, 8 => 0xf1f01c781838061c0c1c0ffe060e07ff0000000007fc0000030600c30060e05970
  | 0, 9 => 0x20000707e0002343c00019b1e00000000000066c7800033e3f0c1fe3e038f0
  | 0, 10 => 0x810020807eff9e7c3ffffb2e0181e0000006ec0370037705bbcfc33cfe181e0000
  | 0, 11 => 0xff911f48e0c018602c5c030e11adfc16effffc03f8707f1c3ff800fc001c1f860f
  | 0, 12 => 0xf1f03cf87ffff8600004482231a1e00003270cf3fff001fc02c5c0b2e060e0187f
  | 0, 13 => 0xe208018380fbc60c038e1ee1e038f0f3f0ffffb9780fbc3fe007d01ff227f91
  | 0, 14 => 0xffffd0407fffe0003ffff82007cff80008100208039787fffc0000f3e102004100
  | 0, 15 => 0x3070cc3fc6b7e0003c7c082c162e0597072f0df7fc6b8705fd3a3f4d1ee5e1beff
  | 1, 0 => 0xc0f20800707f1c3fffff7d019bdf8000810020807ff7e0003ffbb0001ffff807f
  | 1, 1 => 0x8d002080003ff05fc0000820162e05970007fe0bfffc00fa03cfc330e1e3e04100
  | 1, 2 => 0xe0fe387b9780fbc401bb0000000061808d7fc0001838165f80000ff0060e00000
  | 1, 3 => 0xe208060c008202343c0001e3e01870007fc000394f1fe4707bbc3dc0000416e
  | 1, 4 => 0x810020807fffe79fffe003c01ffddffeeffffffc079f8679ffc7fb00017afe0000
  | 1, 5 => 0xcdeff0f778f8001800000ff01ffffbe91f1fefcff7fc89fa47c7c0b2e1ff007e80
  | 1, 6 => 0xc1eec0007fffe0000c1c03cff02c04160000030c07ffff0403fe000001e7e19e7f
  | 1, 7 => 0xffffe0800037601bbf7fc00001cc24761cd8f20805fbfe0000c1c07dfe64e1df7f
  | 1, 8 => 0x72801f40468790402343c0001ffffe180006ec0001838661f801bb82ffffffbe80
  | 1, 9 => 0xcf8fd347ff009f805cbff7dfffe007f00ffffdc780037e01b902004101ff007f00
  | 1, 10 => 0x3cff7fffe183fffff712000220011000020b7000710401ca407d22e5e1ffff
  | 1, 11 => 0xff003f807fc01fa0001c300ffffff860f00001f7fffffe0003363cc301ffffc16e
  | 1, 12 => 0x6ee08000376003bfe00820166e1df7fff903fc8e0c0000000000820000dfc16e
  | 1, 13 => 0xfe803f40408010403ffffc30001ff80ffffffffc040b7705b8018082c1ffff806e
  | 1, 14 => 0x3cf87fffe01bbffffc3dc181f800ebd7f000078f8165c2040000000401860f
  | 1, 15 => 0xf1f020b05fbff7dfffe008201ff027f808d0e20807f481fa47fe40fd201c1fbe9f
  | 2, 0 => 0x8d7fe0bff9f81ffc7c7c0ffe200004100ff003f8078f81e7c0000082007c221e11
  | 2, 1 => 0xff811f4046b7705b839bf0001fc007e910e0103009f3ff7dfc01bb00dc7cffdf7f
  | 2, 2 => 0xe0fc0073f4fefa7fffff0c031e1fc70fffeffff760c01040003ff01ff1e1f8000
  | 2, 3 => 0xff013f007fc01fe47c7c071e000ffbefffe113f08ffffe820000007d23e7e18000
  | 2, 4 => 0x8d6f20b07ffffffb8383f4d1e0000007f8d0f000040871040000003cffff007f00
  | 2, 5 => 0xbd7f2cb87fffe000001ff01fe7c225f11816ee0b7003f705ffffff001c001e0000
  | 2, 6 => 0x6e20b07fffe01b93a3f4d1e1cdfc76f000ec0077fc88fa0204000001fffff9f0
  | 2, 7 => 0xcd8130c00030601bbfffff3e11a020000ffffe0b7003fe01b9c3c071e001ff80ff
  | 2, 8 => 0xc18010401f3fefbff0600ff220000060fbd7f2cb87ffffe7fb06008201831c6180
  | 2, 9 => 0xf1fe3cf87fc71fe03ffff82c1ffffc100006ee08079c81fe47c640712000ddc160
  | 2, 10 => 0xf9ff00ddffffd970810e20807efffe7f9fbff7dfe18df806e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffff2d23ffffb2e1ffffffffffffe0807ffffffffffffd799fffffbfc
  | 0, 1 => 0xffffffffe0c230403fffff7f9ffffc100fffffffffffff0403fffff7f9ffffc100
  | 0, 2 => 0x28330a199c39861c35f33d798a581aaccc78cf3c79f3dc79ece1cc38e7af99ebcc
  | 0, 3 => 0x28330a199c39861c35f33820070e638f4c184608000000100fff33ff995a7e5130
  | 0, 4 => 0xc18470c20019800cfe7ddb2e024810a4800001f7f9c398fbfeb4fcaa67a789ebcc
  | 0, 5 => 0x52c0d56663c67040fe7ddf3e9ffffffffedbf7adbfcfbbe7d35922d491f3eec100
  | 0, 6 => 0xfffff5e6161d850cf0611c309f3eec10028330a19fcfbb0403ff33ff99ffffc100
  | 0, 7 => 0xc78cf1c67ffff0400e1cc79efffffffff00000201fffff040000007dfe00001433
  | 0, 8 => 0xf9f774e27cfbba710e1cc7df870e63eff283308187fe6704030611c30870e63eff
  | 0, 9 => 0xd7ccf5e66be670402b4fc8201db7ec100283308187ffff04031e338e17f3eef9f4
  | 0, 10 => 0xf9f77cfa7effbf7dffffff7f808100403d7eef5e66bf77afbb4f1396907cf71e7b
  | 0, 11 => 0x28110a08f6dfbc6d2e5dcb2e1ffffffffffffe0800304458eff922fc900c11060b
  | 0, 12 => 0xfffffdfe7ffff86135f77d7bb5a7e55333a738d3c7fe67ff32e5dcb2e070e61873
  | 0, 13 => 0xc5ae70d31c39871c6acdea670f1e6b8f4d3c4f5e63d79eebf0a000280050221433
  | 0, 14 => 0xfffff0c27ffff54cfffffffffffffc100a93728986be67af30000071e902084100
  | 0, 15 => 0x38730c387ffff0403e7ddd3c9f3eef9f4124085245686154011a234d1e70e61870
  | 1, 0 => 0xad3f2a99ebe67bf3fffffd799ffffc100fffffdfe7ffff0403ffbb8201ffffc133
  | 1, 1 => 0xad0c2a800019850cfb6fde369fffffbfcd7fff5ffffe67af33efdfb2e1f3eee9c4
  | 1, 2 => 0x60883059c39861c35fbbd798000034b7ad3f20801c398ebf800007d99f3eec100
  | 1, 3 => 0xd7eef5f760c238612b4fc8267f3eef9f4d7ffe08042971048b5fbbd7dc00003eff
  | 1, 4 => 0xd7ccf5e67ffff7defff339691ffddffeeffffffe67dfbf2d23ffff8201ffffc100
  | 1, 5 => 0xfffffffffcfbba71000007dffffffc100fffffdff7f2cdf967e7ddf3e9ff99ffcc
  | 1, 6 => 0xd7eee0807ffff04cce1cc3cf7f3eef9f4000010427ffff54cfff33d799f7efdb78
  | 1, 7 => 0xfffff5e600110008bf7fd8201a3ccede5edbf7adbdfbfd0400e1cc38e7af99ebcc
  | 1, 8 => 0x52c0d56676dfbd6deb4fc8a07ffffebccd7eee0803d79eebf35fbbd7ffffffd500
  | 1, 9 => 0x6088305ff245f92400cc0067fe997f48fffff4e20019800cd02014109ff99ffcc
  | 1, 10 => 0x1d7f7ffff0c23ffffa220002200110000157742971048800000001a789ebcc
  | 1, 11 => 0xffccffe67f245f92000000001ffffc70b00000a19fffff5446b4fcaa67ffffebee
  | 1, 12 => 0xd7eef5e66bf770c2bff33d79926894b48ffccffe660c2386135dbad6d1afffebff
  | 1, 13 => 0xfec8ff6674dbbc6d3ffffeb6e016680b7fffffffffffffeffb4799d3c9ffffcb6a
  | 1, 14 => 0x1e7bfffffaf33ffffd7dc0c11060bfdff60807cfbbe7d20410820004010208
  | 1, 15 => 0xf9f77cfa5fbfd7defff33ff99ffbbffddad2e2a917f245f923f966fcb00c11161b
  | 2, 0 => 0xad3f2a99fcfbbe7d3e7ddfbeb8308e184ff7fbfbc7cfbbf7df5d32d69050221411
  | 2, 1 => 0x28110a08fff77ffbb5fbb8201fc917e5900000200ffffffffc59aa14d47cf71e7b
  | 2, 2 => 0x608810503044182fffff8a035e7f573bffffffffe0c23861000cc00675e7f4100
  | 2, 3 => 0xfe59bf2cffe67ff74e1cc30e000661433fe59bf2cfffff040000002823a789c100
  | 2, 4 => 0xfdff7efbfffffffb818220c1600000033edbf608042971048800003cf7ff99ffcc
  | 2, 5 => 0xfffffffffffff140c00cc0067d32af595d7eef5f76bf77afbbffff861400660033
  | 2, 6 => 0xd5ee74f37ffff048818220c17afddefef06088105140885002a4dc8201fffff9f4
  | 2, 7 => 0xe9957acaa9606ab33fffffbee50221411ffffffff8019800894301518801008087
  | 2, 8 => 0x1f3dc79ef0611eb2a0000060bfdff7efbfffffeffb0611c3098b5ce1a6
  | 2, 9 => 0xfdff7cfb7ff77ffbbffffd3c9ffffe184d7eef0c260c238610a0442021afdde9e4
  | 2, 10 => 0xf9ee14d5fffff9f4ad3f28997fffffffcf9ee3cf67cf71e7b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 33 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 33 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 342 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 342 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 342 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 342 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 2 => 20
  | 3 => 265
  | 4 => 1337
  | 5 => 2933
  | 6 => 2401
  | 7 => 714
  | 8 => 33
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xfa161f0ef24fe268f2070013ec9665feec0e8593e873a59fe4fb481cdb9aaf3dcabac533c0d50ac0b9bf0e72b35e9f9f9ee551d79bf20a529a9574b76675f8dc4e8b6e173bb6bd691e35ebfa15eebf6d
  | 3, 0 => 0x32e1f31b2fa310782e99da6c2d9e2adf2d746a8a2c0275ab2b00af222a9753a529a1f5ce289ef0e02864229127d15dfb26668eac265767e526572b96252bac21245bd9402395b0232365dfd32353b7ec2244c703218bb3691f13f4481ee487cb1eaf86461d28fc821948650d18950a1c182b1a8a17edfd6917489a7716cde5ed1694e8861666b5a8165ab900164b3c01162da6a41457677511ae4d92111fa6ee10bca5491076663e0ffdbf990efbceaf0e81a43c0e7d4cc40e1b3e290d79f7620cd3757d0bb670570ba522040b4c04e50b111e970ae3512207bbfc2505e50e64056afee704f308ac049a0fcf01430ddf00d90d0800c5d5a000b296d100174ab0
  | 3, 1 => 0x6c7d658f6b5290896b4ec6fe6a89ba9b6a584b7d6a35913b69040d9265e4a0cb64b8167864913fea6471e3816403963563aed9605ffc6b145f56e7975e7fc6155e5f48a55db99ad05d933d645d6b9488583b7b4c5784de4c5751e303565faba9557abcf9557a421b54d5eb51548f206e544213ec52e106dc5241147551ddbda651d58789509205184e3ede5e4e0db8a74dc6ec064c213e7a49ba9a14465eff75462dfeb645f25e8f45d993b045a601ce452b427844d3d1754445998e43ee253e43ec8c3443a9a10542cb5d163f8600133c4441783bb6bd693ada5c4339ff94a737d07861378f116137889f6736f7f27735f149d93441901433d262c533116ff8
  | 3, 2 => 0xa93f9aefa826c058a7f31759a7ca7fbea67280f3a4f7cb89a35e5c3ea34206eba248a6afa1a22a4da079835aa029b0ed9f7710009f1903c29e940f909e4bc7a89e4b8b599dc7f9f79d57a9179b371408995a8dc198c4191e96dd126b96d4d86c96acad81954a3f6e9451dea9943bab4b9428bae093e392c49346410191e19911900d39828f7b4a168f3cfa3a8eee4f558e4f325e8e4dce8f8cbcddb48c12e414892484ed87645b1786f97a2a835d2661828212cd808fd130803b23987e5208a57c6a8a547b9923137b3b1f407b20137a78e4b53d779c5291775b7c0f7649b4d0761c30cf74dba12774aa9021711f661470280a1f6f0456416d430df06ca94255
  | 3, 3 => 0xf6589a77f5ffc189f5e04699f340ce88f1be5233ee2e8f25edf04108eb231254ea3b2ab6e9cf1926e9cf16d8e94ed3e1e855feb3e7158856e6beb448e5a655e0e36bf341df907e89deb7fcecde1d47a7ddd810e6dd8122a3db9aaf3ddb75bd24db24a7c5dad5c92bd8ec4dcdd85a38c9d7eb9486d73f2000d6752070d60caf56d32a9c8bd1448e96cf3cd3b0ce6a9fb2cd45db30cb8edeccca4dc02cc67e7427c631d004c5ff5221c3fe110ac1f699e9c0356bdabfd981ffbe411cefbd9404babc05b7e2b9ed5beeb7fb2e42b7ef177cb6373afeb5a9cb1cb4f3c1c3b4463b48b36460d2b252517db051d399af1c928bad67852cad6748ddacbd83bfabd1d5d4
  | 3, 4 => 0xff671c4cff4d6a3efe8186dafda2b922fd65760dfc4c53c5f92b0651f750d9e7f6f92097
  | 4, 0 => 0xb160f730b0ac7240ab17ac80a8b1e4b0a8305170a72356e0a32ee520a05049109cfcb1709cb580b0995b184090ffa450902d0be08e928f908da76fd08d2220508b8171408afc541089bd2a108701fa3085989710832325807d651ff07bbfc250766e880072d81d807199e2f06fe85d906eafe7606d49f8106b4e99506aec2360658d26b06496b5a06097b3506019ea405dcde32059984bf056b6f700561ebff04e65f8b04c81cbe0482cf500467f864046582c404015ac603dbe7fd03d32b5f0380253d037e3d6b037b4b150327274f03221d9501e5e19101c0c30601a4dc16015418d7015363c5011b6eaf00f8b9b200daf639005fc76f002e74eb000cd2dd
  | 4, 1 => 0x1605d8f1157d1d0015765d9a1569cd541563915a155a0f9814eaa41614c880901475145f13f5d44a13cf8b4d1391a86013573d121317edf412f11e5a12e768c512bf3ab4127d5a4812729fca1225778311ff66bd11f27fa311b01a0e11916fb8116bc2f51121f1ac111b6e4f10f486a010d08b08108ab62710805921107fcf7b0ff6b3bd0fe019e80f87501c0f750d3f0f0da44d0f0cbea80edceb100eb0a2a70e9624450e342f4b0e2a7fa00dce3d1c0d9fcdd20d8b48810d8a544f0d8316570d65d88b0d4dc75a0d3845400d2e6d100ccdc19a0cc5d14a0cc18c9c0cb9ce3c0c6c73a10c4b5efd0c111ae00be5801b0bd4a4950bd468460b8395d80b166cf7
  | 4, 2 => 0x21e2fefe2140ac6121189bec205ab8b4203c7bdb1ffc5e8e1fa673ab1fa2cd171f0762f51ef13c8e1ecc01431eb489f21e30c8b51e0200601de69b261dcba7ce1dbe803b1d63b1c31d3086ec1d0ddee81ce7edbb1cb3fe641cb159db1bf80ce61bdef68d1bc6c6bb1bc0aa131b61c9ce1b5d749b1b4868391b3f8c2b1b2d142b1b20343f1b02643a1ad880691abd2c0d1aa558051a9038811a779c051a6eb68c1a322a7b1a22433619ffba5919f7f48719e4373c199c19f0199b9ce41936cbd418ed798918df2bff18863c0d183fd995182b1a8a18293bab18267d3617c68ca91786a294177dae3d16d8405616d7db1a16961bfd16610ced164987b216485133
  | 4, 3 => 0x2c4be3d32c49a1002bf12eaf2ba969eb2ba92d9c2b7434df2b6103642b1e4e602aff80dc2aecd8e92ad8b33f2acafa4f2ac460312abefa722aa7fcec2a47ac5f2a17befd29c9fed929c7e6fb29c7075929a1f5ce29695a5229475f50293d8536292038de291d7dcc290765a928e5c8c628996d5c2842736f280365d427dba12127bc6c4d27a94c462697d88e267848a42653ffd2263420ee2628a05726162a08260c647d25d8d80925c031e025b309dd2552d76725328054252209b924b6f150247d499e2437eb6923d2a0db23ae32c22365dfd3234f1f952348280d231fd6cf2318f4872310dac522b6f1cc22b0df6122a7d175228e9a30227f80dd222c7d9c
  | 4, 4 => 0x384a28bb3825054f381f81a937b13a6b37ab325f37974e58375ef1dc36c3181d36bc6370365908b136377cc635d2a7d635be6f5a35a33e27357e6c4934ee5ac63436f6ab33d060e43338709b331d254f32cd3d54329ed985329cff54327babd7324d3cfc322af274320d3799320cdf7a320af01e3209f3e831e8add931d508fc31a1628c319c7ae131568ce2312ec15f30e29f0230c99a623093d677306a91e5304905603044ad88302d2f2b301043a52ffaf3612fafec492fa8d1ab2fa648f22f8e32a62f8a29e72f2554452f1a388b2ecd5f172eb804f12e768e6e2e4ebd802e43a1d82e3c34482e39f98c2dac01bc2d5a11432d526ecc2d3a39762cda3dbf
  | 4, 5 => 0x4880524b47dc703247d34fa547bec2684773bc6f4770d4a64740851f46d0a6c446996ad145905a89456fe4ee453a83ee445e4f72445d13bc443139a543eb7640439a10e543574d1c434c42fb43465d2b433f070642f4a6ed42be812e4266bae2424ef38c41bfe27c41b8bcd841b4027e41b0231d41a04e6d418373f9415dc5a1412a7b1c40fbb28640e47a1e3fdcf6e53f650e5a3f403c0d3e8b99583e576c073e563e823e3a1f773e13c24f3dba1eb63d85d71d3d5473f03d43021e3d37499c3cf9081c3cefb4243c8649913c861f313bdef34a3b11f2273a9d5d913a5765113a33246f39f4418939bb50f1399ce6553947982a38b0fc71386ca1a938548153
  | 4, 6 => 0x54a3dd69549cf621548f206e5481a9dd547e68b65478ca7b546c8eb3542e944b542d479a541258ac5402f19b53d34fcd537525035361878752eb244d52dc00a952be11f1527d4cf1525ac48a50ebae4250db995b50d2b21050bc0bf15099f06b5092416750920518506efa7050351360502f7129501eb0ac4ff541de4f5e62574f56d5ef4e48d3ce4e26fabe4da7719c4d88ff6f4d87f0f94d29fd304ca06a114c8e2ae64bfe33ba4bf862d74bab21fd4b7a25784b45a16b4b419aaa4b2168544abfaa154aaf108b4aa4be024a5f397a4a3fdf304a0fe31b4a0a62af49b91b1549b3bbfa49ad3ecc49ab997f49491e7a48f4374c48e7232748bb6fe6488b0e7d
  | 4, 7 => 0x5ecdc4205e966e4d5e8957165e7af53a5e7a1fdb5e46cfba5e3955bc5e287bd35df8d73a5dd280705dafa8425d99a0295d866d8f5d35704a5c9668785bedb9735ba8d07b5b5c48fb5b3ff1935b278c445b22645c5b0473e45b02dbe15ad7a6b75a89ddbb5a73547d5a4226995a41f90c5a3ab9d25a37eb455a37b57f5a2d87ae5a2d69585a25f9e259f6944859e4b15759d7638b59d70a6959c9daab59c5937c599f065c5987069d595d651e58c44d6558c21c7058a8a291585e2c1858342d8b58333f625813d65a57f0e7d257a6cc01577ae52256a8fb82564ae4655637435f55a3166f559beef655737d3c5530bea65525756955206ec154c0ed6554b66df3
  | 4, 8 => 0x6b2a21d06ad25d8e6a7370e46a5c7c7f6a32404c6a2422a76a1b9362699fe7dc698f12016910f6d069094d4968d0eb9668c672da68a282c268695d5f6825689467e1b6bb67c0b09f67b65be9679378a567807838674efce667407564671321d166a09bd066956d126622f1c265e2c1ec65540a226545c4d36537347e64e73e5364bf7d1164b59b826434ed35642a18bf63aed960638405fb6359f92f632e163062ebd5f362caa32762ca8cde62adcfc66281e4b0622e9aa0621e358c61814a28616ef6ad6121eb3a60fcc27860ec448d60eb408460b9e3a160a06f6d604636e6601b8f9a601302bf5fb3e2715f6c1ca55f53a7585f3a6e305f2c535e5ed53250
  | 4, 9 => 0x7983801d79654b4c7962b3dd794a53b078f0656a78ece58a78d4acc578d2695378c299f6788bbf6f783de692781cee55774c60b976511a4c760ff9be76046b2b75e1cef375dc2c1a756f772a7562d287752de27074d8c5cd747063fc746c001e7429ccf1740417a173afe939733d917072bd3d2f729a6c0072570be77238d51f722556267224b77272174c89720ef73171d977be71a14666718d00787181e5297062ce126ff376026fe156a66fb92c6c6f9581e96f78baa56f365ef56f0e71386eb2d1936e933bb76e01857b6df0b2146dee0e066dcd1d2a6db5e4cf6d5513406cef98e96ca6c7616c9621946c365d576bdcc3ab6bc2dbcb6b6b680a6b2a45b9
  | 4, 10 => 0x85aa3fc385883360855a384e84f98b6284ea1599845ac818841983af83c181e683b67bd483ad083483a15d81838c8b26835482f283543b01830d6d8a82dee7ef8282c9dc826a21438269fefd8243c6c1818bb55a8183970c81643cc2814fa2ee814113aa8132acb0812ab4b5810e1f0080a4250480715ba9803a0c52802bfff87fd77dc77fcd820a7f6a97697f5bc8637f5287c67f0f8d2d7edae49d7ec648597e9cc13d7e97b3237e83b8f17e7263097e6bb2617df410817dd954927d7c9e427d69728a7d1831eb7d0a46797d0895f67d00ce467ce847ef7cdf4c667cc169107c40e48c7c166b607bc5a6257b67b6c27b5a67377b5a60b57a9b9e9d79ee1b12
  | 4, 11 => 0x93220d349316e6fa92f7b22692f40a2f92d9595f92bc08c492b6519d92ab1408926fbc16921ff29d91f1356b9166569e91516fe1913c44c09105c93c90e6173a909bd84e905b6594903581b68fbfe2888f96217f8f809e558f4dab408f3833ec8eeb25838ebdf19e8e6139698e0a140b8dcd59148dbac6b68d67c3758d6417c78cf3141c8cdc299f8c7b8cb78c3caa768b261a068b2538ce8b24fc7f8afc885f8adb48ef8acf49ab8acbe1de8a7f36de8a5757538a5135848a4399f5898e80da897ef643893a2ce3892535e18908d1fd886d38f98813620787fae13087e37a3387cccdc987a242608791a5968762416787245e6086fe03a3863daa1385b5b403
  | 4, 12 => 0x9e41d0c79e3ef1239dcd37cc9d47372a9c9b6d1d9c577eb49c0cef4f9c01ee149bfb5c449bf23bff9bef13669bc7d9fa9bb6afae9b5865219b50d1e19b4457e59b2707cc9b0c15299acadaf19a4a061d9a47e66b9a3c27b59a1ae3dd9a0488be99fe1fe099fbffd599c763e599bf4ac5999b3ab99977783599768bf8995845739954849d9911fbd198c1aae098b31950989656649862f5a098604f28985ec3f7984f187797da19ac97c5af0c97c52a18978e1472977d7fa696dcd0c196d6eedb96a00f74967d8c2a96364e1b961cdbef95a09e89950245ff95023eab94ff787b94dc4d7e94d0a7c694cdb1399486d5dc9470795493cf6b529349e0ca93354133
  | 4, 13 => 0xa71fe5a1a71a25e8a7129887a6da11f8a6bdd2a3a6b6d308a6a60750a68a9232a689e845a6307d1ca604a2b9a5ca2078a59478dfa590b3aba5559610a5505e77a546ce8fa52e5d0ea5219dc6a4ea2019a4d45b51a4c7da39a49fecf4a47ed512a41dfc2fa4062a20a3f80b02a3f1d000a3e58e72a37c007ca36e5e7aa3604b28a34c260ea331071da30e3087a30d42d5a2f83629a2c3a00aa2bc24e0a2a04956a29bd8bea2128181a1d794e2a19861b2a13bbf13a1339337a1313877a1201f81a1024ecea0e3606da062d292a03f44ada02b994da02186c09fdc15479fcf814b9fbeaa0a9faa50ac9f9bc0a39f1632129eee39c79ed371a19e8c38519e4e49ec
  | 4, 14 => 0xb41466a9b3e7dc62b3c30241b389a73ab33c6350b284288bb27516f8b26ee21ab235bab2b1f2f040b1be865bb1b24d77b171dd10b13f80beb0e7d867b0d1627fb0c537bfb0bb0f4fb08600edb07e5df3b014c2fcaf8f8803af417e04aedb717baeabc790ae4d6874ae32e7dbadf67ad1ad7d5527ad18ca91ad016fc4acd992cfacb36708ac62f4aeabe20214abd9320fabc68edcabc21e46abae443caba81317ab9d129dab94c18eab32df90ab1f6182aae6f55daa795de6aa3044a0aa204c97a9de5941a9d3793da9a570eba975add6a958d38ba9232122a9007658a8bc6222a89c393fa892497ca8564b40a846e684a7df324ba7451ffba7322d54a7232171
  | 4, 15 => 0xc2a3704ec28693bec2096a4cc1d18516c15ac437c0f6006bc0b4fbe9c02b21e6c01018e2bfb3222bbf118f78bf000f54bedf323bbe698a7dbe411cefbdc7e4d2bdaa825cbd89d735bd2af70dbd203c7dbcb8af2dbcb002ffbca5e0ecbc842e08bc756b84bc6c57d4bc0de6b4bb5cd21abaf8db15baef8493bae273f2baa89f91ba8fcd6cba84ec07ba45ec00b9da524fb9cb92eab9a07148b8faf5a1b8944dfbb87a5771b81602c0b7fb2e42b7759988b7596e1db71ecd1cb6c3a52eb6b9f51cb68a71d7b6892ac0b65c148ab5f5cf7cb5dddce0b5d79014b5d45594b5a81683b57a36e0b5604aceb54dd659b4704fe6b45a90aab44a56bdb41d6ae0b414e93a
  | 4, 16 => 0xcef2ae7fcecedfafce85854ece72045ece15036dcdd2f001cd904eb9cd87084bcd597b65ccc4fc1bccb54d28cba1e4e1cb8edecccb64cb0ccb4aa743cb0595aecb00472acaef284acadf9dabcad0ae9ecad0606ccac86b08ca522980ca3cbcf5ca2fbb45c9fcd01ec9dd5cd4c9abeeaac97249acc96b6559c96abf0dc96965dec92362a6c8eaee1bc8dd3887c8a786acc877850cc85079dfc846b8a8c843d7ffc7636d27c6fd5d16c6f5003cc61f628cc5f7ec0ac59bb69fc57c50bcc50dbb39c505b473c4fa67d1c4a72ffac495f464c4458679c44443a0c3f4c664c3908eb8c37f7820c379203ec36e853bc36b6450c34f1c33c32cd3c9c2fe5f53c2a8fdce
  | 4, 17 => 0xdb1a11a5dafb7e45daa3b97eda947b19da71a4ceda586544da1acf1ad98b7e95d926faccd8dfa047d894cf30d86ca05bd8585b34d840b39dd82a50e9d804af56d802d42ed7c8173cd7c77f55d770e262d76a0294d769294fd75ca634d6aa93dcd66f54fdd5a93445d558f115d5080c6fd4de0012d4980e40d47fec25d441dc4cd3bca1b8d3a4a338d3a3d198d370aab0d36d7db8d33dad97d3320952d316c41fd2c2b547d28a42bfd2639b1fd249601cd1de3d5ad1c7dec2d17e3942d1645c42d15abf23d0d39147d0cc1698d0bc300dd096aebad07887a2d073fe11d06f6b10d03f7c3bcfd6ac4ecfc47b0ecf6f44e5cf6305e1cf3cd3b0cf2577b5cf1808ba
  | 4, 18 => 0xe7fb5dcbe7f5adf6e7d3958ae7b08cb4e791d835e736a83ee730fe76e6e094cde6bb66d6e644f5f9e5e26dc9e5b06869e5a54066e596aa1ae53705e7e533b497e52c05e5e50143d9e4e458fce4e37913e4d41202e48382a6e4240aa7e416effbe3d56866e3cc81cbe3c3faf3e3322d92e2d324a9e2b10ba4e2afd480e25f9991e256a29ee2390995e1e5717ee13c87d6e10633c7e0fe7eb0e0cfeda2e0ce830ae048070ee03edf9fe0307425dfec1165dfe4a49edf649332df23f3a1df190a86ded404c7deb5549bdea84301de8b0269de4c512fde3e4fd3de175185dda3023bdd44a3d6dd3a2496dcf46222dc1e7882dc0e91d8dbb02862db58fcb6db580cbf
  | 4, 19 => 0xf4008ca4f3e6c82cf3c4aca6f39a9ce0f37b800bf3467a9ef2fefe0cf2ddfdcbf2973a97f28e909af250b22df2391417f1bfb061f1bb622af1a12712f125aa36f0d6a695f0bab19af05a3c0ef0459355efc4e0d7ef88b000ef804380ef4a10d1ef38fccdef0a7623eedef303eec67930eea52818ee98cb12ee1dc529edf8caeeedb5dd24ed63d6eded0fb81cecf8e7b2ece304e4ecb674dbec6b6544ec3f5dafebf87764ebf75b9aebbdb3ffeb959db9eb46eea0eb4474e4eb416493eb22f5adeb1b0132eb0ca316ead62d1bea3a3addea0bac4ce9f7b42ae9be10a1e97644ece943f0ade911ee3be8d800fce8b9ff6ce8a4ca7de89809f4e8963aa2e82641ae
  | 4, 20 => 0xffc12d8cffa1973aff98e3cfff4d6a3eff37971cfee0892cfeaa9ad6fe8d48bffe88c059fe870536fe7d0857fe748f31fdb7b3ebfdaa13c6fd6ad010fd1e3ba6fd148872fcc5d727fc9b6d41fc366579fbfa35b9fb95bd44fb6d4e25fb65ef12fb2bb420fad7cd3cfad1883cfa7379c5fa30f663fa247007fa1a976ef980151df90d9568f8d9ce25f8d41456f8a57934f8920270f8665fdbf83d79c3f81c9313f800f6b3f7ff163ff7b65eadf77f9019f752fbd3f6fe7589f6912100f68c12e6f67dc73bf677b364f6369fb0f5dcbe63f5d051dcf5c1850cf5816dfcf4e049c1f40b9aa4
  | 5, 0 => 0x618444405f2fac705f001d605d7f56405cfec64059db9e1058d6c6705864cdd05725f71056087790528a59804f3a5ee04d9a6ab04abf26404a5dca30483966b0466be5a0457d2e00427eb0c0423185204113ea203eb30a203e6d7e703e3449103cd71ab039e665d0383ee5e035eef630339de210312b1ef030e6924030dc796030596ee02f472b502dd0c8102919804028b1b9802821aec027b8d1f02652a6b025080200247512502190fce021100f0020a93ed01fa24dc01f723d801d9464801a4dc1601834406017ea3e00136e9f8012c715500f6add000efa7ef00dd1e6400d02af8008f2575007fa0ea0066a57f00470f4f0035c19f00337e98002c2597
  | 5, 1 => 0xc73e3170c3661480c35a1320c2711070c15153e0be8021c0bd8e0770bc9cf330bb478620bb409d20bab8caa0ba1ee250b5614b90b2f965c0b29a6210b2203230b0ac7240b012cf70adfff0d0ade8ff80ad014170a97f1610a8e04cd0a7e0f2c0a79b9210a5e70890a533c650a3769f50a101c260a07392409f1f5fc09ac344e094ab048093f15b9093e27c7091e44d90911a2c508fd725208f1a5c108d4ddc708841e02086b456d0856fe8a080d0732080b753208046d9d07ea0a0b077c1cb7075221cc071fb9c8071b662e06ff68e506c4bfbc06c0269206a80f37069c24fa0695d89c06880ace06748cb10670e89406645263065a9a5f0658d26b06496b5a
  | 5, 2 => 0x1146af841143e9541141a37e11314fef1120be571115189f10b4ea2d10a19123108fa96a108d497910802e6f107fcf7b1076487210530a411052a77c1027beff10245c15101d37fd1013dc2b1010895110031f160fe019e80fd8d5d60fc2b0cd0fae59ca0fa693f80f8e51a30f8a3fe60f667e0d0f6649540f54bbda0f51e89b0f3877290f2b0d790f1b3a7d0f1496690f00799d0efa9f7a0eef84e10eec8ab70ec49c000eac3ba20e8ce11d0e8a86420e7766750e6307010e35a6440e01c7470dfdaaff0deb27900dd763e50d9994090d8f8fff0d80b5990d5526eb0d4c9b5a0d2a88130cdc57830cc965b00cc171470cb9ce3c0ca8edbe0ca565310c8aa621
  | 5, 3 => 0x16c3537c16abfe0f1690a0d21680988e1639f3341623ce8c161a8ed61610758915d90a0e15c6a2db15bafcd11584478a1580f61815768dfc154854201511069d150cfe7d150c3dd91505e11914ed8b3314ece61a14dac73d14d8624614d73e2f14cf6d0614a4c00114a334d014801c521475145f146b021a1462eee5145ec0ae14595443141e8a8514099af113e0f45b13d7503113d2854b13b4806913745350136f31b51356e7071352c38b1350c2b11323574913169ad112e92f2f12cfab7c12b7da9112b7762612a3313f12971c33127abef412611b3012540ee912399f921202f23611f9bfa411a8afc111a052ed119a239e116e6b5f1153de2f1146b6d8
  | 5, 4 => 0x1e5fba9a1e4a147f1e375ea01d65e50e1d3082441d2f5a781d18d74d1cd448291ccfe55c1cc4e9581c83b5861c3c708b1c2be36c1c13f2241bfc59bf1be0317c1bd645611bbfed211bb45eee1bb3be571b7b1df11b62e5091b6114961b2c8ef81b17e27a1b163c4b1af42e031ad56d931a9af49e1a7f73441a7bf41f1a78cbbf1a5f76af1a11be6219dd06cc19cd4ba9198ba8031980030e195aea28194649dd1942fe6b1927b7a9190e475618f42db218dfddf618c17f9b189bef8d189904e6187ef8bd18589eab1848fb39181b9c0b180c4ad318012f8417f368b217c830ff17c01fa417aa12dc179542ba1785d060175acbc3174353dc1707af1316decc49
  | 5, 5 => 0x2364567a235ce30523570960233a7f4823226e17230d05b4230313cd22e2bd6e22d674ea22ce591e22cb604b22c38edd22a98a2c229a95212289720b228256ad2274edf5226e810f226ae210225fe0ee224913922240d3b62239efc1220e915121ffa62b21df594321ddb3f721be83cf21b7235c219f9ec121822c35214a70962118cc2a210e3d27210c4b12210b1a452106a73920ea508c20e45dcd20b2c56f209aab1820546640203640d9202939c82014a6f52011f5591ffc5e8e1fc079551fbb92601fb2cf531faaae601f823d291f51b3ae1f3ca7021f1ee5a41f1c77be1f0095b91ee9613c1ee5f4b01ec562d61ec2ecf01e70795e1e6fd8a81e636b7f
  | 5, 6 => 0x295d40de28c31fbc287d577e285e53e628306d40281da2e8281ced1c281af298280affb527f2b51527ec83f027ea844e27e96e2b27e1837627c6386f27ab6c7f27903185278defd7278a56ca2776ceb72771d2b72763d25b275001fd2709f52b26fbe32c26f6fd3526d42e3b26c7a68326a6d825269c06bf2674b5792650699a262da29a2603089425fed8a225f4daa225e9e1c425e6ea3125db23ea25c6943625c416f425acbaba25a56d84259d44642567b98f2565a9cf25470dba2516fd7e24e24b0a24d7e0ff247d2c31246bcfe5245570f0244427f32408d60823eeb70423cd586923ad013823a237012396e1bf23941d3823769e2d236af8632367924a
  | 5, 7 => 0x2eb352f32e79bf932e771b7e2e76b38a2e63b7bc2e49caec2e3ca9402e39435a2e3736c72e34bf282e32c3432d83585e2d6ae1352d66985f2d5cba332d3bff182d38b5d72d2f4c372d06bfaa2cf8b0252cf5deae2cf4d1b82cc768d32c9faa952c8ba0742c427bf32c13bc172bd3f8dc2bb4ba782baa293a2b9ef62e2b972f132b971a252b794aba2b430b542b2ada0f2b1fe2542b1f7e652af038692aa4d96d2a97d3b92a91d94d2a870ea42a7758b42a6ff89b2a6d84a82a60cdf32a5a4f532a56756a2a4a371f2a285da12a21603e29f692a729eb73ed29e3f1cd29ddff9429d982ab29ca983329c6bb5229adb92929a0c03f2968b2f0296883ea296252c5
  | 5, 8 => 0x337a9165334d3e7f334c8ece3347636a334359b43306d37d33052da932f09df532ea9ec332cd9b9932bc12d132ba76b132a085633290f3a9328d1002328c3b7c32464eb4323d6db93228c338321cef7231eded8631ecad4631d60ded31c561a331c5315531bea7b931a21c10319b08bb31754cf4315b615431335c2d311fb31f3105de0930f7622830f29c2830d70af730d506c0309f0183309ea50430632ffd3032550f302c4d3b3018782c3007731a30053a382fce18132f85539d2f71b8d92f6d041b2f5a73382f4748052f4737502f33e2be2f2d4bd62f2981302f19f1af2f18f3d22f0d62252f0af9d92f0aabe02efc2bd82ec97f642ec65b2a2eb82a8f
  | 5, 9 => 0x39ce480e39c8266239c19a4539967fc6398f536b396f67e6396f15ed396ec39b393e892f391879f038f47d8c38f473d838dec43738d2c04238c89ee138b469c238b30e013873c10f38593d593852578d38425ae33814058137ffda3b37fe461537f9194837d6f92637c5e09137a0b20d377f9df93773f1c0374116b7373d4bee3737bc773733f56c36ed106a36dee15136ce282b36a6144e3665aaf3361cd175361003c336012e4735ff2d3b35b77e4735b18df735647fa33558839735421ac7353c359734ec4a1434e1032f34d650f634bff20134ac038534a7ae7a34997ddf34679cea345ca271345a73993437b43b33f9f24c33c6107e338ee0d6337c74fc
  | 5, 10 => 0x3f7144a23f43f4c43f42d02c3f35fae43f238bae3eed6ea73ecb04973ebd67033e8d765d3e8579283e453eb43de9f79b3de76db53dce25ef3db0f0583da93bde3d9f35103d91130a3d605fbf3d432cf13d3defea3d3a71443d0e84863d023fe73cf821d23cba4f023ca7ec993c9971e93c8c3f773c6bba343c660b133c458a863c37d37d3c2ed9843c25e6793c23ca2b3bfc6bbc3bf793043bcadff93bab0ab73ba7ed8e3b95fadd3b944ca33b929a1a3b8dc17b3b7c7d003b5897043b44802d3b23a3143b20531f3b192ba63b16d6a93ac998383ac5e6be3ab420e53aadfb563a6a42ad3a51f05b3a4cd26b3a3e2a153a27dfa63a00b6d239eef33539cf0c2e
  | 5, 11 => 0x448cabae448b298144899048444b352b43ff859643f831ea43edc34243dd9b5e43da89054357d05543551fd4435460cc433b432d43170ed8430f449e4304550142f7336d42e9f5f142d7d92342aed9da4299e6824274b14a4263d36542616fa8423cff9b42368da4420f9892420c5b794207592141ddfa1a41c0c19541713a3e4158880b4153de06413dcf47410d3a6c40fee27540f193b140ebc9d240eba0d340dc62c140c4777040b89f0140b8835a409fa10c40861395407f16d3407d6a3b407bbed640771ed84074a20a404fb8dd4040d36c40098eda3fd4ff913fd2befe3fc662953fb527f53fb2f6143fa952a83fa2de193f9bae163f8b57683f74ac49
  | 5, 12 => 0x4a1bb3ce4a1760da49f6faa149d2729249c28a4f49a7556f499dec3e499881c649676ba84920ce3248e4811648cd0d5348b070f548ae89ab489fe569488b0e7d4871a004486ed2d24839ac42482379ea480b331e480b2f4a47f8f2c247e41afc47e1de5647d6c380478f181c47838934474cc5a3473aaa4d473399234724febb4722c73d4706da7e46c830bf46b96e7f4690ce98468ba11046812dce46774a0d466c1de346687d34465087d9464f99b0463f38a24621cdad461dac1d45dfb0c445d2820345af2fe645ad44c14567d37f455115cd45488261452b8d6e4514a416450d572f450cb088450a28c54507428144ed4b9244e9a1f644bbf5e54494eab8
  | 5, 13 => 0x4f3e45884f1a63c14f1703cd4f12c3584f080bc64ef30ffb4ee6c4c94eb642c84eaf92ce4ea80bf84e73031f4e5351d44e3dcbda4e2130b14de6193a4dcef6ba4db2cbbc4d9f87434d9f2ffc4d860ba74d5293974d3398994d1bb62a4d18f9d84d10c46e4cf4b93e4cf412974cdb1f934ccee4a84cc5bb2e4cbf321d4c83ed144c6edd344c6ad1844c4ffc7b4c3f7e3f4c39b9894c2af0a34c1c28b34bec73114bd764d24bced15c4bbd05b74bae65b64ba02e724b9f23cd4b88daab4b77e4e44b758dd64b55f1084b364f3e4b13bb134b12c6e24afe70e74ae8fc054ac301834aa97eff4a9592364a781fcc4a647b034a5cb9294a4d04b44a32d8324a1cbedf
  | 5, 14 => 0x5419b9bd5412b15c541258ac53f2899a53e2bf0753db99c153d447fe53c632af53bba80c53ae736d53a8b02253a3b30653a35d6c53a1170d539ad5d4538238d2536b4ab653654c5e535686e35333204b5309c6855304d41153048b0252ef04b552eb961252d9f2ff52d3256a52c5634b52b4264052b3c5d652aafc615289183e52787cf7526f214f52090a4c520420ee51ea7ae551d61ae351b39a0751b073b751a06049519aa67a516baa43514c7d485138e562512c6e23510fcb7e50cfcc9050cc277e50bffb4f50abd04d50a99b26502d8d5c5014bf895013b18b4ff0dc7c4fe842714fb51b894fa859414fa3fe044fa1d1194f8db0e94f767a2b4f59ca67
  | 5, 15 => 0x58c58d0558b3898d58806d2858794298586f98aa586d9cc5586ad1c2584ebac758482dc15802d68c57fb457f57b3397b57abceb457a6cc0157a52403579c7d9857948939578d484e578902ff577512f8575ef2b6575e827e5751a2a5574d975a5744fbd5573fef1e573389a75732b1d05731093c571024da56ff21d956fa256756f4f69e56da7e9556d8ebf256ce26d856833cc0566a08d256524ee55643cbbb56396334562c083156129ae255b19d98558e4bfe5587eafe5581c149557de4d655734f2f556b5734553927a05535f528550f23d65503f5b35503274c54f84bd554e1198b549ccc0d547c6391546ec1c254563f43544745075441cf985429f515
  | 5, 16 => 0x5ee868575ed88e805e90dd045e8f4b545e7b47735e53470d5e20c5435e1f61355e08e6f45dd117ae5dbfee875d86b6445d75b4d55d71c5145d65d8605d50dbec5d145e7b5d12f3e35d0305435cf550335ccce7285cc01baa5ca16c415c9c397e5c99c8285c8350785c6282af5c43dcf15c2786c85c15239c5bf490725bf274af5be7d7405bd0b4c75ba9040b5ba4add15ba1348e5b9f66d25b81a7db5b7fd96c5b699ae15b6286d15b5f0ba35b34a1795af9c5745aecb3da5a8f55f55a2d05c35a26b5b15a24f08c5a21405d59c9daab59b56c0c5994db015994508e598914af597e13325973dcdf595d1ed55924c98559238aa759208bb75917c2f758f24368
  | 5, 17 => 0x64dc7acd64a1842f649634f164743ac9646ab2876448a0d7643b9054643a1ecf6436dcee6419fded641806636414efd3640d60c363fd51fe63fba17b638949b2637b191763673b7b633f83ed632e16306326d20f632505a662f4508162f4476962bb83876292cbda6290f993628966d26272ea19626abab7624ddb65624d72bc6223b9cd62218e9a620e58c4620c529b61e86eb561db1af361b9ffc461b80c7b6195264e6185efc661851b5c61782570617076be6145b4b26127e9ec6103f2a960f14de460d7a3e760c856b66093e2336085fdd8607e329c6050b1ef602000ba5ff831fa5f5e8f6c5f414aae5f1a13df5f0fec2a5f0e34c95f0a54745efec74c
  | 5, 18 => 0x6a9c8c256a913dd46a9038d86a70b4896a6236026a3bd78f6a3940596a1b5b6f6a0b4f3a6a000b7f69e42c2a69c630ea699fe7dc6999cd86696d3d7d6967a6eb695ebef6695ce5f1695b9e9e69394a2b692775bd691e9a3168fae5b468dd355b68c23ba268b6b29668b35ebb68853b7068515bb1683ce83d6805482b67fe063767fbb2f267f81c1a67e8a36267df940967da0e9267c0b09f678b5f796788e5bd6788d6156785d56c677b2c1767676686675c0e706754cb7e673868396708f20a66a693b666a09a17668b5bb06687e86d6642ae6e663d428a663aa91c65f2717365d6526865c7aa1b658dd53865763413654d2e74653a753b65095d1b64e2c97f
  | 5, 19 => 0x715fd83d71564c827124c4d2711b206a71027ed970fe634470e9895570dc0f9c70d49b1270c192b670b3b0fd70a2b6527052d5767042aeb3703057d6702b39057011a1e2700779726fd492c76fb945736f84fa646f4ad2ef6f3a3e136f226ea46f152b5a6eedecb56e704bda6e6574496e485a466e01d2206d9ec88f6d84bdb96d7d962a6d6eac156d6a1b0f6d4a0a796d3ba6836d2ac42c6d085def6cfa683d6cd4e9f16caf8acc6ca272676c9932b16c7ba9796c5b9cd86c0951b06c06041e6bceb6f16bbb7bb96bbae6c36b939e566b7540256b74f3c86b4ee6fc6b4caa3a6b32f0b36b2363dc6b06f9bb6aef3cbe6add3beb6aa1fe626a9eaf9d6a9d4492
  | 5, 20 => 0x7675673c766353ea765fb8e2765f08477644a0af76209f8975cadf0375b4fefa75a54910759b09b77587948475861d387571f030756e06a3755b913b7557c86275405a48750d3b8174f44f4c74e9ea0d74dd90d974bc4c0074b5709c74b428d974aad0b47480fbe3746baeab7467a6d3746103ec74558d007409c47573facf8673fa1f1473f0df5e73e8ddb973da8f9173da19cd73d9ce3973976cac734b2e8f73477f697340100c733badaa7304ca8f72f110dd72bc243d72884c80727b108972779ae77267c23a7257a2ad72463d927238369e723653cb7233a974720ffce77202bd7e71f99bea71e385e271c5ded571bd12cc719bfe7e71885f5d716998e9
  | 5, 21 => 0x7c5143b67c422f167c3f35197c059e657bf713817bf579a77bee5fbe7b88e9267b566d317b3ddaba7b3b543e7b2ee1787b0ed75d7aca8ac47ab9000a7aac06f57a915e2a7a7f967b7a7628de7a5a36527a51796c7a0d6f9179fef3b079fb1ed679ee849f79cc64e479ac76a179ab4c0279a9e6e6799febe77983801d794d95c3793718f37930f3eb79239eca790b2dbf7902827978e935e978dfde1a78d904a678cee4fc789f49e47883ad50787583cc78629d2b784fae8a782b31b0782883f57820855a77da2e1d77c2ca7b77b1befe77ae3ac7779d780e778ee3d37785305d77778e217771a72177694e8f774f03d876ef133a76d3e72f76d1601076d0e937
  | 5, 22 => 0x811e7b02810da72f8100e9ab80f62bf380e166fd80c7402980ac693d80a9f39d805d96f3804bce42804b7485804b5e4d804817a18047489180403c2880179c387ffc54247fd6c8787fd035237fcd7f567f95fd967f7b5c907f6b98287f58df3d7f3ecf357f39a4a27f37cd707f1200997f0f8d2d7f0f28947efbc6e77eb91f7f7e99f1367e8ca9007e6d46417e6c068c7e69ed027e4c79777e2a526a7e230e667e1d53697e1393147e0533df7dfbfef97de94cef7ddf3a627ddecce57da9e8317d9c61097d8c1dd37d824e4c7d7a87077d74e56b7d7319467d65bbc77d5fdf887d1f67127d16da2b7d08d2317cf108477cd1a2537ca07b3d7c7631ef7c7392c0
  | 5, 23 => 0x861f800b860b8e4985fbe12485da225d85d3713685cf774a85bc70d285a42624859091ad85763bd3855d3dde85474197852d99d28528899d8521282e851ee7d68505da3e84f4361a84d0b74684b4907c8499c4f48476a3318475b4cc845da261841ac2d88417906084006cfe83f39a1d83f3391c83f0bf0e83eec34383dc15e183bbde5283b759b283ab595983a1c3e78359208583492a7b831e05e482d89ed582c1163982b86746829d4344824b70a682460f7d823db00e8237636a822238128214bb8381f3952881e655bf81dbafd181bf7ab581bb63aa81b5bea481a85145817f96bf817a02db815e2ee7815bef8a815b2826812ad0648126e09d812664f3
  | 5, 24 => 0x8a85569b8a78a0248a6ef0798a6718948a4ff27d8a4db8758a20a8508a1ca12d89e535b289dc036f89daa76989c1130489aacab589aa4964898ee443897cb6198972dde9894bb33289428a35891ab13489123273890f97848908d1fd88f35f8788f1679688ee2e6188d3e94f88c506d288b5cebc88a6d258888dfb50888b6d3788558bb98852af8c884345e9884161dc8827ea9b8819156e8818bbd887c806b1878bf293877cc3d6875bd394875addd0875a804c875793ae874f3880874f37fd874d2ebb87202662871f7ae486efa4c786eeff3d86ddb76086ccb0f086c9f84b86c775f086c1985586b9ccbf869d5c31866a24f7864ffd1e862d4750862a5f51
  | 5, 25 => 0x8fedb9c88fcc47968fab80188fa78fd88f9badeb8f809e558f7463d38f671bd18f39f2098ee847118ec50e288e9740b38e64f2418e5187068e4c2fd18e38987c8e1530398e06e21a8dfe2e0e8de4d0058dc61ca58db25f6c8db033ce8d7c198f8d7b2b118d5fdf288d39962d8d38f7798d2743e18d1ecfcf8d14fbe18d0c93f08cff462b8ce386338ccf27008cc440548ca311ae8c9f7b288c8c51f18c7e27808c66afeb8c5f61dd8c433c348c2e96908bf6d0df8bee6ef98bd911e88b8fac198b7697f08b6a8fa08b6391788b512f818b4b46ca8b475d288b3779448b0f065f8b07b6098af7657a8aeaf7ed8ae8acbe8adb48ef8abd83028aaed0ef8aa6a8f2
  | 5, 26 => 0x973bc30b971cd0a696c6f20796b682fb96aebd29969affde96851063965b9483964e9f2f96442b3296435e07963c6560960dac1795fc924895d9e8bf958ae7c3957b3cad9560c7289540e2429523ba3b950cc4b394f8ee3c94f46ef594c087e794bc5109948a35f2945cd212944a54d99438e61e94300fca93f5773093ddbe3793cb136d93c0189f9340b1d392eefbfb92e7e51a92bca19392a57dc6929d615d9283e391924a49ca9239c36892080a5f91de590a91940f46915e32e191117cc09109128f9102134390f2bf5f90ec029390cd0a0790beff9890b5df5e90b01c4090674431905dcb44903a4523903a3d03903581b690329d4b90059b838ff3ec10
  | 5, 27 => 0x9b94822a9b9126049b5e63c89b4bd3ce9b2edf0b9b26d99a9b1f88879b07f4bf9afc30bf9ad316fb9ab88b319aa849f49a8ef4e49a8746f79a7f4efc9a75398e9a6e3e129a52e0029a4e2b029a4671399a2f6ed59a1018a79a02f1149a0070e999e6009499db885399d3b90699ce92b999c4a78a99b8252d99b44ffe99a9700699a8229c9974f7c599727ca09968227d99524fc1992c5e949928c6379916cba8991507f398f86f3d98f5cab498e7d27998b0d8f298acfca398740f3a986ccdaa984ed8b59848a39e9828e78898051aec97ffaab597e8ee5197e51aff97ce510a97b234359785cb3997790c729768120497670b6f97605c179746d51397456675
  | 5, 28 => 0xa1974840a1752e4da1679fe0a1623663a1545c15a151a0a1a136256ea1201f81a119d1d6a0f2c420a0d78a23a093d134a07f7a31a0621123a05749afa03f44ada02dc47aa025dc41a00f4a8e9ff2a39b9fe022929fb5b3199faf1a6c9faa50ac9ef8b8099eee39c79eec424e9ec7bfb99e8a78219e70ee759e61ab139e2f6ec99e158dfd9e11d8a19e03cfe09de8586a9dc187459dc10d979d8771409d822e399d52ae009d4203119d2d75349d2bf7bd9d1181569cff1d889cf7cbc99ce2de6c9cdbd1049ccb5b5b9cc326029cb124819c7eb72d9c6beec09c52260b9c40e1de9c13fa6f9c12d51f9c1250d09be13c319be0c2be9bbcbeab9bbbb7f39b9bb281
  | 5, 29 => 0xa71114e2a6f43090a6e40d3ca6c1a557a68c1d38a67f1346a66ce527a647ae63a6470663a642fedda6272306a60e6fb2a5f4b274a5eb0e24a5d70180a5c0ae10a5adcb2ba5a85e96a581f60fa57ee166a55eaa44a553bd73a54bd682a5021eb7a4cd3008a4c13f47a486e448a4731c75a45d64b3a44dadfca43bb72ba432df43a43183daa423e3f2a41a642aa3f49016a39dda34a38b8ed6a386be2ea35fae43a3596a41a321d848a2ef7b69a2eae990a2e795dea2dd4241a2bcb97da2bcad8da29be321a28b1381a27b6e67a279d028a27891c7a2730250a26d1130a26b16eca25bb67ca253a806a240c6d0a21d48e2a210ef59a1f77ab6a1eaf26aa1bb1b15
  | 5, 30 => 0xaddc3703add23473ad6dc8bbad67f9d2ad618439ad4b883aad446995ad20be42ad0e0b3baccebd67acaf4a1dac8c9351ac891e61ac5c223fac54b47eac42cbf6ac083ec7abfde186abf63d2cabe88c94abdea505abd2a37fabce9ac0abc68edcabadd73eab853c43ab7528baab2b4b55ab1c227eab18a5f1aaf586e1aad70088aacffaf6aaadcd7aaa9d02ddaa911a59aa8812b1aa36a80caa31cd7caa09d703a9f07295a9ddb1eca9c2c399a9a83d90a9967bd3a97eaa4fa97404f4a9487cf5a8e9e1aba8d88e0ea8d79abfa8d28ca5a8cc58e3a8baeed0a88e11d9a87fee02a87b3343a8263a7ea7abda83a7a150eca76b5550a762bf39a73149c2a7129bab
  | 5, 31 => 0xb434367bb4167784b415ba7eb3e5689fb3b5c977b3ab8987b3a362b5b39c80b2b34cf6c7b316a4b7b30788f6b2dce8f0b2c8d4d2b2c15d8eb2a46e47b29d798ab2809534b27c3b5eb27bed9fb263da48b255c1e2b241322eb233fddeb207a74bb202e033b1f51695b1c3ba23b1c36bf1b1c2dd22b19a027eb1972bebb18adf89b1453505b13086d2b10cd9b3b0e8137fb0e2aeb9b0d65fd4b0c7e3f3b0b48dd5b08ed120b08e3179b07d83dab06d5e25b047f661b0279f30b0051cdfaff08d85afbd3585afb42820af95f707af5ba23aaf36e384af292b5aaf140347aef4a2fdaee9759daee6a28eaeccada3ae9bd36fae582b2eae2d1eb2ae0b0404ade5d365
  | 5, 32 => 0xb998e4c9b996403eb9847b3bb9670191b941e658b93ba438b92b535cb902270db8fe3c65b8d14fd9b8cb6887b8c6d0eab8c30826b8baea47b8b97b9fb8af4602b895bbecb8921290b85f6c03b85c6a02b85b7731b849bf19b835332fb82f5870b8236423b80aa5d3b7e7283eb7c69cccb79db26bb77d5916b76499bab735216db7190262b6fd9823b6f67189b6e1ce6ab6b78693b6ad3819b67de3d4b66f57f9b641224ab629487bb618833ab613eb6ab5f00764b5de2fe1b58c0903b5820fc2b57890d3b56be0edb54c6da3b5238640b519318ab504b0b6b4f56d4ab4e34dd9b4d736a2b4b11282b4a2b181b48dd1acb48acbffb4712bdab465137fb4398aa2
  | 5, 33 => 0xc075aa7ec05b0e96c0585df2c04523d5c042d940c0289737c019837abffaa197bff03545bfde828cbfd87abfbfca6228bfa5f1babf8377dfbf3d9745bf33c7bebeefd619bebc9082beab2bbbbe46b814be411cefbde9dd0bbdbdf04dbdb7ef80bd5ce6b6bd2f65fabd07c307bce73f44bce1ab55bce1a743bcb7a3c2bca7b7ddbc4fff1abc15a734bc095d23bbfca04fbbe71626bbe4e993bbda00ebbb84ace6bb7a0466bb20f0bcbb03a461bafc3e32baf97e08baec0593bae39f1abade55b4bad227abbad00a31bab358acbab1730dba69bfdfba69110dba583328ba575ddbba3c9fbfba2db200ba2c183aba0cf771b9f57792b9cc9325b9ca47f6b99932f8
  | 5, 34 => 0xc538f3e9c538a825c52c01e6c52b9400c52b61f8c4fac4cdc4cf7f56c4b0cdb1c4af365ac4ab8472c48ea58cc452f89fc438f962c4376129c4281ac9c4033341c3ef2980c3e0d2d4c3e09d5dc3dd3fe7c3c0e5ffc39bc964c39a2191c39961b8c384f5f8c37e8ccbc3762ff6c3616675c34e14f1c348c623c3285220c2ffbc35c2d12fe6c2c7b538c272285cc2667a00c25d9c20c23a8437c1fbbe3ec1f0d386c1dc55c8c1d4cb62c1ba5cb0c1b8c4f0c1b455c7c1afe2f3c19f588fc19b3599c197903bc196c503c18bce88c15cefb2c1505a9bc14a296cc0fcd1ebc0f98d88c0e304a6c0cd43dec0beae3ec0b2ca96c0ae9508c0a69d0dc07e8a1ac079749f
  | 5, 35 => 0xca76325aca650abcca638112ca4b3203ca19d206ca1395bcca0fb2e9ca0fa996c9fa1338c9ebe275c9cc61d2c9b3bbc0c9a1bebfc989cd9bc96e6e09c952a516c9511daac9237a62c900c1bfc8f7e9a8c8c8eac6c8b45b12c8a11e39c891b3d2c830ee1ac81bfceac80affadc800e589c7fc316ac7faffd4c7ebf541c7be9651c7b64645c79cd082c732728fc72fd1bec72efea5c7041aeec6db248cc6d0bde2c6bb1f45c6b131fac6aaa28bc6a6c842c6a3f291c6a162d5c69ac814c68b3e4ec670f81ac64d2a52c63d3391c62109a4c610eb1fc5ca9830c5c9a5f2c5bdccb0c5bc1c4fc5bacd0fc5b9116dc5993d4ac57d23ecc55dbe30c5531032c539377c
  | 5, 36 => 0xcf9a85a4cf2861d4cf271193cf033fa0cefdf0b0cee7c24bcee5c82acec50ebccec1bdcacea28154ce852acece5bc79bce5b39edce4c8115ce41885bce06faa5ce04fac6ce02656bcdde905fcdd84e06cdc767c7cda37e5ecd650e9acd4f3fe7cd200a34cd1fbc64cd01c69dccffc738cce58cd3cce0f722ccd6b240ccd5794eccc3f159ccb36b49cc984bebcc842cd2cc73e202cc6d0814cc632185cc5dd17dcc291dfacc1e54d8cc03b411cbfe4f91cbecaa7ecbde168dcbc8a7c1cbc232a9cbacf693cba2d330cb8bf7c8cb6a809dcb61b14acb3d413dcb3130bccb227d16cb1263a5cb0ff53ecaf1a4b6cae43cdecae255a8ca8d44a7ca88035eca76481e
  | 5, 37 => 0xd4a29cf1d4a24948d477b03bd4383cb4d43690e0d43558abd402c3a1d3eee0cdd3c5148ad3bbdcead3a12a9fd39b01d9d38c9ee3d33319d4d30df777d2842954d270790ad26dca5fd2685966d2580811d24aaed4d24a1241d23be98bd2317bf7d218fe98d2187126d21825d0d1f9e747d1e59c43d1d116a1d19bdaf5d16752fcd164df9ad15733fcd1517e98d12fdafbd12fd0d4d1251bd9d10bdc95d1042e40d0fb16ddd0fadeccd0eaa0a0d0d8ad90d0c61ab6d0c42b50d0b0ff8cd09ca949d096aebad0895c9fd074ccebd056c985d05540abd05369cbd0185029d017c0a6d0087091d004f9fad0035ef9cff7364fcfccf6e4cfb7778dcfa69c62cfa5f860
  | 5, 38 => 0xd9fb53e2d9f1c228d9e81cd1d9c3cec3d9bbef07d9a7f921d99e2dbad9967bbcd96d212bd9541e6dd9445eaad93a2ed3d8dad951d8d7d86dd8b3e2add89d5a9cd889d8c8d8840b58d8604dc3d85f0ed0d85b3a7bd854a99bd83edcdcd83e1e90d8322a4cd81c8a7cd7fc7cb9d7e25848d7bbed94d782b72bd76560bcd7533b24d748e4bdd7389edad70e73a2d709fccad703d35fd6e51d72d6cd2a39d6b9d5d3d6b7c556d6a7b4a2d6895655d683ab17d67bb3e5d64fb612d631befbd61b7b42d60e4b84d5e8b0c0d5e4bf9fd5dd6c4fd5bfb015d5ab2780d5a1d5f7d5956cb1d564fc90d5524314d54bbbe5d53082f5d5249a15d508be3ed4fdee67d4a7b074
  | 5, 39 => 0xdf95cb3ddf908a6fdf8b67b1df816bc9df728709df5667fedf540b0cdf509c12df3cc96ddf3046ccdf151412df12f3d3df0f1400dea137e2de82c542de74234fde729b9ede62a665de4f6bf8de4d2506de25209cde23d002ddfbca41ddbf89d6ddb36786ddb00eaadd7c52efdd70ac43dd69ea3edd665c13dd1ecbbbdd0977f3dcfecb98dcfe547adcd99d23dcc48f63dcbc049adcbb6eb6dca9efc1dc8803cedc6ed760dc50a055dc29c269dc1df8e9dc175575dc06cf34dbf8534adbee0d33db9d9f22db47c853db436d6ddb3ec1bcdb329806db154200db1234f9db0e381ddaeb7b7adae46545dad23c14dad10388dac0403ddabf6613da7dc695da47004e
  | 5, 40 => 0xe53f66a5e52d6fcfe5162d11e50ae3b3e4ff5923e4ec4c8fe4e37913e4d389c1e4cd5e10e4897c93e47adb6ae469d96de4688b82e45b195be4247bc2e42154c2e413980de4052178e3faccc2e3fa269be3f36e87e3ecac2ae3c4e911e3c4cbb8e3c19607e3b7d54de3b2fb25e3afdb7ce3a93bcbe3a1db13e384e63de36e270ee365840ce32efe4be317c7a8e2f755b6e2e0d20ee265144ce262b980e24fb4b7e2331194e22235b1e1f43b98e1d34ef5e1c4a55ee1a07b3ee16ffaefe1517398e151259fe1496ed5e1314b0be103edeae102f832e0da3c6be0c1fce3e0bd2d49e084e2d5e06f7b0be0676549dff0b675dfec7bdddfae3313df98826adf97d41e
  | 5, 41 => 0xead7ac90eac98753eab84e1dea8384ecea65fb68ea597ba2ea467b70ea45f654ea34e296ea0488ede9f5e9ece9eeba51e9c742bbe94be845e94aac45e947bebae933240fe91a803be9192495e90db372e909edbfe906627fe9048269e8fc13dae8d800fce87ace30e877db76e86f2e6ae862f0aae8473079e83841dce835a5f0e8213484e81e83d6e8182197e7d5c9f6e7d23398e7d0f6c0e7a6f6dae79efd56e797df91e7775724e771ab6ee75ff199e74bade2e73635e9e716ce67e6aeb811e6a0ed58e694a2bfe676b125e6769a17e675f662e66a2751e621efa8e605d09de5c19998e5b90b7ce59f689be590e1a5e57af04de5700a38e5514c4de54dbe22
  | 5, 42 => 0xf1372733f11b12fbf10c0faef0d1341bf0a8e274f09c0ebef098f0a6f08fe0c8f0821547f0819c93f056fceef048887af0412017f036f7a7f01efa81eff8a632ef900492ef7ab8b6ef37c8fdef01ae08eee5fa84eed2b936eec1c836eea35a8fee69c6ffee66a2aeee53680aee42b8c4ee397c32ee389706ee2d01f1ee01144aedd77de2edd17151ed7843b4ed6b0066ed69f3e8ed288e60ed0ec940ed019b44ece3d750ecd1f09cecc8b0e6ecb62300eca69c71ec9a9eb2ec95dbbaec874142ec4d7b65ec3296d3ebfb9434ebd9f2c2ebcefac3ebbbc529eba471fdeb96f7ffeb8f2b5eeb82ea97eb6ccd5feb52e211eb13a964eb0b7afceaf7426ceae8ac20
  | 5, 43 => 0xf6e873f4f6d3256df6cd9079f6a92a45f6a16b02f6378bcef630dc95f5f56a1ef5f3ea2cf5cd07b4f5c2784ef5b3e823f5ad070af5a3ae2cf59b4535f5905df6f58580c5f56bc4eaf56111d9f54fa17df54e0377f53b20acf5315663f518b82ff516da2cf50645c0f4e08a2ef4cb1c84f4ae12a4f489fb58f483127af472051ff44dd2e0f432d187f42cad6ff40604d5f3e9d96af3e6c82cf3e21d1af3dd1322f3bd9fd8f3b49821f3aa9b98f3a43f60f39cb50cf39bcc18f3933f92f390d192f36fc72ff355972bf348a55df33e7ca7f31efbccf30096f3f2e49ec5f2e3153bf2cb9900f2b59321f2aa4fdaf28aab66f226fbacf2106325f1839504f13a6eb3
  | 5, 44 => 0xfc8e4669fc734710fc7070d1fc1beea0fc1b3951fc0e9d31fc08b91dfc05bf51fbc47531fbbc520afbb03e15fbafa610fbaf0842fba501e7fb96f89ffb95bd7cfb8fc952fb78b41bfb6fd004fb138712fb0ab932fb0142d7fad8ba72fad75997fad1883cfac5068dfa802601fa671cf6fa2fa497fa0e5dbbf9e7f4ebf9e429dff9d55f26f9ca02f3f9aa2d9ff99f289af998a1b0f94f87e9f93e1922f92cb8c8f92708f4f905d9e9f905d6d1f8ffe83ef8f35386f8d41456f8847b3df84e99c9f83ea9d6f834e219f82fffd1f80a16fef7efde1df7efdc7af7e9c12ef7dfe3c2f79ed18ef7988476f77e820df779739bf75d5551f732b889f71383b5f7058347
  | 5, 45 => 0xfffe066ffff1790dffe60102ffe5ce5affd0fbffffc60e94ffc57bcbffbd0f3affb9db04ffabd8e4ff98abdaff87218dff82f869ff712399ff6c9974ff6abfbdff4c8548ff34e32eff28ae8bfee2574efecbf0c9feb9982efeae921cfea3ae6dfe99d599fe910db2fe8ea629fe88379afe7bf7acfe55de20fe474065fe2c0afafdff0174fdf9e5f2fdcb4bdbfdc95d83fdaa053cfda6a9f4fda60a58fd91bd75fd82a744fd6ce2d4fd64274dfd4e5861fd480828fd456736fd16ceaffce895ddfcd41611fcca0252fcc7ec3dfcbfc916fc9954b9
  | 6, 0 => 0x78bce01076b6a8e076b11d407650a63075c95f3072147d506c9d73206c2dd5006bd49f806b9e02706a5dad8069463560681d39c0670b57b0658d26b05fadf0705f3a13e05ef3b8e05c660260567fa510565955605615fa3055c0a190557d8db0554085d0551f6fd0535d86f050e95af050bdd0a04fa3f9504ef3baa04cef88a04a96fea04a75ff304023b9703d0636c03ac249f03948002037860f70364973b03592334034befb902f9ec8602f0d43f02da419502b0d79202ac972802a69759027b432e0271b829024fff220237563b020aedff0200e1ab01e896fd018969be00e021b900c62e1f00844599007eb38800463176003d46f100380af6002c34b1
  | 6, 1 => 0xedf8f750eda7d8e0ed48efb0ec05f310ea142360e56dde00e3c34370e2183df0dbf77d60da900900d8687440d43751f0d41582d0d2483f40d1e0cd30cd64ec30cabb50a0c6d4c4c0c16c1c20c10b86f0bfd10730bdb54c00bb8d4ac0b7f9c690b61a7a20b5c18b50b59e8440b541b320b510aaa0b42cd820b2ce6710b22aa340abfbc570aa39c660a82b9610a69a9b20a5a9dcf0a5761ff0a38672e0a07784409e1a8c709e0f31409c164a3098b7594097f4255097e0706093c1f17092a3de809019cd608c2985908b036a7088a457a0887ad0d087ef697084674bb082faefc0817d1d108161621080bd7af07ff569707fe25ca07a8c91b07a80251078fb7a3
  | 6, 2 => 0x14a1cfb5149455241463c7f014441b8e14298bd81429475b1422af901412e86613e889c513affff3137eabf9134835e3131d12f71307c2dc12d115f712c7046112ac3a3012a8bcce12a034e412a0055c129c0d1d12946fd3128e379912863df512720e681247edcd122e34fb1212edd911e9b2b711e343ee11da660e1190f8c71184e4d21184735d1182c6e9117b2fc8116bace1116a64391151358c114d5ad8114476c1113fa3ab11146bc310f52f2610e1626c10af052c1093cbc410864e02107ba82710222f101017110b10044b540ffa76940f8522ac0f84eaa20f73cf570f4a04650f43f8020f2c55f30f0eac030f0a2ca10efe0b3a0ef4e94e0ee5c09a
  | 6, 3 => 0x1da6a73c1d6b46321d19c03e1d030f481ce5295c1cb356241cb2e92e1c7cb5f41c53bb671c4b29ff1c37570e1c2f411c1c1beac11be908e01be6d34b1ba45dfc1b8a670d1b4d7f1e1b4bbe1f1b3d28e21b3158e81abdfa251aaa505f1aa61bec1a9fe2901a4840b91a377e811a28c2a41a1b65df1a05f81e19bd0420199390e81965ede9193c3ca21930793e192df72f18dc913518c9197218c133bb18b1b33e18a997431889ff7a1885c24b186289a21856c1a917e5a7ad17d907fb17baaa6917534a9d16ecbacd16ea7f8a16d10b5616c1844516b6ba1b161ff92c15cd944a15a65e781561ff3b155b3c81152c435215250feb14f4ea4614d4a98b14a524e0
  | 6, 4 => 0x25f1deba25e07a2c25df406825be101c25b77f3c258c7f27253f0d2125272f9b25268f5824fed63524ebf29024dd032024c8365d24c3d7a024c1317424924095246cd26b246aab572466a900243735a623e5c1c523760ef323570c84231e836322b518b522a81639227b7ef52274afab22378bb22216ae99220d5f9421fb607021d6d25821878bcf2105b0202104769e20e1feba20d5d3b420b4e70f20b4a5ca2090380e2046d4e81fe77f5d1fe34da11fcb37781fca0f1b1fc791461f4563121f21b31a1f1b63b01f13bc761ef70ec31ee8ec261ed2190f1ebfdf401e95b6a01e51c2711e3884141e34d27a1e28b8031de8a0681de01bef1dc98a3c1dbeb0c8
  | 6, 5 => 0x2ca23b6b2c53e9502c456d6f2c39dbcb2c34fe5e2bfe9cd42bda67e02baf016a2ba15dee2b87f63d2b87f4272b7e35062b6dff4e2b5e9fe22b5874202b526e412ad6f0d42a81a15c2a6a88422a66ff192a4f74dd2a2df1172a20a7dc2a0cc5622a0c979629f4b48629dbe4322980714529676491295f9a5729446a8329282edc28f3baf628e2180028d9584828cb07e9288d1170288c814e288ba39d286732a1284e511b284cafa0283f931a27f1edfa27e9cb8227e1837627deac5827cc96f727ab8edf276fbc2e276eca5b275e2983275d16ca2732949c2702c5bf26faa29826b94a3c26ae209226a7344b26a60199268829d426645027264570c0264098d3
  | 6, 6 => 0x32be52e332a9bb1c3291d80c32761b3a3268995b3259fc2f32585c433234783d32274d5e3224325832008a2931c6809b31bdeefc31a96bab3190de7c3169afc1314fc4ae314ec6a0313a26f5311d982c310a6c5f3104b0b430ff993e30d3a01930cf3cd830bf5dbd3090f7c3308b8d4b304d1dac3035b88930341d6c2ffa3a502fd910aa2fd3b18c2fc1e6f92fa7c9572f92f0ee2f917a772f5711392eca80432eaf42e42eade8092e8223a12e5e8adb2e4c18242e4910ce2e2b84782e26a4a82dfee0f82dd0172c2dcf50622d7eac952d7439532d6157ac2d5f84bb2d514a8c2d4599c22d2c84582d271f922d1da2cd2d1ad0ad2d0c54cc2cf8feae2cd341f9
  | 6, 7 => 0x389ddec838870335387b2ec5386f3bde383f88cd3837a2003829ecab380480eb37ec5dff37be753f37b306d4378bca193773f1c0376561953740af0b372a185c37280ff3371c7d373717310537062fe036f7006636e03eb336db4df636d93da936aebde636a8270e36905ee63685a835366985b0363d37ff36290cfd35e94db235d9d04e35ba75eb35b3742635ab726a35a67e79359ee530359b177d35865731358231293571527635660ea435647fa335543ae8350fd96034f3b6db34e7ad4234a7fb5e34a3dcdc349fe80a34727d5a3464017934337f78342ccf7e3423d1bf340c055d33c1c9ef3376f8993368a63e33290ad63304013532f1a8f232e9902c
  | 6, 8 => 0x3e7ef5103e6d0a443e6a7bf63e51fe3b3e453eb43e32faa33e243f373e14161c3dfecd893dfda9d83de802233ddfa6723dcbf7773dc1325d3dbd11af3daa0b373d80133c3d6993383d4142c43d29a8c93d031f173cf73b6f3cf2da333cf15e1d3cdd8e573ccba3f23cbe6a613cafee803c9a9e9e3c9177783c874a193c59a0cc3c51eb423c4b63883c22f3653bffa80b3bd37f5f3bc9815f3b94aa723b8fd7923b7a7d2d3b4c5dfc3b3a508c3b1726643b05bce13b01015b3acea5463a98bcf63a5f35973a413cd939eb2b8d39e3185639aa8b4139a731c539a6d15b39a1578f398a337c396b887c395184ae393578fc392bb01d391e2d483915b90438a281d2
  | 6, 9 => 0x44bc63f84497508f44606dc344504b724440a243443aaff4441e71a9440eaeaa440c880444076a0043d5dff243d2ad9f43b644c3435f2ce94341fdd5432880044318c4f442fc591d42f3772a42e8636a42d32cdc42cfaf2742b2771e429c0f9042919b2b4281a46a422508f8420f090942008d2841ff3de841efbc8b41ddae2341c9e20c41c119a141b2dc8a418dd568417da85541730c30416fd2d1416a1a4f414df177413bcb184118fc9040aa990a407c203440702fd240502a5a4012fa193ffd045e3fddd2913fd129013fc2fda43fb8988a3fa5d74e3f9ed4713f4b285f3f15a0bf3f03df463ee881cc3eda5b853ebf5c103ea5db9c3ea0c7573e8f891d
  | 6, 10 => 0x4d78efa24d7558ca4d6e7b8b4d361d024d089c294cebbc2e4cd56ea34cd3f93a4ccdcd784cb93dc44c7303784c4ce16a4c496ad34c47cfd24c3db42e4c1a32c54c068e794bfbc8094bdecd4d4bd5d5044b6cd2ad4b4e83714b3060ba4b2d2a544b0b11e84a9faac64a85f9344a802cb14a6e249c4a3f4d984a026ac849e7ef3749d5fd75499f955d499c33ba497c72574977f7c3492567fb48eca4ad48db7a3a48cb741f48a242564879d42d4878fb4b483bf7f74838c0374821d154481af5714806a38247e2fba2478b9574476a33fa4762397847328a6e46bab8f746baa3334631e1e845e62f9845dc9cc345d63c984542b963451770cd44dbcc1c44d624ab
  | 6, 11 => 0x557784d65569c50c555ffe255526984555227c9754ca945354c43c7854c1e82654be130d549fab5454991a74548e9fb3545b3fd854316c29540194d453bba80c53a9d19553981a60538b28a75358b3a8534e6da35348443852fc5d3552cc19b8527c93565260e63452554dc15241f28152166f6151c67a625196b3ed5185edf3517c944b51564ae351554187515040215149d911513be7955138b869511f6359510c4b2250737ffc506cc39e5051ca7b505159a95008d416500332434fedf1394fdf72b24f8965244f274c8b4f1c62434ed591294ecd1a174e90eb114e639ba14e5a720b4e1701a04e148c484e1160e44df6cd324dc3fed24dbeb05b4d9ba4d5
  | 6, 12 => 0x5c24a47f5c0f54645bf2a3ec5bdcf5925bdc44f75bb6ae6a5b9199e25b540f715aeddb0b5adbe93e5ad90b695ac7361b5ac1f24f5aadd8ee5a8a78315a6991755a5e2edf5a5acd895a545ee25a403b1a5a331b915a1f9c0d59d1cb4c59ca73dd59b696b459af2fc259ae5b17597b5805596e1c0e5969d50659633c94594ad7bd59264a045909003c58ee609a58b8ea5a5883ea50586d9cc5585bc64e585218ee58495807582605bb57b59390577e281557520ca55746ae4d5745e0fb5743c5bf572fec535721f51c56f38cdc56dfae7c56d3893256bfb55456b21c8456a201825651d7c2563fc4bb56157a295611fd5555d2089555b19204559b09525588cf83
  | 6, 13 => 0x62ae982a62aae760628435ed6257e376624a41766234eb6d6228844661f0cf7061dee02561c5d6cb61ac0b8f6195def76195bd2661758ef56171e0a8612ddc036122b6cd60e1902460d2075660baab6a609f8a34607f8961607ef8a16060e089600a66675ff44c555fe64bec5fd2e99f5fce904a5fae7b465f896f745f5c38815f377ab85f2eb8e45ecd39a25ec004205eb927d35eaf20db5ea4ca835e8517b25e66a68a5e38ac715e2781395e0a6bbb5df820a75ddfd9db5dd4b3a35dd26f2e5d9e8de65d95e4715d8aa9d35d6872c15d5812945d54d8925d541fdd5d5213cc5cf8635e5ce07c305cba842e5c8e153c5c78473b5c64fbb55c4e9cc05c3d04f0
  | 6, 14 => 0x69533a1969391b02692848296907c708689f7e03689284f5687af5f9687911ec684124c668296a20681ddbe96803173867ba4bae679f74c2679cff2267851a74677aa5eb676bb23d675b6b3c6737e5fe671044446709d82f670627f366e6e0b766e4cb6d66d864d666d44b6b669dec7b668aec496665ab48665ea3ad660bb3946602341965dad3a3659a756f659370866590591e65727670655d956e6548f342651d5def64ef0a7e64ebaa8a64b50a2064a0b75a648ae9856487abed647cb2b5642466ff641a3acf6413c5f164127297640a2da86409e5b063e14d5a63dc506a63d1594863c0104b638772796353537263444f3b63104ee562f8a9ea62d8cb5d
  | 6, 15 => 0x6ffab4866fd7b06b6fd5c46e6fcf15526fbba60e6f99dddd6f636ca56f5ac3e56f4507cc6f43b5406f353eb76f2825146f2786146f0092436ef970426ef495516ebfc6e56ebb12366e6b6c856e4de9556e469ea96e4243826e3412e76dcfec3c6dc805dd6dba81756d59d87f6d5066076d4a1e206d2e0d196d24cf736d19a2926d08329a6ced534d6cd9461b6ccd2de26caf8acc6c7ee0866c7da07b6c7a7a396c48ca516c11f35b6bf7dfed6be7419f6bd4756b6bbf298f6ba79c016b9290a56b7c39d66b71e77c6b50ade66b0dce5d6b0a9be56af378836ae3ca936aa3505c6a9e64de6a9b66bd6a7d07df6a7bacee6a7172ca69e42c2a69904ec96958b340
  | 6, 16 => 0x765ac9a976583ef07652ce9476274c9375cbd91375617f1b7535c06e7530ab3d750fce2474c0d01274794602746583c1743bda597439098c742c02fe7424549b73e796f173c2f2e673bdd48373b74bd9736f25887349f420732ce4cd73089c3172d87a347289d0a0728802cd7260c2e372472698723e829d72385b05721ef47e721883ae7206e92771e001d271c9f19e71c71b6c71aee3027194125671740d8f716baba971580bc271426420711aed51710d7dbf71030a4170e7cc5070d93b7a70d157c370ce6c31709d54e9709224a270711e48706fc19e7065e96e7061c3057045930f702b9c2070268df3701c39857008d5c370053df8700210b17001ac80
  | 6, 17 => 0x7cab16587ca9fad17c951e3b7c7fe16b7c7037c67c6e48327c4ffe757c36375a7c0d93f17bfe4bdd7bb594727b91a72f7b1f4f667b0ca6c27b0a1ce57afad4d17ae81f467ade46727ade03d87ad7cbe37ad57e8b7ace9f557ac068857abf8fd47abe1ef27a98b9f77a762aec7a58b44f7a01116b79e2078079b153ad7998894b798c79017988050b798396a77976ef16793d554f7938d30379219e4b790e732b79024f6078f11c4a78ea6c5078d8361b78b798ad78734632784d29f6783d029e783a65af77e9e44577e972c0776a2b537745b3b0772d50a87715f9157709776676e66d3976d7a8b476c5f4a176c496da768eb97076864f3f7676c6d876741570
  | 6, 18 => 0x824fa40e823db00e8205b98981dd580081bf781281b8e7f381aeace1816d8b52816845138162bb0681342ed88109005a80f5fc9980f0633d80ea4d7c80dba07880af646f80ab2f3380aa390b80a8159a8093291b8076a51f8073565a8067892b804d746480455b468031db5980240ebf801f6a197ff9195d7feb7ac27fe2d7367f7fc5137f7dad997f73cc507f596d6d7f5722c87f41e43a7f318cae7f1bf30d7ed822957ecf8c717ec979357ec464f37ec15c8f7ebe36f57ea99b447e64ce977e5d80a77e4f04c67e20e52d7e0f21807dfdfd7b7def3eca7de94cef7dc78b817d5a099b7d4b8dba7d3736b77d2f70e57d2cd8b07cc4384c7cc411c37cbd48d9
  | 6, 19 => 0x887ad221882c72f5882c496a880e400c880cdd5b880b70ce8808503187e929f887e8539c87b5b03b87a4b1ce879a85928786dcb9874f37fd873c1cfb872300d1871bbd4c87195f23871484f086f9556786e5af2086be29fa86ad2a2c86a8be9e867eb67386525567863666d5862eae4f8615e3a2860b8e498604fe9385f5de5b85f3c59185df4dd385838692857ee65685704c65855a9e658532efc9852c8be484bfbd7584bd5b5584bceff1849b6f6384945206846842f68431b9cc842c402683ee11fb83cc4d4383b6318783acab798397f857837b6dee8343d9be8328c91a8309309582ff6ae982bb46aa829d4344828ebe06828431898277192482645028
  | 6, 20 => 0x8f95338a8f811d5e8f6ea3338f6e3ec88f5b0baa8f54df8d8f4000498efbe6ff8ec56b198eb02b828ea58c098e948c3b8e90e9178e2b11c78e2455478e1d4b798e0cb6028e0792878dfd2ab28dd7a62a8daa02148d8d421d8d7f28bd8d721ecb8d586e528d57f0a88d3e42568d2917338cf1c0508cc440548c8438918c7501948c176a228bed86f98bea21d78bceb0bf8bc03b8d8b79efcd8b35b7fc8ae57d8a8ae435ad8ab237968a88cf968a7a9db88a3c4d9089de04e289daa16389d1525e89cec5d189afc50289aec08a896b9d4c895f415d8954ed61894a67d5891054678903fade88fe3f1588f1c14d88ed5e9788ca24d688c506d2888bf2a2888a53c5
  | 6, 21 => 0x958abab6956462af951333b7950e4b5f950e200194e65ed594d8deea94ab8e0b949d0f84949703ce9491d2c7947a9b5f943e93bf940116c093d183e693d0d583937ec6d09377b4189375871a9367baae9367b8f2934f7123934f2dc49347c0039325c7bb9300942c92ed94c292db9ffa92d844a792d511ab92cb97bc92c5af0492c1a64592b3eb6e929a740f92976d29927e640d924ad8ac9232f59c9209d1b391ed490491c566f191c3067b91ba3482917b1e36916c78379148d2e5912b13ee9129b3919124d9019113dddf9110162190e37e1a90d9bb3a90c5170290aa9ed7909dc51c907f86f79071b5d490543d38903a8f208febd8308fd08c078fb3a28e
  | 6, 22 => 0x9dccd3d09dc69d0e9d99ae799d8577269d7ab9039d30b0289d2053109cfa95c69cb25e1d9ca11b299c963f129c2d391c9c24f22d9c0fa8519c04ea2e9bec94a99be878cf9bd087e19bb3769b9ba41e079b9126049b6995939b5f9e549b5a8a139b31dfc29b2a65899aff4b349ad316fb9ab2c92e9a966e3a9a2ff15499fa947b99d10c5299aa55e79990850f995d48269911e12f98f5ebb898dacc5998b5e8a7988fad41988d0e03983a4e7898218669981fcd3b981ab63a97f82f3097bbf10997b9fa0797b13a8e975aad24973548339719de6c9700898b96c064f896bd3c989684fa609683a3d3961d17c695fd127f95f6553b95dd002b95a4dbe0959c81e3
  | 6, 23 => 0xa3625f11a3591f5ba350f7a2a34fd1cea34690bea313a0cda2e496eaa29d76ada296fa28a277b86ba263835ca25164aea247796da2376bdfa234e072a20fb09ea2064d0fa1c51ec1a1c315b6a16452d6a153fa1aa14b3eada133f4d3a118f062a10b85c3a0e4e6c3a0c19d0aa0bf9eaaa0bd537ba0b065cea0b040bea09ee23da099e1c9a0907e3aa074e6b4a059fd58a04d46e1a035fb0ba03327dda02eafbd9ff147ea9fb9dc6f9fb3cf6c9fae04fb9f95363c9f7ef0219f7918ba9f51768d9f4815039f4784a69f3c6c939f2eb7e69f272e479f186a5b9f166fa89ee43e419ece09959ea8900c9e7b79159e6450af9e62a20d9e14e9459de64ad99dd4d9ef
  | 6, 24 => 0xac1a3638ac1804c4ac142108abe61769abca1f65abb629b2abb174f4ab9ee411ab9601a8ab9500e3ab81ec76ab51d2feab4f6ab2ab2f9743ab0df03daaf860f8aade6832aad49ab5aab3b18daa9cbaccaa78017da9a12b0ca9806ff1a950f310a94af74da93a4f87a911f7efa902b10ca8dd5ffca8d8c034a8c7d6e7a8a77323a8a7614ca7ee9a13a7e36707a7dd1587a768b603a72c7a79a6ddb94ca6d6b280a6cff7bda6cb7f7da6c7661ca6c0a950a6b56ba4a6ae6cdea6768364a660d64ca63beaeea60f090ca5f57cc0a5da4240a5c80871a5c26085a59e3740a50f8eeca507b51fa4772391a456db70a43d5436a3cec7a3a3b64390a39ac362a37da0f2
  | 6, 25 => 0xb16928e7b153004db14b4590b0deedfab0ba4961b0a89fbdb0a1134ab0977828b08d31eeb07cd920b0639ba1b061798eb04b3357b029028eb00a8157afea4c95afb9bfd8afa76697afa33976af90ffa7af8bd443af868f6eaf499e82af47bc4baf350eceaf2f8ca2af2f0f9caf2e22ffaf1cd565aed56482aec01db7aeb1faadaeb1a1d6ae989ab9ae96fbc4ae7a07f8ae61604bae4b558dae0ef082adfc874cadf72673adf6b7d4adce3011adb9bdcdadae2acaadadd3b8ada098f7ad9fd22dad8397bcad818e10ad6f3095ad4a4ee2ad3bd301ad24d17dad1b7bd0ad1a5e2cad1a0d32aca84f4daca10b94ac673b99ac3b6421ac2e6eaaac2bb3aaac1e9f85
  | 6, 26 => 0xb75b4782b749d50ab73c469db70acc2bb6ecff02b6d62080b6c808a4b69903e5b6616a07b655ea40b64d4868b631aa61b6187b80b613eb6ab5faab07b5e81111b5daf09fb5b4c94fb5a56922b5958cd9b579a136b55ceac9b54ed320b541d441b5238640b5233510b517311bb4f845a4b4f77edab4e7f90db4d77993b4b831e8b4b82f0db45c8f06b45973bdb4577aafb4457c08b4424b6cb41b69ffb41315b9b4036fb8b3ea34bab3d8daafb3d8769db3c9bdc5b3a676ceb383ff86b37d63b7b36bcda5b366ed87b3392809b3190e61b2e62e31b2cfad33b2a00218b28d890eb27f034db258d772b21f347db216e21fb1f5fed0b1b5697bb1a9cfd4b180502c
  | 6, 27 => 0xbf5b7fb1bf3fcb31bf2535d1bedf7f89bed46111beb90397be89e10cbe54096bbe503e6bbe226af3be03bb70bdfaf221bda85c53bd978469bd95ac63bd906777bd79b969bd542918bd4e3e11bd022278bd015709bcf79bccbcd0a775bcd077d4bccf5b1cbcca846ebcc99208bc9d13b4bc9980eebc6b0468bc52721cbc17a59abbc6a8c7bbb2eb62bba480ecbb9554cdbb43ec11bb286430bb1cdfc7bac9ea01baa1d6c5ba90d4b6ba750be7b9b6ab6ab9724c9eb95b64ebb946b0c0b945c732b90b7cabb8c42226b8aa7becb8a218e7b896bee0b857eb1fb854ecfeb8448a1db8425026b840dc95b83fbda9b7e59616b7d35c85b7d23254b7b9263bb79ead30
  | 6, 28 => 0xc5993d4ac5653f0bc52d6e65c502f818c4e805fec4cdd8c2c4c583e5c4a6730bc49eaffdc47e1d1bc4776313c4596798c431d6abc3fc8378c3f15fffc3ef2980c3cca8a8c3c7fa0dc38d2943c3800e3ec3789f06c36f2174c3673816c35d1c3dc357fe39c3423f12c32e2226c30ca198c2acae93c2940a89c2748c74c254872dc2355537c21772b3c20b475cc2092a8cc205407ec1f4d389c1ed0db7c1b34bc2c1b27198c1b1a64ec19b3599c19586a6c1790861c170d21ac1438dfbc12e12cfc1215941c0da173fc0d2100dc0aefa8cc09f1559c09e85b0c065c116c04e4038c043423dc03ca2c3bfc27170bfab8a6cbf9ba0aabf976a56bf7fb406bf7ce44d
  | 6, 29 => 0xccc5ed03cca5f06ecc82ff76cc582264cc40c9a7cc3674dacc323b7fcbfdef38cbfcc6d7cbecca1acbd71044cbd221c2cbaf4f18cb96fda6cb8d0299cb82b661cb158435caf82cfdcaf403a7caedd847cac0797bcab7f496ca91e13aca77f1c2ca3c38fdca39ba3cca0e315fc9f08c9bc9ea613bc9be7cc7c987d8fbc9780972c955446dc9519f0ac9476b55c93dd03cc908c267c900aae5c8eb63bec89d7b8fc89b3aa8c86a484bc848adf2c8428493c808a49bc8017690c7f433cbc7ed25cdc7c050a8c7bd4a34c7bd07bbc74c5ad8c742e1c0c71db7eec7052d8fc6b06b64c69c2b72c63b6b7ac631ba9dc62a92a9c616e36bc610b044c6021f85c5c425e3
  | 6, 30 => 0xd4c4de01d4c47cd6d48c9e9ad4822a8ad40f3907d3fd9d1bd3c166f5d3b983d1d3b0dfcdd3ad3bf3d3944dacd33c00f7d33876a8d31f4673d31eef6ed306fbc5d2b65212d245ed96d23889ebd1f60e71d1ea4df1d1e74db8d1cab815d1c63222d15d7993d1566fbed148d45ad13901d9d11cdc94d0ce24c5d08d6518d0894ca2d0864071d07dd85fd03db7cad0305642d029e6a2d0289070d000bef7cff14dd8cfed20fbcfdc8b39cfd6b852cfd3b40ecf93d6a0cf89ee0ccf6fd468cf6dd9b5cf6ae6fbcf179643ce8e225cce84e14cce76a9f5ce6a62a9ce63bf4cce293a1ece1a8bbcce09d9eccdf80ae0cde3b5d8cdc197b0cd93f8ddcd85b4dfcd021b4c
  | 6, 31 => 0xdcde2284dcd8530cdcc752c4dca14ec6dc7f4948dc6ed760dc6aec51dc0825b4db3264eddb20b1e6db1cff59db0d9aa6db0b1b9ada97b7e6da83dd17da769c1bda6c42bfda5dc6deda2b4f54da294b30d9e0fd21d9d0d089d9c01ce8d9b635edd9967bbcd9954cc5d95eb904d94787d2d92b0396d8ffc3fbd8d86d5ed8c66719d8ae1c6bd84410c6d82c4819d8278c8ad80d0df5d7ba5b6cd7950561d78489b0d72b60bbd6f41fb4d6b7ab63d6918e55d6763da3d66f3bded6696165d6026d6fd5f4b98dd5f295bbd5e8b0c0d5d1e85ed5b84db8d5b4d3bbd5a374fad58aab3ad57d319dd56bc4d2d55cd284d546738fd511da0ad4fef663d4e97d5bd4d7944e
  | 6, 32 => 0xe3a1db13e370786ee3662cdee33915e7e323e6a4e3177d95e30efa25e2ed9a8fe2e9aa72e2e50af0e2c28922e2a213c7e27f19f5e2590ed6e24528ede23d05c6e22ed3e8e21ac341e1fdc4b7e1f083c0e1ef6493e1c236f1e1c1513be1b83298e182fc01e16ffaefe153dbe4e14eea49e13719a4e0b8aba2e0aa317be09d3924e08b6b0ce07b4dc7e05a858be04c681ce01fc44ddff8e56edfe459a6dfddf97bdfdae832df83f4c6df6e211fdf5d29e7df4f65fcdf380192df34bc08df17f2addf04a407ded73cb3dec7ed99de924c3ede91dd13de80558ade682aa6de50c374de4beef0de028f63ddfe709dddd99727ddc09bfedd9c35cadd4e7ebfdd2f1d37
  | 6, 33 => 0xe98e7b52e9752671e9726feee95f2a89e93a5caae8ed3061e8d75813e8cd9b3de8a00db1e871af65e832956de81ffbe3e816bc2de814e626e81327cae800842de7ffec92e7ff579ce7e9b955e7da0a89e7d51ee3e7964c7ee777618ce73e5df4e721783ee6fc7586e6f27d44e6d8d9dfe6d5aeade68f2b45e6804868e675f151e65fcc48e65f5618e6447c58e5d9537ce5d562d3e5d34e22e5c5e683e5c2eebbe5bf87d9e5bcef2de5a96247e5a19da1e5877c0ee57b431fe57af04de5630b0ae547f0a0e542f83be53717b4e4dd6fc7e4c9ac49e4bc6908e499b579e44a3babe449b904e43044bce41af4a1e4136412e4052178e3dba162e3d40c7ae3b79f83
  | 6, 34 => 0xf0995352efde4408efab7da8ef8bf042ef80b091ef77527aef702739ef301078ef042341eec50c04eeac3313ee73db6eee5d5cebee472e57ee3e0cc3ee3206a7ee27f6bbee138399ee12c54dee0183a5ede06f57edd43b3aed98a19aed7b1653ed72202fed6935abed679836ed575de8ed2a5a4aed208075ecf5c4e6ece074cbecc25631ec9aa4e8ec6818afec65be9fec41fc6cec1903a0ebc480b4ebc264a6eb8502eeeb7eaeeceb6474eceb1dc811eb1af691eb0b12caeb044a27eafc481deaf987c0eaf6325cea8ccb1fea87b71bea76f9e3ea5b301eea5aa16aea3b865bea3b519aea0ce371ea00d31be9d6c6a2e9c9b6abe9c4d5cfe9a409a1e99083a7
  | 6, 35 => 0xf6b5bc52f69ea72bf68924aaf6815d28f6598992f651e06af6436489f61649e1f5f38522f5a198c5f592069cf56a71faf5680fa3f5561286f54acec0f528b1c9f52542cff51355d5f4e3babdf4c81e29f4a7e967f4897dfef48940b8f48206f7f477dc2af4521d00f422fa3af421cbc3f41d9398f40c5c24f4073b54f401f3b4f3f2aba0f3c9a136f3b617faf399a91ff39374b1f36f3ea8f31a1c8cf31371e3f2d37255f2cc8d54f2b654eef2a7c4c3f2599433f2437e1df22414e8f223da4af222b3a9f222a1e1f1fc7d8cf1f96fd3f1f823b6f1db75f1f1cc055df1c44850f1c09147f1be5cf5f17f684bf0c56cbcf0c4a1c8f0b01f84f0a6e2d1f09f3fd3
  | 6, 36 => 0xfc443316fc398a20fc209fe9fb9a71fefb97cb86fb964055fb8db239fb6408d1fb56a0b7fb2bde13fb138712fb11960afafd9058faeb215efae25ffcfade620ffad3ffe0fad1883cfac590d0fa93a30afa90ea50fa61d58efa5803edfa539259f9e83ecaf9e0d1e2f9c6bf25f9bbff90f9963cc4f9902bfef987a1e2f96dca79f94d430af908304af903a508f8ffe83ef8ff74ddf8f5fdbbf8ec6e65f8c4aaa7f896136ff88e20f6f883a5f2f84b9dd8f839c25df839bb09f837603df836f4d9f836ddb6f8245b74f8147600f813c9dcf80ea727f8082424f7fc51e0f7a7f5b2f7994cc0f7735251f710fef4f70efb9df706e7b0f6f077cef6d5cf03f6d3256d
  | 6, 37 => 0xffca90a9ffc99b28ff8efb12ff8d9b54ff5f7397ff17bf10ff0b9804feedb52afee348f1fece4708fec7e6ddfe9d1e61fe8220e7fe716a62fe45845afe3ebc4bfe365f61fe2ac698fe176376fdf1a6c1fddfd1e5fdc40798fdbe73b4fd73a413fd712108fd6ad5ccfd521808fd4ec0e2fd455a84fcae0856fca332e8fc8fcf26fc5430e4
  | 7, 0 => 0x1877a31717c2485d17a40f2d16ed45d5169ad4dc1658ec56161ad833159b56a6153f23a914c25be714b7efae147be17a14445611141f8fdd141a2b17140ddc3213ec0a3313c64d7e13b478a213a260fd132809e312cd7365123ac61411f546a611c9fc591157a4901113b3610edcd7070ed48efb0e6b1e3e0e62c7b30e55ce230e50224f0de1f81f0dd0f89d0d40c0c30bfd10730a4a18090a42f49509d69a71098a3f7e08a31ba207f8bba507540f08070068790544cdf6052b8f990499b2c10451cc9a03a5f4b3038261540365dd180346c6ec02b51b880296fcee0253480f020c3b2301cfdee30199277100f26ece00aa1560003d46f1002f48270024e540
  | 7, 1 => 0x2b5379482aa950482a53615b29f7564d29db6eef2974afef291e227328f2496d28dc699928a5bcb42880e0ed2870b3da2862de56280c081526b609292698e2d32538d78524f1d90e24ce7c8c24bad1af24344e49241a19e723f62a9c23ea46f4237a559e2315feea22f2b39022805bc7226bc244224f4f8221f40ce020bd10b420946314201138cd1f601c511ec41a3a1eb180c41e5873bd1e586d1a1e1b1b781d7d6fd81c9e7def1c91f0b51c7f660e1c567a591c1160c61c02e4e51bd38e271b9b06e31b92f38f1b6588df1b3158e81b30b0d61b28af1a1ab4d5741a4d160f19e4b47719b22bfc19b15e6819728323196926bf194d07b4193f069f18b98c20
  | 7, 2 => 0x452bb7f644aae8624488eff6443331984422c4e743a4bde9436b52c041ba41a0417604ab4133469f410be4d8405648193ff9d5ab3fe16c1f3f1911403e22f7d83dad5fbf3d32d0403d0508da3ccf49553cc117773ca49d893c82c74f3c5cd0913c153f903bbd9fd83b8c25f93a9cdd1a3a51ea8d3a4179283a3b4fbd3a0bdc633998357138f32a203889bf72385c5d6138495668375c328c3746e7ae369a6943368987d234bd92e333bd472533ac49493357dd27333c7658333adb5732b9d019326a887e317904b9315f0dca3104b0b430a941483092a0e23035b889301ce77630187380300c253e2ffd69612ff00c9c2ec65b2a2dadaeb82d6782ad2cd93b1d
  | 7, 3 => 0x5d3edab75cc71c915b5871ae5b1760205a910ab55a24f22f592b668a58bcfd2358871ddb57c4634857854950575dd378571071d55656782a563d6c9d5615416255e7a0d655a8d8d0555e780a54bb1162539a73d95391b86c538ed0be5310cae852c780f052b23514526f455b5264f3015169512f51529dc450c1bb7d501b53ae5015e3964f85907a4f1c75a54de5a5bd4d90f8004cfebf194cae6cf64c8d80f44c8364a34c6505a34c50a0f34c1b292b4c02950f4b0d46544a026ac849a1a3af499102a1493d4cfb48be36e948a30f484864ec2d48639185482379ea479295b9477294e6475499c0470ecdb246e757da46d95771464f44064621c46945a22c60
  | 7, 4 => 0x70c45de36f1f7e7a6f10fe2d6f014b916e84119e6e160c566d6359866cb455396c96dad26c7692176c62464a6b8e7ae86afb3f026a8b03dc6a18ac136a04d46d69fc3c1a69a97cd669904ec9690b0d3968f8c50e68a7e3c668866d4568273a5d67fc0bdf67e36ec267dd5901679e3ab8679b211f675a94b0673df8996724e6de67108e52664a2e4d65be9174655e0be165508c2c64f1090064bb1a68644d15206438425e63dabd57639e21dd62f1576262aa156062a89ff762125aeb61ede05661c88a1061b3740a618ad0a1617b888d60c081b760a45f326014a9d06013f4555fe64bec5faaa4325f40357b5e4e7aea5dfca3715db7a25f5d6720f55d45da19
  | 7, 5 => 0x893a84f28888a3fa87b4a88f87a34c43878ced4e878389bf87263362868acfaf868841c186448212861a39cc860042dd85db428985cf5b4385b3ccb185a3bc0f852f6aa28507f4ca84fccbd184b9a89384135e9582f7f5b382adecd882843189825a76bf824f20f6821d710e8130b34b809d616c8077f719805053ab7f2d59fd7ec979357e4db8a97e0ce9f17dd7bdf57db3707d7db0481d7d06f33a7c7dc63b7c3a52057b901b097b4724a47ac3e1087a5ac63379e86cae78e4f5a27858dcaa77fd2b037799289e778709f0776a85b476a6ae1375d4877f75a337077530df3e74da844874cad6bb74bb063374aebdfc73b74bd972c1bc447278be2071e3fb21
  | 7, 6 => 0x9ec303e29eb318869d22cb0f9cee05e09ccdfc249c82001a9c535d309c4ff64e9c26fc249c0a3ca09bea8a5f9bca85189b582d4f9b4c7f429b384ec69b1414fc9b0e75849b0132a19ada27799a6675a29a00e6e399d4553f99c2b8b898fd6fd798e90a5598b9baf897941ecf978477cd967edfc89679584796221b2195ed985c95c8700795546bd094ea215094acc95294ab5faf9492ddb2943d5a6793bf864e92a935379291ef96924e94d29244de839242763791e23aae914b1dc690dec3a290d8c5fd90943691902d5b0c8ee1a5988ec5c3078e9d72eb8e4e9f738d0214918cea63e38cac4f718c48bc2d8bfac0a48b3625d88b1d15ca8b0ce0d88ac1d328
  | 7, 7 => 0xb0e39820b0b06ff8b0714057b0049811affa9edcaf3bb977af359018aef48215aed648e5aeaf7316ae6719a8ae35ed45adf62d26adf473f8ad440a17aca10b94ac6105fdac584a90abb1a6e8ab7128a0aabb0592aa8034c8aa7319c3aa6baa8baa5a439ba9ffad1da9536d8da8fc3611a8d53ae9a8aceb64a8985a29a889de48a888922ba86f1acca86c13e6a8211e54a7de7870a6cff7bda69e95f1a64e8b36a6486d73a639255fa5dd0329a5c07eeda54349f0a5157678a5095950a42a80b8a3dc3944a3ac4ce7a37ea8d1a32c9765a31fb0d5a312e913a304b735a2c6670da2bb5a21a258df4ea224bdc7a10a5eb9a039bc459f33e81a9f1f0e929ec6680a
  | 7, 8 => 0xc9d81675c9ad816cc9983151c98e47ffc972257ac90dcec6c8edb51ec8e27018c7abb727c77e7691c76b89aac73f73a1c69023d5c66c1ee5c5ca4838c58557c3c55b362bc4da6697c4cca2acc3dbec7bc3d12e09c3cb5e91c3827a75c3753fb4c2100adec18ac36bc169a7a0c13b630dc088584ac0716189c0425ccabec4c482bead66f1bea60980bda29274bd124211bc282286bbec788ebbb7e986bb7faa1fbaf4e799bab4727abaac8f56ba421ab1ba2b822dba11faf3b9ee7c10b8e919f6b8b93da7b7794bf6b71cf227b6e02c80b6498d71b60aa1c8b5a1bf82b5111350b4ed1118b4e018a8b34b2de9b2c52d47b275c1e6b1e70f2cb158ad0fb1342ee9
  | 7, 9 => 0xe1f93430e1f09bdde1d16d94e18b98f6e183f5d5e110fa02e0d3dd67e0404e8fe015ca21e010dfbadf97c44bdf1c1212de80558adde38353ddc8da88ddb2f137dd91b2b0dd44ebefdc851221dc5b1b28dc52138adc06615adbbb29aedae5b725dabcacbbdab6ff36da860cd9da067d68d916e5cfd8ec7b58d7dfee19d7b87841d7a32b09d673bc16d5fbd361d53a39dcd4f48f2ad4d37adcd45c4130d35f5289d358ca24d2e6725bd271ba71d175aa0ed11892ced10658ffd0c9d227d0657b73cf931936cf46f35bcf1a6defcef2f817ce16f6e3cdef810bcd93f8ddcd7d2942cd7353edcd52d7cdcbbcb7cecb78c448cb3cc489caf82cfdcaccec61ca2c216c
  | 7, 10 => 0xfbadfa39fb1c975dfab21684f9ef9b5ef9db42bef9a8b337f8ec2452f8037aa5f62f2c48f5944dbbf52edd29f50962c5f3f95649f39ec08ff303c3f4f29bf981f267177bf2437e1df1dccc71f071128befb5a3deef1c2e8fee9b0dd6ee82c328ee296cd5ee18b783edbb678dedacebaced92d7bbed876edbed69ac1eed477b1aece24713ec663512ec58a0dbec4ae460ec4713e2ec43e29bebed4b1aeb781bb7eb5f51f7eb5c32c3eb406b8feac36ef1eaac3b0bea7e1bbfea57a2c0e9e3dfc4e9d243d8e8f3ed30e8dba282e72b167be680a6d9e6527f1ce50d18f3e46085a1e45de151e44b50b2e445238de4386609e3963e6de382daabe380a0b4e27a972b
  | 7, 11 => 0xff33d146ff118974feffb783fe073c2afdf4a2a0fddfc652fda9c5a0fd76da79fd1304b1fc4e4806
  | 8, 0 => 0xfe971ab2f9554771f92dd199e8e0e302e5f2c308dc21e8aed43a869fc708d5a6c68acfd0c43bc065c02871debc896e54bc1d1430b03b1c5fa4234630a0e1879595c9546a9437159c8ff96af68f8b65ae8d2c30e477cbd18269904ec95df820a74e31041e46d9577144efaef63ef2c9303d084ce7242a74e01957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2806490a606004000a324c0d322ca8086a0080000400c9203840b2a019280e594614032501e10a010a64a038000003802205000006810a40b1c2114032501c3464a8086a0080000144022052c992a021a8020000000000018b24ca8086a00d00c93150d4010002c80192606594514032501d322aa0064a0000000000000024e98aa021a80255215003250002c2aa0064a0015495400c94000010a801926005940105325000002aa0064980274595010d401000a880192607c0434953150043ca010a86a0086855400c9400
  | 1 => 0x2a1b24002480f1d1654032501c008000c649800000004885205820b2a019280ec0460c9315010000b2006498045459500c9407000000010021000000d1008817b28600c6020250085420c9407002806490a6009d1654032501ca86490a0920380000008c4205c02106490a80fd900816435004baa021064a03b141a254c0404e021a6498a80200000100288143c64a8086a0080000400852050f18aa021a803181654032501e30031926020216545500c94070f132a021a8020015500324c0d8a4ca8086a00d0058048c9407
  | 2 => 0x82801926000630149431012382ca8064a0380085400c9303000008299040a9d50006435004b20928064a03b24580480240700000000000135c264c03150100024a006498180000144802050f0b2a019280e1e500064350058a8c12a6020247185500c9407000000110a40a06325404350043c2ca8086a0096508500c94072ea8062a1a8020626540435007380910a64a03c2145500c9407002800321a603441550032500280c201c86a0097540018c9407a000c8419280e000000000840a0a2ca8064a038000000000005
  | 3 => 0x28900401400688532501c00a008286980801400590d301000000001c20b185008132501c000000000001a74c0504c4404000000001220b402150432501c3462a8086a00a54c5154c0404e2932a021a8029d500c5435004b80928064a0380084400c93002c02c0919280f14264c03150110ac228064a03a74c0315044048c28aa019280f1c5008532501c00800a26498180100214c9300e4a186018a808dd16540435004008692a6298080000204c4205a00b00721a8039c5008532501d3a2a1800920250108514c9407
  | 4 => 0xe4b188a80c809404608532501e80ac88264a038018c5010d30100000001922060000000000020000000001082d0119214c94070000068900401404614532501f806480c80a038015843405301000b2a021a6020016540324c1c00a018a86980800c45010d3010000080192400000000032041400a0a28649820008545406307ae0b2a019280e00254c1300c10000000005082800c95010d301000000018820a0006940434c04002aa1a6018227012500c9407a00b20519280e850694032501e28c028a64a0230495048c0404
  | 5 => 0x2b020a1a602000008532480c00c422a03183800593010d301002304a9806080021454048c1e28c028a64a0380000000801050030242a1060e0026540434c078282a8064a03800003448020364b088a81480e120694032501fa88c80c64a03c70c931402404a000c8a99280e0002940324c1c000000060082f0119018c9407000000010a20a024640632501c00000006008500115500c93078c0aa64980809005604132501c000010242902d0041048c9407090b2a019280f1d0188532501eba2ca8064a0397540414c9407
  | 6 => 0x180a4a18609c0454c9019010008c82c4298380108514c9307000320b21a603141054032501c000010a20900000c5254c030400024a019260e00000c91048023a0b28064a0380055324c0301a00b00519280f9d0190832501e808c08264a03f00c9424064070018aa021a602c106895301010008c28064983d0119514c94070012a629806020016012324c1c00c028a86980f250c058c5404e22320519280e00454c9030c0400869920318080180324853070030064a1060e006010d304c0400628aa601820000000040105
  | 7 => 0x208031806091d1600a32501e080d28064a03800000488520000082a021a602006010d324c0692c098a86202000c1254c030400192091806080050141434c04002c01c869808001a254c0304003008a80c60e1e264c0049010008a98a6018096509500c94078032864882808001500a048c1c000019242901801403250d30100034a019260e000000021440c00a00146498380095410c030464a320b10a80e0042140324c1c348a28064a03e00c945406404a02320319280e0051540324c1c000001c40902800c0324c5304
  | 8 => 0x110a40000000c92148022a4c9800320200000008c92000018aa09926025d5001232501c000c19286980d0114214c94074ca006a0828099c3251501901000c228064983974c05250c404000004880440b400181232501c000302c86980d0119028c94070002864a1a602000000203881400032808698085918324c5404000000010220a0032541314c04000000003082c1140018c9407eca800319280e0041055300c100c8212a6020200104324c0304a03128299280fc03251410501c008a99260180e7540414c9407
  | 9 => 0x342a980608855004132501c0c8612a6020202806500c94070021864980609141654032501d824aa0860202274c45010d401003088a81460f405140632501c00a4a8a061808181a500c9407001b02a980608000008532480000032186018275501500c940784034a019280e064514032501c0000000010818000000041102000340a21a60295314c13010113a601aa03202000000004910500280a2a1a602000000232480c004a80c60182700c9058854070000000000014000005132480c00ca10a0918380118324c0304
  | 10 => 0x18a6480460200324c5434c0400869920118080118314c0304000b00900460e0032454048c1d3a0328064a03800143150d301032808a1928080040085324c0c00c4a18601820010d3140230164b088a81c8080001940324c1cbaa001464a0385919018c940700108a019260f404614132501c00000244090280118154c0304a28b2a019280e0030114314c1238a0a8064a020000e5010d301a00828219280e95048c53010118a8c1920120247185254c0404001928a98060200048c5300c13928ca8064a03d0118324c5404
  | 11 => 0x2b2031806080a0494032501d0aa020a64a03f611532406404a2a800919280f015008532501c000d1926018210540420c940700228601926080025412300c100064a086018246140324c54040028a20a1a6020000885420c1c006490a84183c101a254c0404001808a192608850494032501c008618062982000000000a103001926298060800264c0314c100060a8086980a1519500c9407000000019220a00008c9314c063a0328064a03800c0430c5304eaa186480c8080006016434c052a2c01c602020000021481205
  | 12 => 0x6480c40381460c9315010002a10a0918380000000c1105e2192a021a8021e5000632501e828c19262a0200108324853070000c649806080000012324802808a28a64a03a1540424c94078a834a019280e0001915300c0400a002464983d0158048c94070f2808299280e00058c9314c0400a009a869808010d324c5301000346498a6020060115030c04a84c980092020001a3250d301000000000000200068c5434c07884ca8086a008005430012304428b2a019280f400188532501c000010a07102d0085454c9407
  | 13 => 0x192628826020042016214c1c000000000005800c90590d3010000c8419260f9d0194032501e326a80c40203b0495018c04048c12a6298080800058c5434c04000102c86980801455010d301000004081c40a0030095310c1312a020264a03b14415250c4040000003192401815008532501d8a4aa086020200140424c93070028060a1a6020031504300c100020a806498380055324c03040003442a1060e5d0594032501e120d28064a0380858048c94070010a8419260e000001232480d828c19262a02001580090d301
  | 14 => 0xf1326000c808064654032501d2a8c18a60202000005010d201001322a02460e0a0694032501c006292a601808010d254c0301002804299260e00264c0038c128a0d28064a03d000a410c94070118aa4a1880800018c9434c0532a008264a03d1540410c9407002326a082602000610d018c0414a010a64a038010d018023018a10aa019280e00264c0410c10344a98a60202000d9018c030400192a2a1a6020004855300c10244c98003202000000190d201003088a81c60800018c0048c1000000244010650041018c9407
  | 15 => 0x2b20321060e0050081324c1c000018a0110080118504c93070000064a1a40200000c543480400000286490080118324c5304003026480c60800000163148040000004869008000015012207000b24019260e0000085008814000910a64983801183240e304002800319260e0004816324c10000102464983801191500a307000006018a40800068c9314c10000019224901800c9154c030400000001002060041140324c1c00001000510600054200123078c92a031808080005940434c0432a001464a03b259421412407
  | 16 => 0x24649806080050104324c1c0084a806498380000048c020400228a019260e0000145324804006ca90809838000021505207000828419260e0000095300804000002c6490080006324c1304002080b1926080040016324c1000c028a6498380114324c5304003008a99260e0001812324c1c000c82c6498200085500c9307000a86481c6080056041324c1c00000000000000058028c9307002002099260e00000c1300810006c9000918380000254c0204000006498a4020005904324c1c000c82c6498380000154c0204
  | 17 => 0x42a1040e0000041434804008612a6018200085354803070019242a0a60e0042085008c1c006480c0118380000018852070000c8a1926080046406324c1c008410a6498380000018c0204003288099260e00254c5300c10000019042902800000590d20100000a0a1a4020000908324c1c00a02886498380145048c9307002024299260e0031549430c10000018a0710080101008c930700004a4a186080050105324c1c000000c6490080000104c92010000007004402000000e434804002090a8418380000430c0204
  | 18 => 0x14200000008504881c000119220982000004540220100000a2a1a4020050114324c100064824031820000000080100002080319260e0056406430c1000c4a988098200000154c0201000006490840e0041095300c10000100c6498380118514c930700000648044060000115038810000310a6498380181510c9304001b24a08260e0021515324c1c008028a6498380000324c02040022a0119260e00000c903880400a0a806498380000454c02010020a0119260e0046540324c1c00090146498380119028c9307
  | 19 => 0x1a86482460800410c9104c10000302c64983801843250d30100000000922060040540324c1c000b2106498380000324412010000042a0040e0062505324c1c008c10a6498380000038c9201000006000c40800324c5430c10008a28a6498380109214c9307000000010a2000032500018c1000001926010080002424c9307001aa0510060e000005403881000ac02464983800c9058c53040002c8a19260e000014032481c00002186290200000325082070000026a1a40200454c0018c10004c9a80918200041324c5304
  | 20 => 0x2800721a60200000c0324810000022a061008010c018c03040018282180608000008520081c00002084010380140420c9307000b20b19260e000000000840000000006488000000420852070003464a186080032454048c100000282429038000042002207000008a90a40e00650c9048c1000002124010380000500c9201000008680a402003240e018c1000629826018200119058c9307001806a80c6080010416324c100042a0064983800d920105307000000300440e000001632481c002a9920718200145510c9307
  | 21 => 0x869804080000149030804008c10264983800c93041230400080648826080032540314c1000001904090280085410c9307000008a9804080032504008c1c000002c6010200181214c930700192a0988608000008542481c008a9920318200000504c52040000c8a19260e00454c9038c1000000048490380000325092070018a4a98860800604c9048c1000c022a03182000003050d2010001ca4a186080032515018c1000a0a806498200114214c93070002c2099260e0032495018c1c0000024051038009930006304
  | 22 => 0x40b1926080032485008c1c00032806498200000008c9201002086498a608000000e300810000020042903800c941002304000b0071806080043055300c10000021a03100800c92141230700000608244080001949430c1000648828618200040104c9307000048a19260800460c9008c1000c292a60182001003244130400000648044080046416324c1000ac1928098200184324c030400192628046080062501324c1c000021a6290080140104c9307000008a80c40e00000c532480400c622a031820000032402201
  | 23 => 0x246481c60800410d5200c1c006a90a4218380000420812070002c0919260e0051402324c1c000018860102000c5324c0304001aa4290060e00504c9434c10008a004649838000030012204000000321040e00000c9030804000b22864982000000510d201000006a0044080046041324c1c006480c80982000143240e3040012a869806080000006300804000010a4210380000314c0204000000000000e002540e300c10000022a0510380000434022010020aa019260e0010406324c1c004c8a80918200000038c9204
  | 24 => 0xc0b19260800324c5008c0400a0202649838000041085207000828a19260800600c9304c10000b00c64983800c901904304000320519260e00430c9008c10000021a649008019532441304002102a90060e0005915324c1c00001800710200105058c930700282a021a602000008500881c000010a649038009930012304000148219260e0032402018c1000a01926298200101058c9307000008419240e0051504324c1c00000000000200000301042040012a62180608002140a324c1c0001014649838000035041201
  | 25 => 0x4a81c4020001915324c1c000001464903800c5504c9304000008a99240e0050402324c10002082464983800003140c201002826498a6080036480018c1c00ac8826498380012500c9304002106a90060e0046485324c1c000018a60100800c901901307000000700c40200000c0434804000021a209008000045085207000b20519260e0000141324804008602c629820011901880307000004298040a0006885324c1c000b2126498380140454c9307000004a02440e00104c5430c1000ca1922098200098048c9307
  | 26 => 0x2282099260e00068c9304c10000018a6090200002214c9307000006080440800430c9018c1000a2a8864982000c942406307000000b10a40e00410c9304c10000000462900800005140c20100232a299260e0050416324c1000001080110380016500c93070023064982608000008432481c004c9a82098200000434c1201002086298060800018c9104c1000c09928218200180454c9304000286482460800314c9304c1000649aa0318200114504c930400192a2a0260e00008c9304c1000ac0046498380100058c9307
  | 27 => 0x192072086080005945324c1c00862826498200000500c52040003462980608000000a42081c000000c84903800c935002304001926281c6080032514104c1c00011920718200016214c9307000148a80c60e0005802324c1c0020a9286182000c9400063070018a64a00608000000001840000a2a2864982000004200620700000601924020032416314c04008618a01182000001500e20100000a299240e00324c5048c1000000a805103800c1018c0304000000310040e0032402048c10000020860102001403250d304
  | 28 => 0x2324019260e00054c9038c10000019207102000c921441307001920500c60e0010402324c1c006292a62180800c0304123040021a4a98860200600c9314c10006a80c4018380145018c9307001326021a6020030141310c10000000c8610200119504c9307002320318060800264d4008c1000a02888698080181454c9304001920b10a60e0000006008804000019260900800c910412304000006a80440e00400d4104c10008a9922098200144500c9304002b0011926080032406008c10008c2826498200000310c5204
  | 29 => 0x10020e000000641081c000019286902000000000a107000002098a40200000c0304804004c980829820000052101207001920120860800000c04148100060192609820000245406307001928a80c60e0046495300c10008a19220982000c904802304000004000c40e000008020481c000022862902000000500e201002020b192608000014c40481000c098a8618200000504c9204002800b1926080060145324c100020a086498380104500c9304001aa8490060e000000242081c006498a80982000c900901304
  | 30 => 0x8a08240800000c543081000001928090200000048022040000000180202000011432481c000018a011020000002905207000008480440e00000c941081000002126490380000400c92040000064880402000008032481c00000006008200000100c92070000064a184080000000314410000012a0310380000104c9207000008a80c40800000003244040000024649038000000002107000008099240e000000e410810000001c0910200000000c510100000648824080000041100810000028064902000000010d101
  | 31 => 0x6498240800000c940081000001922010200000000c9107000000001c208000010032481c000002401103800000190420400000a219240800000c9048810000018a07102000005250c2040000062a0840800001003148100000000010808000000006101000008a192408000000e0088100000000028808000000904204000004281440e000008041081c00001a820902000001548020700000000182020000000038404000002c649020000001802204000004a08240e000000042041c0000200071020000031412204
  | 32 => 0x82202000000e0188100000200031020000042080207000000b18a4080000040434804000001401103800000500e2040000062882408000004110081c00000042090200000354062040000003192408000000004841c00000240310200000008c92070000007218408000008120081c000010a821038000035480207000008200440e000010432481c000018a6210200000254c420400000a219240e00000c1018810000000c6490380000314c4201000008a992408000000232481000001888690080000324c5204
  | 33 => 0x508240e000008132481c0000192621020000020012207000002082440e0000006404810000000c8090380000000c11040000082004408000004143081000000240310380000510c9201000008008240800000c1038810000028a64902000000010d104000008280440e00000c9018810000001403103800000000610700000a221a402000000020441c00001aa421038000015012204000000010a20e000000043041000000148210380000414c9207000006a02440800000414108100000192829020000001841207
  | 34 => 0x510040e000004141081c00000aa071020000021441207000000108240e000000a42481c00000040710200000400412070000001024408000001402881c000000c0510380000305042040000007202408000000610481000000148090380000008c12040000000188208000014542481c000022820903800004000620700000a099240e000010002881c0000218011020000000002104000000502440e000008041481c0000212031038000000806204000000021220e000001503881000000004208380000000c1101
  | 35 => 0x828820000000040107000000020020800000001004100000000808820000000012104000000020a20e000000041041c0000000808838000000006104000000008220e000000040041c00000008208200000000411040000000192208000008501881c000018a80902000001540a2070000001202408000008540481c00000048090380000105082070000064988402000000e104810000002a051038000010412204
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 2, 0 => 0x1a0140280001802c050090000200000700c0140200000600800800
  | 3, 0 => 0x380500900c02207c0781e03a0700881202406c0d0110240640c01100a05c0b015028030098120220400780e
  | 3, 1 => 0x640c4060300240481780005c0301682c03a0ac0902a03a048148050500841382204c0701282404608810820
  | 3, 2 => 0x2e1000b8070440fc1f03d0440f0090120760741d03903a0981c0110220800f01306e0c01b0350680cc08815
  | 3, 3 => 0x381300604b0501000604a092014088480260700e81c08e1181402208a1100d00500a0680884308407c0e041
  | 3, 4 => 0x4c0882d0220441642c0570ac04408855064150098220180480382204414c290200a21402784e09a0480601d
  | 3, 5 => 0x24184088120c00882f80e0bc0f41b00f0ba0800f04e0380880e0090380480881306e0881b0110b816c11011
  | 3, 6 => 0xd41a4268680ce1700e8050500c01f011022198330110b80883283603c190268110c61500881f02610002862
  | 3, 7 => 0x440300e070022048108590721003786e0760800e80f0801b40885c0d81a00886b07216c0e02203a16c0e832
  | 3, 8 => 0x750e80880e8730ba04039071
  | 4, 0 => 0x1162284488803821c090860402144205b1062080b85c1022000b81c0fe1f83e87c0f60483d0790381e03b876
  | 4, 1 => 0x13a2701d8930fc0d84d89a1322484c0970f42584a8941262444908f1202444808f0b82380908d10c0544605d
  | 4, 2 => 0x15a2b037886156048498aa0ba2a45409b14e1ec200a614a0485208804028c510a10802800909f06e1004f043
  | 4, 3 => 0x11021c5c8860ba2e0110b716c2d42d8b406e238598b21622b45805b1241101a8400c01ec0902012c2bc070ae
  | 4, 4 => 0x1900486381118c31443893098070620c307826c0e8c2182300090bf16c2f84b81211e2f45e0bb1740700908e
  | 4, 5 => 0x1241006c8d812635c1c0d61aa2ac6a0ad19e34c690d11a0170440a919e23c388ce19a048660cb1942d8648bf
  | 4, 6 => 0x243904d0e30240647108e024384260d10ec3244d05b1c02b44987e1102d86f8de0803746e0120b836c470da
  | 4, 7 => 0x1de070390ec0803b8768ec1d60486008807604844876170354090ea10c398410e91d039c7300c024244268e5
  | 4, 8 => 0x1f416c7c8821f0278090de1ee3d85c01c0242c47a8df10816c470171e83cc558b60382082001c1e43c43b0f0
  | 4, 9 => 0x17c048828362082c40910316c33c4409a13c2ac810ab1f8404479001360487f8fe080048558fd1f814c7d892
  | 4, 10 => 0x11042c0e90c2160705490a0242380e01c122354110402120c85b0200240888409a16c3f42d90702427867906
  | 4, 11 => 0x1d62d88c91802e2684411716c38c7191622a4500e0122262206480c2244444791011e43c498120184385b10d
  | 4, 12 => 0x1260700901c2440480e10016c42c6a1210320489011f0384786688e10c24c5b03b23a2e48e11b0fc1708d10d
  | 4, 13 => 0x2524a06f8540443949381124c4489281c0380d00909a16c2445184c2482f4200b81101001a0990384349190d
  | 4, 14 => 0x2682647605d0240709993213e2fc7313123826c9812f25c048090931222647389325a4b09589b1c4170950d1
  | 4, 15 => 0x6e24c9f93e1264f49e09f1104ec9d09927214c1b93826e2b46688819e278078b80804d88d01210e47c09135
  | 4, 16 => 0x2451443082156174650a313c3989a1440242640e09a04038ca181202405ca10ea25e5040e03628024c49828
  | 4, 17 => 0x15a11c0914f29c534a6093296528718790242640e05c292520090ad038038a382a124048a30be16c42c5e812
  | 4, 18 => 0x8e26cac04e07e0484889116c11c3f9571ec2689d156080170aa8122a854ca91511fa048190120b85402e80c
  | 4, 19 => 0x12648c1b08711c5945b1642c63f0b11611522684d9602be24caf0de1400480915d0a6570ad95a2b20704705d
  | 4, 20 => 0x1f41004f0a80240c82e9690585a05682207c59c061661622ecaf0120bc260488d30182d86a8170245644c893
  | 4, 21 => 0x24048278991363a81116d11e3543b01c038048b606107811c0907d2d62385b0861262f80987908e5a86694e
  | 4, 22 => 0x2ee16c2d8921702202002222405cbb0990445d4699742e60380b8402e4538b88881223f00b1702de1ec5496e
  | 4, 23 => 0x324bc0917c1360dc5c012164430548b611c5ec0e17a1da3f4200931261004981229024c06179132238bc0fe
  | 4, 24 => 0x3023b07196a3005fc0f81224a1f429812110458090e222824c6981215a5f80e11008e0704388608e5f4718c0
  | 4, 25 => 0x156070871081102a40e8200242387509102e6184b09a10e2180918524061049099306088090931d4070c1093
  | 4, 26 => 0x31c454af8cf1cc0ecc69153180480915d2682484c98b16c3a8298881262389798a3126204b09330e34c750c9
  | 4, 27 => 0x13c2444419732c1009001c02e654b719401828c849933240886489a2200704b1910241004999009463c0e012
  | 4, 28 => 0x1260ec4f9901d867c1b81c080048cf01231c674440403380304f03e3366680700f02e60ccc9230186600e103
  | 4, 29 => 0x1823cc807c136694d205c3460584d0931326889d1a121e05c1889311c0dcb38e308011c488b90382ac201a0
  | 4, 30 => 0x2d4038090162b224c061a9120170650121322cc0905d0f20480e1a817269ccb0ad08e2d80904034c0ec0909a
  | 4, 31 => 0x35e2204485735c0480e9ad2a64b80e088358070498b61c630c7305408023c439ab0260d81b8a7230048111aa
  | 4, 32 => 0x3806c641b2362220678ac0ae24c4d15c360048869151620442e0932420485b07a0241002189902410047876
  | 4, 33 => 0x3740384d8b6372440210360382b4dc1b72403acb716336c0701109b0ae3e8248200f66d4da1b31340c81b891
  | 4, 34 => 0x11e0700e11016c6fcb710d29a130441be03a6f4de0b613c6ec5b0a31226382d8932dc0884d8471fa26476976
  | 4, 35 => 0x1a244ce2029036088e185714c070e101211042c678b202470411899122048440123800440e0a903a24c63955
  | 4, 36 => 0x2162082e9c815a3cc488c338e460498b210e048470930a60484409338c070e28f71a6264759342d417456910
  | 4, 37 => 0x170070730a31e82a40e0120a6734e600e0242a4be1cb1a65dc431083942d8430930f2724090b611e390061bd
  | 4, 38 => 0x3a6748768e51cc2a449812038048091d10247409388f15673c4110b39c1000e047126248590120240704c9cb
  | 4, 39 => 0x4a7705c0123b6238ed09102441c090b806c7641901c16c36cae1d83ae758440573aa7502e012018354be84f
  | 4, 40 => 0x31e788090cf16c040cb8120ba24c478931d838cf088e12238cf008812477cef0221c60a0ee8a63ae6047287f
  | 4, 41 => 0x473d20ecb51e81326f0f380c3cc3b0150a6224794f20ab16c210071e321038cb7907
  | 5, 0 => 0x80048cf99115248c201dc3e87cceb9f23ae7c4f80793b867c091ef3dc7b4201ec0381e4090e63883a8f59ea
  | 5, 1 => 0x40c04902a0437a80d010123b8805001253fe100ff1fd3de7f0fd81c3f4264fc9f81322a0f99f73ec100491f5
  | 5, 2 => 0x42c2210a8401d4851099dc424248eb9dc4068450809241e83906a0c3ae1ed05a0a412821039231363a8ee204
  | 5, 3 => 0x1d6048202281341f513a2644a8904922308088885a2144087c7521e43c8750e09a43637d0d21907886106217
  | 5, 4 => 0x2e8cc7a2161348c8092311d68c0491c345e8b8919dc40226d02a2d3b88b07f9914568a8202161c477114920
  | 5, 5 => 0x3889011fa3e38826ce22112468f44d0e9134048491c34783a91d8dd1d41011d2394708dd1b21e46a48d1a0ab
  | 5, 6 => 0x388f91784048e7ec1409919e42c4c9dc48c91420244156878de8ea41086c3c8b64862684ca423e42d820241
  | 5, 7 => 0x40a3acee09b0388dc3c81246010126a4c45a8d1018eb1128004c90b4969292492548a3b40903608042d24012
  | 5, 8 => 0x4b248c492584ae958200e63b88580922a3f68f091a554a8898dea303f477129a334a49452821b1d493c49a4e
  | 5, 9 => 0x4c248ccfa2615a980ee24b15a97c55a5e4ba8bd2e2503b84dc472453e404884a5b41075d2d0e64022650e991
  | 5, 10 => 0x4802484da6c1d49ad2826a3b8049348864d099d3301c1a826cdea204ca9904d2164c6988488ea3b824891812
  | 5, 11 => 0x4ea9d0fd90b0247bcee1dc3c83b539a5f0249c8092014e2100919dc3e286cee2704b475c55a6f4dc9b4eb89a
  | 5, 12 => 0x2468993fa7e4ea4dd1827d0f28100927c4f604905242080835101dc1101e454a7a4f20484ca784ee26c20276
  | 5, 13 => 0x122a11418ea0809a4090405042684da034341003c8ab018268f7a1e03848d128121d4a04eb9dc500688fd857
  | 5, 14 => 0x51c920f584046c1e42021e26e710eb9fa51a3a94628b1249094509a5121e47528850e898eba8650a0484d079
  | 5, 15 => 0x17c100448364faa484d0543b8a4501a4402426cee21b3f2a404928f3b88a891a4b136908fe89a4f27bc5409a
  | 5, 16 => 0x5303984c8124dea5d4b0791f0a54c8a690808c14a1ef4367706f89b26e10139a66526264f7a7b3b82e148246
  | 5, 17 => 0x42c9110f01c1d42ac091523b80494da9a1362204da1e532a144921d3ec8f0092881d47113784029e11d18099
  | 5, 18 => 0x24048fd079546249388b854482550812530770750401366f500244202a8091923080a7c5f29e53a0713329c
  | 5, 19 => 0x4c82684d8910809907520413275d54a951cc875542a721a070de89a54c100c8840080101528ab43410075aa4
  | 5, 20 => 0x3b896c09079038abc091dc55cab42009b2a48fca11fb5584b4061dc5562483d89b4de7aceb88a5549951b079
  | 5, 21 => 0x80ae54aaa8246ae0fdab7124070492b647a100fc2b5568049221be1ba0482027a3b880d59ab2562ac00e040
  | 5, 22 => 0x57eaf8201f83f62acee0be4083a9379f33b85484d89213224c3c89a4060495e89a578a58dd90b5761e55d230
  | 5, 23 => 0x132b14090403e0b1020012586239221dc0807f88589911c75cee123112b093a87924004854092582878e22c0
  | 5, 24 => 0x3b83aceb9f25827b46525e0380484310d55296d0e2c91d62682009b418770092c841486d182c058e9e9631fb
  | 5, 25 => 0xf6900540e259a3ac4d84002433d660994161e4f98990f62b40e2cb156b289ba3208026cf881c1c49704d89a
  | 5, 26 => 0x402770202d3124b49689f80241ed060122ec834200405a07e0fc0791d27f967840124810e18121327d167092
  | 5, 27 => 0x38b707521108085542adb4187ecf69231d4b69212d95b01e53a8405ae0496b2d54368290d9fa1348590aad4
  | 5, 28 => 0x47c7a970892170880092e012624d6f92341e3b87c2bf530b7809252412048202dd136900470eb1248796a25a
  | 5, 29 => 0x406b4139a16136a14eb9235ce7e823ae65ca7ec0e0eb5c88a8200ab454a950a8125c677054952080b88faa15
  | 5, 30 => 0x3e6770c4285484bb175aea4662d901a1e5d2100ee2e813624d36a785808a8201233fa7eccf9fa4020491310b
  | 5, 31 => 0x136a60ebaf35cebc97898b1d242cfda443b81004da405e09100621e5debb8ee0b65da26d73a3c4aa100ee211
  | 5, 32 => 0x3b87ac9189b1242ac55af51d6549602130247ed332103d691522200112a817a2083ec3996f0ea4549203c8ea
  | 5, 33 => 0x1107ac091d75f8645198865f61017d1fd3b8be4471dc3f49903ca9a3b88286fa1543ca9101af85ee75d012f6
  | 5, 34 => 0x380491524508048d228171d2c04752a4410268e23005fe048569dc518100092305fcbf4092f711c2691f9dc
  | 5, 35 => 0x136049822265484252d89b4363d132242412a5009123246bd4ee0924a8048ee3031347f90ab0252e70ca9012
  | 5, 36 => 0x5fa42c3dafe568770093063b896d0b29549087844a4860a0703c8120802e0c8af40f6b291f80c1d43ac821bd
  | 5, 37 => 0x4e2b685ea03476770091ef1d477020309080a416005b4862ad06b0860e878fda6f2f2ba4558125e026c731dc
  | 5, 38 => 0x3b805c4d9dc16ca780905b4fab012c87961c899868173b883054a034f2c31858401ae3b45589a5102ad85294
  | 5, 39 => 0x5ca7e8ebb13080911891dc3f0048202613ea101658405e01ed0daa5024c44ee10b6208fc91a6661e2dc09234
  | 5, 40 => 0x4dc1e4fa81262c0498a9dc4367d4092a74128d96f0be17a8b5343143023a855a2a3de86c090121d207047092
  | 5, 41 => 0x3f4c753795e63880d048e6406264712253eac6caeb1a4ccb08c22954e4c640919f3f68790eb1862e6896e236
  | 5, 42 => 0x12448ca7a19626049900790383980e0eb21648d220ea63e95cee2363de3a83c9dc42a049781911347718f23d
  | 5, 43 => 0x570c85131c43f242c55b21156b980921b1d4238092c43b8921788e9038548a901241c1e47520337a048200e9
  | 5, 44 => 0x3b81e42005b64e7719312364ac911f1f546004875a541cc42c090ea16c3a904abd1366f50eb2308080055b22
  | 5, 45 => 0x12453c0e2fc0f2c800932b454ca85e9ef02405c200be1340300928f0f62484db29454b31153283d626c7c152
  | 5, 46 => 0x4067e4769c3024b104cace1ccb01829f61563ac4d0120808a8a901242acb0ee219038070902933ae3297ea26
  | 5, 47 => 0x66681958b320f280cee1dc6629bcee2bd4a08103cb303b87e96929565e7e87505765ccb54a81c134b907a1f8
  | 5, 48 => 0x247e92d2942466f59b275322ba0091bb66ac4cfaa2e2d89e82008e5409204909264c2ad9a18726e8300e26f
  | 5, 49 => 0x54c48d9db3a3ae0490f1605802480e04029e04901b393f61e5060921942202021e0242d055b385882ad9bac0
  | 5, 50 => 0x4648a99f33d1d41004d0400802650d84021648c858121d4cf0238121326b1549f9322a9c092035e888170840
  | 5, 51 => 0x1d4071a08121341007109226e048dea561d64dda00ad1d6ccd9f812412a306e0e6596048c88ca518771282ab
  | 5, 52 => 0x52ab08ee1bd038b704db485a0c542021e68eb0d0b09a68c24855b4557c2d99b3441d8c31a183c0803a9a11f8
  | 5, 53 => 0x13424da6b5159e0f104b5069ed380926469a3ad180df698d2d37b4a06e049211dc15a239002c1134d24090a8
  | 5, 54 => 0x17c048ee15b2467e91f8d7518a54ad01c08005d4c2e53ead04fab533d6d48ee2de3f03ccce8b842aba0090ea
  | 5, 55 => 0x3507d485a8813277104879404cc4558e66b426c49ac54ded65652080f2bb9ac0796ae070a93566aa3a885b54
  | 5, 56 => 0x55c4dc440a84cc249af35d124b9d04acf2167d80e232484b01ae2886b68fd780125c6324548405987704d840
  | 5, 57 => 0x570d8db104703811c75203080048ae2b66381e5198ab42ad8448326412d71021fb6a07d05f0406c0d7c0e1f8
  | 5, 58 => 0x6d22b4201f85f6108b01b2024da07523a0248b51b03613442ca90ad46a049b3b66246771b2812156bb9b21ef
  | 5, 59 => 0x24626db6a9457026d7eb0424080db62883d8ba4568ea60e3a19ea1a13648d83b6b3f6770fd1c3024871b5040
  | 5, 60 => 0x80bc4752ae136b41b8099136771b7b276dcae12aa6111280c7a24202480c4d87956c8791501c1d47ec91a7a
  | 5, 61 => 0x43cdd12a3730801003c8174eadc87121b45e26c4d9233b81e59626d246c804da48216bedb881c358831a02e8
  | 5, 62 => 0x242dd4a92c43b86446b84015248d180931cc0481e1914607c0eba031e6100ee1233dc770ee28c5b88f90db15
  | 5, 63 => 0x80100090404188fc91b613840713b34066e8542b90b406868fd8403b8549bb9dc4ea26c3c8796ec7d44910d
  | 5, 64 => 0x216db54a2570f27bc91b7442448c3c9dc3b8268091910f2dc871246246b253a8ea080b14093794189f505b78
  | 5, 65 => 0x5103a87509144026885b7b216030749f562661d658d702499d5fa0f43c2f4cf8e6024b280937a132830202e8
  | 5, 66 => 0x1d6031c0b80024c150a89b43a9e84c9d76fe100471526fc48c0909a01867c4db7d3fadf055a58024048fd012
  | 5, 67 => 0x46c8144d07943c2490cb613b82b5500797068392d8124067bd202fe0800482030c1cc4a0491dc704049191bd
  | 5, 68 => 0x1501ed22093500be5048ad2468d9620ea46ce14c084013461d0209213642d1320f246e10488e913624c3ca67
  | 5, 69 => 0x53cc98558be3b880c4c9dc246e18f3a2a1243ad4a2a40808dc27aa93b8100091d762a0711fa1d0806a43daf5
  | 5, 70 => 0x1d61e42009a3ec26db81dc45c8a98c2943de1e40922d6208800e0864b686d0b294436100090404a4e1c4d1dc
  | 5, 71 => 0x3b87e18f88e5e0100090ad12426cfd0405884984d9870809610b0eb0248e4471d747453c0e2191c487875235
  | 5, 72 => 0x48468c090121362496a812712264fc08e710770f78e95c871091a440f237c448402b842c0607908026c7521b
  | 5, 73 => 0x6e88b59b012080031389603f48b99089b12280cee19f17ae312589266686d180ab716a2091aa7080830fdb8a
  | 5, 74 => 0x1da8791cb8f3b8e3875012460bb80910b1360492d991216e34f7a7d37c3acb909b150874a789933e1013c1a3
  | 5, 75 => 0x72026d5799745448c3c8ea4689fc9022640289cee23016c6f08584002424c3ca9d13681c3c84008026d94a84
  | 5, 76 => 0x4ea61dca9dc3b8bc138b417282d1a71ef4967707a09b080770e1b9312448d83b924907707589a3f4e452a012
  | 5, 77 => 0x112a744ca20734e6456a15588a38c88ea13442dcc0b6080645220173b877158aa172e239cb28811c3a8ee0cb
  | 5, 78 => 0x73c269971d73b880cee20373a24900ae83b8a484d89a490e001e26611c2184d230038248559d7246e71cd81c
  | 5, 79 => 0x5182495f3a208010104ba10809d4090404c8d047309a24226d98ba03b87700e1f91943a8ee0176a08d80939f
  | 5, 80 => 0x484d144401240067dcf27826ed400e19f4028c8201ef4f6a754a012460959d204047ee8c0b81213277140088
  | 5, 81 => 0x1f0878ee123156825b089b4da031d38be08077009347156888918170802fc4d9bd412e98559ef11a645d29d7
  | 5, 82 => 0x17c858470d7752388fb2090240487501257cea04c80c4a61e4fe0120f23991008e0240484921b452269a8236
  | 5, 83 => 0x17c8442d9914a475cee1231347c0752153b82e16ab4f1d4048f784069a8540e0930800484da1e4be100ee280
  | 5, 84 => 0x3507e90dbac2467fcee22543cd683c840576771ac8120f20482022f75648d1e8e975480d440be13604820012
  | 5, 85 => 0x1d4eb820209038e1c4709a1340484cbad5e023901a94038818d5aa253aa9903abe3881ec629dc24686cee09a
  | 5, 86 => 0x582ec409012132100ee3721c4231d81dc5929b4ee1235c60484918743c788b60ab1243ad63baf41810162123
  | 5, 87 => 0x383cc4da076187e0ee2f24f42682027a1d4ed0df1eb32205d183110248c1d9af04ca16dba0936cc0484dbb2
  | 5, 88 => 0x6e8ed8f9bb5024548093326da820441813f010020040422248ee2881ccb38201fe5442487325f3f03ac759b4
  | 5, 89 => 0x5b8b6cfe0ab018604ff36f6e4b00cf89a4ea388092035c69e1dba6637a2a16b0123b8d400e0124cc83169137
  | 5, 90 => 0x24710090894f4048919dc60848c0920a3b8950200ea216809019a73222a17f22016c968e22ae436dd1019d7
  | 5, 91 => 0x3bb5101e55c09b5c2238919d7134049dd1dc4683b107bb9770b7d5b092
  | 6, 0 => 0x408f2de53c9400f2055bc778cf1420040504f11e1b9178426d82bc16caf01e02f4024efd04bbe77aef04d840
  | 6, 1 => 0x7aae1d332e94ccf5101bca7a6f48c3b0d79ee1de890b788d39602067a0101e7bce3f6f34092664ccf31bd123
  | 6, 2 => 0x7c4f85f00795cecb085bdf4e6f783cbdd7b8f252f012564101edbdb7b4f640929a79ef61728797aef58e209b
  | 6, 3 => 0xf2770200ad7a448dbd2036ca9983c8791d4a696e0893f6f293309b77e811b3bde7caf91e53c01d4869f1812
  | 6, 4 => 0x7e0fbdf7040504f104d3ed7d8fac4d3ea1d42396cbe9080ced4d2667d0f00c3a067ce9984d8127ccb9d7989a
  | 6, 5 => 0x7d2999333ce780f99eea467d2f883ca15440f3dfb09a794939f3282794f11e53f57e8fcc202c3460101f93f1
  | 6, 6 => 0xf226d6cb677d4048ee3f07f6f79dfa3f246265e53fa024c1c4d25e30ef004dbf90f2825e489b7f0fdd60040
  | 6, 7 => 0x38900d743cd804f99fd26a802999e20790f2ea0203ca8001e5e32827d02ac9189b42a7edffbfe7faff020079
  | 6, 8 => 0x812ffde007b586870090795d30210488e7a29988589a80ea08ee2e57ed01a02a66080f30ee2d9800f12023ad
  | 6, 9 => 0xf303582209794770753aa08103091c0b77a3a820291795029e539d136239e3bfd794f99e224830eb9c753db
  | 6, 10 => 0x6cf0316d36515a101ef2661d4f00cfbca0801003cbca7d026c4c81261a101413ca796f59fb2f3156101033d4
  | 6, 11 => 0x13499933099792f0586ae7596f295fbc48003a9e007b82004965be57b448e053ca70e9990b40f81c42de53db
  | 6, 12 => 0x4ccfbde23d27d0f04752733b8fbd2f3f678048dc38797a8f3ce23f93e881133405024f31e0204792f2420123
  | 6, 13 => 0x820e1d3341082c101e03c0080b960abc9795051b3bef13303a09a9a5cb0493328261af6c3c84015703208b0d
  | 6, 14 => 0x5b2f79ef1fa081069e5012832f9dfc840830cf5e488e3eac16053fa7f4f59333c47e0c352f0ea3b905e02bf6
  | 6, 15 => 0x24fd0203de2470797cbbf7caf558741d080f1d86bca025071fa3e647ef983cbde1d4b95ea3eb4bd0400941b
  | 6, 16 => 0x400fe84d9f584708a10bca7d6e440923f82d0153b879818f50f3bea750102103077cb07d33204780fe9d7be5
  | 6, 17 => 0x60afad332830801e4753ca798999f433d30e9dd049dc0810661240c3f4cf4753e57fec160640c712032053ef
  | 6, 18 => 0x80921d7bc078103de040c7a304dfd2f46ca939872dc83cc340909b0f2f5533425677070ee4107cc101fa2e5
  | 6, 19 => 0x597031a74136ceef2142824ccf11f1c103eaf78203e084f031e24057ef01dce92384c26dee3da7b410055840
  | 6, 20 => 0x1d4100fabeb504c344d0400f204a10c194cc2699198767a3a9fa3c30f3095ed3c0216f31c3ae985481214b0d
  | 6, 21 => 0x85210101a04024939e7c2c857015f1b3b7aad3855a66440f11e518780e939f80797c47e9e03f2247008203da
  | 6, 22 => 0x60af450c3ca1d50b93342e800b68fa42f112b2d0b2098490b9333ca024b9c7542e412f2d2224485ae1de540a
  | 6, 23 => 0x784101be3dd4d4fe9e2266788f01e03f5770819332e7860771f7123780f0213ae860af2e074250f22ade00ea
  | 6, 24 => 0x4ccc35e00125caf89e00ea788f00093e6788f95f8c2d136fbc754027809a844a667de049e2410018f3169bc9
  | 6, 25 => 0x4e70b9e02093f6f01822e7586fc4093077b2f95e53c07a2f3c3c89b7e2825eb0991321e54130e0f2e1c09278
  | 6, 26 => 0x4a8101df20986704161a6a50426def3ca60a101e5266865015f2bc4862101e3203770fe8750997f4fc56023f
  | 6, 27 => 0x60eb9475365136ba1eb4361350583ca48504a32052e77a30d501bf7780f4055bca839015e4b235801e61a1fb
  | 6, 28 => 0x30efd2082f4136dea0289b6aefc43cbf4080fcd333c047ef260007979461d330123b81e61ba6681ab2df83e6
  | 6, 29 => 0x780826050401d5041e0c272d9040fa3f664604973b050810b44dbf761c48c3ca667d299973b0d780f74c3bc0
  | 6, 30 => 0x8026deb28f794d944cbff4070e572bc41370e104a66550fe83c98783e825f8c210f21e5ed209780101738ab
  | 6, 31 => 0x80410205bdd4082ae053d4460fa8202cb024f143c9f54cccb186af31d461df33c0798d5dbd215080efd3343a
  | 6, 32 => 0x5d010091bc960b0f5828402470f0093874cc999d440d080048093e50250ede53c4795001e008985a7d1b3bad
  | 6, 33 => 0xf2f8586bef6caff4203ca5ce2ae118124890a4fa43e806c1e062e77b696c4da157cd0220f3f4216269e3a04
  | 6, 34 => 0x84c8fdf7c1630e101fd3da70ef59330401370fe1f1dc0f3001b3baa676b9c2028259704de289b134ffd333fc
  | 6, 35 => 0x60ef94858791d5101963c4800c36028400802b565c10024049b08ea78ef79e03ca412100093ca6ca61de4879
  | 6, 36 => 0x8861e5e2442080fc4203f1882f01fdc1c61c67de004061ac351fa66780265e03bc82104173bef7bd0a0093ca
  | 6, 37 => 0x4081020807948c88091c0c30e101e83fa88a1021f0407ad014750405181022209b794f11e03af788f3d04b3b
  | 6, 38 => 0x6ca1e4fd8127502b6083f688f10972b0d080f95e5400156fbd873ef82103d86c0261ac15333c908061e08c46
  | 6, 39 => 0x248fa0dc24080d8c202827ecefcf38408170992740a862fda052036aef693330e490fd98681233ef46242c0
  | 6, 40 => 0x894ea214c0a79442dea3e57c6f79f841e7f101c093d083ab0e24a3f1d5031eb012156d9c55bc04ccf11f2c0d
  | 6, 41 => 0x7801e455c0b896999ff40a86a7d5ed2666ca77091bc288e9203cc217fcf2a06879156ffde7bf47accf5ea2e7
  | 6, 42 => 0xf309ddebca1361002042e5d101c202300f2a342004082d13225a6a0f2f110abe51361ee06bd1504e75411fa
  | 6, 43 => 0x60f129334334e63a9e52098482ad72b57080cb214c108268543cc107b2a083c879818f3d7a0797ecf01f1b23
  | 6, 44 => 0x871091e23c0460cb1e1c4d47efc4203c3826f022589984ee7586c3160e8fdeabc90f280e262904cd0b8090ea
  | 6, 45 => 0x80c361290b0f2fce082667a23a820437246f444da82658f2c3c987780ee1330891347e9ed90b60848dea44e
  | 6, 46 => 0x3f713c55bcb24648de389a216fc43dc4787c04902405794f021ea4e780f3d049dc47e100201dc560fe9333be
  | 6, 47 => 0x85c1e5dc4480f6f89e50407c61e42020484848d02203812f98918121321e44723044aa0891812788101e0204
  | 6, 48 => 0x5870159d840586ea1aebcf080c342041447e8c21ac0c3b909213c508201e5738ea820100753ca80a26cc3a09
  | 6, 49 => 0x7a20485c453819015ed3c04ccf284709b80b0204dc528a3105e540030ef01ed3c57def01d7a6a5042ad61bad
  | 6, 50 => 0x47e859e542d7aafa9332780f2f2a2634e520f0dfb1c4794f9c2030760e8100937a0f2b0c200ea800fd1ab879
  | 6, 51 => 0x40004a218797b0f85113c30804b5c8879406f444d879024a0e2a40a1363a9e02c080aba5e023f7507ed1f879
  | 6, 52 => 0xf61e6080ab2162ac203571d4939241dc30e8fc2026647e1e4753cf654101f8bc02461e42022960f0cc55879
  | 6, 53 => 0x780a0e2b879878ba22b23f8aa100fe840080100b60123f461dd4290024c343cbe7794c1deabd4388998fa89b
  | 6, 54 => 0x412ea8200797fe48e0889b7802ad0307979e42de3c008b01e44da661561e43ca8359626df00400810143cbca
  | 6, 55 => 0x87d164c38798787702033b08102a2c1871563a9ef2e5782f6d3325b0802ac201874cd0150abca7ce101f7bc4
  | 6, 56 => 0x79448deb410412b9df79238b8ef1e8b0d7810b5e2bc75348820dc5b156f45272667eaf322d3d2608fc820040
  | 6, 57 => 0x807e83cbc4794f74919f408026de02c3156b9c4d0407b626de03d208048de02667bc9b572b0d5047120ec49
  | 6, 58 => 0x7cd176003db78d0b9333057c2fbde93d07eac35e52048788fd8284087c811f72e7080cec754036ce771f13e5
  | 6, 59 => 0x80fda0f040586f2855ae57940497a40a794ee1e209b5ca61d869234e61e42045e73a9a977c10024a684d123
  | 6, 60 => 0x848f29f82e77a0fbc2044a38877133216812049ef0120f248d8287b7860487523f84cfc00926615710420365
  | 6, 61 => 0x61af119ebb6156f520840a806770753c4136f29e03ca7c81e5f8c0a08117c3cbc07a23a83c923156f1891a66
  | 6, 62 => 0x1d4b2de02cb5041020030542c48c91acb80100225beb79a9982007960f16055bdd080b2df819f7a3065b2c00
  | 6, 63 => 0x47cf01fec257f0e75f7c2e70ef11e73d1788f243cbc0504a09fb23415699a2344f794f0218c00800f2c75225
  | 6, 64 => 0x80f69eb04051ed9409079878f0173a3f7d6f89eb2825070fa12c0579af6c4dc4b83293a25b3d0f3161e08ea
  | 6, 65 => 0x3b8f7820040081009e53e553426c2032c793039413ca73a26cc3bd67f442e302667fcf44203ca49d091413e8
  | 6, 66 => 0x80a48de042e816f6df2a2047e9b5f2bf077061de240a79511d333bd02410085bdb60eba2003e5780fc1049f6
  | 6, 67 => 0x78048c2043d7d0978203be848049e7c2e0f3095e007961a48dfcc61794999e48ea0f30410240d60aea9e023f
  | 6, 68 => 0x491129e54104ccf6875230080f01edbc330e9a9e20403b9039178ad5cf0cc750998188d1f8bfa7bd18820423
  | 6, 69 => 0x7cb0b9333da080fac55c0f50467e03c197b7015ed012024f2dfcb3d1369984d3658c6c362c07988ef01823d6
  | 6, 70 => 0x80af00093317928fe32840884998203c77e8c15e532e818f99e230747f0a1b3bf70f21021ec0a080f5420464
  | 6, 71 => 0x506cf43cac347f01602c191350319ec4c69ca40201878d226d8389b0f226485c4a408f6e344678cc911e042e
  | 6, 72 => 0x7aa2ae0a0ab4130bcee4183b83aa123c488efc182ae515707df5bf07941e6013f0080f6a0c89b430f31e0040
  | 6, 73 => 0x434fee170790f20480924447ef042041f80afe9e8bc0080100c3bf5780b0d9da66080c1c090ad30efb820365
  | 6, 74 => 0x7ec48de63c01d4030cfc0070eba5418407e8f2a0612d80a3a891acb13626cc3bca848d385689b8d410202bc4
  | 6, 75 => 0x79
  | 7, 0 => 0x84f0b22446f0811c616470778efcc3c4f88610237bf07791ba35c6b30f1b5e8bd17a31ac3cc6c8d6ef03c840
  | 7, 1 => 0x80b9dfe42777e61d8287930efc1e74128591bcc3c1208048e2444182509dfe470790ff239040080f443cc6b
  | 7, 2 => 0x7c51b982840886efd738128daf10c3bbc84cef1de46e7e31ca3704084cf0213bd15ceef1e4079790101fe412
  | 7, 3 => 0x882fc5fe4758581e63584084d1d0c398730f1b83cc437b71bdfdbbf8e6f99e23bc8e41e5f8bc07a2ef2163bc
  | 7, 4 => 0x8d91d8c3bca7a2c15edc708d71d1e742c860b9e20c4877e61de73ca7f6100203c084f0e23bc7630e61df346f
  | 7, 5 => 0xf304a1647477f09a373e28901e60901289e61cc387984e049e41877f71be368408ef1b8c3c3077e61cc3bfb
  | 7, 6 => 0x8eef21e404084e61dde3c80f31de163fc8dd048203e28d61e63a3fb8e51ba359878f0f463842c824f28203c8
  | 7, 7 => 0x60aefddfc2a890c1638c1260a101e8bbf8e11c8c3bfc30f1ae13ae708061df33bc0f30e0c3c6e8f2ef1fdc72
  | 7, 8 => 0x8e010213c7084e61de43c88e0ff1f142784d0b0203c88e261e35bfc77904a374487801e6153057f81e635c27
  | 7, 9 => 0x8f061dfe4738e51ca3a4487f6f29e44278eaf21fe3ce84f1ad73bbc790ef1fe4788dc1021542c0801e5e0187
  | 7, 10 => 0x7f709df1474887049e8be28eab9e35bc85cef3a240798da101e8bd1788f45f8bc0780efe3bbd15cf1c9de470
  | 7, 11 => 0x8e71c49198730f13d738798550b0c3bce7f6c15de3058ef1ba244277901e6369877a30e1e20798e71e4c3840
  | 7, 12 => 0x79510de44417c4fc1f104085861e13879858f39e44487f861cc3c2c8db0aa35c737891c1fe3c88ecef1e542c
  | 7, 13 => 0x8d71c9e8c74788101e8c278e8b9df83f1780f21dfc720811d1fe46b79c100204487c5120c3c780f2f44c3c27
  | 7, 14 => 0x84f0c0c3c718e0101dfc2a8d6ff1fdbfb0811c9edbfb60b1e63bc3877f099fdc6d0811de35c778e21e636840
  | 7, 15 => 0x790fedfe4778e6efe3c2e77f91b235c2a8d91c1fe0407b661e380790f261d7384030f09e383c884d1d1fe3fc
  | 7, 16 => 0x80f3a2446b7a31ae13bbc870f22393fc0f261de047230f1ce3c18708048e1644f84d1d4204720f309dde3ca
  | 7, 17 => 0xf2f4635bbc8241e61346e8e6102368400811b173c2c0f2f89de47683e61d82c7479d048c3be230ef382046b
  | 7, 18 => 0x886101dfc2c7781e613be6790ff0c3bbc60aff2370408e7099e7427890f203cbfc30f0b0093fb7c461e3b840
  | 7, 19 => 0x8e10b0c3bc430ef45f1443780fedfe3ce0811bcc3c2c7790b173ae78f21e43cc2c30ef99e504030ef8a36c72
  | 7, 20 => 0x88312173bce794f39738408eaefe2441260afee388408ee61cc38798de61dfdc6b5cf1b2208790810b235c74
  | 7, 21 => 0x8e061e183ce08061e243fb8daefdfe46d77ef283cb0577ec1638412080f39f807977f121dfbbf84d09de73fc
  | 7, 22 => 0x182bdb7f909a383e230e61c3cc12
  | 8, 0 => 0x60ab9d82ae75ceb9cc3ae760ab9d73b0560ac14c3ae75ceb9d73ae75ceb9d8298730eb9d82ae760ac1582b05
  | 8, 1 => 0x2e7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 2 => checkCutEntry dom_42 roots_42 3 s ws hint
  | 3 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 4 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 5 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 6 => checkCutEntry dom_38 roots_38 3 s ws hint
  | 7 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 8 => checkCutEntry dom_51 roots_51 4 s ws hint
  | 9 => checkCutEntry dom_13 roots_13 3 s ws hint
  | 10 => checkCutEntry dom_55 roots_55 5 s ws hint
  | 11 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 12 => checkCutEntry dom_43 roots_43 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 11 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 12 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_32 : ∀ i, 32 ≤ i → i < 48 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_48 : ∀ i, 48 ≤ i → i < 64 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_64 : ∀ i, 64 ≤ i → i < 80 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_80 : ∀ i, 80 ≤ i → i < 93 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 13 80 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 93 → Z 3 i = true := (range_split (range_split z3_0 (range_split z3_16 z3_32)) (range_split z3_48 (range_split z3_64 z3_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 272 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_272 : ∀ i, 272 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_288 : ∀ i, 288 ≤ i → i < 304 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_304 : ∀ i, 304 ≤ i → i < 320 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_320 : ∀ i, 320 ≤ i → i < 336 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_336 : ∀ i, 336 ≤ i → i < 352 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_352 : ∀ i, 352 ≤ i → i < 368 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_368 : ∀ i, 368 ≤ i → i < 384 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_384 : ∀ i, 384 ≤ i → i < 400 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_400 : ∀ i, 400 ≤ i → i < 407 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 400 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 407 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80))) (range_split (range_split z4_96 (range_split z4_112 z4_128)) (range_split (range_split z4_144 z4_160) (range_split z4_176 z4_192)))) (range_split (range_split (range_split z4_208 (range_split z4_224 z4_240)) (range_split z4_256 (range_split z4_272 z4_288))) (range_split (range_split z4_304 (range_split z4_320 z4_336)) (range_split (range_split z4_352 z4_368) (range_split z4_384 z4_400)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1060 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 1056 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1060 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240)))) (range_split (range_split (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304)) (range_split (range_split z5_320 z5_336) (range_split z5_352 z5_368))) (range_split (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432)) (range_split (range_split z5_448 z5_464) (range_split z5_480 (range_split z5_496 z5_512)))))) (range_split (range_split (range_split (range_split (range_split z5_528 z5_544) (range_split z5_560 z5_576)) (range_split (range_split z5_592 z5_608) (range_split z5_624 z5_640))) (range_split (range_split (range_split z5_656 z5_672) (range_split z5_688 z5_704)) (range_split (range_split z5_720 z5_736) (range_split z5_752 (range_split z5_768 z5_784))))) (range_split (range_split (range_split (range_split z5_800 z5_816) (range_split z5_832 z5_848)) (range_split (range_split z5_864 z5_880) (range_split z5_896 z5_912))) (range_split (range_split (range_split z5_928 z5_944) (range_split z5_960 z5_976)) (range_split (range_split z5_992 z5_1008) (range_split z5_1024 (range_split z5_1040 z5_1056)))))))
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
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 935 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 928 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 935 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)) (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448))))) (range_split (range_split (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560))) (range_split (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624)) (range_split (range_split z6_640 z6_656) (range_split z6_672 z6_688)))) (range_split (range_split (range_split z6_704 (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 z6_800))) (range_split (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864)) (range_split (range_split z6_880 z6_896) (range_split z6_912 z6_928))))))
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
private theorem z7_256 : ∀ i, 256 ≤ i → i < 267 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 256 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 267 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 25 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 25 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (786452904728724172 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [11, 3]⟩, ⟨.not, [12]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [13, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_126396__k10_aux

theorem PEqualNP.Outside.V_meta_126396__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (786452904728724172 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (786452904728724172 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126396__k10_aux.upper, PEqualNP.Outside.V_meta_126396__k10_aux.lower⟩
