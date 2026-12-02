import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126572__k10_aux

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

def dom_6 : Nat := 0x55
def goal_6 : Nat := 0x303030303030303030303030303030303030303030303030303030303030303
def roots_6 : List Nat := [xs256.getD 1 0, xs256.getD 2 0]

def dom_17 : Nat := 0x30003
def goal_17 : Nat := 0x555500005555000055550000555500005555000055550000555500005555
def roots_17 : List Nat := [xs256.getD 0 0, xs256.getD 4 0]

def dom_18 : Nat := 0x50005
def goal_18 : Nat := 0x333300003333000033330000333300003333000033330000333300003333
def roots_18 : List Nat := [xs256.getD 1 0, xs256.getD 4 0]

def dom_20 : Nat := 0x110011
def goal_20 : Nat := 0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f
def roots_20 : List Nat := [xs256.getD 2 0, xs256.getD 4 0]

def dom_33 : Nat := 0x300000003
def goal_33 : Nat := 0x55555555000000005555555500000000555555550000000055555555
def roots_33 : List Nat := [xs256.getD 0 0, xs256.getD 5 0]

def dom_48 : Nat := 0x1000100010001
def goal_48 : Nat := 0xffff000000000000ffff000000000000ffff000000000000ffff
def roots_48 : List Nat := [xs256.getD 4 0, xs256.getD 5 0]

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0xa9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0x999900009999000099990000999900009999000099990000999900009999
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0x30300000303000003030000030300000303000003030000030300000303
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xcc003333cc003333cc003333cc003333cc003333cc003333cc003333cc003333
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0xa5a50000a5a50000a5a50000a5a50000a5a50000a5a50000a5a50000a5a5
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xf0000f0ff0000f0ff0000f0ff0000f0ff0000f0ff0000f0ff0000f0ff0000f0f
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0xcccccccc99999999cccccccc99999999cccccccc99999999cccccccc99999999
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_37 : Nat := 0x3300000033
def goal_37 : Nat := 0xf0f0f0f0a5a5a5a5f0f0f0f0a5a5a5a5f0f0f0f0a5a5a5a5f0f0f0f0a5a5a5a5
def roots_37 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0xfcfcfcfc03030303fcfcfcfc03030303fcfcfcfc03030303fcfcfcfc03030303
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_49 : Nat := 0x3000300030003
def goal_49 : Nat := 0x5555000000000000555500000000000055550000000000005555
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xf0f000000f0f0000f0f000000f0f0000f0f000000f0f0000f0f000000f0f
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xa9a90000a9a90000a9a90000a9a90000a9a90000a9a90000a9a90000a9a9
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xcc009999cc009999cc009999cc009999cc009999cc009999cc009999cc009999
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xfc000303fc000303fc000303fc000303fc000303fc000303fc000303fc000303
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xfcfcfcfca9a9a9a9fcfcfcfca9a9a9a9fcfcfcfca9a9a9a9fcfcfcfca9a9a9a9
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xf000a5a5f000a5a5f000a5a5f000a5a5f000a5a5f000a5a5f000a5a5f000a5a5
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xcccc000099990000cccc000099990000cccc000099990000cccc00009999
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xf0f00000a5a50000f0f00000a5a50000f0f00000a5a50000f0f00000a5a5
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xfcfc000003030000fcfc000003030000fcfc000003030000fcfc00000303
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xcc00cccccc003333cc00cccccc003333cc00cccccc003333cc00cccccc003333
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xfc00a9a9fc00a9a9fc00a9a9fc00a9a9fc00a9a9fc00a9a9fc00a9a9fc00a9a9
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xfcfc0000a9a90000fcfc0000a9a90000fcfc0000a9a90000fcfc0000a9a9
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xcc00cccccc009999cc00cccccc009999cc00cccccc009999cc00cccccc009999
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf000f0f0f000a5a5f000f0f0f000a5a5f000f0f0f000a5a5f000f0f0f000a5a5
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfc00fcfcfc000303fc00fcfcfc000303fc00fcfcfc000303fc00fcfcfc000303
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfc00fcfcfc00a9a9fc00fcfcfc00a9a9fc00fcfcfc00a9a9fc00fcfcfc00a9a9
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_6 : Lower dom_6 roots_6 goal_6 1 := lower_base (by decide +kernel)

theorem low_17 : Lower dom_17 roots_17 goal_17 1 := lower_base (by decide +kernel)

theorem low_18 : Lower dom_18 roots_18 goal_18 1 := lower_base (by decide +kernel)

theorem low_20 : Lower dom_20 roots_20 goal_20 1 := lower_base (by decide +kernel)

theorem low_33 : Lower dom_33 roots_33 goal_33 1 := lower_base (by decide +kernel)

theorem low_48 : Lower dom_48 roots_48 goal_48 1 := lower_base (by decide +kernel)

namespace S_7
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (4, 5), (6, 7)]
def r1sG : List Nat := [1, 1, 2, 4, 6]
def r2sG : List Nat := [3, 5, 3, 5, 7]
def mpG : Nat := 0x1f
def pool6G : List Nat := []
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 1 => 2
  | 2 => 3
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xb40b169e1d17b691
  | 2, 0 => 0xd4bda9441d17b691037a6b2b
  | 3, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccf0a8fcaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x28882
  | 2, 0, 0 => 0x380c104583
  | 3, 0, 0 => 0xe03
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 10
  | 2 => 13
  | 3 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x14c0383
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x15d7fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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
  | 1 => 3
  | 2 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xdcc9e598854e54b722a06b23
  | 2, 0 => 0xb54efe3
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
  | 0 => checkCutEntry dom_6 roots_6 1 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_7 == dom_7) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 2 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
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
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_7 goal_7 := by
    have h0 : isConstB dom_7 goal_7 = false := by decide +kernel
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

end S_7

theorem low_7 : Lower dom_7 roots_7 goal_7 4 := S_7.noCircuit

namespace S_19
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3)]
def r1sG : List Nat := [1, 2]
def r2sG : List Nat := [3, 3]
def mpG : Nat := 0x3
def pool6G : List Nat := []
def xsM : List Nat := roots_19.map (· &&& dom_19)
def goalM : Nat := goal_19 &&& dom_19
def NN : Nat → Nat
  | 1 => 6
  | 2 => 6
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xd21d4b82bdd3bb606a1f82643ab277312e7330390f7a3a5f
  | 2, 0 => 0xd92d69ef84e6003a59ab6d0b2e7330392468194f1d57fae2
  | 3, 0 => 0x2468194f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x800080000fa0008f000cf0000f000ac000cf0008
  | 0, 1 => 0xa000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x762452422032212001
  | 2, 0, 0 => 0x37241832313021231831863
  | 3, 0, 0 => 0x3183
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 12
  | 2 => 16
  | 3 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 20 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3218
  | 0, 1 => 0x1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff3f
  | 0, 1 => 0x3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 2 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 2 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
  | 1 => 9
  | 2 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xd92d69efbd6f677c822769358194ac035e48f9e539ab50da39776525156b3a410e3f2853
  | 2, 0 => 0x2ef3eba129373b81
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 1, 0 => 0x1e0
  | 2, 0 => 0x2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_17 roots_17 1 s ws hint
  | 1 => checkCutEntry dom_18 roots_18 1 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_19 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_19 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_19 == dom_19) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_19 goalM u ys) : RunD dom_19 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 6 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 6 0 = true)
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
  scr dom_19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_19 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_19 roots_19 goal_19 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_19 goal_19 := by
    have h0 : isConstB dom_19 goal_19 = false := by decide +kernel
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

end S_19

theorem low_19 : Lower dom_19 roots_19 goal_19 4 := S_19.noCircuit

namespace S_22
def pairsG : List (Nat × Nat) := []
def r1sG : List Nat := []
def r2sG : List Nat := []
def mpG : Nat := 0x0
def pool6G : List Nat := []
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 1 => 1
  | 2 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0x273bdaf2
  | 2, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa0001400142a8028440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x42
  | 2, 0, 0 => 0x383
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 8
  | 2 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 23 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 1 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 1 (i % 8)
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
  | 1 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0x1042a5c1
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 1, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_18 roots_18 1 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_22 == dom_22) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 1 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 2) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_22 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 2) (h : RunD dom_22 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_22 roots_22 goal_22 3 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_22 goal_22 := by
    have h0 : isConstB dom_22 goal_22 = false := by decide +kernel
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

end S_22

theorem low_22 : Lower dom_22 roots_22 goal_22 3 := S_22.noCircuit

namespace S_26
def pairsG : List (Nat × Nat) := [(10, 26), (18, 26), (24, 26)]
def r1sG : List Nat := [10, 18, 24]
def r2sG : List Nat := [26, 26, 26]
def mpG : Nat := 0x7
def pool6G : List Nat := []
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 1 => 3
  | 2 => 5
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0x5e9f5f9348f2faf3463aefb4
  | 2, 0 => 0x78668e3262ba29925e9f5f9353981a8f28383a16
  | 3, 0 => 0x78668e32
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x101010120002005050000a000a0140000020200004000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x19244882
  | 2, 0, 0 => 0x11e38b186484a5193
  | 3, 0, 0 => 0x11e3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 10
  | 2 => 13
  | 3 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 27 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xceb10
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 3 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 3 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 1 => 5
  | 2 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xf7e749b8966943d081e689c453981a8f0833034f
  | 2, 0 => 0x63e3d426
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_18 roots_18 1 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_26 == dom_26) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 3 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 5 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 5 0 = true)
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
  scr dom_26 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_26 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_26 roots_26 goal_26 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_26 goal_26 := by
    have h0 : isConstB dom_26 goal_26 = false := by decide +kernel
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

end S_26

theorem low_26 : Lower dom_26 roots_26 goal_26 4 := S_26.noCircuit

def isoMv_21 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_21 : Lower dom_21 roots_21 goal_21 4 :=
  lower_iso isoMv_21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19

def isoMv_28 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_28 : Lower dom_28 roots_28 goal_28 4 :=
  lower_iso isoMv_28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26

def isoMv_35 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_35 : Lower dom_35 roots_35 goal_35 4 :=
  lower_iso isoMv_35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_37 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_37 : Lower dom_37 roots_37 goal_37 4 :=
  lower_iso isoMv_37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_38 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_38 : Lower dom_38 roots_38 goal_38 4 :=
  lower_iso isoMv_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_49 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_49 : Lower dom_49 roots_49 goal_49 3 :=
  lower_iso isoMv_49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22

def isoMv_52 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_52 : Lower dom_52 roots_52 goal_52 4 :=
  lower_iso isoMv_52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19

namespace S_23
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (4, 5), (6, 7)]
def r1sG : List Nat := [1, 1, 2, 4, 6]
def r2sG : List Nat := [3, 5, 3, 5, 7]
def mpG : Nat := 0x1f
def pool6G : List Nat := [6622940431107]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 1 => 7
  | 2 => 27
  | 3 => 17
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xf8fc5b18f2eee349b45ecd7ba9cef7bc9c9c9ca727f7ecd41f2ab28f
  | 2, 0 => 0xec18c605d4d05976c976e30bc87ba7d8bc62a445ab1de898aa8238989e69350593d95f4689b7698a878372237d7afde777f1a7cd72eb28285565339a4454d7d241090e843f4e582d3de21e9d3c028edf367938c52fe383f82dabfe802ac0c90f2320659d1d970f831417efbd
  | 3, 0 => 0xc5ee4aa6b9d54713a42f04ea9e10cce99d9ea3858bfc49d88a84008e86f5ca337300eb9162cacb745dc44bcf4936bcb131a1b18e2d5626c62a1dc3d2148bcd4a030b8bb2
  | 4, 0 => 0xbc1497279b11465387f6a35c461c63e3279066a0
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa800a8fc00fcff00fcaa00ab00000f000003aa00a8030003
  | 0, 1 => 0x550055000055ff00aaff00ccfe00feaa00aaff00fefc00a8
  | 0, 2 => 0xff0000f000f0ff00faff00f0cc00ccff00a8ff00eeff0003
  | 0, 3 => 0x33
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x12823888c4229082320888202
  | 2, 0, 0 => 0x18245304c050900af2698066508c0d0100a72028445508c0671154036acc606048ac09956a3
  | 2, 0, 1 => 0x2041231162a3699c66538caa19a5a634994692a8da641820a2
  | 3, 0, 0 => 0xb4d4e404d433659584001a62014ca305ccf3000aa205cc73b9940405d403bacca40158a305a6e3034ca3032cf3ad26a4
  | 3, 0, 1 => 0x6da6e4
  | 4, 0, 0 => 0x5cca3036d33bda6f4032ca36da6a4
  | 5, 0, 0 => 0xbda6a4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 14
  | 2 => 19
  | 3 => 24
  | 4 => 24
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x738338c03
  | 0, 1 => 0xe7074f8fe0
  | 0, 2 => 0x6378a02e3
  | 0, 3 => 0xb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff283e0
  | 0, 1 => 0x3f5fffff
  | 0, 2 => 0x6bfaaffe0
  | 0, 3 => 0xa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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
  | 1 => 32
  | 2 => 40
  | 3 => 45
  | 4 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xfeea589df4cb2733f11f45aaec18c605e8b223a0ca4083b7bbe29fd6bbdff2f9baf5971aad56f7379ed359df9d9ea38592cefa5286f5ca3385581355793aeb8f76800e1e6e48790a63c0515362114abe504f09ca4e2a10c34871f45c436b74b7419179f83de21e9d2d86d7ed233fc6441d7de8de16f5ca58097346d30596a3cc
  | 2, 0 => 0xff6a4875ff5f50abfccae25efb1c9176f9436225f88d2d39f11f45aae275c42be1e453e7e10a183cdc039897ca613eeabc149727a0766a379b114653949b75468c89f1c88c029dec84b0e9e57fe99a597f39ad2a7d9e65f77897e65278747e42748326206882b8e4687115d255e72f62461c63e342e89e4231c11235305eb7d22b58382d1c241f2c183bce2d14b0a03911300a320ff4d04009fa1e3404f39e8f
  | 3, 0 => 0xff800bdefa798c39f6e7b060f5ffd007f0aaf6f5e491f362d6498f1ed5a09727d1795b98c82d9abab98739f5b68b410db184c168a706e255a4015a9da10aed97a0275063a017c5f89a8ea88d912669bd7a91d9597a7d906b7972636873f3f83c71f5c8ee706d85296e38bb076dfa6bec6ba07d1e65029c0154acbb0749feb7de45de8df440930dc9338602a22ad22e87259cf6e91da58a0a170320db16ab9aae0da2776906e56ae305ff0f8701af8a6900d88653
  | 4, 0 => 0xfe4b2921d3bc31ecc5a03d88c57cd5f7be8db99ab98739f5b9049c2faf9c5d5f9907ccfb8a1670c089d416e170ab5b186de027f76874ab80643321505f451fac521f5dd5435130c239a42a1b155da4021475c3a9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10000001400851050021440800811050020440800811000021440704852050e2048080000002c121480000411000e2148080000000c5204802040620285008809040a2000e2148040000003c12148070085201c12148080000004c021480a3441200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 1, 0 => 0x2888411084598ca32406320e6018842908118820
  | 2, 0 => 0x398081225308423984c73084819e423dc61340c
  | 2, 1 => 0x108e938c6
  | 3, 0 => 0xace97ad6b6bcf0c9d996c4ed3c5598abb17b5693
  | 3, 1 => 0xe65596ccf359c273
  | 4, 0 => 0x1ad6a1084219ce75acc33ad420c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 3 s ws hint
  | 1 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 2 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 3 => checkCutEntry dom_17 roots_17 1 s ws hint
  | 4 => checkCutEntry dom_6 roots_6 1 s ws hint
  | 5 => checkCutEntry dom_19 roots_19 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 7 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 16 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_16 : ∀ i, 16 ≤ i → i < 27 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 11 16 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 27 → Z 2 i = true := (range_split z2_0 z2_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 17 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 17 → Z 3 i = true := (range_split z3_0 z3_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 6 := S_23.noCircuit

namespace S_27
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (9, 11), (10, 11), (10, 26), (18, 26), (19, 27), (24, 26), (25, 27)]
def r1sG : List Nat := [1, 2, 9, 10, 10, 18, 19, 24, 25]
def r2sG : List Nat := [3, 3, 11, 11, 26, 26, 27, 26, 27]
def mpG : Nat := 0x1ff
def pool6G : List Nat := [20972644270851]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 1 => 2
  | 2 => 3
  | 3 => 8
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xdf32ad17a53e34db
  | 2, 0 => 0xf7378a7b4cdb2286201fba02
  | 3, 0 => 0xea054594dd85b2a29ed4782683a6d67e6ed5b12a56bc14803824976621266bc5
  | 4, 0 => 0xfe59022bf58a9006dfc185119babb3e239a0613537e5d8f9
  | 5, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000a0a0a0af000f000000f0ff000f0fc0c0808f0f0a0ac000c0c
  | 0, 1 => 0xc0c00000000505e0e0a0a3030303c0c0c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x322102
  | 2, 0, 0 => 0x138370635243
  | 3, 0, 0 => 0x58b300522738640752305a83015931584401523
  | 4, 0, 0 => 0x75694001583758645017584058644058c64
  | 5, 0, 0 => 0x75864
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 12
  | 2 => 16
  | 3 => 20
  | 4 => 24
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0517381fcf983ca1a
  | 0, 1 => 0x600d5970a7a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf853ff80ffffffffff
  | 0, 1 => 0x1f0007fc01ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 9 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 9 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 1 => 1
  | 2 => 6
  | 3 => 10
  | 4 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0x5152e5bb
  | 2, 0 => 0xeb734749dd85b2a2d230494caabdf25f8abcd166190ec2bf
  | 3, 0 => 0xe6d77ff9c2c2cfc3bbd08375a2c1aeca9407066c867b03a87d27363c3113a02306ed8a7e056efd13
  | 4, 0 => 0xc0b3abc7b685cbe2a43d78999d277db16a5fbd6e4a5e9c753ba3f4173aa712f82543baa6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa1010000000800811010000000400061010000000c0080102c42048040000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 1, 0 => 0x0
  | 2, 0 => 0x321111
  | 3, 0 => 0x8626673654
  | 4, 0 => 0x755755577
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_18 roots_18 1 s ws hint
  | 1 => checkCutEntry dom_19 roots_19 4 s ws hint
  | 2 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 3 => checkCutEntry dom_17 roots_17 1 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 2 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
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

namespace S_30
def pairsG : List (Nat × Nat) := [(10, 26), (12, 28), (14, 30), (18, 26), (20, 28), (22, 30), (24, 26), (24, 28)]
def r1sG : List Nat := [10, 12, 14, 18, 20, 22, 24, 24]
def r2sG : List Nat := [26, 28, 30, 26, 28, 30, 26, 28]
def mpG : Nat := 0xff
def pool6G : List Nat := []
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 1 => 7
  | 2 => 19
  | 3 => 16
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xe4fc612ac8b6c792c41004cac27ede87713815684bb560fc45fe456f
  | 2, 0 => 0xf5037a88db6dc5aec0c233f7ab09691a8fdcfa93748a09426d8e94a36a1a3c715ad8e02555a8df2d4b8ea2534a9f0c5234867fb9303f8ad11f2d82bc1ecdb4dc1c18aed11a1ed91016cce536
  | 3, 0 => 0xfc5cea94df759640debfb988d9be1aaace96bb23c47c7e49bdf973ffb9a45b00a3eb90238afd3ae373d0b8806faa49926d6c304b50c91f7d1738ef21153f1960
  | 4, 0 => 0xecbe9476e65a0c41c9b6fb73688c709b5863723657ad957e36e74ff5
  | 5, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa8a8000155540002a002a2a540000000202020354040002a808080d4545454
  | 0, 1 => 0xaa00aaab55500002a802a8055000000aaaaa8a955540406a002a0055015501
  | 0, 2 => 0x14141414222222225555550000aa00ab55515552a802a0000005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x1642524907231488321008202
  | 2, 0, 0 => 0x69c66b600c0c1949a73000846880d808199e0373406b324cc801a9a035b4e6c00cd803980e43
  | 2, 0, 1 => 0x3a4cc02199233
  | 3, 0, 0 => 0x1a72034103019803349a0465ab0433ed54a19a04018093034073599a04018133019a33001802334104334034334074
  | 4, 0, 0 => 0xd6acd00065aa666dab05000cd0181b6ac100665aa94336d55
  | 5, 0, 0 => 0x336d54
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 14
  | 2 => 19
  | 3 => 24
  | 4 => 29
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38f80700c0c0c03f
  | 0, 1 => 0xc7f8c7c0fff807c7
  | 0, 2 => 0x362dff38ffc707
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00ffffff
  | 0, 1 => 0xffffffffffffffff
  | 0, 2 => 0xb66dff00ffff00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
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
  | 1 => 12
  | 2 => 36
  | 3 => 27
  | 4 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xfc5cea94f4285128eea95a1edf5f1c4caac845c46fcba2036f3e3fa76d6c304b6a1a3c714b332be433bd40f11215b571
  | 2, 0 => 0xfa526453f9bcaadbe65a0c41e4999976e3e3bcbede9dda5adc4e1b5dd7ff6b8cd68e5c01c2d933afc28b96e2bee88176bec85e36b9c47e409d1f16c888fedb168869219e8733517583475f80834104c6729033816f3e3fa7688c709b6782b8d560f8cbce574b744851c9edf84d74d4f946536c3433df201f2ff7c72d1235d8b11221e0d00bcf9cc00adc68a507a13279
  | 3, 0 => 0xe17a4c91e008ce87cd09d3d7c37afa4fbd16721ab392cc28b249b729add66751a66564c8a35bc42b8de8b1d08b0fbcc66eb5454a6db073d161bff7405c190c1e5445481150ed47823bc70fa53aeebcaa3adbffac3511db8b2e69fb572b6f23c11f29f08e1215b571094e9ccf
  | 4, 0 => 0xe17a4c91aeb30c78ad69f779a757d74d8908f22069d5859a5afd4e8e571d9d084f6588613c68d64537ea3082360efcfa36044e1030321bdb268f6411
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21041000000040021040c00000030010440828412020000000530802038400880c00000008c1048080000002
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 1, 0 => 0x212265431210
  | 2, 0 => 0x27272701211202722280212220707772
  | 2, 1 => 0x2002
  | 3, 0 => 0x8b977bb99b90b2029009a979907
  | 4, 0 => 0x8aa08a888088088
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_6 roots_6 1 s ws hint
  | 1 => checkCutEntry dom_20 roots_20 1 s ws hint
  | 2 => checkCutEntry dom_22 roots_22 3 s ws hint
  | 3 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 4 => checkCutEntry dom_26 roots_26 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_30 == dom_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 7 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 16 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_16 : ∀ i, 16 ≤ i → i < 19 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 16 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 19 → Z 2 i = true := (range_split z2_0 z2_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 6 := S_30.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (2, 34), (4, 5), (4, 36), (6, 7), (6, 38), (32, 34), (32, 36), (33, 35), (33, 37)]
def r1sG : List Nat := [1, 1, 2, 2, 4, 4, 6, 6, 32, 32, 33, 33]
def r2sG : List Nat := [3, 5, 3, 34, 5, 36, 7, 38, 34, 36, 35, 37]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 1 => 1
  | 2 => 5
  | 3 => 3
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xe50e3e62
  | 2, 0 => 0xb2549c14aa5d3ca06e657da62ac242da22e5a4df
  | 3, 0 => 0xf808a08c6ac77643273efcf0
  | 4, 0 => 0x1f99e3be
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000aa000000aa0300000003ff000000aafc000000fc0000000055ff000000fefc000000a8
  | 0, 1 => 0xf0000000f0cc000000cc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x102
  | 2, 0, 0 => 0x14303032214334323
  | 3, 0, 0 => 0x4327365407653
  | 4, 0, 0 => 0x7363
  | 5, 0, 0 => 0x79864
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 12
  | 2 => 16
  | 3 => 20
  | 4 => 16
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00c03f03f030fc0fcfff000
  | 0, 1 => 0xf00cc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa8c57000ffffff000ffffff
  | 0, 1 => 0xaf25cd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  | 1 => 5
  | 2 => 3
  | 3 => 9
  | 4 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xf808a08cdd31a0675f2ef8761183948a0da9ca58
  | 2, 0 => 0x66d4c34d508dcd551f99e3be
  | 3, 0 => 0xb713d15692dd349c76e5fe7b485a5495440f785c33791e3f114e30300cca604606da0ce7
  | 4, 0 => 0x76e5fe7b5e2627a43e9727f53bfcf2ea3bfc7fd12b6625b42b3eec7d195b4b5b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1400000100244100811030214414041101e1048068412010000008000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 26 (i % 32)
def CV : Nat → Nat → Nat
  | 1, 0 => 0x21000
  | 2, 0 => 0x113
  | 3, 0 => 0x668744654
  | 4, 0 => 0x88989898
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_33 roots_33 1 s ws hint
  | 1 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 2 => checkCutEntry dom_6 roots_6 1 s ws hint
  | 3 => checkCutEntry dom_37 roots_37 4 s ws hint
  | 4 => checkCutEntry dom_35 roots_35 4 s ws hint
  | 5 => checkCutEntry dom_7 roots_7 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 1 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 5 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 6 := S_39.noCircuit

def isoMv_29 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_29 : Lower dom_29 roots_29 goal_29 6 :=
  lower_iso isoMv_29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def isoMv_51 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_51 : Lower dom_51 roots_51 goal_51 6 :=
  lower_iso isoMv_51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

def isoMv_53 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_53 : Lower dom_53 roots_53 goal_53 6 :=
  lower_iso isoMv_53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

def isoMv_54 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_54 : Lower dom_54 roots_54 goal_54 6 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

def isoMv_58 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_58 : Lower dom_58 roots_58 goal_58 6 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (4, 5), (6, 7), (9, 11), (9, 13), (10, 11), (10, 26), (12, 13), (12, 28), (14, 15), (14, 30), (18, 26), (19, 27), (20, 28), (21, 29), (22, 30), (23, 31), (24, 26), (24, 28), (25, 27), (25, 29)]
def r1sG : List Nat := [1, 1, 2, 4, 6, 9, 9, 10, 10, 12, 12, 14, 14, 18, 19, 20, 21, 22, 23, 24, 24, 25, 25]
def r2sG : List Nat := [3, 5, 3, 5, 7, 11, 13, 11, 26, 13, 28, 15, 30, 26, 27, 28, 29, 30, 31, 26, 28, 27, 29]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [20972711511299]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 12
  | 4 => 28
  | 5 => 10
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf0bbcad5e3765106d56589f6cd6eac1ab11d40b4a2f7646c98db5ab66eb9281a581bb9af552be57c4cc5c392103b9452
  | 4, 0 => 0xf7dd8761f3aa2649eaea47aee61961b6e44bfa96df472e2fd6874f94cb9456a5c9f081ffc71ffdb0c3dbc56bae30404da60fcb5d885a9f5e7faa45b172b705fe6fc5e13d64a0b81661e31a375e540de44fbfc41444cee5b64150bb9b3c0f071b35dbed802eaf91c12e858644141eb3ce
  | 5, 0 => 0xf70a7f4de7261ad9b5f63518aec1f0bfa5e5bfe064d175ab506e7d9142f490413f3f08bc368eaf0f
  | 6, 0 => 0xb41bdfa3adeee8ab6831ceaf170d0f42
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffffcfcff00ff00fcfca8a8ff030000aaaaaaaaffffaaaaff03ff03fcfcfcfc
  | 0, 1 => 0xcccccccc0101555500005555fffffefeff00ff55fefeaaaa0303030303035757
  | 0, 2 => 0xfcfcfcfc0000ccccddddffff0303f0f0f5f5ababababffff0000f0f0f0f0
  | 0, 3 => 0xffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x581a66038c8349992d3618a62580c414999493019047314c801988203
  | 4, 0, 0 => 0x898124388c04008c93044c5335869411a1545c1ed4008c538846940180d3a1803401805334ded489a494144c9412e0f4
  | 4, 0, 1 => 0x1180948980d4898054019403608c041180d411805430d384a18694884034000c52300774
  | 5, 0, 0 => 0x118060302c3401a0f6a44c01a5402898091341ed511a0f6a80c01e10f13006a0898694
  | 6, 0, 0 => 0x341e3c2822600d002341e8289a0f5
  | 7, 0, 0 => 0x11341e35
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff39e07f803f000780000ca80c7ff818fc0ff187ff9c
  | 0, 1 => 0xcf328607e7000fce7ffffff03ff99f818fc0031f81fff
  | 0, 2 => 0x3f381f800033fce7fe0630f3f39f5018fff000079e18
  | 0, 3 => 0x1fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffff83ffffffff500ca95ffffffffffff07fffff
  | 0, 1 => 0x5cf36a000000000007fffffffffc1fffffc00000000000
  | 0, 2 => 0x15ffffd40173cdafff500af3cb5952bffffa80579e5a
  | 0, 3 => 0xaff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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
  | 2 => 8
  | 3 => 71
  | 4 => 63
  | 5 => 60
  | 6 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xdd0cda70c3dbc56bb509a2efb3b9fa8a6fc8aa8a581bb9af4b52444b2395af94
  | 3, 0 => 0xd04efb5fccf7aea7c9970067c5baa234c4aecd7fc3dbc56bc087511fb7c77284b697ee27b3b17cdfb36f45b0b1b56a06b193579bb156a3cbac18744dabee382caa199758a8f4992c9d92aaf8963e3b088f55bb508bdfc91781ab0c028189227a80f8cb057fefef447e80fe2d7bd2ef3a7a9d302c73b4b074676ff72065aadf4761d1cd1f6032eaad5236c6cb520cbb4e5203855f4f911d4e4d62f04d4b243b9646adc27f452af05745197b9b44d5e5543f9430d43e30fbe33dede3e43c0f071b379889f62b11b67b29ce03c923f325f82103628c19af3c6e183fd43b17315b5315f01ac31048db9b0e717cb80a4ad26607bcad940788fd0006f6fa4200266889
  | 3, 1 => 0xfb62b11af70a7f4df2940228ee6f7167ec16bddde6e8b46cda0c794d
  | 4, 0 => 0xf8e95c16f4933981f2aad284f1cfd0d4e9c6a809df1cf20ede670bf7dd48513adcf16237dc23530ed24925c9ce2bd477c96cf4eac85ca2f0c2847532beacfbaab7d511e1b2a010beb2471a78adeee8abadcbea0ea7c49ca9a6e36a569dcd1dca90577c248fa00dd7889ad2fa8858aab582bfd73081702afd7848357d77d61de677b28098742f9a4a73ff02fb72c2eab6715fb5c56831ceaf62de864262c63dc65dab03c85c420d0b5a15e4195721dfda50296140491ed4a542c432753e74d93d3aeb677638bfd79f3178cd242c59f66d29941556242b1858222bb6f5219e2b4917c537260e6e86260d2f4e770aa7e06908f124ac0208a4f40042f93a
  | 5, 0 => 0xfe6b7a0bf3e72692f1cfd0d4e96f84dfe8fd6d48e3b466bbe2870527e065105fd1761db5ced2532ac3897c2db5d512d9ac12b6d8a9e72701a3ba3009a2b780549fb822329f6829f8998bf09198bb6c5b96015b6c928fa74e8f2570c280515e487f95d5887bcf2fcb7968de906a10ab7865ba88e364b0536c62f720365dc7d3b45aedf76b522905565192c0e74e6fa09c4d4aa27048673124463ba14d429315bb3f43bf5f3a94444c39a4408e33abc49431a6e2062f9e77af2cbb36c82b849aec29a7541427b9bfe11f16380d1ef339701eadfb2518ebec0b180ab9b80e0649380cfce16805ea80fa03c1c15600033e03
  | 6, 0 => 0xf178adaaea902df2d5d7a2ceceef2316c3e14ac6b98e8086b762f0afaacb8ff0a78f08149a98d019974979bd8fd54a8762f72036599be9b2569c8b90564c9356429d6d1734b0cb8f26fc623b202fbf561f16380d1e29e5df14e17f6b0d59fc0a0ab33ff309e2bbbd090d6eb4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x9182400000000000000400001a0429000000034485200000000918240a00000c1214800000002420900800000388520000000070824020000012214800000000042882000001040e201002280710a60000304d1214c0000a89824298000141340853000002a0910a6000030412214c000009182429800001630485300001aa0910a60000000d010480400680244298000085048c1300000000610a40800540c1214c00000b1a020980b4550304854000000000000006000000000000aa2a818242a000695030485400
  | 1 => 0x28000000000006000000001c20000000000000000000000070808000000000004000000001c20a000000010440400000006088000000000c1105000000018220c000000021440000001a22090080000048c1206
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 2, 0 => 0x850840c2040
  | 3, 0 => 0x4063ce08628d30618b18618a08b18618a2481881821c60c6
  | 3, 1 => 0x863c608a2061cb0d34060ca1860c619208d287446186183
  | 3, 2 => 0xe503190486
  | 4, 0 => 0x5dd55d69a79d71555668a69c5955db65b5d96996035d6595
  | 4, 1 => 0x1a60a5d556168a69655a29a61f75665a69a72074a7da7da
  | 5, 0 => 0xaa2a62a238e59669a38e58a59a79238a77a59a59629248e2
  | 5, 1 => 0x9a5565a649648a89a2a299a38e39a65649a2ae98a5
  | 6, 0 => 0x2aaaaaad79eaacb6d7a8b2cb2a7aa79eb5e79e7ac
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 2 => checkCutEntry dom_17 roots_17 1 s ws hint
  | 3 => checkCutEntry dom_6 roots_6 1 s ws hint
  | 4 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 5 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 6 => checkCutEntry dom_27 roots_27 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 12 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 28 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 28 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S_31.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (2, 34), (4, 5), (4, 36), (6, 7), (6, 38), (32, 34), (32, 36), (33, 35), (33, 37)]
def r1sG : List Nat := [1, 1, 2, 2, 4, 4, 6, 6, 32, 32, 33, 33]
def r2sG : List Nat := [3, 5, 3, 34, 5, 36, 7, 38, 34, 36, 35, 37]
def mpG : Nat := 0xfff
def pool6G : List Nat := [36425718498051]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 1 => 7
  | 2 => 35
  | 3 => 42
  | 4 => 20
  | 5 => 8
  | 6 => 2
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xf7f7ed7df0c24cb3d1745f9296c737f945d3ab774049839e1f08a5d3
  | 2, 0 => 0xeb5fce1be0af2ca7dc8d6cf8a794961c9dcb87da7e33c4116d185ded6b9bb4e564f6ff1d64ba58075fc160025f2ef8765cb578e054d42b9f531b160b50445b7044e55db13ce8300235da2d6c2e25586f2d729bd6218888b91f0f0ae61e4ffe1e1bf7522b1b49c9b416d266d112fbdba20ce9407b0a3ed65f0a2b994807cea093069d04340446e193023b0869
  | 3, 0 => 0xe3298f19d94068c3c01a27abad0654efa83b78d599a772e297373d168b0cc84e79e8521b7210d4a46b9545c2628119ab5f2bff86597774f156c754595646faca5029aad54e332f7a411e7a9033febc7b3341af8032d1b06f2f1b80582a9fd65f2a5caac429472ad22144dc931feaec201a2121461971a05c18b53c3017c447a41705e764127cecf3118e4c27110cf52f10c975b6108c9ba00fd83dd9093f584a0875ef0e086b3cd0
  | 4, 0 => 0xe62ff0dce11e2e1c9ffe1b4c9fc95264778482846dcd5a8d67becb4a542e96744bb715a04735cf2f463f7a63390d3be431a5b4da212571271fccc59a1d5c8fce1b4b7f290fcb55650e49e26c06e650a9
  | 5, 0 => 0xd47a80a0964eed2c82234a496c55439444dac8b03d4135d525eea51c06c8b087
  | 6, 0 => 0x47380f1712f22118
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfc00fc00a900a900000000000001fc00fc00fc00a800000000010001ff00fc00aa00a800000000000005ff000000ff0001fc00fc00a800a8
  | 0, 1 => 0x55ff00ff00ff00aafc00fc00fc00fcff00ff00fe00feff00ff00aa00aaff00ff00ff00feff00fc00ff00a8ff000000ff0000
  | 0, 2 => 0xfc00fc00fc00fd03000300030002ff000300ff000300000000550055ff00f000ff00f00000030000000303000300030003ff00ff00ff00ee
  | 0, 3 => 0x5500540000010000000100000300000057ff00fe00ff00feff00ff00aa00ab00000000540054ff00fc00ff00fc00000300000002
  | 0, 4 => 0x3000300020002ff00ff00000000aa00ab00aa00abf000f000f000f0cc00cc00cc00ddff000000ff0054ff00cc00ff00ccf000f000f000f1
  | 0, 5 => 0xffff000000ff0055aa00aa00aa00aacc00cc00cc00ccff00ff00ff00fc00005500000055ff00aa00ff00aaff00ff00ff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x2442207200620c6214420c220402
  | 2, 0, 0 => 0x28334cb658339734ca385338d58c055422834cca30032c348c800430113c8040323403cce346330b14c02832
  | 2, 0, 1 => 0x2e234cb34632e180ce30532cd7cc0309238d78cd1543000744e70536cb34ce344300c0c8b65a300a008e35a3
  | 2, 0, 2 => 0xb04d329900cb35d3
  | 3, 0, 0 => 0x2646a33a9351400064323a9345402834f30194d4338b35140002d5238c2cd400e34f32c8367438b3454026365300a2cd300e923300b24d3
  | 3, 0, 1 => 0xb643338b34f402934532d94d2400034f200b345300b654302b38d300e354328ea0d4000a4529a935e4026952301935430002c520084543
  | 3, 0, 2 => 0x28c2cd42c8344400e30d328b64d400b34f3000391200e3403000009100c200300a38d3
  | 4, 0, 0 => 0x9ad48c002636a30009a944c0ae836d400b20d452664db52500c2c835002e191443a892c3d4000b64d30002c844c02c8340402666d4900a64b0f40002d94cc02e4b0f4
  | 4, 0, 1 => 0xe348002e92c300000800803a4b144
  | 5, 0, 0 => 0x892c510038b92c40002d3b0c000b20d30003a4b0c092cb6f42c892c51403a892c4
  | 6, 0, 0 => 0x98836d49a992c4
  | 7, 0, 0 => 0x26224b2d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 16
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 34
  | 6 => 28
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc000000
  | 0, 1 => 0xfcf030fcffff03fff000000
  | 0, 2 => 0xfcf03f030fc0f0f03f03fcf
  | 0, 3 => 0xfc300fffcfff030fc0fcf03
  | 0, 4 => 0xf03f00f030f00fc0fc0cc0f0
  | 0, 5 => 0xff0fcc030ccffc3fcc03f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff000fff000fff000000fff
  | 0, 1 => 0xffffffffffffffffff000
  | 0, 2 => 0xfff000000000af2000000fff
  | 0, 3 => 0xffffff000fff000
  | 0, 4 => 0xfa8c57af25cd0005cdaf2
  | 0, 5 => 0x57000c575cdfff3a8c57fa8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 1 => 33
  | 2 => 132
  | 3 => 140
  | 4 => 104
  | 5 => 40
  | 6 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0xea3bc0c4e632e4dce62ff0dcdf9084dedb3d6dd4a5d98fe89f448c9d9c3eac678b0cc84e8af18309887d03577d5cb86a7b3cb3c264b84bec5483bc903ce830023cd711de3b2475fa366e75052e6df35f1ccb97a21ace56c317cb8f9316edac1614411e251108938a103644b00dc79fa6070f0aa604d2d64e03600723027b70b6023b0869
  | 2, 0 => 0x36f37d8135d6c5f833d70ffc33c3848f316bb56a3126d18f300b17132fc7878c2f5e011d2eb87fae2e65c0bc2d75c3e22d65cd502d513cf52cd2ebb22bdeff142a5caac42a130236281f2ec5276170db2705a03722bcd2d122a349a221396ae721257127207b3d061d6698801ccb97a21b687dd01b1fa8e71a2790691a10b464191c19ef18b210cf1835cbc1182279e517cb8f931720c95e16fc55c8168ef1ae15fe4b5712a3818c11e5a2081149e83c110cf52f103039f90ee9fcd90e49e26c0dcd485f0dc79fa60d3e9d3509be7cd0093f584a092e3a26092b1f930875ef0e06e468e40559f74c03c58a9b0360072302d9acbd027b70b601b3271c00bad332
  | 2, 1 => 0xe6f797a5e62ff0dcdbe4508dc80d407cb84a5854b1074c3aaf644f67a7a4342ba1b87fec9c3eac679a3d31c497373d169629f16394fc9dcf92043d0890e14f238fac67928d4cc93e89ab9f318537a90b8485eb0881a646b37b3cb3c27908918d78d5955772ba1947728ff92a7230b8307210d4a4713cb92a68d2800867fe648e6590ee29654eb3cb616833de5eb9d2f85ead5c3d5e1eb3d35b9fbdc458832f225646faca56336f5d56300faf5539af1754e6664853edce2f53af2ce5534bc0e152c10fde5029aad54ff761eb4e8d99a84aaebf1c4720ea0147125d2f44724d6e4435735843b5df994357e0a2400a76cb3e3843163caa9dd43c1414883a50ba26
  | 2, 2 => 0xfb23a1b6f7586306ee1cb0d2ea3bc0c4
  | 3, 0 => 0x33a2f5cc332fe29132fe8c2d31a9d19f3129f5ec30e831c9308d2abb301549a22f7177cb2e45496c2d5e0c0b2b0ae39a2a22ebdc28ad59b126d6f50626d09c63251786802121bfa320c77381202df0bc1fbe6df81f2a5c871dfd69371dc90f051d6e2c371b4b7f291b303c2d168ef1ae1655eadb15c76b7512eb8e0311689bda11142a9110d00cec1025c8d50fed37060f872c1a0e78e8ce0e2b5dd20e0f273b0e042e110cf89f210c64fb490b74619d0b0447fd0aab3dc00a8516f30a106bd609711e1c094fdc3d092cf2d407b5b73507143c2706c8b08704d2d64e02f4457302a0c3330294ab7901f85ea2017ea1050173bc0500c6a9c800874333007b2b79
  | 3, 1 => 0xb98448e8b972890ab88dd785b4f63f13af10f6bda76b4783a5d2a221a42f10e5a3ed0e259dfc53b99d3cd6859acca0b9964eed2c8faaecf08d4cc93e8ba579cd889e41f4862e0c2882234a4980b898e57f5fed587a6fdafa7a039760765a24a16f5ae01b6e67b8db6c5543946a8b5ba8686dc1196803162a67ca0f5765235bf863c09cea60fb50965c777ac15abd253e54e6664854ce48df52b76bfc51e6f5e6503f761d4cb1c3874c864f734c60c97c4bb715a04878972c485af70a464b8310460b714c44dac8b044b3de3343de584043709015400a76cb3f2079e73f154f133e673cf93e5415783c14148839922a6a390d3be4378f77f43784cb3b3463e27f
  | 3, 2 => 0xf836275cf7620be2f5f0c3baf327c4abed90932fe21e93bddd61dffcdc876241d22cbd61c77ac9fec3af8b4eb9d005aa
  | 4, 0 => 0x375f43ec361c64473305668f32b3008d2f5358fd2eda7a832d81cef62d75c3e22d2d9a7c2a2061d3292466fd28040af626d15b99269c8c6e265612fe25eea51c25ea46ee24efac67233ef127230249b32283e9e021c891c72192112021901af920cb99d92003df741faae6251f7ebd3c1f7891201f230a331efd95af1eea2d111eaa021c1e1fe593199ee524194a087c18ab163d16c5e1691577beeb14914ffa12f22118123a89e0117e31d610cd205010af1d42105797e2101c40391015a5b20e08cbf00d440b760cdb85a30c9d02650c0cc16f0ae3855e09efb6770840d78e060cc6e2057342410505b75f02f02a7d01fe80a201e2baa401434a76010ab1bb
  | 4, 1 => 0xe9c5547fdb6a0eb6d8bc2391d526bfeed014fd2ecd9a6fc8cbe86b52a5e2e6eba35eb6079dfc53b998e83e458ec021768d80dc4c723085d86f3adca26cfdee3f69af1fd169102d496611eb435b7993e8597c127058ba033156b59a5c55371d9f51ea918b518b2159500697554ef4e0f94d7c61264bee2f7a47380f174666def84605ddc544b9fef140d9a924402a14163c0cb7d03a3890a03827c5d73804431a
  | 5, 0 => 0xa5e2e6eb9fa7ef6d98ac33938545bc3e78ba85e1711a195b6aa8638d64b79eb653ae6dc851f3be584e5013604b770fa548702c534312affc3e1aaeae3b29a9903ad698b63766fb6536afaede368bc24333d197c22e44875427c548fc2776da9926d15b992273a8671e22a7ac1a2f27dc166da9ab16414ce41314cb340f801d7d0f5830270a75a22f0925f6ee03cbbc580371290001052bed00cd12710040b74e
  | 6, 0 => 0xd1cd36f1a5e2e6eb5ed8739944608fe22932dee32659db282352f7d61249c6e811927a61114541110893e0840322b61c0259a61c01e8f02a003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x648824000000000104410000b1a24298380016234413030001c8090a606004508d104c0cb20b12260a0400151214c130100000000000185905891035020000a824469818011523405303002284298260a00000c021482400a818242980b641624441403ca1820910a802000008d1048122aa810a60a0080000134812008aaa06090a80318058853050040000118209025411530449407a8aa06090a8020000000000018000018a40900068953404140300000000000000000000000008000000000002541152140d405
  | 1 => 0xa2140005891304c140000024429008000000041100000000911a4060043412124c1c000000024884e5085048c1401001920908260600000c420480034a898242a00800003108120b00000629024080052441038c0c004a9a02098180085048c1301002284281a61000058d1124c1c0060824429808011530449307000000310240000000c121481000848242098196416244c1405000920918260e000000e20482c008a18242983800003204120a00024429826020054085304c04008a90a069840000000081100
  | 2 => 0x910a40a00000d1204820000010a60900800002140d208000000000001a000005132481c00001222090180000244c1208002a26090a60200000c903880c00000244290180085048c13080010a0918260a000001210480c008482460982800002040e203001820910a60a0005891034c1400608244298380016244c13080010a0901a6100000000024434004a8242098180000000491000022a4298260a0023412014c0c000002460900800410488d3030010a0918260e0042412304c200000000208850001624441303
  | 3 => 0x182210000000021441400000004688180000000c5107000000010a20200000002344200000000408828000000081103000000010a210000000021441c000000000005000000488d205000000918240a0000012204820000000005081800000000e103000006889240e0000091304814000002424900800000448d205000000891a410000008d01480c00001824290380000000000030000009182410000008503481400000246090380000048c5207000006090a402000001212481c00000a2409018000004485203
  | 4 => 0x28000000000008000000000000200000000344040000000608808000000041103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 1, 0 => 0x30f0703020e0b040d020c0203070b030a090708010107060504030303020100
  | 1, 1 => 0x4
  | 2, 0 => 0x2524231801222103201f1e1d1c07031b1a03190c181716151413060212111007
  | 2, 1 => 0x300206010c022f0e0120222e13222d07112c2b112a0102072906282527110226
  | 2, 2 => 0x340206011a063306110e020601070e110e3206020c240620221e2a1a2222311f
  | 2, 3 => 0x383706050322230e0e110c22062d0220220301010c36022511010c3514220c31
  | 2, 4 => 0x7070602
  | 3, 0 => 0x4a494847304640452144111443204241403f3e3d3c3b03263a1d39032d1d2002
  | 3, 1 => 0x30023c474f3d2e304e012d114a4c1e11034c4d4c0203402011403e034b113b44
  | 3, 2 => 0x11302e5301031148424d140152060651023b3049033930452003033050033d01
  | 3, 3 => 0x2d20572d180120112d552d11561103422d22550303211101034c52032d205453
  | 3, 4 => 0x5711031157111e572057574a
  | 4, 0 => 0x352580358580162685867666564636062615c605f5e5e3d5d5c5b59585a5958
  | 4, 1 => 0x45695e6b0159526f59586045715945705c596f605e59595e6e6d5e6c596b6a69
  | 4, 2 => 0x454a3d4501693d3d6559526f01753d6145747361596d5259395945670173726e
  | 4, 3 => 0x6303635d45630368
  | 5, 0 => 0x81787f7f817e787d7c817f7e81767c7f758078767f7e7d787c787b7a79787776
  | 5, 1 => 0x687d808177828081
  | 6, 0 => 0x846884848484838384688585848368
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_49 roots_49 3 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 2 => checkCutEntry dom_33 roots_33 1 s ws hint
  | 3 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 4 => checkCutEntry dom_22 roots_22 3 s ws hint
  | 5 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 6 => checkCutEntry dom_6 roots_6 1 s ws hint
  | 7 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 8 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 9 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 10 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 11 => checkCutEntry dom_37 roots_37 4 s ws hint
  | 12 => checkCutEntry dom_48 roots_48 1 s ws hint
  | 13 => checkCutEntry dom_35 roots_35 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_48 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 7 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 16 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_16 : ∀ i, 16 ≤ i → i < 32 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_32 : ∀ i, 32 ≤ i → i < 35 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 32 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 35 → Z 2 i = true := (range_split z2_0 (range_split z2_16 z2_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_32 : ∀ i, 32 ≤ i → i < 42 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 10 32 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 42 → Z 3 i = true := (range_split z3_0 (range_split z3_16 z3_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 2 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 8 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (2, 34), (9, 11), (10, 11), (10, 26), (10, 42), (18, 26), (19, 27), (24, 26), (25, 27), (32, 34), (33, 35), (40, 42), (41, 43), (50, 58), (51, 59), (56, 58), (57, 59)]
def r1sG : List Nat := [1, 2, 2, 9, 10, 10, 10, 18, 19, 24, 25, 32, 33, 40, 41, 50, 51, 56, 57]
def r2sG : List Nat := [3, 3, 34, 11, 11, 26, 42, 26, 27, 26, 27, 34, 35, 42, 43, 58, 59, 58, 59]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [20973183181315, 11038923825667, 56294992184067]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 2 => 2
  | 3 => 22
  | 4 => 50
  | 5 => 27
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5e85a60048549b92
  | 3, 0 => 0xf6dbb597d4dcb3b9af4475fa8e58f78889a2323488506b02882f67e7774f175d76f4cda767794d2564d01fc660c3c33960446f545996709b52c518ec4ec9192c41ababb63ba31f301ae4c33a11c3bc930320fc7f015a4e46
  | 4, 0 => 0xfbc15f55f1cc57f5ede58412cc3c3c98cbdba9f9ca4e0435c97e7675c82c20faa84f02579e5456c79aabcb2289748dad882f67e7865033bd82cfd17b774f175d73b4c0e6720598427194c2dc6b344093649a6e83615ab66b599404c54d15d14f4720e20345dbbc3d43328ede40821728407c25d13dd2f87239a2e7eb3353eae12d2b88442ab8e71827cbf1d8278232142521e02524d904b523dcba5f1e7d23f319c975ed12e43daf0f4add3e0ed1fe1b0ca1afdf0c71ac2c09d08d2305833036011941f40068857d
  | 5, 0 => 0xfd7a6c6bd72f6e8dd1cfd821c62be9b5bfc4605aa51f0c238ae75afe8587c49280b7fe867f8ef0c67a2f5a5a797e9de370db2dc26c8dd0d5698bff11632b7cc85ba1b685564220194e9ed3ce459aafeb403b197f31a80ded30519ca31f39d6ce1bd3f69417ed22b10f27f96c
  | 6, 0 => 0xe4fac21bcf26aac2c093b47ea967b5095bafac8c3e3a0f2c3d56226338da78c0
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505c0c0c0c0c0c0c0c000000001010505f000f000f000f00000000000000f0ff000f050f000f05f000f000f000f05c0c0c0c0c0c0808
  | 0, 1 => 0xf0f0f0f0e0e0e0ef0f0a0a0f0f0a0a303030303030707f0f0f0f0f0f0a0af030f030f030f03f0f0f0f0a0a0a0af0300000f030000f0f0e0e0f0f0e0e
  | 0, 2 => 0xf0f0f0f0f0f0000c0c0c0c0c0c0000f0f0f0f00000000303030303030202303030303030303f0f0f0f0e0e0a0ac0c0c0c0c0c0d0df0f0f0f0f0f0e0e
  | 0, 3 => 0x5050505f0f00000e0e0000f0f0f0f0c0c0000000050500000505f0f0f0f0c0c0808f0f00000f0f0000f000f000f000f0fa0a0a0a0a0a0a0a
  | 0, 4 => 0xf0f00000f0f0000c0c00000c0cc0c00000c0c0000f0f0f0f0f0f0c0cc0c08080c0c0808101050501010505f0f0c0c0f0f0c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x8020402
  | 3, 0, 0 => 0x1061cd2106330218cc10d328434cc04631111cd010033c400ce10d330b18ca246320400c1187310614c40033
  | 3, 0, 1 => 0x1001cc44c7330444cc2d3330450ca2533
  | 4, 0, 0 => 0x39a100430418043171134284180400c113331a113430418345d919843041874384180428418745ce113430419643041934384183454e2c64
  | 4, 0, 1 => 0x320106430f10646844df429e106449d106454e2d34317100400c100300a100354219c431a100429a100429a2c64308106400e10036ce1064
  | 4, 0, 2 => 0x10699f41184c342841a5430a100410691f4549613430a11348c459845c41a245c41874004187329a2d34684187401210635441a1440c1064
  | 4, 0, 3 => 0x48a10642844e64
  | 5, 0, 0 => 0x55a2c6615710659855c41984d4a81a10653ca684194030a106430a68419635c4198500c384190c39a1065544613995580e106501d106610029a113401a1067d1538419c5
  | 5, 0, 1 => 0xa684193500030418c031a106455a2d84d405ce106400a10699005c461345da1184d402841a440041980d1a1066035
  | 6, 0, 0 => 0x15106626500029a10640151069185560684198601568461350005c4198455a10661360176841985
  | 7, 0, 0 => 0x156841985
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
  | 0, 0 => 0xec607d8013b66678000ff9b9fb333f18180
  | 0, 1 => 0xffbfff5e273f3ffff89cfcf3ff42703007d7ff
  | 0, 2 => 0xfff0060603fc0067e09cfc13ff624c0fb7ffff
  | 0, 3 => 0x5ede1603fcc002876ff301e1e03333fd5509
  | 0, 4 => 0x1e1fc003b18180fffec60601153b787f6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ffffc00007e7f800037fbff3f3fc7ffff
  | 0, 1 => 0xffffff5eec00007fffffcff1ff57fc3d07ffff
  | 0, 2 => 0xfffc9fff93fc220000000001ffffffffffffff
  | 0, 3 => 0x541e1e83fff202844fffffe1e83f3fdd551b
  | 0, 4 => 0x1e17c3c2ff87a0ffffff5eec14227ffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 39 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 39 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 39 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 39 then wireAt i else 0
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
  | 2 => 8
  | 3 => 87
  | 4 => 140
  | 5 => 98
  | 6 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xe05dd7ced863c93fc78c6723c151ce98bec046e63b7f8b832ebf3b23293c840f
  | 3, 0 => 0x9a54a7449900c36c909e37a18ca178908bf906cd87954c1284e2937281d289f3815ab3877dcdee89772cbc2c74838ecd740242e86ff4b0ae6f5df73c69235eb1639d26fb5e7c883359259b3553eeb32a472e62ca45dbbc3d4482b83b43328ede428ee7c84216f135407270c53fe5ba693f7ede493f45b39b3cd5b0ea39be049f2f3c32a42d2b88442d0a4b922a611e3329deb3cf26cfb30726ceaa502451ab0c23dcba5f22f2bdb722bfdfc5208fe5ea1d7fdc6b16748732145c599a145a179913cb59d30ed746380e21c10f0e1f7f0e0dcf83eb0b0b49b40a40ec7008806e7c08621c550812f30c074c05f305d7411d04d0b12901fdc229018fc062014862fe
  | 3, 1 => 0xf9609be6f0d2f0e6ef5396a6ed14088fecae371eea614e1be6e85fade5fb650dd72f6e8dcb833a7bc7ed40c6c5bb93e6c5441367c50e0eacc3fc632fbec046e6a5eed63ba5ee3ee8a08f3fcfa066bcbda000eb4c9fb43db09bf6694c
  | 4, 0 => 0x5940f316588bd62d5854e210576cd20c5544d89153e15caa52628e67522d2c4651c7a9e64fb573ce4ebc251d4c951c944b6816e14b5e5257459aafeb42d045da4262e1af42501d77424ddb7641d5e4e33f4013f83f3dd1f73e3a0f2c3cc0d2b33c34d7ed3976dcfe2d2101722ccb81412cc93f402c3a817a2a2253e22854e67427336ed9273090ac26fa8bf12690e8b6268ea6b52380d4b520ed087d1f417f811dd8cb721bed02591ad6af0c1ab825861887221f16efdb2916337ae0157718a014a04e3c119044bd10bdaa8f0cf8df8708bccd3807c2be4d070e2de005b542950425d6ff036086bf02c9830f02937e5401d9db7901a0754f013261e200860597
  | 4, 1 => 0xd72f6e8dd6599184d3e29a18d0d29099cf26aac2ce8303accd654a58cb72fa2dc7ae7675bec046e6be5dfde2bc778be5bc4353cebbb4d083b960b07ab8fe6776b8236557b67bb10eb6553a17b52c8fa7b2c3ceebb10e092aaba94ed9a7edfda4a7c83982a55f5075a4682e74a268a316a1d237aea14b5b57a0b85724a066bcbd9fbf75b79f5d63dc9de57b1d9daf76629b07265199fea73a9646d343963d1630949632178944326b879a8689855d5e888498b4c5848a7d0a83612be57fc927e57e1dcc357d6b2a117c421c517b7ed528793212d2760a6ccd75b97a786f9607fc6be722a06a6110406a29c3ab688eb789622e354060fef62a60d04bc75a8618dc
  | 4, 2 => 0xfc7d24e3fbbc404cf245804ee9365ce2e8ca2d1be86474bfe6e593a0e3f26222e073b5a0dfba92b1ddb33b0edd7d3653
  | 5, 0 => 0x7d3bef657c8c19e37b58681a795292f67615086a7303ab656f9607fc6a367190670f24d1670c46a46371342b625468be6216d57f5c79341b5baa8f995ab265045862d81758250c465552ce9851382f4b51022a904a24687b44c40fa442a53907421e05ac41b591713f95fca03dafc7e23cdaa5fc3c96e6993c58dadb3b97f6443aed3ab73a4759ac37dd31383737502d358da44b342c1422327d9acc322136462eb917142eb3dbda2e4ba0dc290c2ea628402ab7243e352323ac983a22c20153205d02071d07bdab1c30686f1c2b91e017fdccdd13085bb8129e36710f0260ba0ed2da210da8c54c0d4100500c6a4ba30bb75ff1097343b508b4e6c4010cf73e
  | 5, 1 => 0xf5b595ddf508459ff0e9bf22f055ff71ea756978e7c9b39ce1adeda6df9b2bafddc13115dbe99e57d5747288d471e80fce29633acd22a39dcbd9d64dc9e93b37c91fe863c8c9cccec4746abdbfa5b2aabd46e009ba64c9eeae9c7c4daa0579a3a93ce5e1a86a6d81a64ab497a33f788c9fbf75b79c5f6aa99779b20597316e1a8e3452658c757706
  | 6, 0 => 0xff8168a2ebb17d13df9b2bafbb341e12b5f0be62a693b8829374a8b29113e5438c1e741e89a9dbc07c729c917a230fa478f12a1a771306257407ca1a6ecbae43638b81de4638bc0343cbfcf315a71cec104786800f0260ba0e0519320d6ebd470bb58c4508a582c6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2c869026000004806304c000080a0a46980001454048d30000000801924040021012304c00000000040081801014108d300002926090a6000000002234808008a90860980001414108d30000000621024080052105304c0000a221a40980000064048d3000002c8091a6000051101234c00008480c6098000000410c120500282869086000051109304c00008680c4098000104414c1305000000001020600001053048168882a1260a00069444048d4000d2888690280184405052350028aa220246a000000000000001
  | 1 => 0x8210240000001002348080000202621028000000000002000004090a4000000000234408000000c60902800002048d200000008498240000000c1214800000018205100000000000000600000869024000000000124404000021a42100000004048420000000000122080000006304800000002460900000000188d200000008091a400000000020441000000002088080000210c1200000000911a40000000123048140082a1260980000503040a300000000911a404000000020440400000000000180016424c1300
  | 2 => 0x2144000000000050800000000080102000000000c20a0000000038414000000042080000000000610000000001822000000000000000000000000002800000008d100000000018220a0000000008408000000040880000004348020200000829024000000000028408000011a409010000023485200000004680c400000000000001000000006208280000414c1200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 2, 0 => 0x142030008080
  | 3, 0 => 0x2e3070a22448912c54a101a4c7112648891004078e1a3058a1220386
  | 3, 1 => 0x228499732387a0222870a163079f3c4401d386cd191c38c0a1400513
  | 3, 2 => 0x2d28e0000024448c50e1628ca2003880a0000899
  | 4, 0 => 0x6cd5a3366a80324cc57305cb57ae5ab4b2c0cad5005285400449d326
  | 4, 1 => 0x5685bbf6edc02a7ef9ebc2cedd3772ad9b86eccb336ea802b66a9b80
  | 4, 2 => 0x8d1570000b623754b962d6d0d52356a13c24e85641009d436808c02b
  | 4, 3 => 0x74f55b778dd13756015b800dc037671dba266a952854650aa6ac5c00
  | 4, 4 => 0x5ca1a8080a90b70121ba1
  | 5, 0 => 0x993e64f993e64e9935d4c852e642832e54a932e4bc852c03a010a549
  | 5, 1 => 0x1495429ee80009d56a53a51a650a10684f00aa95184025c1933e84e
  | 5, 2 => 0x852e5d1ab1a84f430a7cb9e0284fad3e8c2973a5d69931521992e7c6
  | 5, 3 => 0x2580
  | 6, 0 => 0x274e850a74d793a6bc9d3a6ce9d366cd79366bc9cf274e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 1 => checkCutEntry dom_49 roots_49 3 s ws hint
  | 2 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 3 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 4 => checkCutEntry dom_35 roots_35 4 s ws hint
  | 5 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 6 => checkCutEntry dom_33 roots_33 1 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_33 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z3_16 : ∀ i, 16 ≤ i → i < 22 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 22 → Z 3 i = true := (range_split z3_0 z3_16)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 50 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 50 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 27 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 27 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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

def isoMv_61 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_61 : Lower dom_61 roots_61 goal_61 8 :=
  lower_iso isoMv_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59

def isoMv_62 : List (Nat × Nat) := [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]
theorem low_62 : Lower dom_62 roots_62 goal_62 8 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (2, 34), (4, 5), (4, 36), (6, 7), (6, 38), (9, 11), (9, 13), (10, 11), (10, 26), (10, 42), (12, 13), (12, 28), (12, 44), (14, 15), (14, 30), (14, 46), (18, 26), (19, 27), (20, 28), (21, 29), (22, 30), (23, 31), (24, 26), (24, 28), (25, 27), (25, 29), (32, 34), (32, 36), (33, 35), (33, 37), (40, 42), (40, 44), (41, 43), (41, 45), (50, 58), (51, 59), (52, 60), (53, 61), (54, 62), (55, 63), (56, 58), (56, 60), (57, 59), (57, 61)]
def r1sG : List Nat := [1, 1, 2, 2, 4, 4, 6, 6, 9, 9, 10, 10, 10, 12, 12, 12, 14, 14, 14, 18, 19, 20, 21, 22, 23, 24, 24, 25, 25, 32, 32, 33, 33, 40, 40, 41, 41, 50, 51, 52, 53, 54, 55, 56, 56, 57, 57]
def r2sG : List Nat := [3, 5, 3, 34, 5, 36, 7, 38, 11, 13, 11, 26, 42, 13, 28, 44, 15, 30, 46, 26, 27, 28, 29, 30, 31, 26, 28, 27, 29, 34, 36, 35, 37, 42, 44, 43, 45, 58, 59, 60, 61, 62, 63, 58, 60, 59, 61]
def mpG : Nat := 0x7fffffffffff
def pool6G : List Nat := [60710287778563, 60710287712802, 56295061464067]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 8
  | 3 => 110
  | 4 => 182
  | 5 => 163
  | 6 => 59
  | 7 => 20
  | 8 => 5
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd774bec8aeea1b4985824d2f676d5cff5b578509570a77f23dba6f2a196409f8
  | 3, 0 => 0x8201beab80a1e015801f7fd97d4f98ad7cce3bc07cca6e8c7ca50c3a7c5b3d8d7abdc60d7a9e899e7a408dfb7489f73671b968b9718579f8707a3f096fabde4c6b12eb0367a2851964a9040a61ec5826602740e75edcd1e25e58ced15d3e923f5d09a5a555566e2d5311575e528ef7224f8e4feb4ec924d94e5a49bb4d0768204ae4b3c14ae0a0d6492b13cb4909412f48c5fb8e481612bd475eb3f9413fbc033c18b4693c113d6f37187b5331cf7bad31b25f7f30d33e4c2b39685f2631ae2a23a46043206ff9bf1b847a991b5b4b131a2295581954c877142583a8122038c10d745a0f0b38d68c09abe3ec08b0ac8406ada50903826c7c03000c4000aa7bbe
  | 3, 1 => 0xfc774443fbf4d118f77207e4f5cdadccf34ea274eee5054eed3318afed108894e9f1a2c4e79e0d03e7899071df0aee63de142fb3dbd43554d8050249d1e9fb5cd1d2d3b9d1c40030ca1d3e7bc63f1034c4a4a762c05db985bf065832b8dacfb3b45bc473b2dbc281b0d81112ae512947aa92803ba8a87520a51798dfa1bdbb91a064f77d9e63f7be9d6453e49bf61d2d9bca4ab49b2d831c967dda049082d341900073058f69f3b789079a0888a7e19d8875048a8535b667
  | 4, 0 => 0x4594e10a458dc6294574903f438cb699431880ad42f7ceef41bc24c24123976e4056bfab4037acbd3a30030b39c93f8d396e74a0390fc0443827d2c43816737736e1f85734cacaba335fda81331c94e03265c1c1324da39631b3711e310238402ff810632fa74e1c2ee1fd392ed14acd2d53c4ff2d3c61392d2170852ceac7412cd8c2102ccefc042c7257c02c4c9bc82a792d26288de36b262832fc2540160324e04a47245f9920243ab764232c2a84220da52d1e96c93f1e5f3c2a1db6e6031c43f4571a9dd42a1a295027191821ad16c50c9d15a5859a147e7726110429c810d61ff90f6aaec00d4584e70cf37bfe0c506a2f049d90b8049695e701b809b3
  | 4, 1 => 0x9696656d94e98bbd939764bd92ddf9f09141d18a90f10f438ca671878c3655fd8bfa51638961209788c27c908896d109872789cd810652a87fe08a667fba3d957f1a4e8e7ef89ce67be925587b2a79f27aa212e178843b407691b5e1760a917174a751fe744f106f73b9c8aa732c252d6d447eaf6ce9229a68c6e7f8684487bc68324b0167e6e1cb67161923652ca65262bae4016173d18a61705689610e3bfd5e91a7bc5ce475fc5cd44b9e5ba786a85aabd096599c91e758dbbb065628df16560353d455a67eda550fff8c5498639b52c0ddec527e06fb51bbcf3a5166cffe50c68ce55069aa7a4f0409aa4e0705714dcb56fe4cce0bed4a710768467d6ac5
  | 4, 2 => 0xfde2347cfc774443faf754bdf952faa5f3c63e65f34ea274eb049011e21b89cbe1a4bb40e159520ae0640fb5db8a4f22db7c7dcdd824b379d7c5ff1dd50389d1d33dc3f2d1dbd647d1d64ebad1d2d3b9d1c40030d19cd37bd0dee261cc0a03d8cbf2a012cbd7af5ec92f6bffc8d6e68dc87679e9c773ec43c7141cb6c608fc0ac5c2f7f0c09fbb10bf4dd81abf44d0ecbe9caa89be2e3723bcea4dadbbf591bdb9df7f33b8df8f00b3a923bcb0963485b060078cae17cd14abfd7074aabe6715aa92803ba4d677c09dd2095f9dc335d699824fce9809397e
  | 5, 0 => 0x4a35136b4a30799748c5895e469dcd86466e6f0f44436b984409a00643632d9142a1229f4110fba440119c253f498d013e1a3ff63d8dda773ba078bf37b4694036e5275a3538bdf73487851933d12514331c94e032e694a232336830305448dd2fd1e8a12cd179872c5ac1ce2bcf39e82aefd19528a293b627a06c1e2778bb69272355ee2669d8a523bab28223789566220da52d209799411e340ed41d43ea741c9d6e8619f6b67818f48ee017d5bd10162faf3d159689e414c4bf04145b6cd211ba42d80cb4fcc20bdedae50aa5e1920a5a23c008fc98a4088e3584073b1c2a053d568c04ca9fae035faf750195ee8300a4927b0086babf007833bd002e86a3
  | 5, 1 => 0xaa4d3fc4a8c9c5c9a816e670a6dea231a5cd320da58d2cbfa46241d49f861c4d9ee4c57c9b7781809b1300b49acb24d79a3493ff9960349e991c6ce79785d31e951ae63b94ffe5aa91337153902bbe60901b0bf48dbc5b278c7f6bd388c27c908771f42387144a80865a932585a95a47827142e1823eb5298224fd1b817dd402810652a87eafc6cb7bda29a27b085ec27a9e97e07a1702ba77c40007730403ff6eda3dfe6d9d4eaa6a4659cb68234f4b677423086633c9a5655f6a44635c980062abe84b6283c7d160195d87600b07d55e2baa2a5b1afaeb571a07e854ceba165498639b53fa5ab552002b295144b4ce4fcf74ac4ef50df44d064c924d05884e
  | 5, 2 => 0xff1bca86fce1e903f9aecbb8f8cf9445f6bd1055f2214aa1ef061c4eebbc8b6beb011510e8267d37e749f266e0e2379ee0425e0ddeefb23fddffcbdadaccae8fd9cdfc67d87106dad4c7a79cd023ff25cb0c792ac98e48e3c8677e33b7aba345b7004ab6b349ec50b2b09125b0741955afd5f94caf151825af09291cae17cd14ab7ed492ab6b3b9bab319a98
  | 6, 0 => 0xfa662e0ef59ae029f45df0d5f0a10192ea1d3a2be9ee78a9e95c5904e3887650e2c79529d12aef7aca624cd3c60a2f2cc4a65927c3cd88f8bc64bc12b983b90db916937eb7aba345b775a307b28e75f5ab767d0b9f64011d937d29578f57406b8c945fe28515c92483aad8eb7e8dab9b720f2589707c086a64c06e05633a7cd0618d50ba5c8d468f59ffcfa35839f7e65806d17c56e4a150560941694ceee8af4c4ad63749703e5e48daef5c3920615f203236161f5a333c1def43031bd8fa3b184a0bdd173a12c214baccc514aa1a590ebd27330d1b35500c7b5bbf0ba358e50a3868ac06e4fc4e051b3b5c
  | 7, 0 => 0xdc95dfe1d0d9e49ccdff4cc3c4843df7bdaf6fc49cd91a4289aa49c183b77f3d7d22bb625e409e394b66fb524aa61a2b485c975d40f3ca77371d845a2bac0dfa23f30f822366aa031355020d031cba00
  | 8, 0 => 0xe5014064e2cfac9eb03b1c5f49134c5c01b1c9c7
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfcfcfcfcfcfca9a9ff00ff00ff01ff0100ff00ff00fe00feff00ff00ff00ff0100ff00fe00ff00feff00ff00ff00ff03fcfcfcfcfcfca8a800ff00ff00ff00fe
  | 0, 1 => 0xfffffffffffffcfcfffffffffefefefe0303030303035757ffffffffffffaaaaff00fe00ff00fe0003030303030303030303030303035656ff00ff00ff00ff00
  | 0, 2 => 0xfc00fc00fc00fc000000030300005757ff00ff00ff00ff55fcfcfcfcfcfcfcfc0000000000005454fcfcfcfcfcfc0303aaaaaaaaaaaaaaaaff00ff00ff00fe00
  | 0, 3 => 0xffffffffffabaaaaffffffffaaaaaaaaff00ff00ff00ab00ff03ff03ff030000ff03ff03ff03ff030000000000005555fffffefefffffefeff00aa00ff00aa00
  | 0, 4 => 0x303030303030202fc00fc00fc00fd00ff000000fe000000ff000000ff000000fffffffffffffefeff00ff00ff000000ff00ff54ff00ff54ff00ab00ff00ab00
  | 0, 5 => 0xff03ff03ff03ff02ff03ff03ff03ff00ff00ff00ff00aa00fc00fc00fc00fcfcff03ff03ff03aa02fc00fc00fc000000ff00ff03ff00ff0300ff00ff00ff00ff
  | 0, 6 => 0xff00ff55ff00ff55fc00fc00fc00a800fffffffffffffffefffffffefffffffeff030000ff0300000000000055555555ff00ff00fe00fe000000000000000303
  | 0, 7 => 0xfc00fc00fc00fc54ffffffffffff0000fffffffffffefffefffffffffefeaaaaff00ff00ff01ff55ff000000ff0100000000000001015555ff03ff03ff03ff57
  | 0, 8 => 0xfc000000fc000000ffffffffffffabab0000000000005757fc00a800fc00a800ffff0303ffff0303ff000300ff0003000000000000000101ff00ff00ff00ff54
  | 0, 9 => 0x5555000055550303030303030000fefeaaaafefeaaaaf0f0f0f0f0f0f0f0ccccccccccccddddfffffcfcfffffcfc0000000001010101fcfcfcfcfcfcfdfd
  | 0, 10 => 0xfffffefeffffaaaafefefefefefeaaaaffffffff00000101fffffffffcfca8a8ffff0000ffff0000ffffaaaaffffaaaaff03aa02ff03aa02ffffffff00000000
  | 0, 11 => 0xffffffff03030303ffffffff00000303ffabaaaaffabaaaaababababababaaaa0000000003035757ffffffffff0300000101010101015555000000000000ffff
  | 0, 12 => 0x30300000303fcfca8a8fcfca8a80000545400005454000000000303ffffffffffffababababfcfcfcfcfcfc0000ffffffffffff03030000ffff0000ffff
  | 0, 13 => 0x303020203030202fc00fc54fc00fc54ff00fffcff00fffc0000ffff0000fefeffffffff03030202fcfc0000fcfc00000000fcfc0000fcfcfffffcfcffffa8a8
  | 0, 14 => 0xf0f0f0f0f0f0f5f5ffff0000fefe0000ffffffffaaaafefeffff0000ffff0101ccccccccccccccccffffababffffababff03ff02ff03ff02ff00ff01ff00ff01
  | 0, 15 => 0xfffffcfcaaaaa8a80000010100000101fffffffffcfc0000ff00ff00ff00ffff000000000000fcfcfcfcfcfca8a8a8a8aaaaababaaaaabababababababababab
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1024840720c0480852080480832040480802
  | 3, 0, 0 => 0x4688098c4250c6201467cd8a33c74518c3828cd9434600a812326009802e588a942662091131840518f1034c7081a63058a3
  | 3, 0, 1 => 0x4428d18c2898ccad0266458131650d18c28b0cf2b14630114328a8d18c5250d18150630da732898d19e4a28c61b026652013
  | 3, 0, 2 => 0x18e0a1b72804d1816c6d440136820098c0850c528346cca3231cc4098802c0c781506380a83187451902868c62f2863170a3
  | 3, 0, 3 => 0x18c4518f02d8c7016c651f9a31880a18c5628cf9b286f8d8137a20098c3850c6371468c097378eca19e7450c40a72679b0a3
  | 3, 0, 4 => 0x18d851952804c4148a63201434690098c8828cb8a3465451a31851f98f025cc7012e70cbb231818a1c214c8c40182700a1a3
  | 3, 0, 5 => 0xdc094714c8c40a34620a3936250d1a32004d20a3468d68138c21398e4804c6151466c51a31874a18c5c50d188026795943
  | 3, 0, 6 => 0xa94346cc53231006499e3604de08146eca39328d8d18c5e28e114646b451a346206988904cc62b286396813
  | 4, 0, 0 => 0x10500d84ae22b144a06ca4f41ef840141820a0d40030a943ab484144a8644144474c4014a14a8944a084a4f4182054e43c20a1341134a394185664b47d284014
  | 4, 0, 1 => 0xa174d8a41f4c40147c20a5c41d4c4014a66ca3241050d134782268a48c7840a4a620a5b47c2051a410527d84b46ca114113259a418f8d8a47c20a5943220a1a4
  | 4, 0, 2 => 0x11888b0418644014006440130020a1a3a1490944194cd8a4a42008a4002009a3198440a4007998a318205584102b03240030d9433c6d9944be20a4f4bd484144
  | 4, 0, 3 => 0x3c2056947c7088a419a041443c6c56043c2008a4a02336741820a13410533584014840d3a0dca6544620a01410445644198c41447d48d944a42310a4a62051a4
  | 4, 0, 4 => 0x18f041441c20a0148620a32400f041433c20a6c400f04013007840d3192840a400304273d74840a47c54a1a4a149494411a85324463040a4c34841443d4ca944
  | 4, 0, 5 => 0x18f8a9447c20a0d4a0dc54f447484014a654a1a41120a1a4105051a41820a6f4a05374f4190c40a43db4a694186ca0a48c3040a41820a6541820a3041e20a014
  | 4, 0, 6 => 0x18205274182310a4194ca9443d28401418224144182008a446784014a1c846f4015c41437c516114a14b88a410534b24a14b81443d4d49441e3040a4183840a4
  | 4, 0, 7 => 0x7da041444620a1a4194cd9447c20a134198441440079994300200d83a149b8a41820a4147dc840a43d0c41443dd04144003040d32b3399a418f8d944a94840a4
  | 4, 0, 8 => 0x3dd840a48c3041443d4c3144a06c54f4ea784144192840141c20a1a446304144463040147c20a654008c40133c6ca6043c2051a43c20a3949420a1a41878d8a4
  | 4, 0, 9 => 0x20a1630030d8a33c6d98a4be2054f4a66c53241820a6743c54a1a418384014105311a4003840132bdf99a4105009a4787840a43ccca0a40020a5b3190c4144
  | 4, 0, 10 => 0x3044837820a0141878a9443c20a0d41820a2740031b9437820a394198c40a47d48d8a4a14b8944182051a41cf04144002241a3002051a30020a3937c2054f4
  | 4, 0, 11 => 0x1854a1a40054a1a31820a4941878d9448620532400f040a3
  | 5, 0, 0 => 0xa14840adeb40d9423814652a620529ea620a015a14c414f2b8cf5310294008222ac20c3c2264b518fa50828a0065210050000a42009807d4c40144631f0828a30f08286946532b339ad01053c605
  | 5, 0, 1 => 0xa0cca1114a000541050e81910527a8c113259a5002264b34801e1e1051001eec20a20c3d4c40a51e31f0828a03e14236104142363da801053d6040030f0802800608efcd00003c2009a3194c4145
  | 5, 0, 2 => 0x30c88288329082829400c1050d25036cc88a5000041434601f08293d007d1044520f194c4145183a98828a0284a1199063e10500a9ea620a49500f841402801f7c28451f082847da803d0c40a4
  | 5, 0, 3 => 0xa1ca90814a0000c1004c0000020090c3c20a0a53d4c477e6b4295336294000d020a1807c22b1447c6690828a38f082981465310500a80a148d944a14c40a9ea0063e1029291599ccd28f10531115
  | 5, 0, 4 => 0xa623bf334a00f081581000c6f339a0e3c20a6a5007a99b288f8411156140531158a20ca45667350001e082874a98828695f5311e05280194c40a400f8414cc8f8477e669403e1053c21e2b3399a5
  | 5, 0, 5 => 0x5667334830f4a1051465311df9a803d4c401400304141488c61e10516988282992d0a420a6f5a14a18814b4291b2829719ea620a28c7c23bf35a020a0a9ea30f1599cd4f531050d2d0954840a5
  | 5, 0, 6 => 0xa06d99422a3df0822295f5310500a801820a5840020a606487a1d310294f53365052803d0c414400f044d28831f0828695f52105052807c20a1a4185667334a7a553102968521053f2803c2350a4
  | 5, 0, 7 => 0x1a2988288226739f61400f11888a003c20a694187841402b429533651401e10500a509420a4f5a023c0ac0a38f76105140082847220ca620a1a50030acce68029882869071ea6205280a0cc88a4
  | 5, 0, 8 => 0xa14a18828a7a99599cd400c1c20a21e11df99a500226733480061e10291f531053c2801928414400329880292a98828c9400829a99200014c4013008c608289439521051681b222b02be118888a5
  | 5, 0, 9 => 0x14199422801f5210290f08282b029e874c414500f84781480000c1028c053102992532b3399a5194c41414a006082989119ea620a280a148d8a4a148414cea006082805007fa620a250a6a4a115
  | 5, 0, 10 => 0xf082869001ea66c521ea620a675
  | 6, 0, 0 => 0x2808293d005310531115194c44ce6698053113399a50000f5310290000187841440001f082229000c11339d850022673c0c9405010508e957d4c4142229803e1053111518f844ce669803e113399a500006521051000c7d4c4145
  | 6, 0, 1 => 0x30f5310514050a4de67357d4c44ce6698050a66c88a501429531029685310508e761efa9882845a808284456060142988f02940007d484144a10e98828458000a020a6640141bcce73d400000304143000298828c9005033484145
  | 6, 0, 2 => 0x14299b28454050954841450000f082981003e10508d85014298829e1400c113399a5000044ce669003e11339cf500006531051001ea620a0a50142988293d4000fa20a114014218822294050a420a0a5187844ce669801e113399a5
  | 6, 0, 3 => 0xe3d4c4145a10e9882229a853365088a601421882845684aa62088a63d4c44ce669805011a888a5007a553105140003c20a6a4000298829e9005010445605
  | 7, 0, 0 => 0x14044ce73d400c3c22673518fa98899cd8050a62088a50000f5310510000a1484144a12a9882845805010535115007844ce7815f0899cc8d86003298899cd405010508e05a14c44ce73d800c7c226735a14c4142229861ea6226736
  | 7, 0, 1 => 0xfa90899cd400018226734014c44ce6c94050a54c4145
  | 8, 0, 0 => 0x50a620a115014290899cd680899cc8e06a14a98899cd801ea6226735
  | 9, 0, 0 => 0x285311339916
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 18
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 46
  | 9 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc003f00001e078781ffc003f0f0fc007ff81e1e07ff000fc303f001ffe078781ffc0c3f000fc000007e1e1f800ff
  | 0, 1 => 0xfffffffff9f9ffffe7ffffffc0fff03fffffffffff80303f0303c0ffe01e07ff8000c0fc0fff03fffff81e1e07ff00
  | 0, 2 => 0xff800007f801fffffc0f0f03fffe07e001fffcfc0000000ff9f81f8007e00c0f2accca80181f81e1e07ff00
  | 0, 3 => 0xfffffea00607ffffe5400c0fc0f0f000180781ffe000000f03ffc0ffe060000001ff3f3ffccffffffff8181e000300
  | 0, 4 => 0xf03ffc0006060000001ff003c000c00000078001e000000ffffffffffffe07878000003c0f0f03fffe781e1e000300
  | 0, 5 => 0xf03ffc0ffe07e07ff81ffc03c0f0f00018000000007fcfcf03ffc000606000000000003c0fff03ff8187e1e1f800ff
  | 0, 6 => 0xf03cfc0ffff8000000000003fffffffffffffff9ffffffff0003c00000000001abff3f3c0f0c03ff80000000000303
  | 0, 7 => 0xff9f9ffffffe00003ffffffffffffffff9f80303f03c3c0ffff9e000780000000000303fe7e781ffe07ffff
  | 0, 8 => 0x1ffffffe00c0c0000003ffff800000000000fffffff00607e07878000c0000000000000781e1e07fffc
  | 0, 9 => 0xcc00ff9f9e07ff80000033fcccfc0181878001e7e0f00cc0033ff9f9ff807ffff3f00000300000007e001fffcfc
  | 0, 10 => 0xfff33ff006079fe667e00c0fffff00000007fffe1f80000ffc03ff00001ffe67fe00c0fc0ccf000181ffffe0000000
  | 0, 11 => 0xfffffc000607ffff80000c0feaccfa80181fd5fff50030300003c0ffffffffff8000000c033303fe7e00000007ffff
  | 0, 12 => 0x3fc00006061f8007e000000000003fe7e00001e07fffffffffea006061f8007e00003ffffffc0181801fe007ffff
  | 0, 13 => 0xf0333c0006060000001ff3f3c0f0f03fffe001fe007fffffffffc0006061f8007e000000000003fe7e7fe01ff80000
  | 0, 14 => 0xf0003cff9f9ff8067e00003ffffcabffffffe01ff800000cc0033e3999ffffffe00c0fc0fcf03ff81f81e7e07ff00
  | 0, 15 => 0xffc032a00000001980000003ffff0fc0000781e1e07ffff0000000ff9f81f80054000032affca80181fd5fff500303
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffffff87ffffc00000f000007ffffe1fffff000003c00001fffff87ffffc03fffffffffff8001e00000ff
  | 0, 1 => 0xfffffffffffffffffffffffc000000000007ffffffffffffffc3ffffe00000000000000000000000007ffe1fffff00
  | 0, 2 => 0xfffc3ffffe00000000000003fff0fffff807fffffffffff000000000001fffffffb62a32accca893abfffe1fffff00
  | 0, 3 => 0xffffffffffffffffe556dffffff0fffff807ffe1ffed800fffc3ffffe00000000000003ffffffffffffff81ffb6f00
  | 0, 4 => 0x1fff87ffffc03ff00ffd24007fe01ffa4800fffffffffffffff87ffb6003fff3fffffd47ff81ffb6f00
  | 0, 5 => 0xfffc3ffffe01fff87ffffc03fff0fffff807ffe1fffff57fffc3ffffe01fff87ffb6003fff0fffff800001e00000ff
  | 0, 6 => 0xfffcffffff51fff87ffffc03fffffffffffffffffffffffffc03ff4900000001aa92003fff0fffff80000000000000
  | 0, 7 => 0xfffc3ffffe01fffffffb62a3ffffffffffffffffffffffffffc3ffffe01ff807fe92000000000000007ffe1fffff00
  | 0, 8 => 0xffc03ff49001fffffffffffc000000000007ff81ffb6f00ffc03ff49001ff807fe92000000000000007ffe1fffff00
  | 0, 9 => 0xcc0092150000000000003ffccffdb7abd79555e7e2f25cd5573e3b9bfffffffffffc000000000007fffffffffff
  | 0, 10 => 0xffffffffffffffffffffffffffff00248547fffffffffffffc03ff49001ffe67fedbd5fffc0ffdb7807fffe00490a8
  | 0, 11 => 0xffffc0092151ffff801242a3ffccffdb7abe55999512757000000000001fffffffb62a000000000000000000012757
  | 0, 12 => 0x1ffe67fedbd5c00330024854000000012757fffff2ab6ffffffffffb62a3fffffff6c54001fe005b7ff
  | 0, 13 => 0x1fff9fffffea3fffffffffff801fe005b7ffffffc0092151ff807fe9200000ff002dbffffffffffffff
  | 0, 14 => 0xaf2aabcfc5e5ff807fe92003ffffcaadbffffe01ffa48005cd5573e3b9bffe67fedbd5ffff0fffff807ffe1fffff00
  | 0, 15 => 0xfffff2ab6ffe000000000003fffffff6c547ffe1fffff57000000024eafffffe556dfff2accca893abe55999512757
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 47 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 47 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 128 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 128 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 128 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 128 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 2 => 39
  | 3 => 272
  | 4 => 966
  | 5 => 786
  | 6 => 477
  | 7 => 142
  | 8 => 30
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xee9a3ba2da90dc1cda8ee2dac4036d2dad52c439aacbdc6ea169298d9b87d2de9adeaae594e2b8ec92f88d2b85bc99947e6394317948eee7788e6d3d77193cc56a34793e678d9e2a66c5885c65e68e7c6472195762e78c015fd119224fb4108f4f710e074f1748f74e6dbbd64ad4fce247c8c706475b53fd4490c5e4388bf0962a6012841ceaace61cbd432f14fc127f124294ac05473b5802dc0d2d
  | 3, 0 => 0x321fd28830714efd2fa74e1c2d53c4ff2caa54ee2b2555ae29ce7826283d2454269f5cc62669d8a5265f55c5261c500e25ee68892576dc6c244f7c0522f01c582034cea01fb47c851f0c3f6e1eeab4671e8fda961e1e1f941e0952361da41fc81c757df61bb346351b3682d11b137c501abe03e01a6b3f391a65b41719d5d31219b4216a19b1533a192c6c9f1909162316a411fb16424d3215ae111115a5859a155a1c6414c4bf0414bd925413ad84e513ac32ae138b28fa135d90d7133fbfc4128d4739104675dd0eaee76a0d31146e0c948aca0b014daa0af86acd0a4e36a609b0ef4d089e870b082e0bb6059c7860035faf750330dab8012d4d1600cfc95b
  | 3, 1 => 0x5e49fb485e28fb9e5d88ef245d64dd795d52e9625ba901e85a70ca2259d4d9505940e05d582239cf5780ed8f56ca360c56c927e5569de882567237be561c6dd35617450e5498639b53aca20c53486001530fda5b52f65ae052d60069527e06fb51bbcf3a512dca95511f00c850cbb6df50c68ce5501a7c8e4f0ac9364dcebdb14c4ad6374c2a30b84b4e13df4b22a5a14a30799748e7ce2a48c5895e4863a50c46bcf5564609d2b744e456cb4409a00641ef43664056bfab405134893f1ca9e03eb825fd3e9ec8f93e451ac73e36d7e93d67cd643cc531543c133f533a49cf25392e49f138fdba4837984b8e36ac2ed135e927c735aa1931335fda81331c94e0
  | 3, 2 => 0x9b30fe1d9b0896279ad6595c9a7fff5a9a780b1896f3da5895db935895411c989347657790f10f4390d7cf43901217e48f7517318e6bfc6c8dbc84b18ce4845188942184872789cd85bc9994851f9b8983af823482ad15157fd49d8c7fce846a7ec7aea17d06851e7ad2332a7863d87f778a8b29771cc6087607537b759c7d7474a751fe7489e48a73ecf6db7379c99a72f7695e728cf55e7083e40670130a7c6f95213a6f63b5c96f0c19a76df948766db9c6176a639ce56a34793e6842d4b167f7663066e639876691c62f65dd0990651308af64cf5a1364acfe2864721957622de71e62160f81606fd8c55fd9e0455fd119225f1ed4775e6ef00c5e5c49d2
  | 3, 3 => 0xe99a5ab0e54831d9e4f9435be2bfdedfe1f3a431e1312332e11e5eb3dfc632f9df077362df040213de41ca52de1f6e67dd4c87fddd299224dcdec2dcdc4a5cc4da423253d96ff282d8630c2ed7044a5dd457913cd3dc43f9d1d64ebad06c1959d055dacecfa9a390cd629befcc0a03d8cab5b915ca348117c6b2660ac67b39bac65cc9d6c608fc0ac55199b4c4f67d96c31c70bbc293f2eec25c0dcbbfa28ff8bd883358bcf2c30fbaa8ea4aba8aa184b96bfaf6b87044e4b4fc070cb4f88c0bb4644feab45f3f74b4105b3db2157806b16e7e32ad861958acb46ec7a7bdd791a5ef9e99a5c403529cf2c3179c5cd56e9bcdc5b59bbb772b9b93904c9b87d2de
  | 3, 4 => 0xfd140bdbfaf9af3bfa5ce7a3f9d1fc0ef8882b4ef40f9c27f332f010f233a084f1c61934f0e12991ec84fc8aec003952eb990d36eb18bc0feb049011eb011510
  | 4, 0 => 0xd2241ef0d1766eb0cf710660cb74f640bb0777f0b79d00c0b60b2fc0b3c9cb60b1a177e0b087ece0abe76a00a97a5c40a7df3500a6a118509a448ae09961adf08da818a089ed9d408835a760881aa31086aed8308685d8d079692ad078e59da07855172075242ce072492f80714825606fb2ce206f517a206e4fc4e06b6cdd706b5e0d9067b300506615a06059c7860057bacec0565298604decbd5046638f9045233f20446fd66042a315804292331041e87a60408753c03bbe1360381f441035faf7502dc0d2d0284d7d60256901a022a782e021d759b01dbad6701bc429b019cb44b00dc9e5500cc4e5a00c55ce600c47cc900919ce9007e58330070bd2e
  | 4, 1 => 0x19d325d619d217af19d02afd19c6eba7193bac4e1933737b192ae8bf18c2031d18bb2b7a184a0bdd18334fbc175ce7f0173a12c216fdc38d1691bc87162faf3d1618f31c15cf1f06159689e41556a1df15506612154877a81526a2ba14e703d014df78d614c4bf0414bbfd8f14ae02e314aaaffd1478d8c814642ecd1427f09213f7ef3b13e088a513db067413cbc2b613a9f4f213526b39133fbfc4133c56f812cafb0512a043c0127214a6123381d7122f555f11f28d3310f9a6e810ab35c2108958ee102c91ac1008d5ac0ff2198b0f8bbef00f60721f0ecce9140e9c04a70e7b6f9b0e03cf1a0e0117010dee790c0da940b90d7214690d5aa48c0d31146e
  | 4, 2 => 0x275958c2272b880e2729ad1c25f78f0325ee688925e62fb625aaa0d225940c77253fa67f252aab6024d095fc2496591b2475b91d2463142124621019244f7c052444f92523b9d302236f73cc2339c95e2332aaa922e3648122da08ec229dfe5f22918c4721117ee320ce414220979941208c28ee20419df32036324b1f9484e11f832d5d1f5558461f2a29d31f211fa01f1bd4701e8fda961e7d3ca11e0651c61dc1a53e1da41fc81d3cc98e1d36a0131cdaf3b11cc5c28b1cb1b9781ca1070c1c8e62fc1c638c9e1c0849a21bdc753c1bd8fa3b1b9b653b1b3e160f1b3d07e81b3c2bc91aa673241a95d8f81a6825bd1a4a8f121a44ab2719f6b67819d598f9
  | 4, 3 => 0x34b7505334a83b53349ce18834878519347e6c8d3450e1463408bfe333f69bd633c9703f339ac62e33649d493333bc83332a8cd132c97356326d2879323cb77a3221363f31a43385317a9b3e3149b6a930e83cec30d82c4a30bd834d305fae202ff714502fceab8c2fc213312f78fc932f49d69b2f4178152eb10b132e4e72232e3dbf8d2e0f3b5a2dfb857e2d7a429b2d271b752c7b3ecc2c6e02702c562ced2bfae8872bc2712d2b695f912b63b73c2b61c32e2b59345c2aefd1952a8ff84e29f9587229b6fb032960107929433a16290d7c3628af047628a293b628381534281b092427f6cc1627dbf95227d849dd27d4c8de2798fbcc278d05342778bb69
  | 4, 4 => 0x4318d56b4300b0f24257f2d74206892141ef436641ca67a041c1afe44148d0f140bb0adf40513489404a7e2d40399d573feb9f993fd8203b3f974ab73f498d013f368c3d3ec8c71c3ea6abec3e8cfeb93e15e0a13df2a6dc3d9155783d8dda773d1031383d024d403cfa146d3c65decd3c64c5c43c642d373baef2233b9b133d3b975d073b8f24343aa73c7c3aa415023a9dc82c39d1b75639adc3f939a5f75f3964598e3920615f3911142f38d7982e38c2c638389ec67038551dc7384f1f85384e0b843849dd113819ee7837393f313722821f3712303136e5275a36db73af36d33adc35b0e9e435888640354efdb9351ee29134f4f0bb34e5e45a34cc28c2
  | 4, 5 => 0x523de480522fb13b5174ec3651696b1e5150af2851482fcf50ea1d1b50c6a75b50360a114fae72ab4fa0d1424f57b66b4f3002264ef65b6b4e2586bf4d5f62a14d13b6144d064c924ce250ce4cba5f604cb060a44c8e8e084c4ad6374c1534984bf6f89d4b280dbb4a52be634a3079974a21cece4a0a508f49ebdb9149ebc4a4498f1f9049703e5e4968ab804966859c49037e9d48e7ce2a48c5895e48a1f6d3489d242c4840bc194803a15b477b1f044755e1be47230153471a325d46eb1c3046ba192d45673e11453473c345212e9a44ffd5bd44960edb4483125944600bd84458156a44319e5d441688774409a00643ed1c1c43b7cec1438645ce435a339f
  | 4, 6 => 0x6286c2ca6282425e62306e12621753ef61fb17d961f43ce5608ef27e5ffbb2e15fe232c85e920f485e90c2a85e78c5a35e2baa2a5d81a6295d6286a95d1d5ff35cf4a9405c8d1d4a5c7522dc5c5916bc5bf796705bed56cb5b96281e5b063a685afe16975aeb6e345ad47e505ace32935a23355b5a1282ef59aa6dd15940e05d593ca68758ee1f6d5806d17c573c2318573bad185731eee556d3c2cd56cdacda5696a437561443fb5568d2945546f5c054ffab4854b3176e54782b255471e536542979b253e8f73453d2565953c8018353bd0266539fc967535913c1533853265326bf735323fe9e52fd829552ebe3e252e3760d52dfdc6f52b9f38b5290160f
  | 4, 7 => 0x70837b54703aef396ff0aaa66fcef05d6e59b8cf6e28e7386dda326b6db0382a6daf8c476d9ec9ea6d89f9d46d7afd626d7287326d706b896d11b1d36d0420976cc859256ca4f9c46c5feb3d6c5edd166c5a94046c523ff56c1a25396c084bc76c0837c76b7de62a6b5721246aee09d56a8a9d246a37e3556a0d562569d7403e69cb6b5869af6ce2691faceb68ccf31c67f76630678413fc6770d816673ac84a670fee1866ca4a7566b4b5f966b45cec66813a9f6653f77f65cc852b65787de86571a4ff6549c5c065450a8b650a77af6505a25d64ff3ac564f701f264d8f6a464ce6b73645c9b5064313f9f6412f51863f5259e63ac8dc06357ab9963501025
  | 4, 8 => 0x7f3424707f2f58927e9c976d7e84bccd7e734be27e6394317e5ed3e97e598e5a7e4312e67e195cce7dad4dc57d5c63427d520ac97d19cc947ca808207b9f19e67b9450397af1a2a17ae4f3267a9e97e07a6b905079c83ec479835f82790c8f20787c9348787b2df078428683781a919c780f440f779cc1cf77947c6377871028772745b377194b077708d0b176ff167376fd7d09767cb63776124237761042537607537b757a289574b4b12274ac784f749fcd597452d5d27444b6bf73f7e597739857557386137972e75506728cf55e725d61af723c42ec7214d842720e5d6b72028da871d6b30671c8f8ef718f744f70e9568970d6192c70afc4d070a3dc1c
  | 4, 9 => 0x9069d12a900e3ffe8fdf47658fc4765e8f8ca7038f8780b48ec9121e8ec403c28ea8611a8e774bcb8e3ffdb28e24226e8e1be99b8e1161c08d3d70e18c80e7138c3802a18c3208478bd1fe4c8ba1c59e8a1da6018a1797e089f686c98928bcf988ee43a58799e403874c670686bc69bb86a2f6f58689d72a863e764c863cffa3863261ee85dd504385bc9994855f742e8557978384cdf00084cb7b2084c370fe842f2fe383e7bf8683a83094839bfc7a838efda7835880c5834dcdb283430b6d8301e36882ec254481a0158c819e7210816f57b180f7c1b1806ae0c7805496bb8016c5948015b76d7ff88bcc7fafbab57f60ba4a7f600ae37f5646147f5012ed
  | 4, 10 => 0xa345ecfea324c820a2fe7beda2b5aa55a2ac48e0a2a23cc5a28160c8a2687dd5a21c84fca1dafcc5a1ce1733a1524678a14aba1ca10ccef3a0e9a0bd9fe9971d9f5cf8e19eea9f019e8de3009e4724259dd584609dc4d57e9d889e339d1f136d9c7af98a9c734ba19c60c1e19bea5b289b08da7c9a3493ff9a21595599fe992d99b2edff9994c69a9971f2a399154be799104b1e98d998b298cf4b5b98b6923197f5eff897ef826497abce6c97a112df9785d31e9745d7fe973631269734157d96ccb250963eb1e295eaedda958acc8f951b581f947c08cd93e480369390a6fd9385bfde937d295793100fdc921cff73920831b091f8d7dd913a371b908de7a4
  | 4, 11 => 0xb8c1a6b9b85d6dd3b8566f09b7ff6ef8b7b9a771b7aba345b75f9c0db70a962bb70a2ca3b703c5b7b6e98e95b6d6bf90b6aee0edb68bfbe9b58e0702b534b86fb4f88c0bb3feb681b2d9a3d6b28e75f5b233de42b21df432b1e3c5e2b1396353b12df1dcb101802fb0f833d2b0741955afa2a79baf2b6de8af2b444caf09291cae9df5c2ae785dd1add2e3c8ad1d9459ad1177a6aced8a37ac2a7d17aaba09ecaa7d76eeaa6f5af4aa4d3fc4aa39d508a9dffa94a9d21e5fa972737fa970a8a6a96f9a7fa9144f60a8e0e403a84ce87ea832e324a7d7bc28a79ff91fa6dea231a694d447a66aefc1a657abaaa5f6f7aaa534cd81a46241d4a45bb828a3c57362
  | 4, 12 => 0xcb694d82cb6093c7cb42da83cb36fb80cb244149cb1c9662caf92e09caa873e1ca089c69c9c45d0dc9437a2fc9134181c87bca6fc7cb3a85c715ae5dc6f752a2c6ee540dc692382bc64f2951c63f529fc629dae9c50d7345c4d46266c434ccb1c3e3065ec3d083f1c3cd88f8c3abb845c31c70bbc2d8f5dbc2c9dc78c2a868fdc284f738c2260d8dc1f54af2c1b32c58c1a3bd34c119df5fc10d8031c0dedb8ec0cfebe0c0cbc54bc0b48750c0291756bfa28ff8bf896094bf84801bbf6c8fbabf371bf9be5eedf1be570512be1e705bbcbee1afbc601c8cbc5a5ea1bc0eb188bc0da361bb187e4abadc0359bacddf25ba8aa184ba2d7b1eb909baf6b8e8f9c3
  | 4, 13 => 0xe130cbb7e11e5eb3e1124200e0ad3889e0425e0de0272638e00b0234df59822ddf3ef56adebd2921debc35ffde8e5f14de28016dddffcbdaddd2e8b9ddcaafe6dd5ceac5dccab0a8dcbd1134dbd6aa54db1c1da6daf850e0d9d23dc4d9cdfc67d98c47aad96452c3d8e682f6d8630c2ed85291d8d78d2f48d709d5bdd6b674afd54b8476d3bd7a49d3945004d3413ef3d2fca2fad2608facd18cc636d184f1e5d12aef7ad0f59f73d0e7e8c8d0d9e49cd08f9b1ed046330ccfdd2244cfb622afcf6a53c0cf1092dacee88b11cedb42d3ced3ffd0cec4be89cebfd8e9ce3b05eece0d5e33cd76dc8fcd520ceecccb8400ccc57a33cca1ebb9cc9fd010cc6ff2d4
  | 4, 14 => 0xfd016de6fce1e903fae6d649f9f4b9e6f8cf9445f86a75ecf844b06ef7686a24f734af01f71ee6ebf6d9c035f6d48db6f6d18762f6c80126f5b3f6b2f4767974f4297c4ef3906eb2f381109ff33666b6f21dd6ddf1ed9e2ff0f80d5af039eb30ef9935b1ef730df6ef09c2e9ee8c10d1ee761fb1ee2e4578edcaa83aed6b298bed0a8550ece51c3dec582d2cec003952ebbc8b6beb011510eac7c8b0ea8f103cea8191d0ea2fed77e9f26a53e99c2083e8de632de896282de82b85cfe6a51de6e6983679e5d25b7ce5d07136e578f10ae5024a89e4f1f1bbe4a733efe429ac33e34b7fd2e2c79529e2bfdedfe29ec01ce27d3239e1cd340be175f26de138965c
  | 4, 15 => 0xff1c3608ff050e65fed25f5afe7efc14fe5baae6fd140bdb
  | 5, 0 => 0x102332dc0f35a6560f02ac410ec495ee0ebd27330eaacde40ea6a6450e5a862e0e43c65a0d75e62f0d0e1e500cfda0da0bbde6e10b95e73e0b84e3a50b7723490b29bbbb0b1bdf860b13a6b30ac170530abc34a60a699ac30a3c37ee0a107a710a0be66b0a03ad9809b9391f09a448ae092ffcb308991b890845707b07a16cd106fe498606e4fc4e06d019bf0612331505cffab1059d507505652986052f29480508dae404d3ca53046deff004597e8c0446c24e043e897b041d784003f60a0703ef194803be66f703a6be3b0317d85a0300debc02f8dbd602f7aebd02cefee702c5cc5a028fe3ed022dfae601ef9b0001b6f49e017e4e400154502601437809
  | 5, 1 => 0x2000b8641fe9759a1fd36d051f9484e11f3870241f2892d41ecf77901e7a56151e4866f01e2f9dff1de26a7b1d9758421d5872af1d5764881d274cd91cb035981bdd3b831b83ef8e1b5bc0b51ae674a61ab3839e1a60b5851a4df89b1a170960196e0d5819438302191a5afa18fb869318f430e318f34dc018b7038018a502fb18334fbc182080b718148b8217ec2d8217e97ba617dbd9f1175e63cd173bd39016c663ff16696a071650d63516424d3215784c0c15777b48156f74041558b7e3154b738b14cf25df146737bf142364fd142360c813d9b6ef139da4901367b5591334e0ed130409bf12d26657111b56d21116d66610c116ac105172e81030d403
  | 5, 2 => 0x2faf8c1f2f3390112f2c68152ea37a082e70bd2d2e1545272db021de2da35dc52d58d5e32d31f3cb2cebf8472cca9a9b2caa54ee2c8381672c5bdd522c2f07842bf235082be9fc352baf08f32bac0dfa2ba055fd2b7c18ef2b5d96b62b590d692afaf5bd2af9fe262a8ff36f2a86060f2a3343e62a1128b6298953c5292e559f29135fcd28bd609028b2419b28666f68284113c9281d75162805f46127dbf9522774b12d273f7cac265f55c525def5da25035c2e24721cc2246905d72438e3a3241175c723e677a12366aa03233f0c1922ef6eea224247aa22289cb521fe487721f1baee21bfd88b20ff751a20f702cf2080dd20205451462003a1f62003246f
  | 5, 3 => 0x3cfd027f3cc256a03c8b5c513c65decd3c48b5d63c4467cf3c4212073c118e983bef20743bebfb423be063f93baef2233bacc3053b8a894d3b79d6e13aee63543a8b51983a1d15673982cd3639821d773964598e396376e73942e6ae3942d2ae38cf94b03851759b3804b0f637fc782337ec678137c8501e3794a7b13790aa683789d47937201307371d845a36cfc941365783ec35769c1a34ffe81734ceee6734cdef32345d7923344cfa1f33f88f8733ba7c4d33524a1132d7ea8a32cf237432ceb30c3231306c32287386321b510a31e67856319334103191a213317c989c3158e32a312da0923108253430bd834d30ac77cf3087830f30723922301dc0f7
  | 5, 4 => 0x4b8254fa4b2e592d4b0bcb8f4adfda3f4adb2e974aa61a2b4a8ca5b049be7e5c496c4b21493e8f71492d50174928cfab49171b5e4907632148eab72a48db151248daef5c48d2dc3f48852296485c975d48295aa248085f3247e558b147709bed476dd73747492615473d1b9a4737776246eab8bd46b51bf24685fdcb46749170463efb1a4611ecf84609b42545dd3fb045a8edc4459c8e9644bf3b5844831d8f44319e5d43fb9e1f43c7a7344356014d42edfc564236c5274177f3b5411ec10840cf57ab40c507f84004c0683f348e813f2b27b43f2870813f1ca9e03f14710d3f1041aa3ed6c1c83ea6abec3e99a61d3e062f913d9af0553d4efc5e3cfd62fe
  | 5, 5 => 0x5cc635ce5cc1f3605c94fc865c1c3dad5c1a419a5c0fcced5c0168e05b0320005b027f2e5ad13d9d5a271a1e5971c1b558b22b4b58a4d53158656c855864ea5f5839f7e657fb6edf57f1eeed577431a257424f3f57284e3956e847eb568bd6dd5682cf6e566bf1a25664c9a3564ddd6c560c50795609416955b5c06455a92d3c55a87b275576f72d548027dd53cd0f8553595d1552dd03445298f95a523f61f2512c543f510a90e2510993ae50538410504d70074ff85be74f83a2794ee4c3574ead5a944e6e62264e3057da4de0c5524daef6384d258c824d0286014ceee8af4cebd2754ccbe22e4c7a3dd54c5a48ea4c4ad6374c3b070c4bc608f24b8e55f8
  | 5, 6 => 0x6fe12e536f56d7156f4d90416e355d0a6ddecf886d7afd626cc391336c837bdf6c523ff56bb411e36ba8c9446ba035d36aee09d56ac015236aad461e6a39a9c5695b7818693b4e7b68cf1299685e437d68016f5267e990ce675bf43c66e6398766722661660500d265ccd5e665bfda1c6539074b65360ed5652e1b2865179d0564c06e05649a1099648ff3b5647dd76c641109c463d9b91463d9a51463a9915463a15881631e250c62c80f6762745306626adad26263a09a62160f8160a2accc6065b8b96050e1be60126a235ffa6fb55f7ce3495f5788145f392f515f1334035e84560a5e409e395dcca4ae5db923655db681225db0ea925d74a0525d00b013
  | 5, 7 => 0x8306aa8c82cfa1e98230b73b8229141481f5cab581f3518d81795396810f49be80e8bfa580a0881f809f196d806ae0c7803b53e77f82221e7f66338b7f3f26517f306ac97e76ef7a7e64502c7e6420757e2d190f7e195cce7d849df87d26fcaa7d22bb627c85ecf07c734efb7b5a0e3b7b144dcb7a54149a795e4ca9783cfdfa7818a4c176ab6e1676a7bb0a767cac947624c25675e2541c75a255c2756df406752378167500c6f174d45f107488bc6f73dcbe6c73b358c673a85d157358550e7347744f73317c1772f89c80720f258971e5845e71b29c37716d5b79715f7f4470ffd46470d644e070602f337016aa3b700e71686fe7e86c6fe538166fe429ef
  | 5, 8 => 0x9413347d9366c803933f9db793151945930b037292edf4ac9235d4c691f2c6a291a96f4791a136749166d7a99140d577913e957b91389ca490c2bdba90bbe28b909c38d09076e3a4904bf2ca8fba7e548fabb97e8f57406b8ef5e1598eb045ca8e9dd0228dc4fff38d8e748f8c945fe28c5b14b28c029aef8b4319998b23a1638ad014fc8a7c83618a10599e89c5044889a4c7078982abd7897cd82a88b93fbd88b83196886881c086f461f986ec292686ddcd9e865c330d865305748644582285d8249f858d3bc78582a4ca854502c484cdf0008477ae92845d031284103851840335c583b77f3d83a23d78839c126d839b0446837b3008836aec97834a5bb8
  | 5, 9 => 0xa9e54a66a8f276c7a8c27a52a8672e26a85ef553a83479e4a7a16653a7549b62a7324671a6ba011ca66aefc1a560499ea4d006f5a4703c80a3381425a3242ec9a1ba3e60a140c7dda1301571a112d464a07e4fa8a0724a85a00a8eff9fcf2fc29fa7f94c9f09285b9e4a6c5d9e4850b49e4724259e46c3a69e2c39e19d8f6ee69d83e6069d554b619d35a6f49d1368ff9cd91a429c5ee58b9c3bdf0a9bea5b289be7b9a59be744e59bb45aea9b43224b9b2266759abb7dff9a8ca7d59976123599422f08992a3460991a802d9914becb990156d7982190419701230b96ff14de96be63c4961c448f958d7e899525de04950184cb947584479459c3ce9458e4e5
  | 5, 10 => 0xc8c7678fc859af3fc716970dc712eab8c6ee540dc6c746d3c6b3b10ac65e42b4c60a2f2cc5a65c77c5387931c4d98c92c4b2d0a0c4843df7c4836847c4716cfbc45da509c3fcc323c3b49bf9c0f4ed32c0cfa7aac09c5b89c00d9516bed0df56be5a3b88bdded1adbda02294bc64bc12bba68685bac3c79bba98788dba42b080b995c121b98fcd47b983b90db916937eb8feb448b88bd7d2b8244c31b7163e39b613146ab507150eb425b2ddb381c846b1b156a5b0f833d2b096c47fb00eec43af59a406af1af811aef8b75fadcd20cfad7fed4bad73660cacbf0c24ac757706ac558cb6abe86727ab767d0bab0b13e9aaf75a6daa7d76eeaa753e1ba9ebb7fa
  | 5, 11 => 0xf0fee3edf0a10192ee1cfb4eee1b84a5ee11163aed3801b7ed216d5cec8012c6ebc64488eb832aa6eb602425e957a855e7ecb81ce7c173c0e734cb16e63d58ebe618c35de5d07136e4978ed9e48ccc94e4328562e3d4f2b6e39899bfe372d53be34393dde24182d8e0a0073bdf7b46d1dd40aba5dc95dfe1dc61760fd924cda9d8d0d14fd8b49e2ed8630c2ed672d2bad65a49f9d5fe7249d5f63976d555b5c0d4b2976fd3bf108bd295dfb3d1a9f05ad184b060d1645f2cd0dff233d0d9e49ccff53fadcf65c82bcf6298fecee1ccc8cebc4859ceaa1887cea1e33bcdff4cc3cd76dc8fcc9ae5cecb0b5643ca6547ccca54a982c9ed3112c8df5697c8cdd523
  | 5, 12 => 0xff7eb123ff74018bfdc972dcfc238ac8fa5f0d0efa56d43bf939438bf7847535f76605b6f7065d78f65eabb2f45f6c15f440496ff3c472d7f3471424f23e9aacf1932efcf186b957
  | 6, 0 => 0x131bb6dd127ce487126d3b24121d82f4113203e810ea231710d0fbc9104cc34f1045b328103d7a55103c352b0efb381c0e0757810c97fc1e0c7ffec10c54d5100c4c9c3d0bc0a6370b6cdc030b68f6050b5508190b3f86950b2f0b8d0ac430210a95827809b0ef4d09a8b67a08f516a208f159660892442a0839f5c10831c76508314bdd082b20d2082a12ab082669e907d96a1d07d42c3e07a561e607890ec6078352180782e3bb0756113306e7ad5d0626d5b60577ce0a054ead60052e27d20509cf0104f411a004cf90f304c9649b04c1fbde043d0f2f03979317037c815903659c6902f32eda02bc29c9026f2176025c958b01b1c9c7006dbd6c00206cd1
  | 6, 1 => 0x245e3e2723bbf78a2366aa03231314fd22bb484622a85bd0225b8f4321fcc4d4216e524920edf3f020caed6f2076c80a2028aac42002d1331f67c99d1f4a8c641ef4c33b1e936add1e0ffb841dfd0bad1db942c51da98e921d4f1a5d1d47c44a1d34b28f1cba1ec21c941b1c1c7efb311bd658c71bd4957b1bb8d3041b5c3c3d1b39035b1b118d831a471acc19d598f9195a6b0e190dcbe3190492ac18e7f34a18bc57af18a242e2188766f917fa05cb177d0311174e6d6e1711035e16c4e32b16a54fd116387dac163044d915cfe3dc15c7ab0915b579e9156f7404155e724d1551cc1f1536c19814d0213d14c8626d149d912614621bf5144792d91355020d
  | 6, 2 => 0x3c4f08743b8e274d3a4e52533988418a3972e5433931e34d38c2c6383887e12c3862780738551dc737b020fb37604dbc3698b71535f236d135cbf6cb3525d2e433aed28a33905733337e3885337c39f23351206a331dfa0031cbb61431c8e1ae30ac5a2530a5ec91305bd02a2f46cf802ef51c0f2e99c21e2e46c0512e1795bc2d5188b72ccbe5e72c9e12ea2c9b4f402c769d122b36f2392af9fe262ae9f8e52a4f66222a2917be2a2158052a1128b629ef580329ec7688296c5440295f155a28f9fc7728a29dea287ae08b285cabdf2838153427f2d74527ef22d3277207b12761febb274659932681a046257c20c32532825a25183f6c2509444d24976fd8
  | 6, 3 => 0x5c2ab2975ba2f7d95b30613b5b2599265a8d80ae5a8547db5941a5d457d953af571ba05056981a1655ef9b3c55cb83d455a7bfe9556f009854b368f354844e12534b56be5330f1a0525e156951fdd607511271e2510a390f50d640414fb6b4e34f9ff8c24f233e2e4e052caa4daef6384d4cf2944d45835b4ce8bda44be35e164aed51194a97d8804a356adc49ebc4a449c7879649be182049134c5c491276ac490b34e74906b47b487e8c3d47628484471a325d45590713451e73074487715b431f3e8342b7951c4231e648410352ab40f3ca7740edd42a3f7130b23f56a8bf3f52d6003f0d37313ed3612f3e51a5543e38cefb3e351bef3e24cf863d92e382
  | 6, 4 => 0x78387a6f768952e67623081f7615ac81756d21ef749f8c5f7495f0fe73746c40730dacf072befb7d729874ce723b94a9721abcf071b07bc171ac95c37193addc7172ab4b7120304471039af0705118607000a4e66ff48f0b6de6b6ba6d8fc2266c7bc6816c3362b16bc3a69b6b71c7906b37b15e6b2f08496b059b9c6aa4515c6a9ddd18699aab6369904ec969269d3e691bdaf968ac31b36858349267ab88666778e51866ea28f066d36ae065f27bf665888a41652f15a0645c9a8464541f1d64187f3862c7134c60d6851a60b24994609edd446077676c5fab8e725f65a2dc5df9a16a5dc4456b5db9d14c5d9ccf935d86a0875d5fdfb45c9a57a55c81a72b
  | 6, 5 => 0xa1774ae19fe335f89fdafd259f758a069f0665f69d38e19b9d2a25209d29e44a9caf8f1c9af8786c9aad380e99fe8269993628a8990ecff198d395a0988f175897d778919712151396161d9e9337926b926e78719211c8e891f638f691efadb891276de2906cb77c9024f5a38fe479638fba7e548faaedeb8fa2b5188ead50b88ea04b9d8e7bb4f28e3677038cd47ee08c307b368a0721b789b0308f899e5d8d8885186c8835cca087b1f20785d2866e85c0ef7d84d70a9b814c925a8117d225801938b77eee1b737ee5e2a07dc851f07d849df87d7faab37c7c1d6a7c13839a7b956bdd7afe6c837aedba177ad8269f7a7f9cac79950b2778f9dbd478cf57d4
  | 6, 6 => 0xd4e29275d4a21635d2bf663fd16eb718d0d9e49ccfdff454cf6a3cfccf4861c2cec4be89cdab5ae8ccfdd30acb881656cb7fdd83cace097fc6bb072ac5ef2e30c4f3527bc4eb19a8c3abb845c3a37f72c2afc29fc19aa2e5c0f4ed32c0d1206cc0436f61bf1a5ffdbe4a76a4be4a713abc1afec4bbab9487b98ef67cb95cfd97b8ec8788b8320912b7f5400eb7b5b2c9b75611a0b5189c7fb4a6c71db2a4538cb23e04a6b197312eb1396353b11d1473b10bd519b0e5e823b081436db0790a9ab00dddffb00b2754aea0371bada62442ada26e32acd8171facd0222eac9502c6ac3944c9a97a6efaa95eacf0a6d1560fa608fc7fa451e2baa1e78114a1e672ed
  | 6, 7 => 0xff942d84f85568a6f7ab43a0f5ee8da9f5a384f5f56cf991f3f20cebf1529f98eec8b82aeced51e2ebeebd53e6a51de6e531bb31e5014064e4a17888e40bf1aee37a7862e2cfac9ee15101c5e0a94fffde00d01add4c7908d90f3642d7fa1a2dd7f52f3dd7ecf66ad7e86b7ad76c11a9d72c1543
  | 7, 0 => 0x4279c7413fd89f2f3facb2003e518b853cc117773c847ce43c44c12e3be5200539e89f473967cfb33957c6bd3818317e378e05cb356a86a3355c720534bd92e332ea3d91323532a731672584315f0dca308932df2f783a892d52043f2d46a6c32cd1d77d2cc99eaa2a980ae429a076c02881864f281ae5f42472ac8923f983c62373bfe12327cbea230df9331f9437cb1f47ae601e75c6c31df0a8231dc5370d1dbf2e791d62a4051c8b4a7a1ae554351a20e56a1685475b167ebc1d147387c813fa8a9e132f5a021234acde11795352116ab8e31070d2ba1044ef600fed4c800db3a33c0b4e6507099f69260938c8cb07540f08038f05d20342f9cf00f26ece
  | 7, 1 => 0xb647aabcb100760ab0e9b9e9afc6009eaef8b75faea0371bacebba44a7376a35a6ea9da8a26b9307a065672ca02c3f0599fe826997aac54296ccd29d94dbd1b494da185a9479d4429315773b91efadb8914f4c9790e3e37590dbaaa28fbe19f28e3ffdb28e37c4df8b9a7c8c8653057484233be983b31a7d83a643c3824f20f67cc8e7197c3a52057a3e2a5c79fc07f67624c256739f2b39726d2f6e718f744f71873b7c6f7c68896f55a7b66a3b1a8d69904ec96983b6e8675223226013f4555c808a965931249a58cabc705849ecdc5839e3e657be53ea574ecf1555fdc57d4f6b50084a7e3c95498260e0497a280d4629b14a4541e84843876b2042d97f9f
  | 7, 2 => 0xf8037aa5f4839d70e43a9cd7dd1129f4d8b0cf2cd7d3140dd5a18047d5994774d529c7e5cd0d9aa2cbf192e9c9a1f5b9be2f0ccbbe01f3a8
  | 8, 0 => 0xf92dd199f61e82b4f61649e1c0a94172b749d50ab160e5e2b158ad0fa42346308ff96af68302b3d677cbd18269904ec95d017f515c6222725a785beb55d974724e31041e4dcf06ac44efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6caa06488280d1d651012150332aca1a220a03d455032441406002a06090a60a000008c10482400a682042982f3501058854084e8348688280e00058d0104c042ccaa0242a060799434441407428348a9828100045085304c16020d1aa42a0406950324414066c2020b10a8101e6510d10501c00608244298280141340853054c1a00908280350344c9105018344a9a020a0334550324414068a22a4298280b9032491105018000001842901540162344140600000000000080000000000000000000000001d401632441406
  | 1 => 0x80ab00710a8100000000000034000b18242982b759443441407ca0346888280e0045485304c14000910a609828001234041301001a009082602d15400d2150162aca02242a066041a3448540800000680824020021412304c14000b18242985800000000000aca0348688280edd650d110501c000000000007078d945041407000004080c4000000000104424000b10a60982b5594434414070b0348688280e1e53485405021b84c82c20a03a741643441407002a00690a60a1e464d410501c0000000428812141a53501408
  | 2 => 0x609b20b10a81000068d1214c2000ca1a220983801140448530c689320b08280e9d0694d405020320b1a242a040019135041307e89a80b08280e0000012214816026a02c42a040000003841201ec01c0b20282194354d110501c340b10a80a042141a054d14086e82c6090a8119465501215030006c02c42984001944048530c4e834a6a0281fc13501621502232ca98242a040694d21501408ca21a6090a81181650d1215023a2ca18242a047614d2150140800000001022010d2641610501c348a10a60a02b741a4048540c
  | 3 => 0x4e8346888280e0043416104c1c000002460905f5119304854080002c8688260e99544163050402c0d1a220a03c341905885408003288688260e0016416434c1cba0d22a60a04404d9058854080f1aa6090a8105d0694d40502322ca18242a047458135085408000000000a2001a034d1215022b86c90a80a040599530485408809b20b10a81800000d110480798ac90a80a04404d505885408ca8346890a810dd560854050201cac10a80a047059434485408000000010a201d4064d1215020000002420900868d534485408
  | 4 => 0x922019d058c1215022020702c42a0403519058854080c9aa6890a81119058c12150232a8c98242a04000001040e201209320b1a280e0030416214c203cc89a842a04000d905841307ea8326890a81194034d121502034ac90a80a046541a34441407eca9a42a0281000654d1104c1d0a6c82c80a0675519304854080b3286890a810000694d404c3f020b1a242a04574d821501408ca1aa6890a8100e05885405020000882c42986470d90588540c0002c0908260e1e605142150300000024469033741a21501408
  | 5 => 0x348688260fc145016215030ba0d29a80a085654d21501408ca32a6888280ed5058c12150200000024609028010105885308001b20b202618995441630503fb00702c80a04068d5344414078e8346a90a8100026416104c1db2a690a80a040001634441307ae0348090a8181e644d410501db20b10a80a040001a4048530c2e834a6a0281e000580e104c1c000d182429842741a53501410001aa8688260f94654d1215020002082c86983858d8215014088a82c8090a81991058c1215020000d02a689840759434485408
  | 6 => 0xd1aa6090a81016434c12150202c0d1a242a04000120448530c0001c8a08260ed856485405023286a98242a04000d103485305000346888260e0065501214c313a0d02a68a040001a35485308000820b1a260e0021416344c2000a882c609840580d34485408caa1a6090a810000694d404c202c0d18242a045701a34441407ca32a6090a810000010c1048042c0d20242a060395921501408ca8326890a8100004515214c3032ca9a242a04651154048540c00034a6a026211d650c1215022326a98242a045701a34485408
  | 7 => 0x110a40a000001621483000ac01c429840011905885308003286090a6100053485404c20000002c8090600000058d1208000008688240e0056012214c300000020429028000e21501308003286890a6100006416214c20000a8244298287416344854080b3286090a8100003816104c1c004a82460982800d5058413070d21a6090a811c1644d42150203cac90a80a04000160390d307ce02c6888280e1a058d110501c00c0a28429860681630485408ec01c0b20281e0026416434c1f220d18242a045741a21501408
  | 8 => 0x32a6890a61000464c1214c20006c82c429840000000000009000006090a40a00354d1214c20000b182429840019135085308000004298240a0046416104c1c000c9a242984000000488520c003026a10a610000001210481c0000000000008015921501308000240b10a6180046416214c30000d02a6898780016215013080032a6090a6100005901214c30006a982429840001a21501308000000b1a240e000000e10481c00ac10a80984001154048530c0002c6890a6100050416344c40004c82c6898780016434c1310
  | 9 => 0x1c0b10a6100000016214820000012a0710380000058c1208000348a982610000000d214814006a02c20983800d90588530c000000702440e0000000038404000c82c429860000e059013100000000082202000001643481c000702c8098400099058c130f000340a9a2620000590d304c2000a882c60987800d534441307001320b1a260e0050416344c20000d22a609880000d34485308001a80b10a610000011421483000001aa209038010d30485308000006a08240e0036085404c20006c90a8098400151058c1310
  | 10 => 0x69a24100000115304840000029a809080000003901210000000b18242000001012148300000000428828000005901208000000b18241e000014d404820000002a6890780000454c1208000006a10a410000001634484000001a242904000005350120f000000a9a242000000c1214820000021a6090800000054d1208000000b1a241e0000085404820000000000003800000390d207000000000000400000d1214814000b21a60987800004548520c002b00708260e0035416214c20008a02c429860000005841207
  | 11 => 0x182210000000003843c00000006888800000000d1108000000010a2180000000000014000000080887800000000e10800000001a221e0000000304440000000060887800000000e110000008698241e000000004841c000000086883800000000e1070000000000018000011530483c000001c42904000000001210c00000069a241e0000000034414000000060882800000590120f0000086982410000000034441c000000001082800000390120f000000b20242000000d110481c00001aa429040000003901208
  | 12 => 0x20000000000003c0000000000040000000101108000000008220e00000004044300000000808880000000085108
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 2, 0 => 0x100812020102404020182004020181c0c020101406040180c0402008080402018080200
  | 2, 1 => 0x81603050080602
  | 3, 0 => 0xa0180a1a0c8601a17010381a030b00c2a0e0a014241309004180308808200f070341803
  | 3, 1 => 0x1300c4a241000804230c88826211007c3c180e87006160906c2c0d0900c06100180c0403
  | 3, 2 => 0x190c44c30178985c2e0281c5a2c0900c04261583008020181454020786c0629010345027
  | 3, 3 => 0x1c8e00601180606012010080e10018146e02010886c35148d006330180806020181c3602
  | 3, 4 => 0x1e0502436038b8061200808040309048243b1d03c06030680c06020b09824030100c0403
  | 3, 5 => 0x182002030783424310d0942c020180804021800c043e010001a12190087a030180c2412
  | 3, 6 => 0x148cc0212068e480320186004020100806180680c0402180f47e1201858060d018e40402
  | 3, 7 => 0x189804021c00c24020104806030184806291480c5c29218c806030100c06420380c8209
  | 3, 8 => 0x1900c06121480872121490404021d00c0627
  | 4, 0 => 0x115888552a14c9652289104c501c8309e13261109c4d2612c884a011249003239188a44
  | 4, 1 => 0x698c42622e8340602069844a602f978045d01170ac432d96888442c80890292c15c9802
  | 4, 2 => 0x381c0de21011b80402369b0a05a281ac9262230a8d412229a4d01333954cc3309194c813
  | 4, 3 => 0x22188fa4722914f82b3e1ec247a3c9e0367709188ec623a9d0e620390cc2412019c4c444
  | 4, 4 => 0x3e2240461092206602311d10e492200c688624a150803419c8886224208f88140190fe7e
  | 4, 5 => 0x13159269210081224848190d62a1980c884c3e1f0dc8f47234f880461900433311b5168a
  | 4, 6 => 0x3a27cc89e26274049c2226cc8022d268ba4424264e862222612e96310481a62262545294
  | 4, 7 => 0x109954ca525100228f151f07ea41512006a351120888822049425928a8004482e970c25b
  | 4, 8 => 0x221111cab479f80466012a87225452815202442a00644008094e66330349c02221212c33
  | 4, 9 => 0x3a174f888010d0065d3100842b30d9e136b258808ba03091f006b0579108832572b558a4
  | 4, 10 => 0x5e20d76620109804ba0108c803f19ae570b738208d40d22120347c5b2d490025a1f09003
  | 4, 11 => 0x9194c4700900c042633008a0441908580693e1f91aa6249257ebe011f04c775e808c8a1
  | 4, 12 => 0x22188f6020931cc4c662af0c4462ea6988440280d56b8220e912b101950c4c361188e8c1
  | 4, 13 => 0x219ad5ec46592578446529888445913824443e110f8c9090e8423a2415888c81a2185402
  | 4, 14 => 0x21a788833479a0a0232400cc4440911006524798896952f9b4da123c33598895892440bd
  | 4, 15 => 0x69121a2d0220cc88cf102588a4d24120f82623110c4622e8cd860212a3cd402220cc42ce
  | 4, 16 => 0x808acd86b8e9aca044354a25119930cc4c352489c4c013284ca6200a85ad4698fc6602
  | 4, 17 => 0x10978cc6225998e85d5e36d0aa04218962023a0484c7b2236804a46c940f029479d04c48
  | 4, 18 => 0x130e4041201975be44309d0020201910c2de3310dba0344120c2122218806a201b713a02
  | 4, 19 => 0x2411072b1011d0889e2223d9c623100c88b822080cc262234d56442d08490122410c5211
  | 4, 20 => 0x4396cd248440691e7c588a4f2c21280c8844709201ae05680c88885e2b96269199100444
  | 4, 21 => 0x222ac184424009ca6d2d111c8ae221351e6600991780201830ac661fb0d10e346b884a44
  | 4, 22 => 0x65048f48819a19ce69670082446731202a443125ce0b1091855843010e4f234330ccca44
  | 4, 23 => 0x93a44c03133a042210180c5279670044c69241d1227b01144e0ce2e8cc047738898045d
  | 4, 24 => 0x768a9d812222344c555d849bc401311004eb06a60044472af0e8484491474a00111162ea
  | 4, 25 => 0x2a120da44010493ce400a3ccc265884ca80d4b03488446103488444790ddcce3a1108839
  | 4, 26 => 0x220a802032d1100455091104cb9331119c0d220492c4477935508f36b380448319108844
  | 4, 27 => 0x1022066122e91072bc0180488f02eac8904801008ba323094510773c0a4e8022b1511044
  | 4, 28 => 0x588cc6e023f1ec4c88652b4cc4401120d2ce09111706119804ccda5e03404ca19994723f
  | 4, 29 => 0x1ac804f1128cc88020684888e0220e824121ca208861330802461220e93a66521117003
  | 4, 30 => 0x148322b0996226
  | 5, 0 => 0x7dbdd86b22615987007f809fcfd7e3f1f6fa7cbe1eea901bd9ea337a25114e579809e4a9
  | 5, 1 => 0x82bed1cc3014220e214504a0c5d82bd20b046bbe9f4ce6b0a852d781c0e040280885e8d7
  | 5, 2 => 0x8bb5e2c5e8ac061e028a2b0c2fa89bce243988c0daf1087c3a1b0c54bce16438533a12ce
  | 5, 3 => 0x7dc0e2e8a01009605d8997643207d4563f1e8eb59a3158e2c9871b8446a33058bc1630b0
  | 5, 4 => 0x9449c990a8bac1e9179348a3d0d10b5dcb1d8aab20f2585aa6452491c8915138b8094318
  | 5, 5 => 0x2c486162a2b3ea592b8b464acf37d17560f954aa404ee8ac5e2b218eae6452a8bc1a52f3
  | 5, 6 => 0x8cc7a64022e979f4587d45e0b136713230219117543242e931f33110cc25ea1584ba5afb
  | 5, 7 => 0x583ce31336741a184c8cb5cc2ac85c0a68c356338acb20149c04b261cce110814be8ac02
  | 5, 8 => 0x7a3c9e51e5bb3a3335674ba14589b4423c562647442027dbcdf4fa1500404d79abba3202
  | 5, 9 => 0x6bb0de50a99ce6710a61c5e2f047ebd0bcfb92bedf537580aa3cc38cb0e3cb98cc7042f3
  | 5, 10 => 0x9c33a67178bbea58b084c4e70f49ccda150f8f4cdf4029f3e6773d8acf22d3b7b80a7503
  | 5, 11 => 0x9e3ea73112a4adae0272c20baf7010091429a046a5e4c7d00a7f198ac220b308cc8d613e
  | 5, 12 => 0x592e5585d998092908844b00502874d1f4fa5cc21f51e8b979ae5685c19d9056bc163056
  | 5, 13 => 0x133a44f3a0c9e2e2199bb9862a014e9aefa54bd62b1791229652278ae610ce9122a133b
  | 5, 14 => 0x54d0a14ce7c49e170887159fc5d68aa42456958ccad3d58395aefa6b4ac05219080a2b15
  | 5, 15 => 0xa247e331da1cae15235480a2b33964ae33052645d14d77984a0f1d893e8069f19c5a2cac
  | 5, 16 => 0x99c74ac0292c8e32ce50c3221107d17a80fb453ce3b17010e80521863b952fa8abca3ed7
  | 5, 17 => 0x7d0a9ecf561be952948ac56210c8ec31f5057dc5e06566b008985d84bd1e94094175f48a
  | 5, 18 => 0x7d228b012990aa3c8a10b528afd82be804ce8cbfe184c79ccd432450c76664c7dab27efa
  | 5, 19 => 0x2b0a5530884465863a011762efa7d1aa8cfe84caa6308014cde5241548a1108012c0bc56
  | 5, 20 => 0x5645e8132962c210437a984c2fb4700a67437ec427c5d9080a444c7933a81198eb399d09
  | 5, 21 => 0x14bea10b08cc1666fa592a62f4701501af26884161cb961c85ad335480972d79f0e63b09
  | 5, 22 => 0x7d3f404f390c3218ce99ae666027d30e19327d44284ce7d4322f37670091c0299c20ad21
  | 5, 23 => 0x99a50acd491441f5178e8a9f6fa7d0a67f1d8cc2267248b950431d10be9e91d925228721
  | 5, 24 => 0x4ce2b339f4fa8bc323afa1ccfa2f17843399cfa
  | 6, 0 => 0x9e55a993c83d42ab1ca855005539f4f2a54ca8d427947a83fa9f4ea6c1e994ba55260d40
  | 6, 1 => 0xa8d76b560aa57cad069f4f9f34ead57abb4ea7572ad5bad536b340a852a95149f561fd57
  | 6, 2 => 0xaf57a8962a8c1df356b155abd54ab53eb53c91d329958ac41e6761ab54a975ba9c1eaf40
  | 6, 3 => 0xb3d72cd627c086294eacc72a94792cfa475601576895db2d624d57af48e294f83592c750
  | 6, 4 => 0x9e556bb64aed2ad359a6d66c917ab5760f567c49ac362a75764d50b1549f325a5d8e8168
  | 6, 5 => 0xa249a9f54b1532a16bb4d3a88f9b554aa111a6d01fd5da058a7cfeb095abb239f576815d
  | 6, 6 => 0xab58a794cb4d3a93078bd6adb4ea55420d6caa579f36183d3ebd5c5cd56b740b0d69f350
  | 6, 7 => 0xb7566c53eac56223518a592a740afd62a156ab5a6795da753abb402b58e9f3eadd8aacf9
  | 6, 8 => 0xb85429311b3da281407c5bebd64aa582bb5d91d12bd3caed76b559a658e9b63a855a9754
  | 6, 9 => 0xaecfadb268a3faa96da20869d5d2b55ab750acd3df3507f52aad50ab536794ca8532a16d
  | 6, 10 => 0xb153abb6083d4eb553ab5c6b33cb0d767d50b155aad6983c8e9958ab51d72f9a7c500569
  | 6, 11 => 0xb44fa7d5ca853a674083be6a7728bd6e9d267f586b961a9d66c506abd66c16dacd5aad52
  | 6, 12 => 0xb4db69b4aa75428156b448ead59acdb6793cb9da6e14eafd46d360aed02c73ca7542ad4c
  | 6, 13 => 0xb0566ad14b8d4e2368a9cfa0d3e9f582bb5aa552aad569f52a23582b3e67d59a5566ad56
  | 6, 14 => 0x14aacc1aad6db6d76d356b4d86ad56a055ad34ea4d5a6d719f446b961b0da6ad53
  | 7, 0 => 0xb85fecd80bcddacd69ba5feeb7ebb59ae178bed9acd76be5eef579bc5deed75ba59ae170
  | 7, 1 => 0xc05d30766bc5db097fbb5d70766bdd9b056cbddfef974bb602eb7fc0602ff82c0de6ed80
  | 7, 2 => 0xb35c2fb78be5d2ed80c05d6ff80a4def0570c15eb0379c1d9aeb6cc0e0b0984c25fafb7a
  | 7, 3 => 0xbae0eb384c05a6cd47b65e6e17688df2ed70c1dfb0159c0dfeff7ac2612e983c25faff70
  | 7, 4 => 0x2f184c1606ed80bfdfef385bfe0eed66
  | 8, 0 => 0x30f85c2e1f0f85c2e170d49c35270f85b7dbe9386c3d270f49c35269349a4dbf0b7a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_49 roots_49 3 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 2 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 3 => checkCutEntry dom_33 roots_33 1 s ws hint
  | 4 => checkCutEntry dom_6 roots_6 1 s ws hint
  | 5 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 6 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 7 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 8 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 9 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 10 => checkCutEntry dom_17 roots_17 1 s ws hint
  | 11 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 12 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 13 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 14 => checkCutEntry dom_48 roots_48 1 s ws hint
  | 15 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 16 => checkCutEntry dom_61 roots_61 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_48 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 8 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 8 0 = true)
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
private theorem z3_80 : ∀ i, 80 ≤ i → i < 96 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_96 : ∀ i, 96 ≤ i → i < 110 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 14 96 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 110 → Z 3 i = true := (range_split (range_split z3_0 (range_split z3_16 z3_32)) (range_split (range_split z3_48 z3_64) (range_split z3_80 z3_96)))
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
private theorem z4_176 : ∀ i, 176 ≤ i → i < 182 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 176 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 182 → Z 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80))) (range_split (range_split z4_96 (range_split z4_112 z4_128)) (range_split z4_144 (range_split z4_160 z4_176))))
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 163 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 163 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 59 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 59 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 5 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (18158791861047699881 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [10, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_126572__k10_aux

theorem PEqualNP.Outside.V_meta_126572__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158791861047699881 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158791861047699881 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126572__k10_aux.upper, PEqualNP.Outside.V_meta_126572__k10_aux.lower⟩
