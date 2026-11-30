import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78848__k11_aux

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

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xee008800ee008800ee008800ee008800ee008800ee008800ee008800ee008800
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xe8e8e8e880808080e8e8e8e880808080e8e8e8e880808080e8e8e8e880808080
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xfe808880fe808880fe808880fe808880fe808880fe808880fe808880fe808880
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xe8e8e8e888808880e8e8e8e888808880e8e8e8e888808880e8e8e8e888808880
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xee888888ee008800ee888888ee008800ee888888ee008800ee888888ee008800
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfaa0a0a0fa000000faa0a0a0fa000000faa0a0a0fa000000faa0a0a0fa000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfcc0c0c0fc000000fcc0c0c0fc000000fcc0c0c0fc000000fcc0c0c0fc000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfee8e8e8fe808880fee8e8e8fe808880fee8e8e8fe808880fee8e8e8fe808880
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_27
def pairsG : List (Nat × Nat) := [(3, 11), (9, 11), (9, 25), (10, 11), (10, 26), (17, 25), (18, 26), (19, 27), (24, 25), (24, 26)]
def r1sG : List Nat := [3, 9, 9, 10, 10, 17, 18, 19, 24, 24]
def r2sG : List Nat := [11, 11, 25, 11, 26, 25, 26, 27, 25, 26]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [11034175346955]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000f000f00c0c0c0ca0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf831e364a7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd3ffb6daf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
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

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(3, 7), (3, 35), (5, 7), (5, 37), (6, 7), (6, 38), (33, 35), (33, 37), (34, 35), (34, 38), (36, 37), (36, 38)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 6, 33, 33, 34, 34, 36, 36]
def r2sG : List Nat := [7, 35, 7, 37, 7, 38, 35, 37, 35, 38, 37, 38]
def mpG : Nat := 0xfff
def pool6G : List Nat := [5510999122695]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000f0000000f0cc000000ccaa000000aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0c3c3330cf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfeaebdb775df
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 5 := by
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

theorem low_39 : Lower dom_39 roots_39 goal_39 5 := S_39.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (6, 7), (9, 11), (9, 25), (10, 11), (10, 26), (12, 28), (13, 15), (13, 29), (14, 15), (14, 30), (17, 25), (18, 26), (19, 23), (19, 27), (20, 28), (21, 23), (21, 29), (22, 23), (22, 30), (24, 25), (24, 26), (24, 28)]
def r1sG : List Nat := [3, 3, 5, 6, 9, 9, 10, 10, 12, 13, 13, 14, 14, 17, 18, 19, 19, 20, 21, 21, 22, 22, 24, 24, 24]
def r2sG : List Nat := [7, 11, 7, 7, 11, 25, 11, 26, 28, 15, 29, 15, 30, 25, 26, 23, 27, 28, 23, 29, 23, 30, 25, 26, 28]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [20946909464331, 15449401727239, 20951254964487, 20946959997447, 26478792869660, 20951221274379]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xea902df2b41bdfa326fc623b14e17f6b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffff000000aaaaaaaaffff0000ff00ff00f0f0f0f0cccccccc55555555
  | 0, 1 => 0xff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x421585321575362155432105
  | 6, 0, 0 => 0x432155
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff0000001b4c6fffe000e00ff80f87c3063b197f259c8
  | 0, 1 => 0x3fe00f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x52ffadd680bb5cfffff5a0f5bff94fa7c356bb5bfa25180
  | 0, 1 => 0x14800d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x599be9b21f16380d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 35), (5, 7), (5, 37), (6, 7), (6, 38), (9, 11), (10, 11), (13, 15), (13, 45), (14, 15), (14, 46), (33, 35), (33, 37), (34, 35), (34, 38), (36, 37), (36, 38), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 6, 6, 9, 10, 13, 13, 14, 14, 33, 33, 34, 34, 36, 36, 41, 41, 42, 42, 44, 44]
def r2sG : List Nat := [7, 11, 35, 7, 37, 7, 38, 11, 11, 15, 45, 15, 46, 35, 37, 35, 38, 37, 38, 43, 45, 43, 46, 45, 46]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [15449738061063, 3479160882979, 3355059751687, 48559590542118, 48434583570213, 45135863940901, 48438861694758, 6619285826823, 3359371561735, 46356322723107, 48434398825253, 3479160884003, 3474849073955, 48435053332261, 48438693792550]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 33
  | 6 => 16
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x35d8470c
  | 4, 0 => 0xd88999b68a9ce7ac55d36afb293c197527b9d7fb
  | 5, 0 => 0xf4051e9bcec1e1d5ce512dc7cc709d48cc33711e9107ddc8865412197167d63b6ce020e06ad339606acb8a7f5802747a4617139e394065e23370cdf630a1b3ac2f9f757d25ef70e4246b0ba321e148bb213471ea1f8672b61ec7ac1f1e8492181c85056e1b1daa6418d17288137fdc2e0f49110e0e0202b80af1ee9b058fe46505345356
  | 6, 0 => 0xddfd62dfcec1e1d5bcaa8a548151f4be3f42ac8c3c6da0a33c08d0233b576e792c66de411f8672b618745f7a14f99a1c14de6d040bf0396e058fe46505616d1d
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888800008888ffff0000fff0aaaa0000aaaaffff00000000f0f00000f0f0f0f000000000cccc0000ccccaaaa0000aaa0
  | 0, 1 => 0xffff00000000ff00ffff00000f000f0f00000f0fcccc00000000aaaa00008888ff000000ff00eeee00000000
  | 0, 2 => 0xffff0000ff0000ff000000ffff330000ff33a8a80000a8a8ffff0000f0f0333300003333ff550000ff55555500005555
  | 0, 3 => 0xfff00000fff000cc000000ccfafa0000fafaa0a00000a0a00000000000fff0f00000a0a0faf00000faf0cc000000cc00
  | 0, 4 => 0xffff0000ccccffcc0000ffccaa000000aa00aaaa00000000fff00000ff00eeee0000eeeeffcc0000ff00aaa00000aaa0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x34114c42432ca4243207418204541030404
  | 5, 0, 0 => 0x40c115b500425a0455004643045500405814c501710304552430812c560040c54965004543045500610304550042430545013242045500424548c500444305050090c8045500424305050030453ce5
  | 5, 0, 1 => 0x424114c50040d8152511f0c11476004243887501f0c114f50047c114c5004045316500904530f50170c2045500484304550040c1610500424341250040c116050047c315250040c115e500425d05c5
  | 5, 0, 2 => 0x48c30455
  | 6, 0, 0 => 0x40c1156500424114c511f24304561090e204561090c115269c42430456126243045600424304551090c2045601710304550040c116551090c116461090c114761090c114c600424305054c42430456
  | 7, 0, 0 => 0x42430455
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fffffe030cd3fffe000c30f3c6180000c332ce186698
  | 0, 1 => 0xfff8007e03ffc30079e18730c000061801ff03f0079e000
  | 0, 2 => 0xffffc001f81fffcff3000061fffff3c6799a63ff3fc1e79960
  | 0, 3 => 0xff0ffc006019f3cfdfe00061800003fe1818633c3df0601900
  | 0, 4 => 0xfffcb3fe67f9c300d00186000ff0fc01e7fffff33f00180698
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1455d7ffffffd75df7ffff454ebaf3cf5d5142db77debaefbf
  | 0, 1 => 0x5d58002e0bffebac28a186b6d8222ebbefff03f05fff454
  | 0, 2 => 0xffffeb01f81f7f4bf24baefbfffff3ea491043fa3f85451040
  | 0, 3 => 0xffaffd81681b7fffffe924e39000014f5d79e7febff7681b82
  | 0, 4 => 0xffffffff6ffbd701f04bae414ffafe97fffffffb7f8cba4fbb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 40 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 40 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 40 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 40 then wireAt i else 0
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
  | 5 => 11
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xddfd62dfc4efad0fae94b5a17fec207778fd1a206716144b3b576e79226161931dc192ce18745f7a0cf263e3
  | 6, 0 => 0xa7be4e76578aea25058847cc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 33 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 33 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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

namespace S_59
def pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (9, 11), (9, 25), (10, 11), (10, 26), (17, 25), (18, 26), (19, 27), (19, 51), (24, 25), (24, 26), (33, 35), (34, 35), (41, 43), (41, 57), (42, 43), (42, 58), (49, 51), (49, 57), (50, 51), (50, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [3, 3, 9, 9, 10, 10, 17, 18, 19, 19, 24, 24, 33, 34, 41, 41, 42, 42, 49, 49, 50, 50, 56, 56]
def r2sG : List Nat := [11, 35, 11, 25, 11, 26, 25, 26, 27, 51, 25, 26, 35, 35, 43, 57, 43, 58, 51, 57, 51, 58, 57, 58]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [61753729288986, 61655096695321, 9978034856715, 61749451164441, 46356523260171]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6d98a015
  | 4, 0 => 0x6e95e79d134727cb
  | 5, 0 => 0xe4fac21bbc640ccd9113e5437c729c915bafac8c14446f53
  | 6, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303030303030303f0f00000f0f0000f000f000f000f00f0f0f0f0f000f00c0c0c0c0c0c0c0cf0000000f000000c0c0c0c0c000c00a0a0a0a0a0a0a0a
  | 0, 1 => 0xf0f00000f0f80808080808080800f000f000f000ff0f0f0f00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x6510442304
  | 5, 0, 0 => 0x8530b586530a60863095085230508650750465305
  | 6, 0, 0 => 0x865305
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 28
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xccdc4cfc0fc0c3cc3cfffc3c3323b3c00c003320300cd34f
  | 0, 1 => 0x3f03f0003033c33c3fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x488448fe8fe8ebcdfdffffffb77bb7ea8de8b77bb75df75f
  | 0, 1 => 0x17017157317143202fff202
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x8c1e741e6ecbae430f0260ba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 7 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 7 := S_59.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(5, 37), (9, 25), (12, 28), (13, 29), (13, 45), (17, 25), (20, 28), (21, 29), (21, 53), (24, 25), (24, 28), (33, 37), (36, 37), (41, 45), (41, 57), (44, 45), (44, 60), (49, 53), (49, 57), (52, 53), (52, 60), (56, 57), (56, 60)]
def r1sG : List Nat := [5, 9, 12, 13, 13, 17, 20, 21, 21, 24, 24, 33, 36, 41, 41, 44, 44, 49, 49, 52, 52, 56, 56]
def r2sG : List Nat := [37, 25, 28, 29, 45, 25, 28, 29, 53, 25, 28, 37, 37, 45, 57, 45, 60, 53, 57, 53, 60, 57, 60]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [61749485444121, 61629176027420, 61663720315929]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe4cf753b
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0003300330033003300cccccccc00000003300000033000000c0c0c0c0c0c0c0c2222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0x3f03f061e61efff001801800cc8ee8669bb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fa3f775e6fefff223d51bbaddeeeaefbbb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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

def isoMv_62 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 35), (5, 7), (5, 37), (6, 7), (6, 38), (9, 11), (9, 25), (10, 11), (10, 26), (12, 28), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (17, 25), (18, 26), (19, 23), (19, 27), (19, 51), (20, 28), (21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (22, 54), (24, 25), (24, 26), (24, 28), (33, 35), (33, 37), (34, 35), (34, 38), (36, 37), (36, 38), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (44, 60), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 6, 6, 9, 9, 10, 10, 12, 13, 13, 13, 14, 14, 14, 17, 18, 19, 19, 19, 20, 21, 21, 21, 22, 22, 22, 24, 24, 24, 33, 33, 34, 34, 36, 36, 41, 41, 41, 42, 42, 42, 44, 44, 44, 49, 49, 49, 50, 50, 50, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [7, 11, 35, 7, 37, 7, 38, 11, 25, 11, 26, 28, 15, 29, 45, 15, 30, 46, 25, 26, 23, 27, 51, 28, 23, 29, 53, 23, 30, 54, 25, 26, 28, 35, 37, 35, 38, 37, 38, 43, 45, 57, 43, 46, 58, 45, 46, 60, 51, 53, 57, 51, 54, 58, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [53958028887843, 61629226884121, 61633487837724, 15449738061063, 20951221274379, 61783979400217, 61753729288986, 46239938971430, 23172173079303, 48434583570213, 61633521392666, 48555546646821, 61629176027420, 20946909464331, 26444855782681, 61654626146841, 48438861694758, 45136132376357, 61628722318105, 5511133858567, 45161801648931, 61655079917850, 20947496868359, 24271567850247, 15449938598155, 3359371567879, 20951791835399, 61655096695321]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 162
  | 6 => 1260
  | 7 => 2211
  | 8 => 566
  | 9 => 29
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1eed5fde
  | 4, 0 => 0xf5f80184d2527968cd62f1548b81551481cb69340c9ace41
  | 5, 0 => 0x377c4b01364ed47635284ef2332ce0a53040faaa300d1ade2fa5bdb12d79a0752d5391202ca0f4c32c82433f2c30fd932be522512a41b71229fdbd4328d7f3c0265fa3ba264306422546deda24eaf23524de996623c528b223b91a892352d4b52287243121b341c31ede97f31df956d61da111131c8ade071b3ae2e31a997ab01a5af7ce1a3c328519a91dcf19a6f3ee181204c11694b48a15342c0714507e3213fbc2f1137533b912909ec7124f6a3611cba4a90ea4338c0d0442b10c3dfa730a74d3700a4491b60a4247ee09e9fe6409e0dbdb07ede7d1046743000361b21d0321925602e7efe40204f8a90162a43500df2f2600c13c0200a4c504007b4b3c
  | 5, 1 => 0x949fbd1f91262c628d4b1a2c8cfdd0a18c56d5278c2550a98a157acc89e2f8a9884b48e984fd36ae7fe4f69f7fa236657eb96e1c7e418d1e7b92656e793a475676412e4a750188b771b23f00702eba616ebf5a7a6c6b24076c601cc96bcedebf6ad8b39e69a056346958488567532109657a818863479b32632c219b621ea230619cd1a060fcfdaa60e795a560963b3c5fc641a55f9396e95d0b948d5ba9c16f5b86627f59fbdf2d5846c79e57cd5030564ed0cd54744cf754693cf3534e8374502713244f9305404ecc16334d536a064c1d7a544bd1d85147c492f247b8f05f467933714419f5c042a195eb40ba5b353b536ca33b00a2063959f44738b6d6a1
  | 5, 2 => 0xfc04f736fadf2db3f78a343bf5aeca09f2f3de46f1ce14c3ebb59be8e8ff77d7e4bdc16be471f2a0d50c955cd2007e2bd1dd5d3acd2889ccbf977f3cbca6241bbc3a35edb9aac576b6eed59cb6c27663b434601db23014e3b1236b47ae48e196accd96cba798be06a75f1b6ca3bc1dae9fd286c899a480ea9929b0f6987a01e0984b8af9964ef01f
  | 6, 0 => 0x79bfe3c075b3a9107522af6073c0d490728c521070bcdf006f1658806b5185e06a78a3d067eff1d05fcea2e059b33740579eaf60576c925054c2c580520d23a0517acfc04ebb28c04d08f6604ab5bb5047ba7a5044c50f704146e6303fe10b503df1df803ddfe9703d88c7403d201c10390b6ab0365ebe603335433032e490f0314456602f4eecb02e58f2b02e1d34902b42f7a029f6f5202860b77024cf50b02402263020992f20207093e01c3bc7d01bb969f016f12db015b005a013248aa012acba00122dec800fdc35500cf0fdc00c78cfd00c64e4d00bf18a700b7a61c00b29abb007d2f410070b0dc006f9cb6006244bc00598859001b1c2300063b19
  | 6, 1 => 0x10847a16105a07ab1022ddbf0fd49d440fcbfe0d0fb28dd10fb0432e0f6a17a90efd143c0eb89cf20e9d1b740e9214770de558180de1bbc50dd3409d0da2053a0d891f440d857c160d58ffc40d46fd670d43642b0d164cff0cf0b81f0cd8f1440cc10bfd0cbf84090ca8f7570ca3b5de0c7981ea0c76b2fc0c6db7120c591acc0c4514960c0bba520bfc72640bd75b0f0bb2b8d70b7d11210b78f5370abdf96e0ab79e860ab1918c0a9e86080a7f7b200a532bb40a3edfed0a34a7db09fa4f0909ba3b35098078e5095e84ee0922416a091b5e6b09185426090df60b08fdd22408a714d3088c481508770ba608650e2c0819667a080ee65a07d1e70807c45d50
  | 6, 2 => 0x1a0921041a04d9fd19f7a8a219a4c6871981549a196efee4195c32831933962018e4060618e3578118dee42818da50a118bffa91189c252818917f94188ee002187f7397186ab20417b9006f17b5b276177c24c61772a8cc173f070f173b7e141678d054165701d016557865164e746c1615b49115e0cb1c15bfccd615bd3c38158d7e831582f96d156d437214d3327d148bc27614838254146e894814294f9914164e5d1406a45513810b82136794bf134452dd133e7d0b13102a0012d1799e12c3915e12ae0f5c12aa2150129169a3123931b212348d041195ce4e1161e45f11274d231125c5fe111ee2ff10d2472810a9795110a1a593108fe12c108dfb00
  | 6, 3 => 0x238ec989237b1fe72374b284235d45e122f092d422ced8f7228932ab22758892224f4a54223cdded220c1d132208d2ba22085e9121ace7a321a84b1b21743cea213afd3d213ac02e212acd6b20ed7a8a20d99900209fa9bc20765c63205a9570201efaa42014f6ab1ffcf6b01ff2102c1fed83051fe5a0601fe0758f1fd528dc1fb112c11f8f9bdb1f7372221f32b6a61f09a8731f0326801e9985821e2caa511dee74ea1de8e6291daadea11d98d8401d6de0d61d4a39ee1d11b6e41cf8dd4c1cf130e91cefc42a1ce2825e1bfced1d1be6d6b51bb172e21baf92ab1b95fac31b38f3c41adc55c31ac720e31aace10f1a97ec0a1a8fe4ca1a6e78b81a25df46
  | 6, 4 => 0x2cf047572ca0f4c32c2d59f52c1735d62c0d606a2bedc5d12b91338d2b80b0652b62165d2b5c24492b533c942b2d716b2b0f24572af711b02af417682aedfda82ab133252aa5d5152aa422e42a96e67c2a836b2f2a79e4412a5cb8c42a081f1b29a503c4298c2afd296764912955e05729358e3229343bc428ce70c728ae58f328815b882836fe1928003a5427e8e49627ab7f4b27808a64275b92052738926826d53b2026974f9b2695dd89267ce0962663523b2651c098263f8ca326246d06261c860925fa3fed25bdd52c25a1e0f8259972a52532ea532528a268250a180f249a7c07244bec26241ff1da241c10242402d8e523f4a27a23ddec6a23b2fb69
  | 6, 5 => 0x3552552735284ef23520161f34f6604934b4ec9a34702ab8345710dd3456a4b434401f943423c24a33e5ce0d33db60b333d88edc33c8e71433c19dce33a83f6633a6ed97338e7bf1338770d63381b484336981e933671c963347b365333c467d33347131331a561132fdf8c732fc7e7c32eb32e132eafe2c32d17cb132adedcd32951f29327ae4c032603d58325beb013230fe13320c1d743209c3cc31c5695e319bf51e316caf9d313c1fa431365e27313138da30d3574030bbb4ab304552d5300a388d2ff09e262fd2dc832fc22b332f9ad2e52f28a87a2e9707072e83174c2e55452c2e5295f42dd1ad8b2d9a2ae62d92e3372d7eac952d1c918b2d138f54
  | 6, 6 => 0x3fbf8a8c3f25fd303efccea83ec947913e8d81263e86536b3e74c7453e59312c3dc299f73d77d6e33d6089e83d5644b73d45543c3ce2c1c13ccf8b983ccc44623c80a6b73c6423b73c5a15173c23b23c3c151c9b3be09d3f3bd2c6a83bcc4b8e3bb056a63ac12caf3a9a032d3a290ebc3a151ed139f7395239ea96b639bddf0e39b9eed639b487b639b2d81e394db5853910650538d4220938c2cc773878ba993849c30d383ef5c9383a77d1382c477937d1bf1f37c6b39837b7d278379a7acf377c4b0137461f84372a55b836f9d07136f87838369f127c36989b3936499911362df404362447b5360e84c735d52bcb35bf156335823129355b6399355b6058
  | 6, 7 => 0x4754e05c474fc30547207c3246de17bb46ce433746bfb55f469e4fb446894df54688cade467afdf8467933714644ec974640466d45d842c745bf225c45b84e3845aee6c9457f936d457a8313457a03ce456d4dbb456b35304527afae45232a8f451a7cea44fc22f344d4894944bc3b874459c9ea4418a12f441460eb43d365e843cfd02243c5ecb543aebfc643a66a4d43a6031e4370d9a54363d1ab4350554f43481c7c433fa33f4324f003431aae58430fa67f42ad9c6542a829fb42a496f942a04b52424b1022422b28ee41b23be941826078417ecd76417ae7e7417a81cf4166d3dd41204cd84110a36f4105534d40f26d1a40e5540f40410a5a40254ec6
  | 6, 8 => 0x5147c27251056b655104745550e4481950e013e250b9396150a1877b502e5936501a0c4f4ffc86634fe672644fddb15a4fb261fa4f5a6fd74f33a2474eef53df4ee4194c4ee260ef4ec31ab64e8eef6e4e712c5d4e66e07c4e2ee3624e08c2864e015d0f4ddac3214dc98a5c4d7402de4d5361564d526bc54d51a4484d1ff2134cf541454cc706e34c862c7b4c76402e4c4a84764c175c9b4c093cc14bdf18ca4bcf77c24ad2296f4ac2494e4abffefe4aa3cfe64a0bcdbb49cfcaf549be38b94987bd60497e066349731193496afadf4931c4c848facd0148e58c7a48abebed487e617148554725484f3fc9481b4fe548024325479893a0477f824a47550ab3
  | 6, 9 => 0x5b5b8b7b5af999885ab12b455aa29fd459f4644959c60ea159617a58594ac6ac58e6ce7758a3698a585e9219584d05f35803963e57f8662e57ee351557e001835748b5315738c89657180b2f57119b7f56fd88d656c687de56896b8556609b14563267f6562822d05609ad2055f2918a55c4d39e5540f56555238465551cf90e5513a0ec55099ce654f00e2054761e8b54474a1554418b1c541de1e2541d3785540cc15553ed5d7f53b8b46d53a4ff795350838453353561532e86e0532180925317ee9052fd7d8a52e9505f52de306d522b34e852249ad151facf8d51b244395197661051943fbd5190112651769627517537e65164ba37516450065162bd94
  | 6, 10 => 0x657e37b6656b220765333af3652c2f0d64982fdf6493b3bf6483ed3d647d01536412729763ed302163b96b5b6379ff8a6367c169635e23ba6310b28c62facecc62ba0831629f985e623d605b62335cfc61da81d361d813c061a23531619bc0ad616ac2cf61464e0560ec6bf960c081b760ae891c60aca819606216ad60508a87602b4efd600058145f97610a5f932b0a5f65cf7d5f459f325f3c4d2a5f1bda835eb484ae5ea19efc5dff2b7d5df604e25dec9f995dbeadc75d9e2b635d92f88e5d915def5d182a325ce704d55ccca9bf5cb15bad5cab8ec95cab12795c9fd6025c7c911d5c76c1ff5c72c7f85c7143ec5c1eece45bf0e2135bce51b95b786d77
  | 6, 11 => 0x7137fbaa71120da570fd72ea70e6aba8701232276fcee2026fc899086f9c25fc6ef537bc6ef4837e6ee453ac6ea8488b6e994f826e40b82e6dd9e4066dce3ec56dc45a186d9b8b716d50b4c56d36bf876d0694e56c8945096c2e04506b85ca486b2ed6a86b2001206af64a296acf1db86ac351116a4412eb6a2d03866a0d4c9969e1f7e169b7b87869a5669b69828d83694fe006694f4be46929058e68ff711e68fb648468f9ee5668db5e1668aa06796897c12f687f04ae683c1605683af68c682674af67d59b0167cb503567bb5db467b12ee3674946da67332564672da8f866ad06a56690eb8a6665aa5b664a7a6265ff9bac65f0242d65bc40d065b97d42
  | 6, 12 => 0x7f9f49177f5676647db414037d8e36897d8e09817d8764d97d7791617d52c8427d0ceb047d0936b07d021aee7cd063437ca423e57c90e3047c3c9d8d7c2cfebf7bf653c87be36d2d7bdfce387bdc9c767ba973927b98ce3b7b3832d67ac6acb57ab91d2f7ab6d2f37a98c0657a86c7ca79d896c279d6382f79aa718a7976ef16796e8542796887ab7947534a78f5839378f4193178d9264978371883781a751377ce439077a096e0772c47be76c0602576750a6b75f3e2ec7599c6ae7576c4be7566191c75562fb0754f43ae74e917c374d433ae74297a2b7408bcc473fef701739549a77335d40d724a0319724642967211abb471b7877771619400713c9a21
  | 6, 13 => 0x8b7e11088b766b3b8b2d687e8b103a588b0492338af066f98ae9629e8ad5b1988a34f76c8a1c6d558a1c45d68a18015f89ea70d589a720b0898984eb897c50e5891e122788a5f81c88931dff8889d7908888c9e78880873988567ac088263da48825f519881f883d881dc30088132d2f875d8dfa8759faf88755af5186f0117886e6ffce868a2ee8861c37dc861464b985fe4e5185bb4ac48551a64284acbde384a1e078849fcae6848ab735841c5199839aa8f1833bb76a8310b59f82ddbc4b829da30182806403828038a78246639c823172d882064d6581dc1b56817f4afb8169c1c0808545538078c4a58054e4af803ce571800164217fda4eaa7fa6d873
  | 6, 14 => 0x9ba24f159b93eba79b52b2589ab297509a9fa49c9a99b85e9a9288b59a75c6029a75201f99ccfa9499bd0b2a99a3c81d98c09a869888358398789285986a0d909833b31297b1a282970c269296e098e796c4db0596c4a0ca96b01561969db1309617042c95f8f04695dfe20b95d8c595959256c39577e7ad95710ce9956ebb0b9562efe79419aea4934f2dc4934cb01992e4948192ba42249269d4aa924addd691d301e191aaa54491a8a26b915efa7b9112dd2890840bcd903b8cba8f346e288f31a1888f2f69968ec156718eac2eb38e953daa8e13f7218df5f2938dbbc8b68d622b388d0e12bb8ca35ca58c95ff338c8cd7918c0b847c8bd505418b937bba
  | 6, 15 => 0xaaa50823aa416867a9d70228a9c359c0a9966de4a989727fa98398f3a977cf7aa96993e6a91fb509a9032beca8d99a93a8cb6c5ca79c9d6da72eaaf3a7076b63a6e3d100a6bbc524a67b9b53a665163fa642900fa6409491a5e26feaa5dd8462a5da4240a5564fb6a545f5a9a5222040a4c1a14ca4853ec4a449e919a3f9f809a3c19300a38d3d59a3548f93a2dee76ea2b342f0a2a99461a219dcb6a1f7c6eba0eb6c8aa0bf761da06a4c3f9fee60d09fd9030a9fb69ad49f3fc5959f3f73b09f36a4059f03e6cf9ed2a53b9ebc5f909eb63d339db8a1379db30a8b9d9609859d13f6189ce8f44d9c8d41089c556d109c4875af9c1a15d69c16e7739bc97ee4
  | 6, 16 => 0xc021bcacc01acebdbf977f3cbf80a1adbf61bd47bf0785bcbe5d1e3ebc81d30fbc59854ebc3a48fcbc09b4a8bc050e6dbbf7cea5bb9554cdbae3eb25ba346190b95ec9e6b8d91b38b888a3f9b8111256b69f1060b5fe9187b5dbdb6fb461afb7b434601db4002e20b3ef3f6bb3c41c7cb39d4d71b31bd8a1b1bdd8aeb18ac331b18aaecdb13c9edfb122a2fab10a7905b088540fb06f5725aff1a968afd3408faf9e4e05af35d473aecbdfe5ae67fbfbae62d9dcae4cf411ae3b3197ade9db15addf0efdadda46ddadd504f4adb0c883ad40f3b4acd3d68dacc8d67dacbcd32fac269518aba30cfaab8fa38bab581427ab464f89ab23472daafccbabaaa96276
  | 6, 17 => 0xd59f15bad522cb00d4f8d4aad4de39bdd42a9433d33ecd1bd3315ec6d316ce88d2cd9f0dd2b4ccc6d2526e28d234e1e1d19c6ca2d1658bc5d1424602d12fc961d0323fa6d014941ace062cfcce020e29cded7163cdd66c68cda0bf6ecd8d090dcd830333cd76c522cd4ac79bcc6b0061cc396529cc01f8cecbc5a530cb4742dcca3dedf4c9f8c54fc9c0c485c9aa2632c9a227b8c91e7a09c8d3bb45c885b61fc7d897a9c7adf1c2c66c8706c66735e2c5fed3c6c58e3f6bc4f09b0fc4990330c44d7d6dc43dcd90c3b8265ec3623e48c3008a4fc2cf689fc2b1b8dec24bb30ac1f6bcedc147862fc139d54dc0dfaa11c0dc9fccc0c5361bc0920075c04cb72b
  | 6, 18 => 0xedec1ea2edb12d2aed5e1a66ed170bc9ec8d0b74ec27a291eb8ec74aeb01a236eaaf7e87e989b504e90e7c97e8f8c310e8ee01dbe87354cce80a176fe7e357f1e738f8eae6ee0f9fe61ea7a8e6132f67e5d1e550e5b6d593e542f83be4d4de3fe4cca1b0e47f9459e47777d2e3cb2457e3234971e2686e8ae24836b6e237a782e1fd7feee1fbfcb7e015b95bdf9219c5de160c3edde9401eddd391e7dd1a5b1cdcca149adc20f739dbe06c38db53152fdb38ed15db1fc4dddada37dcdaca455bdab4de7ad9f9fb5ad9b46e59d9a47bd8d9930d2bd97abeb0d90c1837d8ce7b18d8a61d79d7a0c930d7999e19d6b68496d69dedb0d6666b99d5dd4d1bd5d00d53
  | 6, 19 => 0xff0d80a2fec3e67afe92b87dfe804993fe4fb680fdf9659afd6ceefafc9ceb97fc02cecffbe59cf9fbd43b65fbbd14fefb6ed06dfb1edbe9fa8ef652f729cb2af6b5bc52f68291c6f6807c71f63dee73f61be5f3f57fe96ef55cc843f556203ef51824f0f43412aff409828ef3b3a410f386b3c7f36b4bd9f314027af300b296f22433b6f221ca1bf17e3a7cf1204db8f0e28f08f06ab220f0469ad8efbff551ef88d055ef4a02bcef44e89deee104b3
  | 7, 0 => 0x451cc9a043f6445043d33b9041cbc310408974203fe10b503f5a31803afd08103ad58cf039a82b70390b6ab03887dd8036514f1036355ec034547c70342ee7a033566240335143e0331cac60302184902e42d5302db817802d3625402d338cd02c4fbd302a36d9d02975820028e484802850993027dd2a40244bc38023de7c80229321f021f2246021dfac80212a70a020343d901fc194601e2920c01dd076b01c0cf2f01bf50c301ace7900188bf72016d7b82015f4010015c99440135cd9e012d94cb012ae1990129179e01271ba701189fc600d64fc300cb0f8c00bd628100bcc88900af5a5c00abd30d009978f5008e8ae400242408001528ba0010041b
  | 7, 1 => 0x81475360801277907fc058607f760fd07cb813407c6446507b893450798ef0d07852a5a0750f592074e33b20749dc2007493bb1074686bf071ebcc6070b6e2706e0c14b06d1977a06be7c2e06a471e50694c235068dc3d40674bcee0672c3e806533b1406487f4b063c79fb063719b70632a5a5062c153d0620bd3c0614be9f05eae67805e0f05005dba0bf05d3351c05d2cb9505c6c8a205b8ad5a05b329cf05b2eac505aa94bf05a82a2b05a7c76305a5de470584bedf056af0ba0567fa5105406a46053be41f0533fba60532d2370524aa2c050cdc2204fa6d9d04e70ca904d4175504b1bc0e04ad5e0d04a65b0d047e8d15046f3483046531a9045ed36e
  | 7, 2 => 0xc94b27f0c809ee40c76b2fc0c7515ce0c6465da0c4d96010c3025590c2ff16d0c26e5a30c2225300c1b94cd0c0600430bd38b9f0bd00f4f0bb355150bb25d320b9db11b0b236e970b0d46330af5dfad0ae4e73e0adb1bc30ad79ab60acc9fe20aa50bd80a9cd3050a75aa570a6f545e0a5d2fbd0a5133e10a4b0a760a4a18090a3edfed0a3643350a1c88f40a0eeb570a01adfb09e616a009d69626097f4255096ac2cc095e84ee095b5a84094a91aa093a3eb9093426e0092d9a5f0918ed40090b2c30090422d808ec0de808eb11d108e7c17a08c04d1d08a938ef08a714d30895d519088ec9d5086df8bb0869cb9a08359101083137aa0828fed70821344b
  | 7, 3 => 0x112ec5f51117f30010fafe6d10ee966510de65df109959ad108dfb001082e40b107eac71107e292e106602d2105cb29610391595101cf3100ffae5910fcf05c80fcc143d0fb89c5c0fa403fd0f88b3880f86cbb10f7c4e400f78e0f80f747f2a0f713d840f5e8c8c0f51ae2d0f4f24830f4449ac0f250b2c0f232de10eeac9300ed51c0e0ed4fd100ed40be50eccb7400ec4bc360eb3ce750eabbbcd0e9b4d760e99059e0e60baee0e5684bd0e4d53920e499dbe0de050250dd6cf3b0dd55dce0dbee7360db9ad4e0db6ae630da2053a0d9adf510d8687440d55eedc0d52fdb80d4c96070d4b6ee40d37803a0d2f75e70d0b05da0cfdf2310cd48c5c0c9f1b37
  | 7, 4 => 0x16b5a5a3169ad4dc16942b50161b607615e3d4b915c0182415bf0bfb15b8d2ee15907a511586e4e015653d6815613a26155737d015572c4b15554fd0154ef378152b3c71152825e815236ee614d1b9a314b7c4bd149a4ea1148ebdcd145be6f1144ddb3d1425a52614236703141f8fdd140ddc32140d7af7140640e714061e1d13fda56313e81e5613e23a6c13b13c8e13ac2e7a13a768e4138eec7e138bc72e1383ce7913602ce51357233a133bd6551332ca01132f6d1512ed65f812e4a74a12a9817012a8906c129e49aa128628ed12819f611227f09d1205328f11ac345011a8ad8e119bc9621182c6e91174cb24115edf1811514c771149f2221142bc93
  | 7, 5 => 0x1ae777391acb72991ac720e31aa077081a985c9c1a81704b1a63bf4d1a42518a1a2448241a0a201f1a0397ba19f7a8a219ed676819d6e25419bfab7f19b45c241990580c19729319196f6736196c97d4196939d21954cdfe194a9f681946412719324a89192f3fd61929eff6191c8807190eaf2f1907eea118e1ea7318b26e22189eabce189a812518917f94188cd130187a62a61877b40718667dc9182077a4181b6ec817ec8ed517ebe64817e17fa417e0543f17d58bc317cbc60d17bd685317bc20f017919cb6178494c71772a8cc176a6ff91769b970176707ad1765f31f1747ce4017345874172babbb171ccc751714a0de16ed244d16c7550716c4ecbb
  | 7, 6 => 0x1ecad99b1ec8714f1eb1f0a11eb180c41eaca2dd1e9fd7d01e99e7201e82e74f1e495c2b1e1b2e8b1e0807f01df5c4f81df400891de93ccb1de8e6291de210981de04d2a1dd645d51dcc6a7a1dc4ed111daf8ff81d9ebe2f1d7550671d64beba1d1ff9bc1d1a31a91d10e4581d0839f91cfe81b51ce99b8f1cbc6c011cb356241ca711891c92106b1c8242da1c6ef0421c6686f61c5f3cfa1c3932451c3444581c313daa1c1160c61c02e4e51bf4dd061bf4b44a1bf318101bb028501ba9074c1ba123781b9086521b8f8cf31b8f4bc21b67bfdb1b5aa7ce1b57338b1b3609e11b2fe9a21b29613d1b249c4c1b13bb7c1b01564c1af7262a1af0de741af08038
  | 7, 7 => 0x2371f15e2363757d23450ca4232fdfb723176e0b2304dae022b0f35f22a39c5a228d43d42287964f22670883223ec96b222383cc220099e721f924cf21f40ce021f0ebfc21e29fbb21da66e821d7148121cfe53d21883b572185dc3721701c6821677a512164fee02161cccc2156469b214525f5213b8299213afd3d2132c46a212acd6b2118d8ca2112506520fee97020edd6ff20e5768320e11eae20dc7ec920d3d93220d1d0a420b14afe20af737b20814bc4207c3c6c20448ff3203f2ac8202b40b22014b8841ff874121fe54a321fe205301fd910571fcf4aa11fcef5c61fa9b9161f90ec081f904b671f4b79f41f2f304f1f0fd3db1ed593121ed2190f
  | 7, 8 => 0x292d555f292cb8d42929ecdb2920d6ee290c466228c5433128b7dffc289b6973289037b8287632fc286f845228508030283a5cab282e0aca2807443f27d6774d27d27a5a27c003a927af0de9279ca96f2794709c2773e486273c4f3c2730f4cd2724f3bb2707962226df5c3926d06c1026c65b7f26b6092926a6ede5267759e5264570c026144d3626099ed525f87f7325c7bf3b25c57f8825c5372925b75869257d279f2579079a256a2da72565128125613c15255eaa50252fa4c325044d2724fc8f4624f1d90e24ecb71b24d5ba0324bff09524bc32c924a4de9024946f0f246a0b8a2455a93a2405f5cc23f07cd123e4b78223e1233a23b0b50723aa1339
  | 7, 9 => 0x2e83174c2e80ed852e7ade792e79a6882e2316352e1add622ddbe4da2dd5e4112dd594182dca65fb2dc9d3762d8a2b0a2d81375d2d7eac952d528c3d2d4ca52a2d3b72e82d1928f62d0b08af2cfda1512cfd4cb22ceb381e2cc6b4a22cbfb75d2cafca952ca409f32c4e51f92c3fd6182c39acb42c2e786a2c13df762c0d41422c08fd222c05dd8b2c002f4b2b7e36a02b77caf02b5379482b343acd2b08aee72afbe5a92ae3339f2ad101ba2aca669f2ac5b9242a9e670e2a807e052a71ab6e2a71985b2a6bb0532a62b2842a551c522a46a0712a3e98622a20277c29d523c129c132f629bfe79b29a617f2297cc0d42968837429676491293af7802935e746
  | 7, 10 => 0x3456a4b434417343342937f4340c055d3403b3df33f8b6f933d8322e33c4b98f33be834033b8069c33b3dc6c33b2c29e33ac4949338c9ad2333fecef33036e7132d4864e32aa415a3294060a328aacd0327951d13276ea7c32681bf4322d9d313217679231da1a7e31d82ab231c32ec331b0b551316e3c87312d716f31226240311656bb3107d3ae30fb29e030fa01e730e763cc30dd7ceb30dd2abe30d3ff1530b123c5308f3f3f302f8f99302c87ea301e2274301c9a442ff39f242fd90f922fcef3112fcb51632fc216982fb61adb2fb2927d2fa75c792f76da822f56ff032f3d7c162f244e602f15f2d72f01ae5d2efbad942ef501342edd7aa82ed10623
  | 7, 11 => 0x3944bdf9393fefff39368b373929bb1a38f9c63438de45a83899b8e1387cf532382d8f77382b4aaf381819cc38168c59380acf4538019ffe37ff5c8b37f723b837b7d27837b130ac376a4f69374bf4fe374100aa3729f273372231663715fedf370a73e83709d18b3705812c36ff322836f8386a36f2504936f03f6536c90eb0368e6c5f366ba4ef364f2538364134b435dc57f135db239335d968a535ccf2f835bfff7d3597574d3592eb57358bfea635823129357d82c5355a85df3551a029354c0f9d3545db6c353ffe8935389f973532e67c35265444350e8d4334ea9d8534c7ce2534ae4d7b34824e4b346c53a4346766133459aef93457b94234570b1a
  | 7, 12 => 0x3eca17bc3ec4f5c93ebf5c103eadf8b13e9bf4f73e686bb03e51fe3b3e4fe5173e209aba3e1439d73e098a5f3e066e433e0108f43dccbcab3dc651123da473e03d964f053d927cff3d6b71c53d6a91643d68e4823d5edcee3d21d1683d1bf2473cfa499c3ceaa2313ce410fd3cbd1f853c9f81c53c83af333c7bdb083c6f81ec3c5fea2a3c5d338d3c54033b3c3a00f33bfbc27a3bd1ee373bcc4b8e3bc75aa43bc2caa43bbb8b303bab3e393ba453603b9858393b27d3a13b1fa0fa3b1437703b02a7df3aca73853aa0418d3a9e17353a99cd023a8e31643a8927f03a8916763a7a6f103a76391a3a6372fa3a53774939f7320a39f5ae2a39bb472c39adce07
  | 7, 13 => 0x451526ee4512459e450fbe9044e39bca44e3171544d8eb5a448f2a7c447f5f9c4421a80f441edf1f43ff470e43f299ad43e12dec43db200343cfd02243bdd24743bdc42543a70ae543a5743a43a4a4f94398ddee43662798435248cf4346ea6b433fa33f42f9159c42e4851042d3da7d42cb687442a5c7fd4266f78e424c735b423d3c4e4224a1e64222f01b4206349d41eec1fc41e6977c41bbd4fa41b76904418491fc417c5d42417ae7e74173da3e41588a4440fed52240eb971d40e06b1a40bc93b040ba3bb340a8a5e540a1669c408d440640811af0400633023fe1dd833fe11e263fbdbece3fbcee743f74bb453f73c4e33f36e8fe3f2c37c63efbbcfe
  | 7, 14 => 0x4aee95694ae809a44ad05e494acc55044ac781234abb17904ab651bf4a8e4a264a74d1b44a64fe6e4a4d8f334a07ce474a058ddf4a04c69849c16cfa49b6faac49a68b81499166484988577f49700ee1496afadf495faea7494f19304910e1cf48f220d548efca7f48b7e811489636af488041ea486b9cc54819470e4807b8db47ffdf4047a969a6477294e6473a6d9246e757da46e2ca6946da15bd46cd9c5046ba482546b17d4546b0993046a5aa934697f60b469151e1468beab7464f4da1463f6b2246373f9e462698db4623f110461814c6460ee11d45eb319d45e12de845d5b36a45cc75a245bd00e6459a7aba4566e491456621344561370c45477192
  | 7, 15 => 0x513f899f50fece0850fcb6f250fc017750f4e59f50ebe3bd50d3428850ca353950c6031e50b5442c50af841c50a7d0d150a37433509f8ca35067d0f35047ce89502eaa454fd1be924fc4d3114f968dac4f8a3cb44f87c10a4f5a6fd74f55c1734f09552f4ee29ddf4ed0ff924eabf50f4e8eef6e4e8393474e68e09d4e5a8cf94e3c11704e318c0d4e2ff7f04e2ee3624e2e2ce84e1ca4aa4e10be834defa2b84d453e1a4d15650f4cba213e4cacc4fc4ca0b7c64c8d80f44c7de44c4c6a49da4c3bfec74c2263b34c17e98e4bf87aaf4bef9b8c4be15cf54be144934bafb81c4b9c124d4b5abdb94b59e9114b45bfcc4b4480574b3060ba4b0721694afc9a30
  | 7, 16 => 0x56951586565e118d56335ecc563267f6562c126855f8209255f262bd55dcb79c55abb40855a973975593c9de557784d6555e780a5539a68b552ca0295522f610551157dc550d954955073dee54d197f454c849755478803b545cd27954465654542a9fec540efd8e540cc15553e2572653c3f8a453878570535def0f53561912534612f9533d603a532e0442530dd6955302965c52f219fd52dfc42352ceeebc52bc8da35271f78f52504350523c843952368d01522f6d7b52267abf5221cafa521aaf2252138bae520b52db52084b2c52083abf5200f47051f858f951e0511051c4dc1351bb968e5190112651750ba6515b0c33515ad697514d96cf5142489f
  | 7, 17 => 0x5d45a2725d03b9ec5ceb5e295cab1d725c92f3005c8704475c8048ac5c7c04cf5c4850ef5c46243c5c4539315c14ed2a5bf026f65bde734b5b9966485b791fcb5b7034a45b6d297d5b4c7f215b212d615b1760205b0742dd5affc35a5aef23a75aca5d735ab8a9c85a79a54a5a757c235a5fdbb45a2e99a55a0f56b15a07e1e659e3c8af599a9372599395ba5949efae594545ac5943b1655916f36a59166efa58e0007b58c7185158bd7e3858bcfd2358acce975874c9ef583699eb583429945830b881580aba2258039e4a57f1606e57e0996b57d412c657b0cc4c571648a45710d068570a8d8356fb2fd856f51c3656d3c25556ae68fc569d4e59569c48aa
  | 7, 18 => 0x6262777d62626a1b624a5f756245d47962415fa36214668b61d9161e61d28c4a61c37cf261b54b9061b1a3f561a59074617b542161609c4c61597ca761431a3c6142791d6139d0eb611d9ecd60c081b760b6159e608f820d608f0109608a602b6088d7de607e89b760483a30601d50b960140768600403e25ffed7895ff7d54a5fef18d95fdec53c5fc7fb7a5fb0237e5fb0106b5faaa4325fa624535fa2262d5f83829a5f63a4c65f1837695f16df6a5f13a1b05f00935f5effee5c5ef7b5895ecff8945ebdbb665eb338c75e86d97f5e6df5515e6b6bf55e4644e35e3900465e29836f5e214a9c5de69a595dadfbca5d97f1e35d915def5d6bedbf5d470a60
  | 7, 19 => 0x6983a78f69658b7469627b6269548d24693e0e7b6936857069273a41689eda766894954568832f496821124f6814c4b1680afefb680a94f067fcab5667d44f0c67bd3c8767a5dec4676ae4a96722c01367103ec567068df5670425a966f87fdc66f41fba66eb5a2f669093be668217dd667312616658320f664606fd65df9c0165dc67c365b9e4e5658fd573657bce9e6564da55655c4e5a6506604864f86a7064a6aa8e6493563e648c0613646287ce64545b1d64499c766412729763e1f7df63d37bfe63ccff8763965c28636b9dfc6366802663518439633cbe4b632c349262f642ee62e9c1c962d8cb5d62bc2e5c62b0a60762adb27b629b960b6287a976
  | 7, 20 => 0x6fef05cc6fc727d96fa224ac6f987e2f6f658ee36f43ea976f36b6b86f043d436efc04706ef35a186eec8df16ee8d5556ee55b736edf7c9c6eac48236e9f61156e9f0d0f6e86a0426e7696f56e4b952a6e3d60666e2ca2d66e2912af6e060c2e6da035b16d60d6bf6d1f9e616cf10f6b6cc833996cc270276cb4bf456c6b07056c5999e06c55ce416c453e1d6bee0e686beab1006bc738476ba8875c6b9ca6a46b77d9276b504f2a6b408f3a6b3af8516b3017626ada373b6ad9b6196ad97ffd6ad5748f6ac996826ac987926ac5e7666ac4e77d6ac103f16a8773836a7bb2e16a6b8ad86a161b4269f45ddb69c4a3f969be6e3d69bc6b2669b46fdc699fe53c
  | 7, 21 => 0x773d6e78773a3b4c77300fd376cc466276bbf7e376af784d76abcfae76a8ae26768b9554765f42f575f7d78c75f001ec75885984754f25c87537454074ce386a74bbcf377497a7197480d24774730a65746f8f6a7440dbf174391d8f7438a39874381a627404923d73ff5c9c73a86ee7739605b4739446207371dd9673609e997334bc7273328c427322a3cc730f6ab072fae8f172bc21e472ab5f4f72a6417172800926727f3775727e079d7278be20722f623071fe05ed71e21fda71d3a02871cee00e71c5b78b71c45d7b71c312f171686d2e710533a270fd72ea70f3945670cd5ae470cbec1270ac39d170a7275b70827fab7050cc067026e8ed700eb7ac
  | 7, 22 => 0x7e5eb0787e2fc5837e1ad5ed7e151cff7dabbaac7d80ec7b7d4a419d7d39201b7ce672987ce0aeae7cd889d67cd5b69e7ccd7dcb7cbd2ffa7cb55eb97c9266867c85f1297c43d7c97c3f68397bdfce387bd6da417bd66e1b7b8f7e127b5f89e47b5ee8917b31925d7b28e4477b2108ee7b103aa87af607237aba2e2f7a98c0657a63319d7a5120837a3b1f977a32e6c47a2269da79f15f8f79e6d0c779cd3ffc79c81d307993c5dc7983a4957976ef16795b686a795752d27947fe6c790cff8978ebe05e78de9bf378d0df787891b1e4788c2ff5786dfc59786a6656786337fb7862d689785ddb127853efe678205ff577de3c3077d9cbd577863a7877496a09
  | 7, 23 => 0x85f38ef1857df6d88577d8858574e55285695839850d645c84cdc56e84b1beab849fcae68498e7e78469e184844f1631844692f5841cbaf9841371a884135e958409e6148401ad4183f73f8a83e19bc583b377ea838cae8a834f36938346864d83461925833dca2282e41c9182b6236a82b5af53829f1014828f2ba38232e6648232a1da81a29664819c32b281957b358167be3481450cb28119fa028103242c80fd971480fcaa6180fac72880e5759f80c6784c80bc79ac80b8c97c806943d1805a568b80576af380458e7c803b4860803070bd80245b577fe457a97fcb0c4b7f91f7df7f3ae6827f348d087ed0a91e7ec9c7b37eb814087e9f37be7e9acbe4
  | 7, 24 => 0x8bfbe3e68bf35c008bb1328c8ba1dbf28b90331e8b7e8f3a8b5058e28b4987898b414eb68b3698a28b33bd8c8b2f2b7f8b277e8b8b246a3a8b226ac38b19b7c88b04dcb88ad5b1988ad241ee8abc62618a9de2f18a78a1178a1656d289c7447a89a6aaae8998ffc98997b887898c341e895dd9a18952d79488ef6b0288ed27e288dc7bf188d4431e88cdf3a2888b0dc6888486d1885ddb1f88567ac08844fe928833f5518808c2b587f2956287a82a1f8782d64e8779fbe08778f3be8778745f87772c7f875926028746a1cb8738119c8737715887276c6e870c485c86d960d486d42db286bb989c869aaed586489b9786453eb986355d73861a5c81860c2be6
  | 7, 25 => 0x95826379957a19a9956af0e495546bd095225003951eb3b894e879569486a72a94603ffe941fa7229419aea494135e45940b25729400e2b093e0b84b93d611bd935241a4934ff48a934f2dc49336a7449309a0c393075bb992f9ae4292e53e3792dddd6d92db4d9f92d1721092baeec892a41e069274f2959274a52892352ad991e1923691d39d7891d301e191cac90e91b813ea91a8cec7917d6985915e5498914ccf48911fadd9908305448ff0a8ab8f98755c8f6eb9328f432bff8f2f8aec8f07c6d88ec451bd8eb7eef38e9e33698e4b49138e1d627c8e0d0afe8db72a9c8d9225708d7869e68d0756338cf0a16a8cb5433f8c59870f8c13567c8c0b847c
  | 7, 26 => 0x9d78660b9d66305e9d2f0f239d246afc9cf1c6669cebfdea9cd157399ca75a479c926e6c9c8ba87b9c8ac0209c869c639c6d66999c0945a09c0635639bd7494f9b751e6d9b65def89b5a06fd9b53791e9b52b2589b3cd8b89af1f8a09af0fb9e9aeb76b19ae8c2cb9a9a44729a4707359a3fdc749a1dcd2a99850a42993636ee9934fd52991a12f1990cd04898a20661989a6e7d9897bb25987023bc986d91f79851bf2298455cd79836ef26980f33cf97e3684197a7d92797956ff4977cddc1977147d697562793974a5a399747c8749728c2da971f043a96f39f2996ed0cbe967c8c2e96517699964ecda796305e1095d6492b95cdd5a695c7433b95aba284
  | 7, 27 => 0xa7683111a76199bca73a9fe2a7352dc1a72b3a68a721479da715035ca6f57586a6e386d1a6d49e51a65571c8a5f87e3ba5f76dbda5ef34eaa5ef21d7a5da4240a5d62380a5cc6a95a57de989a5695ebba54714f0a4de7bb2a497b3aaa3db5ae4a3d38329a3bde632a3b71eeaa333f748a2f38e3ea2e7f739a2dee76ea2abd7d4a23d3a6aa22151bea214873fa1dfedcaa1c22db6a15def42a13530fba10922f3a0ba2447a0b577d0a0a58af5a08d943ca08598c0a0855b69a06bbb55a03a73baa039bc459ff515579feba4889f846c869f75beff9f67cab99f219ef39e99574a9e68ddc59e4513fa9df4f9a79debb0569deb9d439db837ef9daa7bcd9d8ffde0
  | 7, 28 => 0xb152b547b13c9edfb1200722b11cca9ab0e9a2f8b0e0351cb0dba452b0c95c27b09a7092b085131baffbd78dafcbe12cafb5dacfafb405dbafae9a9dafacb969afa392a4af7e5c2daf6bb838af5aa227af552038af359018af3327ccaf0603d3aee0d5deaed822e5aeb1faadae8e3c58ae8c1e47ae45eeb5ae118f86ae08364cadbb0c5bad5c62cbad4fc582ad4fb26fad1760b6ad09eef0ad0806d3acebc603ac77f2fbac2a5629abfc1d0eabea86aeab49c28aab3fb4afab377bdcaa687f22aa56a34aa9744f92a946f7e0a917ebcda89a1b07a89118d0a86cfacfa85af744a808a41ba7d11002a78eb2fba78974f5a77db8c7a77b3b4ba778c454a76b4f4d
  | 7, 29 => 0xbb49c479bac6d6c8bac6ac71ba924847ba4d6184ba495539ba47a138ba2fc850b9f78960b9a8cac8b9839c69b9713336b95bf854b94d0b18b9238bb6b91f90c3b8fa157bb8e49b11b8c1e75fb8c028f6b8a2641cb89f0619b8997bc3b8110090b80431b8b7c51bbdb7bed18eb7aef41ab75e26bbb758a4ccb6f40975b6f01593b6d59dc0b6c22164b6b5f28cb6af85aab6a6b661b62c130ab5ca4c10b5b94823b5af91d3b5902909b52bb7ccb5151766b4abb72fb4826f84b4728320b4659c05b432dd63b403b48eb3aebd22b34d471eb2a00218b28f99edb28cc84eb245d0a5b21cccbcb1aadc9eb1a29070b1918fb0b18896bbb18017d5b177d426b16daea2
  | 7, 30 => 0xc72a8082c722d832c6e637d6c6d9a3e1c6af14d6c69e7be3c66f499fc599a974c58eebc9c517f35dc50fba8ac4f09b0fc4b98e87c4443a21c3f04a81c38bd864c368bb42c35a0575c3583e79c29fa425c29f33dfc269577ec2157f87c1f6bcedc1732924c1438dfbc12b8c51c1002656c0ed612bc0e82d6ac005c2cec0033078bff60ab6bfd53b9fbfccba17bfc6c247bf48c4b4bf1f539ebf12365abee9f73abecb0aa5bebd2cbbbeab9042be620e8cbe54e56bbe390894be16890ebe12bb2ebd9624e0bd73ce20bd55ac4fbd189bfabd1857eabcf7f118bc7607b4bc4e049dbc29ef1dbc1fcf15bbfcd59abbf2c6b6bbecc5edbbce6b82bbbca07bbb9554cd
  | 7, 31 => 0xd3ef151ad3dc1b95d3d3e2c2d3a8e0f7d39eec29d36d52f2d342f70ad2edace3d2ca2b1fd2b65212d2b50bfad2a6e32cd28da698d2818fffd25fdb2ad25270bad227a095d1c7e360d1ba769bd18f4277d130e37ad111535ad0f3126dd0656311d0593b13d05129b7d01d5aded0042302cfb93b24cf6ae6fbcf363de9cf2e0516ce8368cace5b66c8ce46d685cdef810bcdb8e0f1cd8357a1cd66305ecd359d45cd2585ccccf8af74ccf29522ccbf29a0ccaf2f41cc67d89bcc5a0563cbf50b6acb69ce5ecb5012d4cb349801cae7dc61ca84926bca54dc08c9f8ee7ac9ac6cdec974095fc966dd57c928a34fc90dcec6c90b667ac8144c74c7cf9c77c76aca4f
  | 7, 32 => 0xe0a57a9edffb111edf64b5e8df550ee6de9849e3de91cd35de90a8c9de4f76e1de498400de3eec65ddf8560cddea6151dde58fc0dd29ad5edd2587bbdd2502e9dd22f5f6dcc2d6ebdcae849bdc7a461adc56894adbff3966dba270bddb9b557cdb491d5bdb23ac58da7d77d8da655f17da4e3c2ad9fde2d5d9cb3932d9a4f755d98f9349d96a2915d91eb794d8df48fdd8961c4ad871e3f2d80f767ed809fbf4d7eecd68d7e7ef97d7bd6d5dd7bcbfb8d793416cd74112a8d6951e9fd6827ea1d6666b99d65e32c6d5e6dcbdd5d51448d5aa7164d5a576d8d57fac65d53a0bd0d52c7513d5220327d4f171c4d466f399d45e380ed45296d2d420b052d3f88ffe
  | 7, 33 => 0xf556203ef535e655f4d90d55f42bd9dcf3f82decf39639ddf3782b78f311152cf2f55546f2c6f385f25261f5f21939acf2091ed0f1de31ecf153f5cff1195156f0ddb18af07b02c5f06e67e2efae69a2ef95be8def4e4fe0ef2c4c96ee9a1a7eee28865dee0296c1ed8d83bded105b43ece05157ecc20354ecb91f5fecaefd5dec9ca3e1ec309f4aec15bfe8eb8c4128ea50b532e9a37503e9840b59e9060583e897412be77177a8e72c0a9ce6d3c175e69d8a9ce69551c9e59d96b3e542f83be529538ce50cd6afe47777d2e42d1ab6e3dad3b9e39c43bce2d452cfe2cbffe1e2b50a36e2a3a791e2664f93e251264ce244b55ee1a30e15e14e448de1410c7a
  | 7, 34 => 0xfffea3a6ffa45b0bff1f3eceff0d80a2fe4fb680fdf3875ffda51dacfd99ff10fd682a30fc4e4806fc02cecffbb39904fba57992fb50f6a5fb2d2338fad3ffe0fabde7d5fa5d4e62f9f779d9f9a363a4f983ac7ef9542660f9008fb6f886c02cf82e5cddf7ae3710f760f6a9f7062731f6fb34a4f6b5bc52f62fb43bf61649e1f5ed84a4f5e05daef5dbf51a
  | 8, 0 => 0xf90e7c10f88aeee0f1c517e0ed96cbf0ecd7e060eccb7400e9187990e62c7b30e5b66e90de1f81f0db6ae630db3a33c0d4c5b2b0d359d660d31a8270d2c2e290cf6d6570cda57470cd4669f0c11c00d0bedd9ed0b8bbf6b0b5d6d290b203b970af1fed60aeb16150a9f6c030a5133e10a4a180909d69a7109c8d28f0907828d08cb2a350879d88b0801277907f0d02407e6419707a3890607852a5a07695452075d3abb07540f0806940e5506533b1405c078cc058c8cb80544cdf604be9b5d0499b2c1046cf47e045a056d0451cc9a0426a5410402104d03e5727602fbbdeb02f5fddb02183851020fff7e01dd076b01c0cf2f01737d8800f26ece002f4827
  | 8, 1 => 0x212bd53220bd10b42085ba6f204508b51f28e87e1eb180c41da0f8bb1d42c60e1d3ebfa81d0c61251cc1ea541c1a73291c1160c61c0b1db81c02e4e51b9b06e31ae554351a52295d1a44266019edd2a919b15e6819728323196939d2196926bf194d07b41917953718ed5c0818bc18ae18b98c20180f157b18097fbf1803566017c028151742223f174164871723715416ed244d169f5cd9169ad4dc1658ec56159b56a6155b070715303b8814c25be714445611141f8fdd140ddc3213ec0a3313b478a2133606d912fd05a512a036a6128177ed126ac74e11c9fc5911b6e00f116093e11106cdc71101c9f510eee49c10dfc44d10af5719108a8de8106602d2
  | 8, 2 => 0x36209e1535e35c6635db2393358f846f352b3a5934bd92e334bca48e33dbc03533c0c90033ac4949335495453284d74d327c9e7a3265f7993263f9b831c32ec331b30d7c315f0dca30a941483092a0e2307f0a653069bd2d30452eee300d39e92ff00c9c2f21b87a2f1583e82dc35a212dbb214e2d6782ad2cfda1512ceb381e2cc710002c9d909e2c8995d12c33b3742b5379482ad2a9b42a5066c529ac83962900b4f728a5bcb427a4a9782781934226dddbc726c74c0626b60929268e2ccc259565192547379b24f1d90e24c639ab24c4815c248349f2244d7067241a19e723937e8522f2b39022b3913a226d9e5f225227cd220a9a9b21f40ce021d460ea
  | 8, 3 => 0x48a30f48482cc71147e5621747aec13b477294e64749554c46e757da46cd9c504667b1cb465f78f84541e84844aae862448b58424488eff643cfd02243cb072843a4ce5743a4cbbe4307780a42de074342a809fe41e4c45341cd32dd417604ab414c634940fe68b240f62fdf409f8ab440957cd9408d44063ff1a89f3fd89f2f3f643da43eca17bc3eb72f933e51fe3b3e22f7d83de6e0fa3d9cd9ed3d41059b3d0bb5b13cc117773c8ae61d3c394efb3bcc4b8e3ba453603b8c25f93b6b92a33aa5adab3a9cdd1a3a2919be3a1aa6c2392a12193913ae5c3889bf72387f886f3860df7e38495668382614fb380b1a5e376a4f6936fa74a836aa15773661bf25
  | 8, 4 => 0x67e36ec2679b211f6716b47367103ec5664b1a3364ede01564d6e24c63e033f763e020e463d8096f62125aeb619f6a456139bdd86131850560c081b7608a602b604bbc7e6013f4555faaa4325e6214035c6c86d75c5597f65b8a9b545b1760205a9a33625a0f56b158bcfd2358652e3d56a65876567ab1f45619d07f555e780a5514da2a53fc1e2653ebb6ee538ed0be532569085310cae852d41b9452c6dafb52b235145164663951529dc4509f8ca3509cfade5046c4424fc5f4ae4f85907a4f4e6d214f2308104f1c75a54f01e97c4def43ed4cae6cf64c8d80f44c50a0f34c1021324bba97004b36c4a04b0d46544a258bc549e5240849dfd61949d837ae
  | 8, 5 => 0x82fc963681d2870381a2fbbd816c4ed88124f5e7810644fc80b1852280067e947fbb0c1d7f82a65d7f2d59fd7f1e4fa97e67abc27dcefbd27d601b887d57e2b57c3a52057b9abeb87a98c0657a076bf279ff8fe979cd3ffc795af53878e4f5a277cbd182779b444e773a3b4c770282c076e1ad9c76abcfae7673e45e7663a7c6764d3db575a337077584e273752fd48174e1c74f72f58c2c7278be20711403f87082196870227bd6700149d46f36b6b86ee55b736ea16f056e04382c6d7b8cdc6cd46e566cb455396c96dad26bf88c416bf5ec266bf2d3266afb3f026a866f276a75398c6a20792e69da4585699990036952e2d9690b0d3968f8c50e684ad96a
  | 8, 6 => 0x9deb9d439de491ff9d717a869b237b579839f57d97de4ccf9790a9e0977c745d97181da9967edfc896019b3795f9626495cb9afe95a70165956af0e495546bd09542aab194dbd1b49353153f93494f89928a0576913e368f90c13cd390943691902d5b0c8f95124e8f8b65ae8f66a91b8f0252678ed4acb68ea9ee8a8ea1b5b78dbf9f568d8425078d4f66ca8d29a2818cc0460f8cb80d3c8cac4f718c5bef5b8c53b6888c27a7848c0b847c8b9a7c8c8b3625d88b1d15ca8ae474e1895dd9a188c3fb8588a3b6dc8899f1fd881c49d6877f470c868acfaf8646d6de86229554861a5c818513d73f84fccbd184d8e40084d0ab2d84135e9583b31a7d8302b3d6
  | 8, 7 => 0xc242cba7c2157f87c1959e42c18ac36bc0edcc81c016ba9bbfd6d0e9bf9c689bbf942fc8bebd2cbbbe769f18be620e8cbd880469bd4946fdbcc844cbbb5f66ffba47a138ba427f45ba2b822dba11faf3b9653685b93140c9b8b93da7b800f691b7f96484b5e0fc76b4659c05b40748eeb25ec8e9b1f1f8aeb1838f47b158ad0fb14a7c74b141b29ab0b62913b0b06ff8afabcd08af359018af0a244eae6ff2a8ae08364cadcd7c31ad7136f2aba7945fab7128a0aaea7c7ea8aceb64a77db8c7a5ef21d7a57263d1a558841ea549f6c7a4c92733a4a77657a38fee89a203df1fa185d949a156df12a0c6aa12a08ce91fa039bc45a022680c9ee8568d9e60f45a
  | 8, 8 => 0xfffdfc59fe96364ffd76da79fcd4c3e5fc4e4806fbd7e007fbcfa734fab21684fa4e329af9294428f8350b36f8037aa5f61649e1f4da989ff42e45c1f28c5bebf0715766f04782b3efb5a3deee9a4055ee12c54deac36ef1e76e1fb8e68136c5e5f2c308e3cc9162e2760958e010dfbadfcb65f5df5c7d15de53bb01dc06615adb7c6105d992242bd7fdd228d5f72ec6d544585fd43a869fd35f5289d271ba71d111535ace63f497cdef810bcd0d9aa2ca5896e9c9ac6cdec98e47ffc90dcec6c88323f1c6dc9e7ac66c1ee5c634e73dc5825014c4cca2ac
  | 9, 0 => 0xfe971ab2f61649e1ee12c54de5f2c308d43a869fc708d5a6c68acfd0c02871debc1d1430ba47a138b40748eeb160e5e2b158ad0fb03b1c5fa42346308f8b65ae8302b3d677cbd18269904ec94e31041e46d9577144efaef6448b58423e51fe3b3d084ce73ba45360358f846f242a74e0196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeeeeeeeee00ee008888888888888888ffffffff00000000ff008800ff0088009999999999999999ff888888ff888888f0f0f0f0f0f0f0f0eeeeeeeeee008800
  | 0, 1 => 0xff00ff0000ff00ffccccccccccccccccaaaaaaaaaaaaaaaaeee0eee0eee0eee0eeeeeeee00000000ee00ee00ee00ee00ffffffffff008800eeeeeeeeeeeeeeee
  | 0, 2 => 0xffff0000ffff0f0f0f0f0f0f0f0f00ff77ff00ff77ffffffffff03030303ffff0000ffff0000ff00ff00ff00ff00c3c3c3c3c3c3c3c3ffff0000ff000000
  | 0, 3 => 0x33cc33cc33cc33ccaaaaaaaa5555555555aa55aa55aa55aa3333333333333333fe00fe00fe00fe00e0e0e0e0e0e0e0e0ff000000ff0000005555555555555555
  | 0, 4 => 0xfaf0faf0faf0faf0cc33cc33cc33cc33fafafafafaf0faf0a0a0a0a0a0a0a0a0f0f0f0f0f000f000aaaaaaaaaaa0aaa0f0f0f0f000000000ccccccccccc0ccc0
  | 0, 5 => 0xc0c0c0c0c0c0c0c0ffff8888ffff8888fff0fff0fff0fff0aa55aa55aa55aa55fffffffff0f0f0f0f0f0f0f0f0a0f0a0aaaaaaaaaa00aa00fcfcfcfc00000000
  | 0, 6 => 0xffffffffcccccccccccccccc88008800f0f0f0f00f0f0f0fffffffff88808880ffff0055ffff0055ffffffff0f000f00c8c8c8c8c8c8c8c8fc00fc00fc00fc00
  | 0, 7 => 0xff77fffefe0000fefe0000a8a8a8a8a8a8a8a800000000f0fff0fff000f000f000f000ccc8ccc8ccc8ccc8aaa0aaa0aaa0aaa000000000ffffffff
  | 0, 8 => 0xcccccccc00000000ccccc8c8ccccc8c8ccc8ccc8ccc0ccc0cccccccc3333333300ff00ff00ff00fff8f8f8f8f8f8f8f86666666666666666ffffffff0c000c00
  | 0, 9 => 0xf0c0f0c0f0c0f0c0cc00cc00cc00cc00aaa8aaa8aaa8aaa8ffaa0000ffaa0000aaaaaaaaaa80aa80f00ff00ff00ff00fffffffff88008800ffffffffccc0ccc0
  | 0, 10 => 0x1111111111111111ff88ff88ff88ff88ffffffffff00ff00070f070f070f070fffff000fffff000f0077777700777777ffffffffcc00cc00cccccccc88888888
  | 0, 11 => 0xf0f0f0f0f0f08080fcfcfcfcfc00fc00ff888888ff008800ccc0ccc0ccc0ccc0f0e0f0e0f0e0f0e055555555555f555fff000800ff000800ff808880ff808880
  | 0, 12 => 0xfafafafafafafafaa8a0a8a0a8a0a8a0cccccccccc00cc00fff0fff000000000fffffffffcf0fcf0aa88aa88aa88aa88fff0fff0aaa0aaa0aaaaaaaa00000000
  | 0, 13 => 0xa5a5a5a5a5a5a5a5f0f0f0f0fcf0fcf0cccccccccccc88880000000077ff77fffac8fac8fac8fac8fff00000fff00000ffffffff11111111fffcfffc00000000
  | 0, 14 => 0xf8f8f8f888888888aaaaaaaaaa88aa88ff000000ff008800ffffffff00ff00ffff000000ffff00ffff0f000fff0f000ff0fff0fff0fff0fffafafafa00000000
  | 0, 15 => 0xf8f0f8f0f8f0f8f0ffff0000ffff00fffffff8f800000000ffffffff88888888fcf0fcf0fcf0fcf0fcfcfcfcfcf0fcf0f8f8f8f800000000ff008800ffffffff
  | 1, 0 => 0x3030303ffffffffffffccccffffccccff00aa00ff00aa00ff00ff33ff00ff3300000000555555550f0e0f0e0f0e0f0effccffccffccffccf8f8f8f8f8f0f8f0
  | 1, 1 => 0xffff00ccffff00cc00ff00fa00ff00faffffffffaaaaaaaaffcc0000ffcc0000ff55ff55ff00ff008800880088008800000000000f0f0f0fff330000ff330000
  | 1, 2 => 0xff00fc00ff00fc00fffcfffcfffcfffc555f555f555f555fc8c0c8c0c8c0c8c0f0faf0faf0faf0fac0ccc0ccc0ccc0ccffeeffeeff00ff00ffa0ffa0ffa0ffa0
  | 1, 3 => 0x33ff33ff33ff33ff0000ffcc0000ffccff00ff00ff00aa000000ffaa0000ffaaff55ff55ff55ff55550055005500550000000000eaeaeaeaffffffff05050505
  | 1, 4 => 0xff550000ff550000fcfcfcfcfcfcfcfcff00ff00ff00cc00f0f0f0f0f0f0c0c022aa22aa22aa22aaffffaaaacccc888833333333333322223333333333223322
  | 1, 5 => 0xffaa0000ff000000f0f0f0f0fcfcfcfc00000000f0f0f0f0fff0fff0ffc0ffc0ffff0000fff00000ff00cc00ff00cc000505050505050505aaaaaaaaaaaa8888
  | 1, 6 => 0xfff00000fff0ffe0ffe0ffe0ffe0ffff00aaffff00aa00ff00aa00ff00aaff440000ff440000ffaaffaaffaaffaa55ff55ff55ff55ff0000000000ff00ff
  | 1, 7 => 0xeca0eca0eca0eca0ffff8800ffff88003333333333303330fffafffa00000000dd55dd55dd55dd55ffff00f0ffff00f011111111ffffffffffccffccaa88aa88
  | 1, 8 => 0xffff0033ffff00330f0f0f0f0f0a0f0affffccccffff0000cccccdcdcccccdcdff33ff33ff33ff33ffffffff070707070000ff000000ff00aa00aa00aa00aa00
  | 1, 9 => 0x3333333333ff33ff0f0f0f0f0f0f0c0cfa00fa00fa00fa00aaaaa0a0aaaaa0a00033003300330033ff0fff0fff00ff00aa88aa88aa00aa003332333233323332
  | 1, 10 => 0xffff00faffff00fa00ff00ff00000000fff0fff0faf0faf0ffff00ffffff00ff00007777000077770000ffaa0000ff00ffff0000ffff0055ffffcccc00000000
  | 1, 11 => 0xff00cc00ff00cc00000000fcfcfcfcfefefefefefefefeffc00000ffc00000ffffffffffff0000ffeeffee0000000000aa00aa00aa00aa0000555500005555
  | 1, 12 => 0xf000f000f000ffff0fff0ff00ff00ff000000ffaa0000ffee0000ffee0000aaaaa8a8aaaaa8a8bbbbbbbbbbbbbbbb2222222222222222fffafffaff00ff00
  | 1, 13 => 0x3300330033003300fffa0000fffa0000ffffffffffa0ffa0ffff00ffffff00ccfffff0f0fffff0f0ff00ff0000000000ffff88ccffff88ccffaaffaaffa0ffa0
  | 1, 14 => 0xfff00000ff0000000f000f000f000f000000ffff0000ff00cc88cc88cc88cc88cccc00cccccc00ccfffffcfc00000000ffff00ffffff0000aaa0aaa0aa00aa00
  | 1, 15 => 0xcccccccccc88cc88f0f0f0f0f0f0a0a0ff22ff22ff22ff2200000000fafafafacccccccceeeeeeee00000000cccccccc00ff00ff00ff00ccf0a0f0a0f0a0f0a0
  | 2, 0 => 0xfca8fca8fca8fca8fefefefe00000000ff000000ff00aa00ff00ff00ff00000000fc00fc00fc00fcfffcfffcfff0fff00055005500550055cccccccc00cc00cc
  | 2, 1 => 0xff50ff50ff50ff50ffffffffffaaffaaff00ff00aa00aa0000000000f8f8f8f8fffffffffaf0faf0f0f0f0f0f0c0f0c0ffccffccff00ff00f0f0e0e0f0f0e0e0
  | 2, 2 => 0xffff0005ffff0005ffff00ffff00000000ff00ff00cc00cc00000000ff00ff00f3f3f3f3f3f3f3f33030303030303030ffcc00ccffcc00ccffff0055ffff00ff
  | 2, 3 => 0xcccc8888cccc8888f0fcf0fc000000000000ff0f0000ff0fffffaaaaffffaaaaaaaa8888aaaa8888f0f1f0f1f0f1f0f1ffccccccffccccccffccffcc00000000
  | 2, 4 => 0xffffffff0003000305050505ffffffffffffffffaaa0aaa0ffcc0000ff000000aa22aa22aa22aa22fafafafafa00fa00ffff0000ffcc0000ffffffffaa00aa00
  | 2, 5 => 0x33ff33ffbb33bb33bb33bb3300ff00ee00ff00ee00000000fffafffaeaeaeaea00000000f8f8f8f8f0f0f0f0ff00ff00ff00ff55ffffeeee00000000
  | 2, 6 => 0xffffffff0000030300ff33ff00ff33ffffff000fffff00ffffffffff00aa00aaff00f800ff00f800ffff0000ffaa0000ffa00000ffa000000303030303030303
  | 2, 7 => 0xffff8080ffff8080f888f888f888f888f0f0f0f0f0f5f0f50000ff330000ff33f0f0f0f0f0fff0ffffff8888ff0088000033003300ff00ffffffffff00110011
  | 2, 8 => 0x7777777777777777ccffccffccffccff00cc00cc00cc00ccff880000ff880000050f050f050f050f0f0f0f0f0f000f00ff00ff00cc00cc00fffffafa00000000
  | 2, 9 => 0xffffeeeeffffffffffccffccff00fa00ff00fa000000000033333333eeaaeeaacc00cc00ffffffff333333333333333300000000fff88888fff88888
  | 2, 10 => 0xbb00bb00bb00bb00ffc0ffc0ffc0ffc0faf0faf0aa00aa00eeeeeeeeeeee0000ff00ff55ff00ff55ffff0000ffff888800000000eeeeeeeeccccccccc0c0c0c0
  | 2, 11 => 0xff000a00ff000a00003f003f003f003f0000ffc00000ffc08888888888008800ff00ff05ff00ff05aaabaaabaaabaaab00000000ffeeffeeff00ff00fff0fff0
  | 2, 12 => 0xf0f0c0c0f0f0c0c0fef0fef0fef0fef0fffff0f0ffff00000000fffa0000fffaddddddddddddddddfffffffffff0fff0ffaaffaaff00ff00fff0f8f0fff0f8f0
  | 2, 13 => 0xffffffffffff8888ffff888800000000ff0f0000ff000000ffcc8888ffcc8888f0fff0ff00000000ff00ff11ff00ff11ff550055ff550055ecececec00000000
  | 2, 14 => 0xff00ee00ff00ee00ff44ff44ff44ff44ffff00ffffff00f0ffff00eeffff00eeffeeffeeffeeffeefff5fff5fff5fff5fffc0000fffc0000ff0a0000ff0a0000
  | 2, 15 => 0xffffffffeeeeeeee00ff55ff00ff55ff00f000f000f000f000000000fefefefe000c000c000c000c00ff008800ff00880f0f0e0e0f0f0e0effffa0a0ffffa0a0
  | 3, 0 => 0xaaaaaaaafafafafa00000000aaaaaaaafff000f0fff000f0ffffffff8080808000000000fff0fff0ff808080ff808080cc80cc80cc80cc80aaaaaaaa88888888
  | 3, 1 => 0xfff0fff0ccc0ccc0ffff00fcffff00fcffffffff000f000fff88ff8888888888ffaaffaa00000000f0808080f0808080ffff0101ffff0101ffff0088ffff0088
  | 3, 2 => 0xffff8888ff888888fff08880fff08880f0f0f0f0fff0fff0ffff8888ffff0000f0f0f0f0faf0faf0ffff003fffff003fffffffff555555555555555500000000
  | 3, 3 => 0xff01ff01ff01ff010000fff00000ff000000000000aa00aa0000ffff0000ffaa00ff00ff00ff0000ff00ff00ff55ff55aaaaaaaaaaafaaafffff0808ffff0808
  | 3, 4 => 0x8888ff888888ff880a000a000a000a00f5f5f5f5f5f5f5f55050505050505050fffffffffa00fa00ff03ff03ff03ff0300000000aa00aa0000fe00fe00fe00fe
  | 3, 5 => 0xfffffcfcffff0011ffff0011ffffffff01010101ff00ff77ff00ff77cc44cc44cc44cc44888088808880888077770000777700000000ffee0000ffee
  | 3, 6 => 0xff550000ff55aaaaaaaaaabbaabbaaaaaaaaaaaabbbbffffffffee00ee000f000f00ffffffffff300000ff300000f0f000f0f0f000f00000ff880000ff88
  | 3, 7 => 0xffffffff13131313cccccccccccc0000fffff8f8fffff8f8f0f08080f0f08080f0f0f0f0f0f0f5f50000ffff0000fff0aaffaaffaaffaaffff330000ff000000
  | 3, 8 => 0x33333232333332320000ff000000ffffff00ff00ff008800ff11ff11ff11ff11000f000f00ff00ffffff3333ffff3333eeeee0e0eeeee0e00088008800880088
  | 3, 9 => 0xf000ffafac8c8fafac8c8ffffff88ffffff88fffafffafffafffaffffffff00001111ff888888ff0000000000fefe0000fefef0f0f1f1f0f0f1f1
  | 3, 10 => 0xff88ff88ff00ff0000ee00ee00ee00eeffaa00aaffaa00aaffff00ff00000000ffff0000ffff000fff80ff80ff80ff80ffff0077ffff007700ff00f000ff00f0
  | 3, 11 => 0xffffccccffffc0c0eeaaeeaaeeaaeeaaffccffcccccccccc0707070707070707f3f0f3f0f3f0f3f00101010101010101fffcfffcfcfcfcfcff000000fff00000
  | 3, 12 => 0xffffaaaa0f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0cf5f5f5f500000000cfcccfcccfcccfccf2f2f2f2f2f2f2f25555550055555500ffff333300000000
  | 3, 13 => 0xf0f0fff0f0f0fff0ffffaaaaffff0000f0f0a0a0f0f0a0a0fffffcfcfffffcfcfffffffffcfcfcfcffffffffffffccccffffff00ffffff00f0f0f0f0f5f5f5f5
  | 3, 14 => 0xffffffff33003300fcfcfcf0fcfcfcf0ffffffff00cc00ccfff0fff0f0f0f0f0fffffff0fffffff0ffeeffeeeeeeeeeeffffeeeeffffeeeeffff0c0cffff0c0c
  | 3, 15 => 0xfff0faf0fff0faf088cc88cc88cc88ccffffff00ffff0000fff0fff0fff0f0f00a0a0a0a0a0a0a0affffccc0ffffccc0eeeeeeeeccccccccccccccccccffccff
  | 4, 0 => 0xafaaafaaafaaafaaffffcc00ffffcc003333333333330000ffaaffaaeeaaeeaaffff0000ffff3333ff00ff00ffaaffaaffaaffaaaaaaaaaafffffffffafafafa
  | 4, 1 => 0xffffffff55005500ffaaffaaffaa0000ffffc0c0ffffc0c0eecceecceecceecc5555555555005500f0fff0fff0f0f0f0ffffaa00ffffaa00f030f030f030f030
  | 4, 2 => 0xf0f0f0f0a0a0a0a0fffffffffffff0f0ffccffc0ffccffc00f0c0f0c0f0c0f0cffffffffff00f000ffffffffffffff0000000f0f00000f0fddccddccddccddcc
  | 4, 3 => 0xecececececececec33333030333330300055005500ff00ff0f0f0f0f0000000033303330333033302222222200000000fffff0f0aaaaa0a0ffcceeccffcceecc
  | 4, 4 => 0xff0aff0aff0aff0affff0f00ffff0f00030f030f030f030f3333333333003300abababababababab000000000000ffffffffffaaffffaaaaffffffffffeeffee
  | 4, 5 => 0xffffffaaffffff00fefefefeeeeeeeee3333333330303030fffffffffffcfffc00000000000000ff3333333322222222eaeaeaeaeaeaeaeafcfca8a8fcfca8a8
  | 4, 6 => 0xffffffff0000ff00ffffffffffffaaaaf5f5f5f5f0f0f0f0fcccfcccfcccfcccf0f0f0f030303030ffff0000ffffff00ffffffffffffffaaffffffffc0c0c0c0
  | 4, 7 => 0xaa00aa00000000002200220022002200f0f0f0f0f0f000005544554455445544aabbaabbaabbaabbffffffffa0a0a0a0eeeeeeeeaaaaaaaa000000ff000000ff
  | 4, 8 => 0xccfcccfcccfcccfcffffffffffffcc00fafafafaf0f0f0f0ff33ff3300000000fffff0f0000000000505050555555555ffffffaaffffffaafcfcfcfcf0f0f0f0
  | 4, 9 => 0xfcfcfcfcf8f8f8f8feeefeeefeeefeeef0f03030f0f03030ffaacc88ffaacc88f0f0f0f0c0c0c0c0f0f0f000f0f0f000ffff4444ffff4444ffffffff0c0c0c0c
  | 4, 10 => 0xcceecceecceecceeccffccff000000004444444444444444ccccc0c0ccccc0c0c4c4c4c4c4c4c4c4ffffff0000000000aaaaaaaaaaaa0000fffffcccfffffccc
  | 4, 11 => 0xffff5555ffff0000ffecffecffecffecffff0505ffff0505ffffccccffff88885555555544444444fffffffffffffff080808080808080803232323232323232
  | 4, 12 => 0xffffeaeaffffeaea0f0f0f000f0f0f00ffffffffeaeaeaeaaeaeaeaeaeaeaeaeffff0000ffffccccfefafefafefafefa0000000005050505ffffffffcccc8888
  | 4, 13 => 0x333300003333fffffafaffffaaaafffffafafffffafaaaaaaaaaa0a0a0a03333222233332222feccfeccfeccfeccffffeeeeffffccccffffffff44444444
  | 4, 14 => 0x3333ffffffff50505050babababababababa005f005f005f005ffffffffff000f000fefefefefcfcfcfc0000000055ff55ff0f0f0a0a0f0f0a0a
  | 4, 15 => 0xeac0eac0eac0eac0ccccccccccccfffffaaafaaafaaafaaadddddddd000000000003000300030003ff0cff0cff0cff0cffff0000fffff0f01111111133333333
  | 5, 0 => 0xaaaaaa00aaaaaa00a0f0a0f0a0f0a0f0ccccccccddddddddffffffffcccccc000000000000330033cfcfcfcfccccccccccccffccccccffccff00ff00f000f000
  | 5, 1 => 0xffaaffaafffffefefffffefe00ff00ff00f000f0ffff5050ffff5050fffff000fffff000fafafafaaaaaaaaaffff0a0affff0a0aff00f000ff00f000
  | 5, 2 => 0xfa00fa00fa00fa00000033000000330f0f0f0f0a0a0a0affffffff0a0a0a0aff003300ff003300ffffffccffffffccf0f3f0f3f0f3f0f3ffffc8c8ffffc8c8
  | 5, 3 => 0xffaaeeaaffaaeeaaeecceeccaa00aa00ff00ff0055005500ffaaff88ffaaff880055005555555555fcfcfcfcccccccccf1f1f1f1f1f1f1f1eeeeeeeeeeaaeeaa
  | 5, 4 => 0xfffffcf0fffffcf08888888800000000aaaaaaaaffaaffaabbbbbbbbaaaaaaaa0077007700770077ccccccccffccffccfffff0f0ff00f000ffccffccfcccfccc
  | 5, 5 => 0xf0f0f0f0f0f0000ffffffffff00cc00ff00ff00ffccffcc00005f5f00005f5fff30ff30ff30ff30ff00ff00ff33ff330e0e0e0e0e0e0e0eaaafaaafaaafaaaf
  | 5, 6 => 0x1515151515151515ffff0f0fffff0000ffffaaaa000000000000000011111111f0f0f0f0f0f0ffffccffccffcccccccc1133113311331133ffffffffffc0ffc0
  | 5, 7 => 0xaaaaaaaa22222222555550505555505000000000fffff0f0cccccfcfcccccfcfeeeeeeeeeeeeaaaafafafafafafa0000fafaf8f8fafaf8f8eeeeeecceeeeeecc
  | 5, 8 => 0x8080808080808080000111100001111aaeeaaeeaaeeaaeeffffeeaaffffeeaaffffccccffffcc00ffff5500ffff550000000000ffffff00ffffffa0ffffffa0
  | 5, 9 => 0xb0b0b0b0b0b0b0b0ffff5555ffff5555fffafffaffaaffaafcfcfcfca8a8a8a8ffffffffccccc0c00000000f0000000fccccddddccccdddd3322332233223322
  | 5, 10 => 0xffa8ffa8ffa8ffa8f0f0f0f000f000f0eeeeeeeeececececfcfcfcfcfcfcf0f0bbaabbaabbaabbaacccc4444cccc4444ffffcc88ffffcc88ffffffff00550055
  | 5, 11 => 0xfffffffcfffffffcffffffffffffa0a00000000000000f0feeeaeeeaeeeaeeeaffffffffcc88cc88fffffffffffffafaffaaffaaffaaff005454545454545454
  | 5, 12 => 0xffccf0c0ffccf0c0fff8fff8fff8fff8eeeeeaeaeeeeeaeaffeeffeeffccffccc000c000c000c000ffffccccaaaa8888ffffffffeecceeccffffffffff88ff88
  | 5, 13 => 0xffffffffff00aa00ffaafaaaffaafaaaffffccccff00cc0003330333033303335550555055505550ffffffffc8c8c8c8ffffffff00f000f0f300f300f300f300
  | 5, 14 => 0xfffffffff8f8f8f8000033330000ffffffff1111ffff1111f0f0f5f5f0f0f5f5ffccffccffccccccfffffff0ffffff00fffefffefffefffefff0ccc0fff0ccc0
  | 5, 15 => 0xff00ff0fff00ff0f0000050500000505fffffcfcfffff0f000000f0f0000fffffffffffffffff000ff00ff00ff00ffffffffffff00003333fcf8fcf8fcf8fcf8
  | 6, 0 => 0x110011001100110000000077777777fff0fff0fff00000ffffffff00000f0fffffffeeffffffee0000000088888888fffffff0fffff0f0fffffffffefefefe
  | 6, 1 => 0xfffffffffaaafaaaffffffffffffeeeeffaaffaaff88ff88
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2004003
  | 4, 0, 0 => 0x14020040c40080102c0a402402004084014020040740100100006401404004034
  | 5, 0, 0 => 0x506425038245000050642303822506401084070380d600005064010801850000504c0d07c1650001303c010341c5000130480e0781650000504c010741c500009008010380d50000504c1b0680650000f064010380d5000050100e0601650000f0040e034175000050380d0581550001404c120440d50001003c010380d5
  | 5, 0, 1 => 0x37064010d80d5000130483503818500034064010380d5000050cc010382c5000320640e0601650000504c1b0c4245000190a0300bc0d5000050b812004035000040040802c06500005064010382c5000050b402004085000050040e0b01750002b010210380d5000050642a038295000190a0270380d50000504c01098185
  | 5, 0, 2 => 0x32064010341c5000130040e078435000050644203839500005048190044150001303c0e0341650000504801104175000130040d07c385000400640e034165000050640101c065000040040e0343f50000504c1200c165000050483e0bc3d5000190040e0343c50000504c3b0e8395000040040e060385000010380d054385
  | 5, 0, 3 => 0x504c010980d50000504c0e0b016500005064010800d500005130010382c5000090100102006500005064010384b5000131280e034385000490640e0341650001306c0102c065000050100e034165000480640111c0d500005010011180d500005064011140d5000050081202016500012064011100d50001200444034175
  | 5, 0, 4 => 0x130040e0b038500005158040040850005501402004085000050640e03454500005008010204350000514c4a0380d50000504c121041650000504801020525000040040e034385000020480102038500051064011400d50000504c0100c43500005004080181550000504c4f1384d50000504c3b030065000130480100c385
  | 5, 0, 5 => 0x1304801104385000130480102c0350000504c5b13862500061064010386050000901001038185000050105f0380d5000050645e0bc0d500005174010380d500005008011700d50000504c5b02806500005064010385a5000051640e03416500005160010380d500005048190440d500005010010185750000504811034175
  | 5, 0, 6 => 0x5008010200a5000190040e0346c50000504c6b13824500005064010e8395000040040b0380d5000051a84a0380d500002048010200b50006904c12004035000050040e0601550000504c01104435000190040b02806500068064011700d5000050646703866500005008011940d500064064010800d500063064210380d5
  | 5, 0, 7 => 0x40a0010380d5000130481103438500012064350380d50000506401030065000050483e068065000120d40e034175000051c8710380d5000130480102c415000190380d0583c50002b064210800d50000504c4a038185000050640108022500013048700386f50000500804004085000191b80e03438500005010011b40d5
  | 5, 0, 8 => 0x1304801110185000120f80102c0650000504c12004035000191e8210380d5000040380d058385000041e4010380d500005008120045750000504c121bc1c500078010010380d50002b04c121dc085000050642003416500005064011947650000504c11034435000750040e034385000741cc010380d50000504c300bc4d5
  | 5, 0, 9 => 0x5064800380d5000090100e034165000050644a0380d5000051280e0341750000400408018385000191fc0e0343850007e03c010380d500005010010601c5000191c001038395000130d40e03443500005010080181650007d010010380d500005008120040850007c064011940d5000050647b0c40d50001900420034385
  | 5, 0, 10 => 0x504819004035000050480100c175
  | 6, 0, 0 => 0x8d230120040e1818001a012064010380d600051014190040d0718000148b064010381860000504c1b0040e061800064010380d228386000130840e03443225800014880480e03416600013048010381821d80001486214010341c60000504c120a80e061800014130480103006600013210010380d0e180004c12004600708360000504c120380d20980004c811c0011380d6
  | 6, 0, 1 => 0x9804c12038180598000141325c010341c60000504c960ec5c035800014190040e03495600055014190a80e035800014190040e2500d600005064930040e035800014190040e2480d6000120040802c0605d800244190040b0380d600005040900040e03580001413048010881c600012010010380d0e1800014530380d0584360008f048010380d0e1800014130040e0348e6
  | 6, 0, 2 => 0x51a8010341c10d80001413048010200360000504c120040d2858001541303c010380d60003204c120341c0598000141304801034a06000190040e0349f0e1800014120040e0349e60002b04c120840e08980004c9d0040e0343860000504801038182718000141326c012681c600005240190040e035800048190040802c06600013048010380d265800014120f8010341c6
  | 6, 0, 3 => 0x50100e03406059800014132a8010601c60000504c01038a810d800014130480e1bca960000504c122900e2a180004c68048010341c600019004210386503580029c120040e06038600005040122982f03580001413294a40380d60000504c080181610d800014191380d07016600005064010380d28d8000141316c0a0380d6000050cc120040d071800288130480111c0d6
  | 6, 0, 4 => 0x132a8700040e03580004cb8048010386060000523c010380d10d800048010380d2dc3860001004801038180e18000142e0480e060166000052d8190040e0358002d4010380d10c3860000504c010380d2d1800014b3048010381860000504cb2038b10598001d0190040e034b06000052bc120040d07180004c122b80e034ad6000052b0190040e0358002ac120040e034386
  | 6, 0, 5 => 0x50483e2982f0358000141325ca60bc0d6000be048010380d0e180001412064670901c60000504c120040d2f58000dc132a80111c0d600098048190040e0358002f02d064010380d600005064012ec0e0618000141219c24070176000052e8120040d0718000dc130480111c76600098048010380d05d80001453048010380d60001304801020062e580004c2d0ec0e060386
  | 6, 0, 6 => 0x1302c0e0341610d800014130480e034c66000050b4af0040e035800014190040802806600005314850040e03580001413048011947660000504c12004c40358000b8040040e0343860000530c1900418071800014332c801038c06000c204c120040e0358000000504c120440d5000050480e06016305800014132c8013001c600055014040040e03580001419004bf0380d6
  | 6, 0, 7 => 0x513012038180598000141933401038186000190040d070430e18000141304801118cc6000190040e034390e1800014130040d27ccb600000014040040d0714000a0010380d10c176000010341c10c170e1800014a70040e06043600005328190040e0358000ac132c821038c0600005064010380d3258000141304801034c8600005064270380d059800014c7048010380d6
  | 6, 0, 8 => 0x37014190046503580001404004080380d600005048010341c34d800014120040e034d2600005344120040e0358003401304801038a8600005064010380d33d80026013048010341c60000504c120380d339800014010380d10cb7600005040010381810d8000142e0b43b0380d600005064011700d071800014190380d058b06000190a0010380d10d80004c1200418070386
  | 6, 0, 9 => 0x504cb22982f30180004c010380d10cde600013048dd0040b0198000640102c0a0380d600005370120040d07180036c05010010380d6000da230120040e0358000144c0040e034d96000052a8010380d361800014d7048010380d60007404c0103818359800014d5064010380d60000504c120800d059800154190a0010380d600005350670382410d800154190040d070386
  | 6, 0, 10 => 0x55040ea0040e06180001419004650341c6000053a4010380d10d800014e8064010380d6000130ec0e034e70e1800014e6064010380d600012394010380d0e18000141206401388e16000130a0010341c10d800014e4048010341c60009b064010380d0e180004c120a001038e360000504801388e105d80004c850040d07038600005380190040e035800014130040d070df6
  | 6, 0, 11 => 0x553a8190040e0618001a8120380d058386000053c4010380d10d80004c122982f0603860002b0b8120840e035800014190040e034f060000504cc3034ef059800014ee048010341c600005350010380d2d1800154ea0040e060176000ed014190040e035800014330040e060436000053b0120040e0358001f8120040e0343860000504c010601c10d800014eb010010380d6
  | 6, 0, 12 => 0x53dc120040e061800014190341c058f660002b048210380d3058001d0050640e034166000050480e034163d58000b8120040802c06600005064010380d08980012405064010380d600013368120040e18980004c120040b3d00d600005048010341c3058000ac130840e0604360000504c8113818059800220120040e03438600005218013cc0d10d8003c8132a8010380d6
  | 6, 0, 13 => 0x504012004ff03580004ca60a02f034436000190044e0341c0e180001413048fe0341c6000053501200408019800014fd064010380d6000052c8190040e0a5800014ba0040e06043600051014190380d05980004c120040e034fc600013048013ec0d3e980004c010380d10c3c600005218850380d05980004c12038600588360000504c010380d3e580001413048f80e80d6
  | 6, 0, 14 => 0x50647b0040e03580001412064013fc0d60006904c120040e0358000ac4c048210380d60003204c120040e0618000147e0040e0344360000504c010382c40580001413204010341f6000050483e0380d05980001412004ff03417600005230120040e135800154133a8010601c60000506401039000358000141325c0e034166000190a0010384e03580004c010200610c386
  | 6, 0, 15 => 0x504c1216c0e06180001413049070bc0d600012418010380d05d80004d050040e0343860002e04801038180e1800048700040d0701760001304870038242a58000141201001020066000132c801038b10e1800014330480e0341660005504d040040d071800014190040e035036000051a80e0341610d80001502064010380d60000504ca60bc1810d800010010380d018386
  | 6, 1, 0 => 0x5064710040e061800438134340103860600013048010380d43180004c121e8210380d60010b04c120840e0358000148c0490a0380d600005064011380d32d800014af0480e03416600012065060040e035800014132a80e06016600005424190040d071800014132a9080380d6000050044e034cb05d800048191c0010341c600005048a60bc0d30580001419094010380d6
  | 6, 1, 1 => 0x50481944c0d449800014190040d071146000551f8ea0040e0358000144c048a60bc0d60001909c010380d0e1800014190040e0a406600005049130351205d800015110040e034436000050b4190041807180001413048011704d6000d40480102c0e0358001448d064010380d600005440120040e0358000480103818304386000130480802c060598000150f06401038186
  | 6, 1, 2 => 0x5464040040e03580004c1219c0e090fc600013048790040e06180015518064010380d600013049060040d071800064010380d0e0b060004c04801038180e180004cbc0480103839600005230120040801980001517048010380d60000504cb2038c005980001516048010380d600005064010380d4558000b4191c0010380d600005350010601c10d800049060f8010380d6
  | 6, 1, 3 => 0x373500111c0d10d800000050100e03416500005048010391b361800014130490847c0d60000522c190040e0358000380d0584305c38600013478010380d10d800014010380d10d1d600005470850040e46d8003c8130040e0344360000504c124680e035800350700040e0344360000506401038360358000dc2d0640111c0d6000050b8010381810d80004c68204011380d6
  | 6, 1, 4 => 0x504c124880e09180004cbc048010e80d60000504c1b00431035800154190380d058386000050480e0341634d8000dd210480111c0d60000504cb2004ff30180048005064010380d6000050040e06043305800260130480e0341660000504c1200408105800014190385c034166000050b8040040801980004c120381805838600013048010800d0e18000640e0341610c386
  | 6, 1, 5 => 0x12804c120040d07180049c13048010380d600005130010381810d800048010380d49817600005350120341c05980001419004c00601c600013048010381e20d8000480102c0e0601760000504c12004760718000c805064010380d6000bc1a8120040e03580049405064010380d60008c0480102c0e03580001524048010341c600005218120051f061800014190040d48c1c6
  | 6, 1, 6 => 0x130487000408019800014130490a1940d600005064010392e035800048190040e035266000130a00e0341610d800014130040e0352d600005390120380d05980004c120040e0352c60001330c01034ef0e1800048014ac0e034176000050492a0380d05d80004c0d0701610c386000120640102c0e061800014134a4010380d6000132140e034160e1800014130380d058df6
  | 6, 1, 7 => 0x504d080380d10d80000005064010800d50000504c010800d10d800014130480e0346f60002b04caa0840e03580004c810044e06038600005064010341c39d8000142e0480e03416600012064014ac0e035800014120652a0380d6000054c8120a80e0358004c4120040e0343860000504c120bc184c1800014190040e0352f6000190040e06038451800014530ec0e034e76
  | 6, 1, 8 => 0x141300426035400218850040e034386000053984c0040e03580001535048010380d600134014190040e03580001413274011b40d6000050b9330040e03580001413048670e8246000370640111c0d301800014ee0480e03416600005218850051f0358001d0190040e034386000120040e034f50e18000141303818058436000050640e1940d05980001419004501380d6
  | 6, 1, 9 => 0x1304801038182e580004d040040e034b060000504c960c02f035800014190040e060f66000054e8120040e03580004c120040b0601c60000504c1b19c0e091800014190040c0380d600005064010380d4e58004e013048010380d60013704c120040e035800014130040d071366000050483e0680e035800144190040e034386000050480e0341630580004cea0040e060b06
  | 6, 1, 10 => 0x5504cea004200358000640e1380d0583860000506401034b1071800014130b53e0380d600033048010380d0e18001a8010380d10c3860000504c124f40e03580004c120040d0703860000504caa2982f035800014010380d10d3c6000e0064700040e03580004c120052b0341c60000504c12388e10598000483e0040e034386000050653b0040e03580004c970040e034386
  | 6, 1, 11 => 0x121c00e0341605d80004c010386010c8360005504d040380d0598000151c0040e03536600055015310040e03580001412064180701660000504c121180d0598000ac05010010380d6000050040e034433d5800014190380d05942600005048180701605d80001541064010381860014004c120040d071800154133a80e060166000054fc010380d10d800014190040a038186
  | 6, 1, 12 => 0x1206467038240e1800528120040d52417600005064010341c36580001548048010380d600037048470341605d800014120040851c1760000504c01038c0405800048670382405c386000da048190040e035800014130054606145600005424190380d05980001544048010341c60000513012004ff035800048191c00e034166000da048010380d05d800014190040e035436
  | 6, 1, 13 => 0x504c010341c10d8000142d0640e06016600012004470341753180001413048a40341c60006904c12004180718005281206401035496000050b41900420035800000320640e0341650003204c0e0341610d80004cb20040e300386000050640152c0e03580001481010010380d600005008120040d071800014120040615c176000370481911c0d0598000141206401021476
  | 6, 1, 14 => 0x52d4120040d071800014120640e090a960000004c120d40e03540001419005501380d600013048010380d53d800538133a8011940d6000050640e03416451800154ea0040e034f56000050b43b0341c05d8000142e2a8010380d6000120640111c0d53180004d4d1c0010380d6000050480e090a905d800014330040e0344360000504c123fc0d0598000141206401018576
  | 6, 1, 15 => 0x5558190040e06180004cda048010341c600005065550040e035800048190040e03551600013048700341c0598000142d1a83b0381860000504c12005540198000141354c010341c6000054c8120040e061800548120040e03438600000010010380d0e14000142d510010380d6000050b4190ec0d07180004c680040e034436000053500e0601610d800048010380d05d516
  | 6, 2, 0 => 0x5064010380d571800014670382410c176000120040e034d30e1800014ba0040e0344360000504d5b0040e03580004c120840e0608960000504cc30054603580001413048010395a600013048700040e0e58000141919ccd038246000050b4020040e03580004c010200b0184360000504c4e0341632d80004c120040e03559600005560190040e03580001419005570341c6
  | 6, 2, 1 => 0x5048190040e13580004c120040d071516000130040e034df0e1800350120a0010380d60000504c2d0ec0e13580001561064010341c6000d4048010341c0e1800014850040e0351b600005048010384d05d80001560010010380d60000504d5f0380d059800014190040e0355e600005064670382410d800014120040e0355d60008d04801038603058000142d0644f0380d6
  | 6, 2, 2 => 0x504ca50040e06180001419004471700d600013368b20040e301800014d40480103818600005220120341c05980004c121c0010e80d60002e048010380d0e18000141304908020066000190a0300040e0358002344c048010386060002b048210341c05d800014191ec210380d6000051a81200418071800154050646703824600005434190040e061800390120040e034386
  | 6, 2, 3 => 0x50640e0341639d800014124280e034176000050640113831035800014130480158ce260001306c700040e03580004c121ec700380d600005040124280e035800260130040e03443600005064300040e0618003b8120040e03438600162190190040e0358000146a424010380d60006a048700040e03580004c010381810c386000190040e1940d0e18000ac12064210341c6
  | 6, 2, 4 => 0x1404c120bc0d4c180001419598010380d6000051c8120040e03580001413048011341c600005048194280e03580001565214010380d600005048040040e061800014120040e03564600055064010840e06180001404298010380d6000120040e034c10e1800014010380d10cd36000371a81200447035800014530b43b0380d6000090b8040040e0358000150f064010380d6
  | 6, 2, 5 => 0x5040120040801980004c125ac010341c60000530c190380d059800014135a8010380d6000052c819004c00718000146a0ec0e034e76000055a4120040e035800014132740103818600005350010341c10d80004c12004e2384386000190380d058f60e180004c12005680341c60000504c1216cf40358000141304967038e36000130480102050181800014b2004c0070176
  | 6, 2, 6 => 0x50b85604801021800048010601c05c3860000523c010341c10d800230120a0010380d600005010010840e035800014120f8010383d600005258190045c035800014130040d070b46000050b8010380d10d8000acd40840e034436000055b4120380d059800014130b43b020066000130480b0381805980001491064010380d6000055b0120040e035800014130380d059366
  | 6, 2, 7 => 0x531c120040d07180001572064010380d6000050483e0040801980001571048010341c600005064670384e09180050013048011180d60000504801038182dd800014190380d2c4166000055c0120380d059800368e4048010380d600012064010601c0e180004c1200446034386000052ac120040e06180001453048010341c60008d04c810044e1818005bd6e048010380d6
  | 6, 2, 8 => 0x1404c120040e0358000142e010010381860000504c120380d5e5800015782a8010380d60000504d774200e0358000157606401038186000685c4120040e035800040120040b0380d6000055d4010380d10d8000142e0040e034156000055d0120040e03580004c121fc0e034386000050b8120040615d80001413004e23844360000504d730040a019800014190040d071456
  | 6, 2, 9 => 0x12804caa0040e035800014020480e034166000d40040e060430e180001413048010380360002b064210380d301800014130040e0357a600005004180704305d800014190380d058d960001304828004180718000ac13048210200660000504cfe0380d10d800015440480e03416600013048013fc0d0e180004c120040e060de60002d06401038180e18001542e3a8010380d6
  | 6, 2, 10 => 0x504d730044e189800014b50480e034166000120f80102c0e035800014f104801038186000130044e034cb0e18005fc130480102c0660008d04caa0040e181800014130040d0717e60000504c710341c5f580004c120040e0357c6001620141900420035800014130380d058436000052048c1380d059800014190040e0357b600005064010601c10d8000141300446034436
  | 6, 2, 11 => 0x504c1202147059800610120040e0341760001304913035120e1800014e6064010341c6000190040e0343860d800048010380d05cfc6000370640111c0d10d800000050647f0380d5000130480102c0d07180001582048010380d6000055c4122982f0358000141354c0e0341660000506401039810358000dc0111c0d10c1760005501419004180718005fc130480111d806
  | 6, 2, 12 => 0x12804c120051f0358001a4120040e03417600013048a60a02f061800014130ec0e060e76000053c4010341c10d8000142e0485f0380d600000014040040801940001585048010380d60000504c120185705980061012064010380d60000504c121280e035800528130480d52416600009010010380d01980001413004ff0344360008d04c120040e079800048190040e034fc6
  | 6, 2, 13 => 0x51a8120042003580004c120380d059516000052301216c0e03580004d8b048013fc0d600013418010380d10d805008120058a0380d700005624120040e035800015880040e03443600069048190040e035800350120380d058386000051f8120040e06180004c700040d070436000135ac010381810d80004c851c0010380d6000130480103987619800014100480d070166
  | 6, 2, 14 => 0x1363c120044703580001413534010341c60005504cea004ff0358000141344c0d44843600005638010380d10d80063405064010380d60005504d8c0040e03580004cb20040b038c060000504d770040d071800064010380d39c386000050081200408039800014880480103818600120064010840e0358000146a0480e06016600005048010200634d80004c0f0040e034b06
  | 6, 2, 15 => 0x52c819038c0059800014010380d018156000053500e0341610d800015940040e034436000052c80e3001605d800014130480e13416600013049930380d0e180058805064010341c6000130040e035360e1800014191ec010341c60006904c120040d071800014120380d0589e600055190190040e03580001592048010380d600005390120040801980064413048016401c6
  | 6, 3, 0 => 0xe40480102c0e035800014190040d0a41c6000120640e060160e1800014530480e03416600013048010380d0798000480e0601605c3860000523c0e0341610d800014b2130013001c60008c0480e034160e1800015210480e03416600005048010200630580001413048230800d6000191c0010384e0358005882b064210380d60012804c010380d10d800014132a8a40380d6
  | 6, 3, 1 => 0x50b4191080e035800014130482a0341c600005328190380d05980004c014ac0e034436000190040e034d90e1800014134a80e034436000130040e0352610d80001419654010380d600144048010380d0e180004c0102c0e06043600005064010382909180001413204011384d60002e0480102c0e03580001413010010341c600005204011380d27980004c1203c010380d6
  | 6, 3, 2 => 0x504c814284e0358000b43b0380d05c3860000504c840040e03580023412064011801c60000565c120040e0358000148c0380d0584360001304818070160e180001596048010380d60000506401038182c18002341200460070176000130040e034430e18002048c0044e03438600002048010380d0e18000480102c0e034c1600013048010341c21d8000141304808018166
  | 6, 3, 3 => 0x55014190042003580004c120040851c38604c120042101c0e035c000159a064010380d60000504c124200e061800014130480103999600005048010380d149800014190381805843600005660120380d0598000b4190ec0e0343860000513001034c0071800014120040d0709c60000504c123742f0f58000151c010010380d600120014190040d0718000140e0601610c176
  | 6, 3, 4 => 0x5064010380d67580015405510010380d600010048280040e035800014b206401038396000130480e090a90e180004c124180102006600005008010380d10d800014120040e0359c60000531c011380d32d80004c120040615c38600005350010380d66d800154051cc010380d60016f014040040e035800154050640e0601660000504c1219c0e1bd8000148f00546035456
  | 6, 3, 5 => 0x504c120040e0b1800014d40486703824600013368010380d10d8001d005064010381860000504801038183d5800014120040e0359e600005158040040e035800014130490a038766000053c40e0341610d800014120040e034b7600055014020040e0358001a8120040e06038600005010010380d34d800014130601c0584360000504c85038180598000152104801038766
  | 6, 3, 6 => 0x504d9f0040e03580004c120a0300bc0d6000130480e034163f180053805064011940d60000504c010185710d800048010380d278386000050b8040040e035800528130040d524436000051c8010380d39d800014135dc0e034166000120f8280040e035800240190040e0343860003704c470341610d800014130040851c4360001319c0e090430e18000151c2a8010341c6
  | 6, 3, 7 => 0x504c121b40d059800014ee048010e80d60000506401038390198002c8190040e30038600000024040040e035400014131ac011380d6000052300e1380d059800350010380d10c3860000504c0e090a910d800014132a8010200660000504d4d004460358004a01304801020066000b20040e300170e180004c120040e1343860000504c010380d6818000144c0480d070166
  | 6, 3, 8 => 0x375041900447035800014130480100c06600053048010380d0e180018c05064010380d60000504c010984e03580004c68048010381860008d014040040e0358000ac190840e0344360007e3a8010380d2c1800484120040e034386000050640e138180598000ac210380d10c17600162014190380d05980001413048010601c60006904c120380d05980004c010380d10d516
  | 6, 3, 9 => 0x504c12695a40718000147e048010380d60001304801020060e180068c05064010380d60000504c040380d0598000242e048010380d600005688190040e03580001556130010380d60000526c190040e035800014130040e134436000132a80102c0e035800014130480138c1c600013048010380d0f1800014010380d10c9e6000190040e0343868580001413004c0071016
  | 6, 3, 10 => 0x131c40e0357d0e1800014190040e170186000052d4010380d2d1800014134280e0344360000514c010380d10d800100130480e0341660000504c1b0380d059800014120645b0380d600000014010380d055400014130480101c06600005048010380d69d80001419178010380d6000050640e034166998000141216c0e0341760008c0040e034430e1800014040040e034166
  | 6, 3, 11 => 0x504c4a0380d39d800014dc048010381860000504c010200610d80001511048010380d60000506401039ab035800014190040e035aa600005008120040801980001413048a60bce360000504c852982f03580001412005a90601c60000004c120040e07940004c120040b47c0d60012804d770040e035800015440480102006600005048010380d6a18002601304801038186
  | 6, 3, 12 => 0x14130040d07d400040120380d058386000133681200408019800015ae048010380d60008d04c121801c059800014132c8010382c600012064790040e03580023413048011b46060001300418070430e180004c850040e060386000121e4010380d05d8000b8120a0010380d60000535012004180718006b413048010380d600032014190380d059800014136b0010380d6
  | 6, 3, 13 => 0x4c048280040e035800014120040e035b060004c048010341c0e180004c0102c0e0344360005504cea00408019800014c30640d07016600013048010380d6bd80004d770040e0343860004904c120380d0598000dc132940111c0d60003735012004470358000142d064010384d600005010420040e035800048280040e034c1600005010010380d0e180004d0606c010380d6
  | 6, 3, 14 => 0x52301200418071800014130040e0342c6000190040e138180e1800588190040e03438600005064cd0380d059800015b2048010341c6000050b4720040e03580050013534010380d600005130120040e06180004c120046d034386000053b0010380d10d8001f8010380d10c3860008c0040e1380d0e1800014eb6c40e034436000130480102006545800014132c85b038c06
  | 6, 3, 15 => 0x56e0120040d071800014120040e061b76000121c0010381805d8000141304801039b66000050b419004080198000141304801039b56000ea0040e034172c18006d005064010380d60007404c0e03416359800040ea0040e034b060000513001038c040580004c010380d6cc436000130480102c0615d80004c120040802d47600005064a60045c035800014100380d058436
  | 6, 4, 0 => 0x504c8500446035800014e40485b0380d600013204280044e0358001a4130040e0344360014e04d180044e035800014120040e035ba600012064010380d2e580004c040040e0343860000504c0e6e416365800048010380d2e417600005350010200610d8000144c0040d0704360018404c010380d10d8000000504c4a0380d500012064700040e0618003a8190040e034b06
  | 6, 4, 1 => 0x51309b0040e035800014120040e034f560002d0640102c0e0358000156e010010380d60001306c010380d0e180015405064013fc0d6000553a8190380d05980001461064010380d60000504c12005be2a1800015bd049bc0380d6000553a80e0341605d800154103a80e0341660000504c1b0680e03580001413049bb0380d600005048010380d4f180004cb2038c0058386
  | 6, 4, 2 => 0x504c2d1280e0358000b8120380d0583860000522012004180718001f005010010380d6000bc048010380d05d8000b8121e4010380d600005458010380d10d80005013048a60bc0d600000014130480100d40001402010010380d6001bf04c120040e03580001413334010e80d60006904c120040615d8003500102c0e034436000320640e034163d98000ac05064010800d6
  | 6, 4, 3 => 0x5048080181605d800064cd0040e03438600000014020480102140001532048010341c6000050b8010380d5e9800014c30640103818600005064010380d70180030c190040d070386000190040b0380d3018000480e0341630438600012064210380d225800014191c40e03416600005470120391b05980004c120040802c066000120840e034172258000001303c010380d5
  | 6, 4, 4 => 0x14004c120040e0618000140e0341610cc1600005064010380d70d800014190040e2c418600005708aa0040e03580000049064010380d50000504d7700408019800014ab048010800d600000014040040e03540001412064080181660000504c12005c1019800040010380d10c386000050b80e0341610d800014130480e0345460008d04c011801c10d80001556064010341c6
  | 6, 4, 5 => 0x135dc0102c0e03580001419298270380d60000504c127200e0358000640e034160e11460002b350120840e0358000141304801035c76000120640b0380d05980001413048012a01c6000050040e034437198000480b0380d058176000051a8120040e1358001a41304801020066000130040e6e4d90e18000142e714010380d600005048010380d34d800015c4064010380d6
  | 6, 4, 6 => 0x50b4040040e0358000146a04801020066000050b41908c0e03580001419004070380d6000ba0040e034430e180004c121c00e06016600005728120040e03585506401084080380d7000133a80e034162c18000141301001020066000050647f0040e035800015bd010010380d600005010016f00e035800560190040e034386000050b43b0380d2dd800014120040e035c96
  | 6, 4, 7 => 0x5064010380d73d80001413049ce03824600005734040040e0358001f42e048010380d600068230120040e035800015410640e0341660000504c2d0ec180718000acab048210380d600005064010380d509800014190280e034166000050401200418071800014b50040d0704360000504dcc3e00e3018000148c584010380d60000504c1b0040801980072c13048010380d6
  | 6, 4, 8 => 0x2e0040e034430e1800048010200605c38600012298280bc0d05d8000143b0380d39c176000050b812020060598000ac13048770380d600005064710380d39d80004c1b0040b0380d6000000c8190040e0354001a8120040b0380d600005350010380d74180004c120040d070de600013190120042003580001509064010380d6000191c4010380d0e1800470120040e46c386
  | 6, 4, 9 => 0x5004080184305d800014120380d6a416600005064010380d60d8005c4120a0010380d6000010380d10cc10e18001547c064010380d600005470010391b10d8000000504c12004415000130480102c0a019800015d1048010380d60002b04c12084180718000141316c0e03443600005230122982f035800048190040801838600012064a60a02f035800014190ec0e034e76
  | 6, 4, 10 => 0x5748190040e035800014190380d2281660000574c120040e035800015d20040e034176000550141900408019800014730040e034b06000130380d058430e1800014130ec0c0380d60000504ca50380d059800154190040e034ad600005350120380d05980002405010010380d600005064010200610d80004c790040e0344360000504c810041827d800064010840e034b06
  | 6, 4, 11 => 0x52ac120380d05980036dd40040e034436000550640102c0e035800504190040e034386000190040a0380d0e18000142e048010601c6001620141908c0e03580001413048dd068066000190040b0380d10d8000040b0380d10c176000190040e034f60e1800015740040e0344360000504c121dc0102180004c120040e0346c60000504c120054715d800014120100e034166
  | 6, 4, 12 => 0x2d0640e034160e18000b812004080183860000504c12004200898000142e0100e034166000052f8120380d059800014130480100c576000130040e034b910d800014121cc010380d600005064270040d07180001412064010800d600005754010380d365800014130b43b0800d600005048010601c305800014120380d058b7600005048010800d05d80001410048010800d6
  | 6, 4, 13 => 0x50b8010200610d80004c121e40102006600012760010380d0e1800015ac0040e034d360000504c120601c059800014c306401034ef60002d1a83b0380d0e1800015d7064010380d60000504caa0040e2a18003500e0341610c3860000530c01034ef05d80001402048010380d60000575c010380d05d800014190040e035d660000504c1216c08019800015850040e034436
  | 6, 4, 14 => 0x13048010380d5458000147e0480e03416600032048190380d05980004d6b0380d058436000d4048010380d0e180004c1202006058386000320480e0341605d800065950040e0343860000504c120040615d8000142e6b0010380d6000120040e035a90e180004c120380d0583c6
  | 7, 0, 0 => 0x2b04c120840e034437000052c8120040e0349c70000504c12038e20341670000504c8119c011380d70000504c810484e03416700005048010200e0181770002b0148c048010380d70000504c120040e035dc70008d048010380d05c3870000504c1276c010380d700005048190380d1801670000504c120040e035da70000504012004080380d70000504dd9048010380d70000504c120384e060167000000ac120840e034176
  | 7, 0, 1 => 0x504c010384706043700013048671c0010341c70006301413048010380d70000577c13048010380d70000504c2d334010380d70000504819004080380670008d048190040e0343870000504c120040e0348370005501413048010341c70000504c12005de0381870000504c56048010381870000504ddd048010381870000504c2d0ec080380d70002b014120040e060177000052c84c0040e034c07000000ac12064210380d6
  | 7, 0, 2 => 0x504c040040e0340670010e014132c801038c070000504c010341c38443700037014190040e034c070000504c120391f0341670000504c120040e061e170000504cb2434010380d7000000141319c0e090436000130490619c010380d70003704c125040111c0d70000578013048010341c70000504c120380d0593070002b01412064010381870000504c930040e0344370000504c0103892034437000370141304801020067
  | 7, 0, 3 => 0x504c2d0040e034437000057a42e048010380d70000504c127a0010380d700005314130480e0341670000504c120040e035e7700000014120040e0349e60000504c120040e035e67000130480158c0e06038700013048010380d0e1a170000504c120341c059e570000001490064010380d60000504c900040e0344370000504c12790010381870000504c12005e30380d70000504c12788010380d7000db014130b43b0380d7
  | 7, 0, 4 => 0x504c017b40e034437001ec3c813048010380d700013048010380d330387001eb01413048010341c70000001413048010384d600005048010380d404177001ea04c120040e0343870007c01413048010200670008d0141304801039807000050b81304801038187000052e8120040e03443700005350010380d10cd970000504cb20380d3001670010e0141304801038297000053ac13048270380d7000050480103847034c17
  | 7, 0, 5 => 0x1f501413048010380d70000504df40040e0344370000504da2048010380d7000051a8120040e0340670000504c810044e0342470017f01413048010200670000504c120380d0a416700013048010380d514387000057cc13048010341c70000504df2048010380d7000057c413049080380d7000057c0130480e03416700005049ef0040e034c17000053adee048010380d7000057a4130040e06043700000014b20040e300176
  | 7, 0, 6 => 0x504c010380d690437000b2048010380d05c387001a301413048010380d70000504c12005f80380d70000504c120346007016700000014b206401038c060000504c123a80e0601670005504c123a8010341c700000014d40040e0344360000504c811ec011380d7001f701413048010380d70005501413240010380d700005048190040e035017000050483e004080380d700005204120040e0601770000504c127d8010380d7
  | 7, 0, 7 => 0x8d048010380d1801770000504c12004080341c700005218132a8010341c7000b2048190040e0343870008d04c120040d070387000050480e034167ec17700005230120040e034cb7000057e813048010380d700013048010380d3003870000504c127e40e034167001eb0ac13048210380d70000504da50040e0344370000504d730040a0380d7000052041206401038187000000ac13048210341c600000014122982f034176
  | 7, 0, 8 => 0x57f4130480e0341670000504c120380d059a6700005048190380d059fb700000230120040e0343860000504dfc048010380d70008d014010380d10c17700005064010380d3001c700000014130040e034b46000130480e034180583870000504c124100e0341670002b01413048010601c700005130120040e11c0d7000120040e0341605c3870000001412064a60bc0d60000504c122982f034437000051a8120040e034387
  | 7, 0, 9 => 0x1453048010380d600013298010380d10c3870002b04c12084080380d70000504c1244c0e0353070001304801038182683870008d014190040e0344370000504dff214010380d700000048010381805c3860000535012298010380d7000000148f0040e03443600012064010380d0583870000504c12178010380d70008d048190040e03460700055014132c801038c070000504c010380d7f84370000504c12005460341c7
  | 7, 0, 10 => 0x504e04048010380d70000504c120040e17018700013204010384e03438700005064a60c0010380d70000580c13048010380d70000504caa19c010380d70005501413048a60bc0d70000504c122a80e03416700000048190040e06038600013048010381810c3870000504c120382f0353070000504e02048010380d700051014190040e1380d70008d01413048010381870000504e01048010381870020001413048010380d7
  | 7, 0, 11 => 0x5523405064010380d70000547013048017780e700000014132c8013001c600005048013e00e034177000050cc120040e0350170008d04c1219c01038607000050b4120040d0701770000504c12006080341c70000504c81048011700d70000504c1203a070341670000504c120040d0710170020604c120040e034387000053ac1325c010380d70000504c120040d0720570000504c0158c0e0604370005504c2d3a8010380d7
  | 7, 0, 12 => 0x14190040e0354560000504c120040e0360b70000504c010380d10d45700000014c7048010380d60000504819004f80380d70000001413204010349f6000050b412064010341c70017f04c120040b0380d70000504e0a0040e0344370005504c120040e0603870000504c010380d3304370000504c81048010601c7000058241304801038187001ea014130040e034437001ea01413048a40380d700120014130480e034167
  | 7, 0, 13 => 0x52c8010380d10c1770000504c120341c059fb70000535012004210380d70000001413048010200660000504c12006100380d70020f01413048010381870000504e0e048010380d7000db0160d048010380d7000052191c2a8010380d700005064018300e034c0700037014120380d058177000132c8120a0010380d7001eb01413048a60bc0d7000132c8120040d070387000052c84c0480e034167000050b46a04801038187
  | 7, 0, 14 => 0x504c010380d10cdf7000120040e0340605c3870008d01413214010380d700032014130480e0341670000504caa0040e03424700037014120640e034167000051a8120040e0346070000504cb200408038c07000130480102c0e0341c7002120141304801038187000050b8120380d01816700005350120040d07043700013048010341c0583870000504c010380d10dd070008d04c120040d1801c70000504c120040e062117
  | 7, 0, 15 => 0x8604c120040d0703870000504c12298080bc0d70000004c120a001038186000000148c0040e03443600012064010380d0183870000504c0e034180584370000004c120041807038600005048010380d05d4c70000504c120040e0361470002b04c120840e1380d70000504cb2048010381870021301413048010380d7000050040e0341610c177000120040e0bc0d05c387000052c8190040e0344370008d014130040d070437
  | 7, 1, 0 => 0x55014b2064010380d700000014190040e0604360000504e15048010380d70000504c121c4010341c700012298280040e0341770000504c120380d15c1670000504c010381826843700013048670040e03526700005048190040e0354c70008604c120a0010380d700000014010381810c176000050b8120040e03443700005064010380d0584370003704c810480111c0d7000db014132c801038c0700012064010382f034387
  | 7, 1, 1 => 0x50480e0341c0581770000504c81048011940d700000014130040e0357e600000014131c40e0357d60000504c0185c0e03443700012064a60a0010380d70000504cb20040e30101700013048010200e0603870000504c12004f80341c70000504c2d048010384d70011c04c120380d0583870021601413048010341c70000504c960480e034167000db04c120040e034b07000db01413048a60bc0d70000504c120040e194187
  | 7, 1, 2 => 0x504dcc0480103839700055014190040e1940d700005048190380d0701670000504c120040d0721b70000504c120040d0721a700005048a60040e060177000053502d0040e0344370000504c120040802c0670000586413048010380d7000057c413048010341c7000550142e048010380d70000504c12374010380d700013048670040e03438700055014190040e0341670000504e18048010380d70000523012298010380d7
  | 7, 1, 3 => 0x504c120040e0361d70000504c1209c010380d7000052191c0480147c0d70000504cc30480d0701670000504cb20040d0704370000504819298010381870000504c120040e0621c70000504cb2214010380d70010e0144c048010380d70014004c1219c010380d700037014130480d070167000db04c120040e060387002160ac13048210380d7000001540506401038186000053ac132c801038c0700055014130040e060437
  | 7, 1, 4 => 0x50040e0340610c1770000504c120040d0714c700055014120040e034c1700000014e6064010380d60000504ce60040e0344370000504c1203818058f670000504801034c0070177000000142e048010341c60000504c010341c05843700013048280040e03406700013048010bc0d0703870000504c850040e0341670000504c120040d0721e70000504c120040e034a9700013048010340607038700013049130040d070387
  | 7, 1, 5 => 0x5708130480e03416700013048a60040e034de700000014130041807043600005048190040d3001c70000514c2d048010380d7000db154130480e034167000000141321401038186000050040e0bc0d10c1770000504c120380d05a2270000504c12374010c40d70000588413048010380d70022001413048010380d7001ea34013048010380d7000130480187c0e03438700086470120040e0343870000504c015180e035457
  | 7, 1, 6 => 0x13048a60a0010341c70014e014120040e0341770000523012004210380d7000eb04c120040e0603870000504c120040e034b070000539012004080380d70000504c1244c0103818700005064010382f03443700005218130040d070437000130487b0040e0343870000504c120040e88c0d7000120040e034170e11470014e01410048010380d7000052181304801038e3700005064010380d0184370010e014130480e034167
  | 7, 1, 7 => 0x19104c120040e11c1870000504c120040e03625700000014120040d070c160000504c12298011700d70014e01412064010380d700000014100480e034166000050b812004080380d700012064010380d0e11470000504c96204011380d7000050040e0344305c38700005048010840e06017700000014f10040e03443600013048010384e0603870016204c120040e0343870000504c120040d0722470000504c123340e034167
  | 7, 1, 8 => 0x57b01325c010380d700055014190040e034067000550144c048010380d70000504c010200e0604370000504c120380d26816700005470130380d058437000051a8120040e034e7700005898130480e03416700005064010380d10c387000050481900421038187000055c42d048010380d70000504dcc048010e80d70001304801038e20343870000504cb2004f8038c0700013204120044e0343870000004c700040e034436
  | 7, 1, 9 => 0x504c015180e0604370000504c010380d301017000055e013048010381870009801413048010380d700013048010380d4c0387000057306a048010380d7000db0142e048010380d70000504c12108010381870000504caa0040e11c0d70000504c670040e0344370000504c120380d05843700055014190040e0bc0d700074014130380d0584370000504c128a0010380d70000504e27048010380d70000504c12298010601c7
  | 7, 1, 10 => 0xdb04c010380d10cd67000050cc13048010380d7000050b4190040e034c0700005048010200e034c17000057b013048010341c70000504c120040e0362a700000014135dc010380d6000db014130040e0604370014a014130480e034167000130040e034430e186700013048018a52b0380d70000504c2d048010200670000504c016c40e034437001b401413048010380d700013048010391f034387000000dc1300447034436
  | 7, 1, 11 => 0x504c01034060704370000504d130040d0704370000504c120040d0722d700055014130480e0341670000504c121dc010380d70000504c850040e0340670000504d09048010381870000504c120040e6f8187000370146a048010380d700013048ea0040e034b0700013048a61c0010380d70022c01413048010380d70000504c81460011380d70000504c120040e0362b70000004c120040e034fc60010e01413048013fc0d7
  | 7, 1, 12 => 0x13048010341c0e11470000064413048010399060000504c120040e061e570000504c01039000344370000001413534010380d60000504c0187c0e034437000052191c0040e03443700013048010ec0e0603870000504c010381810d01700013048010380d0a4387000058bc13048010380d7000052c8190040e1380d70000504c010bc0d07043700013048671c00e0341670000504c128b8010380d7000000144c048010341c6
  | 7, 1, 13 => 0x1a413048010380d60000504c010341c10c3870000504c12004210601c70000523c010380d10d4570000504c850040e0343870008d7a413048010386070000504cb20485b0380d70000504c12374670382470000001413048011b40d60023001413048010381870000526c120040e06017700005064010384e0341670014e01413048010341c7000db14413048010380d7000053ac2e048010380d7000000148c0040e1380d6
  | 7, 1, 14 => 0x504c010384e0604370000058805064010380d600162014130040e0344370000526c12064010381870000513012004080380d70000504c128d4010381870000504c280040e034437000053ac130040e060437000120040e034170e0fa70001304a340040e034387000050040e0346010c1770000504c12006330341c70023204c120040e0343870023101413048010380d700000014191ec010380d60000504c7b0040e034437
  | 7, 1, 15 => 0x5504cea19c010380d70005504c123a80e0341670000504c61048010380d700005048010380d5f417700237014120040e034c170000504c01038e20344370000504c120040e061147000057cc130480e03416700012064010380d0e0fa700005064010380d18043700013049040040e0343870023601413048011b40d7001eb014130480e0341670000504c010380d10d03700000014190040e13818600000014130480d070166
  | 7, 2, 0 => 0x2b01413048010800d70000504c120200e03416700005218132a80e0341670000504c120200e0181670000504c010391f0344370008d04c120380d05838700013048aa0040e034387000130b4120040b0380d70000504c010380d4c043700005048190040e0357d7000db01413048fe0380d7000051a8120040e0341c70000504c12006390381870005501413048013fc0d70000504c120040d0723870000504c1219c0e090a97
  | 7, 2, 1 => 0x14b213001038c060000504c710040e0604370000504c125180e03416700005314130040e0344370000504c120040d46c1c70000504c120040d0723e70000504cc30040e034cb70000504c120040d070f670000504c120063d0341c70000504c1219c0e0c42470000504c120040e0363c70000504c120040e8ec0d70000504d73048010381870002b014130480e0601670003204c120380d058f670023a0141304801038187
  | 7, 2, 2 => 0x504c010ec0e0604370000504c9b048010601c7000b2130120040e03438700000014190040e0342960000504c010380d0a44370000590413048010381870000504c12005b90341c70000504d8b04801038187000050b8123a8010380d70000504c12900670380d7000db15413410010380d70000504c120040d8fc1c7000057b013048a60bc0d70005101413048010380d7000050b8120043b0380d70012004c120040e034387
  | 7, 2, 3 => 0x504c010380d10d1570000504c017e40e0344370002e048010380d018387000050b4120380d0581770000504c120380d0590170024601413048010380d70000504e450040e0344370000504801034240701770000504c0108c0e03443700013048010341c0e0fa70000504e44048010341c70000504cea0040e0604370000001413010010380d60021690c13048010380d70000504c120040e0364270016f01413048010380d7
  | 7, 2, 4 => 0x130040e0341810c38700248014130480e034167000053ac13048011180d7000050b41919c010380d7000050b4120640e0341670000504c120040d0717d70000504c810480e0601670000504c0191c0e03443700005048190040d0901c70000504c12504010341c700005350120040e0341870000504c120041a0381870000504e340040e03443700000014132c80e30016600162154133a8010380d70000504c120040a0341c7
  | 7, 2, 5 => 0x504819004e20341c7000000141306c010380d600013048010380d15c3870000504c120040e0359b70000504e4c048010380d70000504c120384e0341670000504c120040e034d37000050480192c0e0341770000504c120040e060fa700005048013880d070177000132c8120380d0583870010e23413048010386070000504c120064a03818700005924130480103818700005064010384e034387000130040e034430e0b07
  | 7, 2, 6 => 0x5350016c40e0344370005501413410010380d700013258120040e0343870000504c12005de0380d700000234120040e1801760000504c56048010380d70000590413214010380d70008d014130380d05843700005558120040e03417700005048010380d0f417700005350670040e03443700005350120380d0584370002b01410048010380d700005048190064b0380d70008d04c120380d1801670000559413048010341c7
  | 7, 2, 7 => 0x48005064010380d600005340130480103818700120014130040e0344370000504c12938010380d70000023412064010386060008d04c120040e18043700005048700040e034177000120040e0341c05c3870000555812064010380d70000535013048010341c700005048190040e0343d70000504c120064d0341c70001304906004080380d70000004c12038180583860000513012004f80380d70000504c010380d10c897
  | 7, 2, 8 => 0x17f0141304801039807000130480102c0e034c070000504dff048010380d701413048010680e034068000052c84c0040e0344370000504c12005670341c70000504c121c40e03416700055014132a8010380d70003704c120040d0703870020004c121c0010380d70000594013048010380d700005048191c0010380d700012064010380d0703870005504cea0040e0342970000504c1293c010380d70000504c120040e060e77
  | 7, 2, 9 => 0x57c4130480e0341670000504801038189541770000504081048010380d700005350010380d09043700005470130486703824700013048790040e0340670000504c1219c010383d70000504c1203a540341670000504c120040e94c1870000594813048010381870000504c2d0480d07016700216014130480e034167001620142d064010380d700236014130480103a5170001330c120040d0703870000504dcc04801038187
  | 7, 2, 10 => 0x504cb20380d058437000055951c048010380d700012064010380d0e0ad70010e04c120040e0343870000504cc304801038187001c204c120040e0343870000504c120040d07258700005048190040e0625570000504c120064b0341c70000504c2d2043b0380d700005064010384e0346070003701413048010381870000504c12006570380d7000120040e034170e0ad7000050b8010380d0184370000504c019580e034437
  | 7, 2, 11 => 0x142e0480e03416600005230120040e03418700005048190040e0365970000023413048011801c60000504c010380d15c4370000597413048010380d70000597013048010380d700013048421e4010380d70000504d56048010341c7000130480e034060583870000504c120040e0625b70000504c120040d0f41c70002b01413048010341c700013048cd0040e0343870025a01413048010380d700005048010380d964177
  | 7, 2, 12 => 0x17f0141304801038187000050480111c0d07017700013048010380d2683870000004c2d0ec0e0343860011c04c010380d10c3870000504c12004fb0380d70000504c960040e0344370000504c121c0010341c70000504c1219c010200670000504e5e048010380d70000504c120380d0594c70007c014130480103818700005470d4048010380d700000040120040e034386000050480e034c005817700005350010380d10cd67
  | 7, 2, 13 => 0x5504012004210380d70000504819004470341c70026001413048010380d70000012413048010380d60000504d730485b0380d700013048010380d10c387000050040e0341c10c1770007404c010380d10c3870000504d8c048010380d70000504caa004080380d70012804c12004080380d700005064670040e034c0700000014130381805843600005048190380d3001670000597c130480103818700013048280040e0341c7
  | 7, 2, 14 => 0x14120380d058c160000504c81584010380d70000504c120040e0601c70000598c13048010380d700037014130040d0704370000504c120040e035c370000504c84048010380d70003701413214010380d70000504c12988010380d70008d04c120040803860700005190120040e03417700005064010380d0704370014a04c120040e03438700055048010840e03417700134014130040e0344370000504c120040e036617
  | 7, 2, 15 => 0x599c13048010380d70000504c120380d05a667000000151c2a8010380d60026501413048010380d700013048dd1c0010380d70000504d180040e0344370000504c122980e06016700013048010341c0e0ad70000504c0e034168704370000519012064010380d70005504819004210380d70000504c12004189541c70000504dc4048010380d70000504c120040e9900d700000014c3064010341c60000504cc30040d070437
  | 7, 3, 0 => 0x504c120040e060ad70000504c01039b9060437000057b0130480e0341670026801413048010381870000504c120040d070cb70010e014130040e0344370002b04c81048210380d70003704c120044703580700005708130040e034437000131a081048010380d7000130480e03416794387000db154130040e0344370000504c010380d10e2270000547013274010380d70000504c12434010341c700055014190040e0341c7
  | 7, 3, 1 => 0x504c120041807112700000014100040e03443600013048670040b0380d700005064010380d10cd97001eb04c120040e03438700013048010200b0381870000004c120040d07038600013048700040e034a97000000144c0480e0341660000504c0e03406058437000050b4190040e11c0d70000504cb2048010380d70000001419334010380d6000059a413048010380d70002b014132c801038c07000050040e03443364177
  | 7, 3, 2 => 0x13048700040e0c40d70000504c120040847c0d70008d04c120040e1386070000504c12298270380d70000504c120040e0366b70000504c129a8010380d70000504c120060c038187000130480e034160e11470000504c12005630345770008d3ac13048010386070000504c81240010380d70000504c850040e0341c70003748013048010380d70000504c120c0010341c7001f304c120040e0343870014a04c12004210341c7
  | 7, 3, 3 => 0x13048010200e0343870008604caa0040e034387000001d0130040e034d6600013048010200e0183870000504c129000103818700013048a60a00e0bc0d70000001413048010381860014a04c120040e0346070010e04d8b048010380d70000504c64048010341c70000504c0e0341610c38700005048010380d9b01770005504c12004210341c70000504c010381810d7d70008d01532048010380d7000053500103847034437
  | 7, 3, 4 => 0x504c121fc010380d70000504c2d0483b03818700037014190040e1380d70000504c120380d05a38700055014130040e0344370000504c122980e0bc1870003704c120044703418700013048015180e0343870000504c812c801038c07000052d4120040e0344370023601413048010381870000504012298010380d700013560120040e0343870002b04c120040e06038700005048190040e0366c70014a014130040e034437
  | 7, 3, 5 => 0x504c120040e0626f7000059b813048010380d70000504c010341c10cd97000050481919c0e0341670010e154133a8010380d70026d04c121c0010380d7000057c4132a8010380d7001f14a013048010380d70000504c81048a60bc0d700000014130040e6e4d9600000014130040e3010160000504c12004070380d700005350130040e0604371541304801084080380d80001319c700040e03443700005048670380d058177
  | 7, 3, 6 => 0x154103a8010380d60000504c1200418070ef7000000141304801038e360000504c129c8010380d7000050b812010010380d70000504c010380d524437000052582d064010380d700005558dc048010380d70000004cb20040e3003860002d048010380d05c38700013048010380d4043870000504c1209c210380d70000504c120040e0367170000504c120380d05a7070000504c0e034167944370008d0141304867038247
  | 7, 3, 7 => 0x504c120040d9b01c7000050483e298010380d70023601413214010380d700005048190040e1400d70000004c122982f0343860000504c97298010380d70008d0150d064010380d7000057cc130040e03443700000154ea0040e0341760002d048190040e034387001eb014130040e034437000051f8120040e034b070000504c120040b038187000054c8b2048010380d700000014130040d070436000050480103850034177
  | 7, 3, 8 => 0x504c120040e0354270000504c120040e0367470000504c120280e034167001403ac13048010380d7000d4048010380d10c3870002b0142e048010380d7000000ac130840e0344360000504c2d0ec0e0343970027301413048010381870008d014d4048010380d700005048010341c10c1770000504c12298300bc0d7000130480e034160e0fa700005048010380d0e41770000504c0e0346005843700000154ea064010380d6
  | 7, 3, 9 => 0x14a01412064010341c70000001413049a5039a460000504c12108010380d70002b014130040e0604370000504c12298010341c700005048190040d0704370014a014120040d0701770000504c010200e0344370027601413048010381870000504c010200e0184370000504c125040e0341670000547013048010601c70008d04c010380d10c3870000504d610480103818700005048190040e0343970000504c12006750341c7
  | 7, 3, 10 => 0x504a7d0040e0341770005501412064010341c70000504c120067c0381870002b014120040e034c1700000014ba0040e034436000057a4130480102006700013048710040e0343870000504c120040e035cf70000504c120040e0367b7000131a012298010380d70000504e7a0480e0341670027904c120040e0343870000504c120040e03678700055014120040d0701770000504c120040e0367770005501410048010341c7
  | 7, 3, 11 => 0x1f104c120040e0343870000504c010380d10d017000050b881048010380d700005048199f4010380d700037470130480111c0d700005350130480e0341670000504801a040e034c170000504c12a00010341c7000130b4120a0010380d70000504c120067f0380d70001336812004080380d7000130b4120040d0703870000504c120067e0380d70021604c120040e0343870000539081048010380d7000057c4130480147c0d7
  | 7, 3, 12 => 0x28401413048010380d7000050b4190040e034437000000c813048010380d60000547013214010341c70000526c120040e0341770000525971048010380d700005350b2048010380d700005218130486703824700005708120040e0366f70008d01413274010380d70000504c120040e036837000057b0132a8010380d700005048010341c52417700000154133a8010341c60000504c12a080e034167000050b4010380d10c177
  | 7, 3, 13 => 0x504c120ec0e034e7700005204120040e034c17000120040e034c005c387000000b8120040e0343860005504cea004080380d70000504df404801038187000130040e0341610c3870008d04c010380d18043700005350120040e0341670000526c12064010380d70000504c1200408018577000132c8010380d10c3870000504c12214010341c70000504c2d048010381870000504c121c40e034e7700005048190040d071497
  | 7, 3, 14 => 0x52181304801038a870000504819004080341c700013048010200e0355170000504c120040d07083700000014132a80e0341660000504c1219c010e80d70000004c010381810c38600012064010380d3003870000504c12006850380d70000504c123880d070167000550142d064010380d700005048010200d07017700000014d4048010381860000504dcc048f80380d70000504c1276c010341c700013048010380d0e14c7
  | 7, 3, 15 => 0x504c0e0341610ce770000504c12788010341c700000234130480e1801660008d014120040e06017700200014120040e034177001e904c120040b0380d7000051a81219c010380d700055014d40040e0344370000504ce6204010380d70000504c129f4010341c70000504c120040da1c1c70000504c010380da184370000504c120380d0f41670000504d73048010380d70008d0148c048010380d70000504c120341c059307
  | 7, 4, 0 => 0x20001412064010380d7000000142d064010341c60000504c2d0040d07043700216014130040e0344370000504a8a0040e0341770000504c1b19c010380d70000504c124f8010380d70000504c2d214010380d700005a2413048010380d70000504c12a20010341c700000048010380d30438600013048ae0040e034387000551f013048010380d700000014191c4010380d6000000151c048010391b60000521813210010380d7
  | 7, 4, 1 => 0x52048c048010341c70000504c120040e6e50170000504819a28010380d70000504c12005470601c70005501521048010380d7000057c4130040e03443700005a3013048010381870000504c85005ed0380d700005048010380d05d86700013048a60040e0603870000504c013e00e034437000052044c048010380d7000050480e11c0d0581770000504c121e8010380d700005a2c13048010341c70008d0141206401038187
  | 7, 4, 2 => 0x50b419004080380d700005048011380d0701770000504c120381895416700055014130490a0380d700005350120040e034067001ec04c120040e0343870000504c120040e0368f7000130480102c0e03457700005a3813048010380d7000553ac133a8010380d700000014d40040d07043600005048190040e0358670000504cb200421038c070000504c120040e0358370000504caa0040e0351b70000504c010380d10e8d7
  | 7, 4, 3 => 0x504c12004080184370000504c010380d10d4c700005048190044e0341c7000000142e0040e03443600005a4013048010380d7000130040e0bc0d10c3870000504c120040e0614570000592413048010380d700013048280040e034c0700013048010840e034b07000130040e0340610c3870000001412004080181760000504c810480e034167001ea014130480103818700005350120040e0bc0d70000504d73048013d00d7
  | 7, 4, 4 => 0x29401413048010380d70008d01413048010601c70020001413048010341c70005504c120040e034ad700005230120040e0341670000504c120040e0355170000504c12a4c010341c700005350120040e034387000052c8120040e06017700005350010200e0344370000504c2da20010380d700005a48130480e0341670000504c12a44010380d70000504c01038f3034437000000141206401020066001620146a048010380d7
  | 7, 4, 5 => 0x504c120040e03697700005048190040e06016700000014010380d10cc16000050b812298010380d70000504c1211c0d0701670005501413048010200670000504c12a28010341c7000059b41304801038cc7000db014d40040e0344370000504c120040e0369670000504cb8048010380d70000004c120380d0583860000504c120380d05a957000050480103818058177000052c8120640103818700005048040040e034067
  | 7, 4, 6 => 0x504c010341c10d45700005048ea0040d0701770000504c810040e1381870001304801038180e08370000504dcc048010380d70002b01413048420380d70000504c12006980380d700005048010ec0d07017700005048dd0040e0341770001219c010380d05c38700013048010380d8e03870000504ca60040e0604370000504c120380d22816700005750130040e0344370000504c120040e034e7700055014190040e034c07
  | 7, 4, 7 => 0x5048270040e034177000000480102c0e034176000053acd40040e03443700005048a60040e034c1700005048ea064010341c7000057a4130480d07016700013048010380d3d8387000057b0130040e0344370000504c1241c010380d700005048010380d95417700005818130480103818700005048190043b0341c70000504819374010380d700012064670040e0343870000504c12004080383d70000504c12a64010380d7
  | 7, 4, 8 => 0x504c1219c0103980700005048190040e034a97000050b812004210380d70000504c120040e0369b700005350120040e034607000050481909c010380d70000504c12a68010341c7000052d413048010380d700000048190040b0380d6000130480102c0e03443700005a4813204011380d70000504c120380d27c16700005048010380d2a41770000005013048010380d600005048190040e0365570000504cb204801038627
  | 7, 4, 9 => 0x504c12a74010381870000504c010840e06043700005230120040e0bc0d700005040120040e034b0700005040120040e0341870007c01413048010380d70000504ce6048010381870000504e9c048010380d70000504c120041807016700005230120040e0340670006904c120040e03457700000014130482f0353060000504c0e0341610cd970016201413048230380d700000064010380d0e1146000130040e034430e1147
  | 7, 4, 10 => 0x2b014132a8010380d700005048190040e034b0700005048190040e01818700000014130380d0584360000513012298010380d700005048010380d4481770000504c2d0ec0e0341870017f01413048010380d700013049410040e034387000132c8121c0010380d700005064010200e034c070000504801038f403417700005048010380d05cb0700005048dd0f8010380d700013048010280e034387000050480103806060177
  | 7, 4, 11 => 0x504c12006a20380d700005a8413048010380d70000504ea0048010380d700005048010381805c3870003704cb20480111c0d700005048010840e034c170000504c12374010341c7000050b4ea064010380d70000504e9f2a8010380d700005048190040e03512700005230120040e0343870000504c120040d6001c700013730bc048010380d70000504c120069e0380d7000db014130480102006700005048190040e3d00d7
  | 7, 4, 12 => 0x5048190380d0584370008604c121c0010380d700005470130480e06016700005048190040e0603870000547013049080380d7000050b8040040e03406700005048010380da981770000004c121c0010381860005104c12004210380d7000057b813048010341c70000004cea0040e034b060000519c010380d10c177000130480103aa5034387000050480e0341610c1770000504c12006a40341c70000504c120040e036a37
  | 7, 4, 13 => 0x26801413048010380d700005a9c13048010380d700037218130480111c0d70000504c120044f0341c7000053ac130480102006700055014120380d0581770000504c810480103876700055014100480e0341670000504c120040d070a97000d404c120040e03438700000014190040e034f6600005048190040e036a670000504c1209c010341c70000504c018f40e0344370000004c120040b0341c600005064670040e034437
  | 7, 4, 14 => 0x504c12038500341670000504c120040e035d670000504c120042f0601c70000504c120040d070b0700013048010200b0380d70000504c12004060601c70000504c1244c010601c7000130b4120380d05838700013048010200b0380670000535001038f3034437000550141919c010380d700055014120640e03416700013048010342407038700005708130480d07016700013048010380d0e0de70000504c120040eaa00d7
  | 7, 4, 15 => 0x5398f7048010380d70000504c120380d0e41670000004caa0040e0343860000504c12004180703870002b04c120840e0341870000504c120040e036ac70000504eab048010341c700000014120341c0581760000001541064010380d60000504eaa048010380d700000154133a80e0341660000504c120061f038187000052191c0480103818700000014190040a0380d60000504c120040e036a970000504dcc04867038247
  | 7, 5, 0 => 0x504c120040e036af7002ae01413048010380d70000504c81298011380d7000059b413048010341c7000050040e0344335817700013ab4120040e03438700013558120040e03438700013048010380d0f438700005351d40040e0344370016201413048010381870000504cc304801034ef700000014120640d0701660003701413048670382470000504c120341c0584370000504c120380d058d870000504c8519c010380d7
  | 7, 5, 1 => 0x16215405064010380d70000504c120040e060d670000504c123a801020067002b001413048010380d700005064010380d10cd670000504c120043b020067000057c4130480102006700005048080380d058177000055cc8c048010380d700005470130b43b0380d70000504c120040e3881870005501413504010380d70000504c8104801138187000db9cc13048010380d700005594130040e0344370014a014130480d070167
  | 7, 5, 2 => 0x504c01ac80e0344370005101412064010380d70000504c01034240704370000504c850040e034247000370141304801038a870000504d77004080380d700005218120040e034d870000521812214010380d70000504c120380da1c16700051014120040e0341770000504c120040e036b17000eb04c120040b0380d70004801413048010380d700005048190200e0341670000504c12005c10380d700055014130480d070167
  | 7, 5, 3 => 0x504c9b0480e03416700005ad4130040e0344370000523c130040e0344370000504c120040e036b470000504c1219c0e0901c70000504c120341c52416700013204120040e034387000000142d0640e0341660000504c2d0380d0584370000504c12006290381870000504c12acc010380d7000000142e048010200660000504c120040d070ef70001304801038189543870000504c12a200e0341670000504cb20040e3d0c07
  | 7, 5, 4 => 0x504c12ae8010380d70000504c12ae4010380d70000504c12006b80380d70014e01521048010380d70000504c12005f90381870009804c120040e034a9700000014d40380d0584360000504c12914010381870029204c120040e0343870000504c12004230381870000504c12004600601c70000504c120040e036b770000514c13048010380d700005ad8130480e0341670010e014130482a0380d700013049950040e034387
  | 7, 5, 5 => 0x1f104c120040b0380d700005064670040e1380d7000057f413048010381870005501419004230380d70000504c12006bb0380d70000590c13048010341c70000504c120200d0701670000504c12410010381870000504c960c0010380d70000504c010380d0f44370007401413048010341c70002b014130040e034437000130480e034c0058387000000142d1a83b0380d60006904c12004080380d70000504c010341c10cd67
  | 7, 5, 6 => 0x515812064010380d70000577412064010380d7000db014130480d0701670000504c120380d9441670005101413048010341c70000504c8b048010381870000004c120840e034896000f221813048010380d700013048010380d228387000056f413048010380d70002b47013048210380d700005048017780e03417700005158120040e0341770000504c12006bc0380d700005774120040e034177000db01413048011b40d7
  | 7, 5, 7 => 0x5048010380d51c1770000504c810040e0344370000504c120040e036be7001e904c120a0010380d70000504c120380d0598670000504c120040e034fc70000504c120040d070e17000058351c048010380d700013048010380d0e2bd7001e904c120040d0703870000504c1224c010380d70008d04c12298010386070000504c120040e060897000550146a048010380d70010e01413434010380d70000504819005de0380d7
  | 7, 5, 8 => 0x130040e034433643870000504c010380d96443700005a48130040e034437000000146a048010341c6000053ac130480d07016700037014120040e0601770000504c120040dafc1c700005048190040e0354770000504c12004186401c700005048ea0380d058177000050647b0040e1380d700005350120040e034d9700005064010384e034247000370148c048010380d700013048010380d27c387000130040e034430e0ad7
  | 7, 5, 9 => 0x13048010840e1940d7000057c4135dc010380d700000014190380d3001660000504c0e034c00584370000001413294010380d60006901413048010380d70000504caa004210380d700000014d4048010380d600013048010380d0e2c1700037014120640103818700005048ea0640e03416700000014130480801816600005b0013048010380d700005470132c801038c0700005350010380d10d7d70000504c121380d070167
  | 7, 5, 10 => 0x120040e0344305c38700000014190040e0348a60000504c120040e0605770000001413210010380d60007404c120040e034b070008d01410048010380d7000051a812004080380d70000504c120056303a55700005b08130480103818700013258120a0010380d70000504c120380d05a1470000504c0111c0d0704370000504cb20480e0601670000504c850040e11c0d70001336881048010380d70000004c010380d10c386
  | 7, 5, 11 => 0x5218130480e060167000132f02d048010380d700013048010398703438700005048010381807017700012064010380d10c38700005230120040e0341c70000504c96048010381870000001412010010380d600005048010380d060c170000504c640040e034437000000148f048010380d60000015419004210380d60005504c010840e0344370000504c1b004080380d70008d014130b43b0380d70000573413048010380d7
  | 7, 5, 12 => 0x55048190040e03438700005b1013048010380d70000504c120380d954167000053c4130040e034437001c204c120040d07038700005b0c13048010380d70000504c2d158010380d70000504c840040e0366f700000014190040e0349f600005048190040e0601c700055048010380d05c38700055040120040e0343870000504c123740e03416700013048670380d0583870008d04c120040e1808370005504c813a8010380d7
  | 7, 5, 13 => 0x14a7048010381860000504c120040d072c870000504c120380d05ac770001304801038500343870000504c120040e036c670000504c1209c0e0341670000504d18048010381870000004c1202c0e0341660000504c12a28010200e70000504c0103ac503443700005130120040e3d00d70000504c12298017e40d70023601413274010380d70002b0142d064010380d70000504c12004080280670000504c120381805a1c7
  | 7, 5, 14 => 0x48190a0010380d600013048280040e0344370000504c12038060601670000504c010380d9b04370000504c12006c90380d700013048010380d36038700005040120040e0341670002b1f013048010380d70000504c120040e034df700013048010380d0e438700000048280040e0341760000570813048010381870002b014d40040e0344370000504c120040e035d07000db15413048010381870000504c120040e062227
  | 7, 5, 15 => 0x5048190040e1940d7000050b481064010380d700000014130b43b03818600012004080380d05c3870000504c120040e036ca70010e15405064010380d70000504801038650341770014a04c120040d07038700000014120040e034b7600000014100480103818600005040120040e1940d700005219ee048010380d7000054702e048010380d70000504c12038f40341670000504c120380d058b070000504c120380d060167
  | 7, 6, 0 => 0x5350810040e03443700013048dd418010380d7000059b413048011180d700055014010380d10c1770014a01413048010381870017f0dc130480111c0d70020023413048010386070000504cd5048010380d700055014100040e0344370000504c670380d05843700012064010200e0343870000504c81048010384d70000504c12038180583870003701413048011940d70000504c120040e06043700074014130040e060437
  | 7, 6, 1 => 0xb4190040e034386000130b4010380d10c38700005048190040e0361c700013048010380d0e1e770001304a880040e03438700055014190040e034437000000142e010010380d6000130480102c0a0380d700005708130040d070437000053502d048010380d70016f0142e048010380d700005048010380d87017700013048700040e0341c700000014be048010380d6002cb01413048010380d700013048010380da1c387
  | 7, 6, 2 => 0x504c810044e03418700000350010380d10c38600005040120040e0340670008d014132c801038c07000052181325c010380d700005048190380d058f670019101413048010601c70001326c120040e034387000050ccb2048010380d70000504c01038500344370000504c12b30010380d70000504c12004080398070000504cb2048010341c7000050480e034163d81770028b04c120040e034387000130480103850034607
  | 7, 6, 3 => 0x504ecd048010380d70002b014190040e034c070000504c2d0ec0e0340670000504c120040e0614970000504c010380d10cd870000504c810490a0380d7000050b8120040e034d3700000014190040e0343960000504c010380d0e443700005040120040e0bc0d700005049130040e0341770002b01413048010200670000504ce8048010380d7000050b464064010380d70000504c120040d0726b70008d01413048018a40e7
  | 7, 6, 4 => 0x4901413048010380d70000504c0e0341610cd670000504819298010341c700005064010200e03443700013048010380d94438700005048420040e034177000055c481048010380d700013048010380d18083700005048a60040d07017700005004080380d10c177000050b856048010380d70001304828004080380d70014a014130040d070437000050481944c010380d70000547013048fe0380d70000001413048010601c6
  | 7, 6, 5 => 0x5048010380d7941770003701413048016f80d7000000149b064010380d60000504c9b0040e034437000120043b0380d05c3870000542412064010380d7000052ac2d048010380d70000001413214010341c60005501419004080380d70000504c010341c52443700005424120040e0341770000504c81048010200670000504c12006cf0341c700074014130480e0341670000504819108010380d700005b3813048010601c7
  | 7, 6, 6 => 0x13048280040e1380d7001e904c120380d0583870000004c12004080183860005501413a20010380d70000004c12298280bc0d600005048190040e035e5700000014130ec0e034e7600013048011380d07038700012064010ec0e034387000050b4120040e034b77000eb04c120a0010380d700230014120040e034177000050b48c048010380d70000504cfd048010380d70000504cb2048a60bc0d70000504cb20040e300167
  | 7, 6, 7 => 0x146a0480e034166000055e013048010341c70000504c120040e1381870016201413048010380d70000001413048a60bc1860000504d02048010380d7000132c8120040e06038700005b4413048010380d70002b04c120840e03406700005218132c801038c07000000147e048010380d600000064010380d300386000130040e034c010c387002d001413048010380d70023001412064010380d70000004d6b0040e034436
  | 7, 6, 8 => 0x504ddd0480e034167000050481969401038187000055cc120040e0341770002b014120380d058177000057cc13a20010380d70141206401084080380d80000504819006390380d700005048190040e061a470000504c123741a0380d70000504c12006d30341c70000504c010380d94443700005049a50040e0601770000504c120040eb4818700005048018e40e0341770000504801038186901770008d0142e048010380d7
  | 7, 6, 9 => 0x50481919c0e0342470000562c120040e0341770008d014120040e034c1700013048dd0040e0343870000504c120044e034cb70000504c010380d10d867000055cc12064010380d70002b014120640e0341670005101413204011380d70000504c12b50010380d70008604c120040e06038700005048670380d0901770000504e8a0040e0344370000504c127780e0341670000504c560480e03416700013204120040b0380d7
  | 7, 6, 10 => 0x504ed7048010380d700005048010680e03417700005350010840e034437000057a4130380d0584370000001413004080184360000504c120380d51c1670000504c01b580e03443700000014190044e0341c60000504c120040e9501870000504c011380d070437000050b8130480e0341670000504c2d048010601c70000562c12064010380d700013048010380d954387000050b4190040e0343970000504c12006d50380d7
  | 7, 6, 11 => 0x8d01413048fe0380d700005218130040e034df700005204120640e034167000050b8120040e03416700000014040040e0340660000504cb20040e0604370000504c2d424010380d70000504c120040e03515700005048010380d64017700005048190041a0380d70000504ed9048010380d7000055c412298010380d700037014130480e06016700005204120380d0581770000504cb20040e3003870000504c120040e036d87
  | 7, 6, 12 => 0x8d014130480e03416700013048010380d3e986700005048010380d018d370000504c1216c080380d70012847013048010380d7000000480e0341605c3860005504c120040e0362270000504c81005de1380d70003704c2d0480111c0d7001620ac05064010380d70001304801038f403438700013048010380d0e0b0700013048010380d06038700005048190040e035907002da01413048010380d700055014190043b0380d7
  | 7, 6, 13 => 0x504dcc0b43b0380d70000504c010380d9544370000504c120381807016700005048190040e034e7700005730120040e0341770000504c810040a0380d70000504c2d0ec0e034e77002db01413048010380d700005048010380d39c1770000535012005b10380d70000504cdd0040e03443700000048190380d05838600005048010380d058c17000130480e0341610c3870000590413048010341c700005218130040e060437
  | 7, 6, 14 => 0x504c12006dc0380d70000504d732c801038c070000504c12004c00601c70008d01413048013fc0d700212014130480e0341670003201413048010380d700005064010840e034c070019104c12004210380d70000504c1200421020067000050b46a0480e0341670000504c120040d48c1c70005504c120380d05838700005824130480e0341670000573012064010380d70000004c0102c0e0344360000504c1203a64034167
  | 7, 6, 15 => 0x521a09048010380d70000504c120040e0185770002b0146a048010380d70017f014120040e0341770008d01413204011380d70019104c120040e034837001ea0dc130480111c0d7000050b8120040e0343870000004c120a00e0341660020d04c120040e0343870007c014120040e0341770000504c01038f403443700000014190040e034b060000504c010380d10cb070000504c010380d060437000000144c04801038186
  | 7, 7, 0 => 0x5048010380d30438700013048080380d0583870007404c120040e0343870000504c010380da984370000001413048010800d600000014190380d05843600005048010382f034c170017f01412064010380d700005048010380d018c1700005350120040e034d67000050b812108010380d70014e01413048010381870000504c120040e0345770007c01412064010380d70000534013048010341c7000000140e0341610c176
  | 7, 7, 1 => 0x120040802c0e0341770000504c124ec010380d70005504cea0040e034b070005504cea0040e034187002e001413048010380d700005b7c13048010380d7002de01413048010380d700005048010380d05cad700005130120040e0bc0d70000504c120040e036dd7000051a881048010380d70000504c120040c0380d7000db04c120380d05838700000154050640e03416600055014130380d0584370000504c12298019500d7
  | 7, 7, 2 => 0x504801038240601770001304801038180e0fa70019101412064010380d7000001a8120040e034386000eb04c120380d0583870000504c120380d0181670000504c1244c0e03416700162014ab048010380d700012064010200b0380d700005834130040e034437000000141330c01034ef600005048010380d364177002e101413048010380d700191014120040e03417700005048190040e034ad70010e01413048010380d7
  | 7, 7, 3 => 0x1d005064010380d600000014120040e034f560002b048010380d05c3870000504c120040eb8c1870000504c120380d059427000057a4130486703824700005064010380d10d7d700005048190040e09018700005b8813048010380d70000504a400040e03417700013048010380d2b58670000504c120040d2c41c7000050040e034435f417700005048190040e034d97000052e8130040e034437000055cce4048010380d7
  | 7, 7, 4 => 0x50b4190040e0341870000504c120040d1881c70021201413410010380d7000db014130380d0584370000004c120040e1808360000504d460380d0584370000504ee4048010380d70002b048190040e0343870000504c121080e0341670000504819900010380d7000051906a048010380d70000504c122980d0701670000590c130040e03443700013048017780e0343870000504c080380d05843700013158120040e034387
  | 7, 7, 5 => 0x504c2d048010800d7000000c8130480e03416600005048190040d070ef70000504c12005670381870000515944048010380d700005350010380d060437000050480102c0e03417700005130120040e03460700013048010200e034b9700005048010341c3bc177001e904c010380d10c38700013048010380d51c3870000504c810c0010380d70000504d090480e0341670002e04c120040e03438700013048671c0010380d7
  | 7, 7, 6 => 0x504c12004e20601c70027301412064010380d700005064010200a0380d7000050b96e048010380d70000504c12ba0010341c70000504ee7048010380d70000504c120380d05914700055470133a8010380d70000504c010380d10d9b70000504ee6048010380d700273014120040e0341770000504c12006e50380d7000000146a0040e034436000053ac130380d0584370000504cb22a8010380d700005048190040b0380d7
  | 7, 7, 7 => 0x504d730480e0341670000504c12005570341c70000504d56048010381870000504c12554010380d7002e9014130040e0344370002b014190040e0344370000504c12004080380d70000504c126940e0601670000562c4c048010380d700013048013ec0e0343870000504c017780e0344370000504c560040e0344370000504c12374010200670000504ddd0040e0344370002b014010380d10c1770000504c120064b038187
  | 7, 7, 8 => 0x2d1a8120040e03438700005048190040e11c18700005ad413214010380d70000504c010380d51c4370000504c120040e036ec7000550ac05064010380d7000050b8130040e0344370000504801038470601770000504c120040e036eb70005501413158010380d70000504c710380d0584370000504c121c0010381870001304801038180703870026304c120040e034387002ea01413048010380d70000004c120040802c066
  | 7, 7, 9 => 0x504eee048010380d700005218130040e0353670000504c810044e0346070007c0142e048010380d70023023413048010380d70021204c120040e034387002000141304a170380d700005bb413048010380d70000504c12004083d00d700000014132c801038c0600013048010380d8443870000504c120040e0350170000504c010380d10dc070000504cea0380d0584370000504c120040e036057000050402d048010380d7
  | 7, 7, 10 => 0x59b413049ed0380d70000504c01038b10604370016204c64048010380d7000057304c048010380d700005584af048010380d700000064010380d10c3860008d014130040e0344370000000005010010380d500013048280c0010380d7000000040e0344305c386000057d012064010380d7002ef01413214010380d700005470d40040e03443700013048dd0040b0380d7000057d0120040e034177000051a8120040e034397
  | 7, 7, 11 => 0x130480e034163d838700212014130040e034437000052181304a340040d70000504ef1048010380d70000504c010380d10e117000057a413048010601c70000504c12598010380d7000050b46a0040e0344370000504ef0048010380d700000154190040e0343860005504c010380d10c38700000014120040e034d360000504c120380d058e7700055014d4048010380d70000504c01038180704370000504c120c001038187
  | 7, 7, 12 => 0x13048a60040d07038700013004080380d10c3870017f014130480e034167002160141304a3d0380d70000535012004080380d70007c014130480e0341670000504c1200418070577000000142e048010380d60005504c120063d0380d70000547013048010200670000504c12bd0010380d700013048010380d01838700013049130040e0343870000504c120040d6901c70000504ef3048010380d700005bc813048010380d7
  | 7, 7, 13 => 0x212154133a8010380d700005204190040e1380d700005510120040e0340670000504c122980103818700055014ab048010380d70000504c010380d8704370000504c1219c0e13824700005204010384e034177000db04c010380d10c3870000504c2d2c801038c070000504c122b8010380d700005bd413048010380d7000db01413294010380d700013005460380d10c387000db014d4048010380d700013048420040e034387
  | 7, 7, 14 => 0x504c560480102006700005004210380d10c177000130480802c0e03416700005398120040e034177000eb04c010380d10c3870000504c010380d0184370011c04c120040b0380d7000053acd4048010380d70008d0142d064010380d700005008120040e0340670000504d76048010381870005559413048010380d700013048010380d794387000000141304801388e1600000014190380d058f660000504c0e034163d8437
  | 7, 7, 15 => 0x50b812005bc0380d70000001412064010601c60000504c12004180704370000504c12214010381870001304801038186903870000504ca60040d0704370000504c1229801038e3700005064010840e0344370000504c12be0010380d70000001412004180701760000539812064010380d70000504c120380d05aa970000504c120380d058d97002f701413048010380d70000504c120040e036f670008d014d40040e034437
  | 7, 8, 0 => 0x1509064010380d60000504d090040e03443700013048670380d090387000131c4010380d10c387002fb01413048010380d700236014130480e0341670000504c120380d05aaf7000053c4120040e034437000050b81304801020067000135cc120040e0343870000504efa048010380d7002f901413048010380d70016201413048010800d70000015413410010380d6000056f42e048010380d70000504c420040e034437
  | 7, 8, 1 => 0x504c120341c3bc1670000001413048013fc0d60000504c850040e034d8700013048010380d0e28f700230014130040e0344370005504cea0040e03406700005470135dc010380d700013048010380d0e183700000014130487f0380d6000050b82d048010380d70000504c129f4010381870000504c010380d794437000130043b0380d10c38700005350130380d0584370000504cdd06c010380d70005501413048010601c7
  | 7, 8, 2 => 0x2b014130380d0584370000504c12004080601c7000057342e048010380d700162014130b43b0380d700013048010380d0e151700162014120040e0341770000504c01038186904370016201410048010380d7000050b4120040e034c1700005048190061f0380d700000014190040e03514600005350120040e3cc0d7000052048c04801038187000050480187c0e03417700005350010380d0584370000504c120040e036fc7
  | 7, 8, 3 => 0x135ccda048010380d70018d01413048010380d700005048190040e034d67000050b4190040e034067000db01413048010601c700013048010380d39c387000550147e048010380d700005048190040e3880d700005bf413048010380d700005048010380d3581770000504caa0040e0341c70000504c670380d09043700005351d4048010380d70000504801038e20341770000504d730040e0344370016201412064010380d7
  | 7, 8, 4 => 0x1620ac13048210380d70017f04c120040e03438700000014d40480e0341660007c04c120040e0343870000504819004230380d700005350010380d10c3870000504eff048010380d70000504c120040e036fe7000050480108c0e034177000053ac13048010601c70000504c121ec010341c70000504012004230380d70000504c1200408018167000050b4190040e03438700005350010380d0184370000504c010680e034437
  | 7, 8, 5 => 0x504d6b0040e0344370007c014130040e0344370000504c12004080183870000504c12654010380d700005c0413048010380d70009804c1219c010380d70000504c123a8010601c70000504c120043b0601c700005048190040e03489700005048010380d05c8970000531413048010341c70030001413048010380d700000014190040e034e760000504c010380d10ce770000504c120040d0713070000004c0e0341610c386
  | 7, 8, 6 => 0x504c2d410010380d7000130b4120ec0e03438700055014190040e034b070012001413048010341c700005c0c13048010380d700005048190040e03457700013048010380d0e3027000050b813010010380d700005048010380d15c1770000504c120040e036957000130040e034435f43870017f014130040e0344370000504c2d048420380d700005350120040e0357d70000504cca0480e0341670000504c1210801020067
  | 7, 8, 7 => 0x1402048010380d60000504c120040e037067000050b4190040e034e770000504c010380d10dd670002b7a413048210380d7000130040802c0e03443700005048190380d05a1c70005501413048010800d70000504f05048010380d70000504c010380d10cad7000050480e034168701770000504c12005540380d70000504c120040e036bd70030401413048010380d7000130480102c0e034067000d404c010380d10c387
  | 7, 8, 8 => 0x504f08048010380d70000504c12420080380d700005048190380d0583870000504c120040e037077000000142d0643b0380d6000050480e0341605c3870008d014130482a0380d7000000142d0ec0e03417600005048190380d0181670002b04c010380d10c3870000001413048180701660002b014d4048010380d700000014130040e0344360000504c120040e060ef7000050480e034060581770000504d7304801020067
  | 7, 8, 9 => 0x4c120040e03551600000350120040e034386000052191c0480e0341670030a01413048010380d700273014130040e034437000135cc120040b0380d7000130b4120040e03438700000014130480101857600055014120040e034f570000504c0102c0e0344370030901413048010380d700055014130b43b0380d70000001413048010214760000514c120040e034e77000051f813048010380d70000504c1200408068067
  | 7, 8, 10 => 0x162014130480e0341670002b014ab048010380d7000057cc130b43b0380d7
  | 8, 0, 0 => 0x504c120040d07149700005a2c13048010380d7000000142d064010380d60000504c2d0040e03443701413204120040e034c080000504c12a20010380d736c0504c120040e0344380000504c129f4010380d70000504c120040e0368770000504819004080380d701413048010200e0344380000504c120040e0348370005501413048010341c70151c04c120040e03438800005048010200e0341770014a01413048010341c7
  | 8, 0, 1 => 0x151c04c120040e03460800005048190040e1380d70000504c12004080341c7014eb04c120040e03443801413158120040e0340682340504cb2048010380d800013048010380d300387014130b412298010380d80dc0504c120040e03580800005048010384e03417736c5501413048010380d800000014d40040e03443601413048010380d061908000052048c048010380d70000504c9b048010380d71540504c12004080380d8
  | 8, 0, 2 => 0x14130b4120040e0343980dc0504c120040e03418836c0504c12004080380d80000504c120040e0358670ac0504c1219c010380d80000504c12038470341670000504c12a28010380d71540504c120040e1380d82340521813048010380d80142e04c120040e034068154053ac13048010380d80008d01413048010381870020001413048010380d7000db01413048010341c70000504c120040e0365172340504c120040e034168
  | 8, 0, 3 => 0x14190040e034c060000504c010380d300437014132c8120040e03416800005048ea064010380d7000057a4130480e034167000000141304801020066015f33ac13048010380d80000504c120044e0341c700005048190043b0380d7000053ac13048010341c70000504c010380d10d45700005048ea0040e0341770164147013048010380d800005048010ec0e0341770000504c120040e5400d701413048671c0010380d8
  | 8, 0, 4 => 0x5218130480103818736c0504c120040e1380d801413048010380d07112801413048a60040e034c0801413048010380d0601c80148604c120040e0341680000504c120040e0601675882b01413048010380d801413048010200e1380d80148604cb2048010380d81540504c120043b0380d82340504c120040e0bc0d8014eb04c12004080380d8014132041219c010380d82340504c120040e0340680000504cb204801038187
  | 8, 0, 5 => 0x1413048ea004080380d801413048010ec080380d8014eb04c120040e1380d8015f104c12004080380d80000504c120040e034a97014132c8120040e0340680000504c1209c010380d70000004c120040b0380d60000504c120040e03655701413204120040e034248000057b813048010380d70000504c123a8010341c70000504c120043b0341c70000504c12374010380d700013048670040e0343870000504c120040e035807
  | 8, 0, 6 => 0x14120380d0581760148604c120040e0bc0d801413048010380d070ef80148604c120040e0340680000504c120040e0bc1870000504c120040e3d00d70000504c120040e034b070000504c120040e0341870000504c120040e01818736c0504c120043b0380d8014132c8120040e0343880000504c120040e0c40d700013048010380d090387858db01413048010380d801413048010840e034c0801413048010380d018168
  | 8, 0, 7 => 0x504c120040e034ef70000504c010380d0904370ac057a413048010380d8014132c8120040e03460801413048a619c010380d800055014130480e034167014eb04c123a8010380d80151c04c120040e0341c85385501413048010380d8000059b413048010380d7014eb04c120040e9500d8858053ac13048010380d80000504c670040e03443700000014120640e0341660000504c120380d0584370000504c120040e060387
  | 8, 0, 8 => 0x8d80547013048010380d8015e904c81048010380d80000504c120200e0341670164104cb2048010380d80007401413048010380d7014132c98b048010380d801413048010380d10d7d80000504c010380d10cd670148604c120040e0346080000504c120040e180187014135ccb2048010380d801413048420040e0340680000583413048010380d701413048010380d070e1800000014130480d07016601413048010380d018388
  | 8, 0, 9 => 0x504ddd048010380d70002b014120040e0341775fc8d01413048010380d801413048010200a0380d80000504c120384e034167000053ac130480e03416736c0504c120063d0380d80141325881048010380d80dc8d01413048010380d8001e904c120040e034387014130b4120040e03418801413048a60040e035308016927a413048010380d8000db014130480e0341670005101413048010380d7015ec3ac13048010380d8
  | 8, 0, 10 => 0x504c123a80e03416700005204120040e034177000057a4130040e0344370000504c120040e03547701413048a60040e11c0d81542b01413048010380d88000504c1219c010380d801413048270040e034c08000050b813048010380d70148634013048010380d80dc0504cb2048010380d80002b01412064010380d70ac0504c120040e0344380000504c01038470344370000504c12005de0380d70000504c56048010380d7
  | 8, 0, 11 => 0x1413048010380d07016800000048190040e03438600013048010380d10c3870008d01413048010380d71540504c81048010380d800000048010380d05c386014132c8120040e0341c87ac2b01413048010380d8015e904c12298010380d80002b01413048010341c70151c04c12005ed0380d80000520412064010380d701413204120040e0344380151c04c2d048010380d80dc0521813048010380d8000370141304801038187
  | 8, 0, 12 => 0x1f00504c120040e0340680021201413048010380d70000504c120040e03611701413048dd19c010380d8015e904c12004210380d8000050b46a048010380d70005504c120040e03438736c2b01413048010380d80dc0504c120040e0bc0d80000582413048010380d70141325812298010380d80148604c120040e0341c80000504c120040e0601c78d88d01413048010380d80ac0504c12004080380d80000504c120040e1700d7
  | 8, 0, 13 => 0x1413048670040e03418800013048010200e03438701413048670040e0c40d80000001413048010381860000504c120040e1940d700000014190040e0344360151c04c120040e034c0836c0504c81048010380d80ac0504c120040e1380d800000014010380d10c1760ac053ac13048010380d80000004c120a0010380d60000004c120040d0703860000504cb2048010380d70003704c120040e11c0d70141320412004080380d8
  | 8, 0, 14 => 0x1413214010380d61540504c12298010380d80166d04c1219c010380d80148604c120040e0366f80000504c120380d058f678582b01413048010380d801413204120040e1380d800005b381304801038187014eb04c81048010380d80000504819298010380d701413048a60040e034438000db04c120040e0343870000015405064010380d600055014130040e03443701413048010380d07038800005048a60040e034177
  | 8, 0, 15 => 0xdb014130040e03443701413204123a8010380d80000504c015180e03443701413204120043b0380d80000504c12108010380d701413048010380d1801c80000504c12298010341c70000504c010200e0344370000504819004210380d701413048010840e03443800005048010840e034177000eb04c120040e0343870000504c120040e0340670000504c1244c010380d700000014130040d0704362340504c2d048010380d8
  | 8, 1, 0 => 0x141304801084080380d80000504c12006390380d70000504c120040e061a472340504c120040e034c080000504c120040e035147000053ac130040e0344370000504c2d048010381870000504c12004210341c70023001413048010380d736c0504c12298010380d80000504c120040e035e5700013048010ec0e0343870151c04c1219c010380d801413048a6004080380d8014130b4b2048010380d80000504d09048010380d7
  | 8, 1, 1 => 0x14130b4120040e034388015e904c120040e0341885380504c81048010380d80000504cea0040e0344372340504c12006170380d80000504c010ec0e0344370151c04c120040e47c0d8014130b4120040e0340680000590413048010380d70000504c1219c0e0342470000504c710040e0344370000504d73048010380d70002b014130480e03416701413048a60040e1380d8014eb04c12298010380d80000504c1269401038187
  | 8, 1, 2 => 0x1413048010380d30038800005048010380d0601770007c01413048010380d701413048010382f034c08014130b4120040e03460836c0504c120040e0365182340504c1219c010380d80000504dcc048010380d7014eb04c12a20010380d80000504c120040e034e770000004c120380d0583860148604c120040e034c0801413048ea298010380d801413048010380d3001680dc0504c120040e0341c80000504c810480e034167
  | 8, 1, 3 => 0x504c120040e034d970019101413048010380d70ac0504c81048010380d800013048010200b0380d7014132c8120040e0342480148604c1219c010380d801413048dd004080380d81540504c120040e034b081540504c120040e0341880000504c122980e0341670000504c120040e034b17014132c81219c010380d800005048190040e03418701413048010380d06043800000014130380d0584360017f01413048010380d7
  | 8, 1, 4 => 0x1413048670040e03438800005b3813048010380d700005350130040e0344370000504c2d0483b0380d736c0504c120040e0341880151c04c120040e0344380023601413048010380d701413048670040e0340680002b04c120040e03438701413048010200e0341880000504c12900010380d70148604c120040e034248014137302d048010380d80000504c010380d10d7d70000504c120040e090187014130b4120040e034e78
  | 8, 1, 5 => 0x1413048670382460000504c120040e11c1870148604c122a8010380d8848057a413048010380d80151c04c12004080380d8014132c8120040e11c0d80002b014130040e0344370027301413048010380d701413048010384e034188234057a413048010380d8014eb04c120040e03418800013204120040e0343870000504c120040d070ef71540547013048010380d801413204120040e034cb80000504c120040e0366f7
  | 8, 1, 6 => 0x8d014120040e034177014eb90c13048010380d80000004c010380d10c3864388d01413048010380d80000504cb204801038c0700000014d4048010380d60000504df4048010380d7000057a413048010381870000504c2d048010380d7015e904c120040e0341680000504c810040e0344370000504c90048010380d701413048ea0040e0341880000504c120040d070e170dc0504c120040e034c0801413048010ec0e034188
  | 8, 1, 7 => 0xdc0504c1219c010380d801413048018300e034c080151c04c123a8010380d8015e904c120040e0343880151c04c120043b0380d8015f147013048010380d80000504c120040e034cc71548d01413048010380d80141320412004210380d8015e904c120040e0bc0d80000504c1200563038187015e904c120040e03406801413048a60c0010380d81440504c120040e1380d80008d01412064010380d72340504c120040e034438
  | 8, 1, 8 => 0x15e904c120040e03460801413048670040e0341c81540504c120040e1940d836c8d01413048010380d81540504c120040e0341680000504c810040e1380d72340504c12004080380d80000001412064010381860000504c120040e0604378485501413048010380d800000014120040e06017600005048190040e03416701413048010380d0584380000504c120380d06016700005048010380d0581770000504c120040e034c07
  | 8, 1, 9 => 0x1413048010200e03416800005048010380d05c38701413048010380d0901c8848db01413048010380d800005048190040e0bc0d701413048010382f0344380000521813048010341c700005048190040e03406701413048010380d018438234053ac13048010380d80000001413048010601c600005048010382f03417700005048010380d0181770000504c010840e0344370000504ce6048010380d70000504cb2048010341c7
  | 8, 1, 10 => 0x1413048010200e03406800005048010380d1801770000504c120061f0380d7000052191c048010380d72340504c120043b0380d8014130b4120040e034c08014eb04c120040e03611800013048010380d0e1867000000dc130480111c0d636c0504c120040e0341680000504c1219c010380d71540504c120040e0bc0d81540504c120040e03406800005470130480e03416700005048190040e03438701413048010380d10c388
  | 8, 1, 11 => 0x13048010380d0603870000504c12410010380d7014eb04c120040e034388014eb04c120040e0340680000504c120040e47c0d7014132c812004f80380d801413048010200e03438836c0504c120040e0bc0d836c0504c120040e0340680000504c120040e3880d700005048190040e03460701413048010380d1804380ac0504c120040e03418801413048010200e0bc0d80000504c120040e1381870016201413048010380d7
  | 8, 1, 12 => 0x504c010380d06043701413048010201a0380d8015ec21813048010380d801413048010384e034608014eb04c120040e034608000050b8120040e0340675880504c2d048010380d801413048ea0040e03406801413048010ec0e034068014135cc12004080380d80000504c120040e0348970ac0547013048010380d80008d014130480e0341670000504c122a8010380d701413048010200e034608000057f413048010380d7
  | 8, 1, 13 => 0x74014130040e0344375fc0504c12004080380d800000014130b43b0380d600005470130040e03443701413048010380d10cd980000504c120380d0181670000504c12334010380d701413048010840e0341880010e01413048010380d7000db15413048010380d70000504c120040e0362270000504c120380d05a1c70000504cc3048010341c77ac3701413048010380d80011c04c120040e0343870000504c120040e034577
  | 8, 1, 14 => 0x504c12004080380d700005218132a8010380d70000504c12004080380670008d04c120040e034387000000ac13048210380d60151c04c12004210380d80005504c123a8010380d72340504c12434010380d8000057cc13048010380d70000504c120380d059e5700013048671c0010380d70005501413048010380d7015e904c2d048010380d80ac8d01413048010380d80000504c120380d0583870000504c120040e034437
  | 8, 1, 15 => 0x1540504c2d048010380d80008d014130040e03443700005350120040e03443700013048010380d0583870ac0504c120040e0340680148604c81048010380d801413048010200b0380d8000050b412064010380d7014130b4120040e03443800000014132c801038c06000050b4120040e0341770000504c120040e0350178d8db01413048010380d80dc0504c120040e0354c801413204b2048010380d80000504c12005460380d7
  | 8, 2, 0 => 0x504c010380d10c38700013048010380d0e11470000504c010380d018437014eb04c2d048010380d80000504c122980103818700000014120040e034c1636c0504c2d048010380d8000000142e048010380d60000504c010380d05843700013048010380d018387014130b412004080380d801413048670040e11c0d8000057c413048010380d7015f304c2d048010380d80021601413048010380d70000504c121c4010380d7
  | 8, 2, 1 => 0x1413204120040e0346281540504c12004230380d80002b01413048010380d701413204120040e0341c80000504c2d0480e0341670000535013048010380d75885501413048010380d801413048010380d10cd680000559413048010380d70000504c12504010380d70000504c120040a0380d701413048010840e0340680000504c120040e034f670000504c120040e036387014130b4123a8010380d800000014130480e034166
  | 8, 2, 2 => 0x1540504c120040e03443800055014120040e0341770005501410048010380d700005048190040e03443701413048010200e03457800005048010380d10c17700000014130040e034436015e904c12004080380d80ac0504c2d048010380d8015f37a413048010380d836c0504c12410010380d80005504c12004210380d70000504c120040e0348a7154057a413048010380d80000004c120040e03438600013048010380d0e0ad7
  | 8, 2, 3 => 0x36c0504c120040e036228014130b464048010380d800000154133a8010380d60000504c12a00010380d7000130b4120040e0343870005501412064010380d7
  | 9, 0, 0 => 0x5048010380d05d8057a413048010380d701413048670040e035c0504c120040e034c07014130b4120040e035c0001413048010380d601413048010380d181c0504c120040e03438701413048010382f035c0504c120040e0340670000504c120040e06180504c120040e034167014132c8120040e035c8d01413048010380d70151c04c120040e035c0504c120040e034187
  | 9, 0, 1 => 0x504c12004210380d70000504c010380d10d80004c120040e0343860ac0504c120040e035c00014130480e03416601413048ea0040e035c0504c120043b0380d7014eb04c120040e035cdb01413048010380d701413048010200e035c5501413048010380d700005048190040e03580504c120040e034437
  | 10, 0, 0 => 0x1413048010380d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 84
  | 9 => 74
  | 10 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f1f9e0003f780000000000700007ffffffe00000000e000001c0000000fc0e061c0f00807e000001c07000071c0e0603f83f87803f1f9e00000000
  | 0, 1 => 0xe00ff803ffc007f0381c18387b866700703860774719f0001f803f03f7f803f1f9e000000000001f800003f780fffffffc000000003f1f9e3f7ff7ff
  | 0, 2 => 0xfffe0003ffffe3f1f9fc07c07871fffffe3ffffffffffffffc0040180fff0001fffc0000e00ff81c003ff80e070387f80781e0fff0001c0000000
  | 0, 3 => 0xe38e399f87879e70070387f88b8e60e07fc07c7778e1ffc7e3e7c7847998000ff800003ff8000000003f03f078e000001c0000000ff8fc79f88b8e60
  | 0, 4 => 0x1c0e3e03f83f9f81c71c66078786181c7e3e63f83f9f80000000070070181c0e0600003f8000070386070071981c0e060000000000381c1838038660
  | 0, 5 => 0x38038060fff0001fffc0007fc0ffe1ff83fff81f803f8388871e0ffffffe3f83f8781c0e0600703f8180070386000071801f8fc7800000000
  | 0, 6 => 0xffffffe387b86670381c18000000001c0e061c07c0787ffffffe00000000fff0079fffc0060fffffffc0000780000000038738067000fc000003fe00
  | 0, 7 => 0x3fffffff1ff00003ffc000000000000770701f00000003ffff87f000e0000003f8000001c00387386670000380070071980000001ffffffff
  | 0, 8 => 0x381c18000000000380000387b80670001c00380386600381c19c78479981ff007e3ffc007f1c0e0603ff3f87f03f1f9e3f0ff7f8ffffffe00000600
  | 0, 9 => 0xe0003803f8600001c000003860000003800770719fe070001c774000000703860000718003fe01e007ff807ffffffe00000000ffffffe38038660
  | 0, 10 => 0xfc0e061c0800800e00ff81c073ff87fffffffc003ff80e3f1f9fc07c0787fff001ffffc00071fffffe3f8ffff8ffffffe000386000381c1800700007
  | 0, 11 => 0x1c0e0603f8000001f8fc780003fe00e000001c00000000001c0038038660000e0003f03f878ff8fc79f8ff8e67e000001c0000000e000001c0000000
  | 0, 12 => 0x1c7e3e63ff7f9ff0000000070070180381c1800038600fc0ffe000000000ffffffe3f83fe78000038000707187fc0ffe007007198007038600000000
  | 0, 13 => 0xe381c19c70876181c0e0603f83fe780381c18387800070000001ffffffff000e3803873f9e7fc00001ff800000fffffffc0800800ff8fff800000000
  | 0, 14 => 0x1c0e06000700007007038600707187e000001c0000000ffffffe3ffc007fe000001fffc007fe3f001fc07c00071ffe07e3ffff87f1c7e3e600000000
  | 0, 15 => 0x1c0e0603f83f878fff0001fffc007ffffe06000000000ffffffe007000071c0fc603f83fe781f8fc783f83fe781c0e06000000000e000001ffffffff
  | 1, 0 => 0xe070387fffffffffff1c19ffff8667e000381c0007180e00ffe7c003ff980000001f88b8e60e3f1f9fc07c0787e38ff99f87bffe71c0e0603f83f878
  | 1, 1 => 0xfff0019fffc00671ff00663ffc007fffffffe0774719fe380001f8780000ff8fff9c003ff800000000000000000000001c07c0787fc70001c7840000
  | 1, 2 => 0xe00fc01c003fe00ff8fff9fffbffffffffc7ff8ff8e670000000380380601c7e0663ff7f87f0380018387b8067e3fff9fc003ff80e00ff81c703ff98
  | 1, 3 => 0xfffe3fffffc79ff000ff980003ffe7e00ff81c0007180000ff860003ff9fff8fff9f88bffe0e00fc01c0038e0000000003f77f1fffffffffc0080600
  | 1, 4 => 0xff80001f88800001f8fc783ffbfe7fe00ff81c00386001c0e0603f83806000703860774719ffff038638780007fc7e3e7c7847198fc7e3e7c7047998
  | 1, 5 => 0xe070001c00000001c0e0603ffbfe7f00000003f83f878fc0ffe1f803ffe0fff0001ff800000e001c01c0038600e381c19c0080600007038607740007
  | 1, 6 => 0xffe00003fff8e00ff81ff03fff8fff0007fffc001f1ff00063ffc001fe380001f8080000e07ff87c777ff9fffffc7fffff8e7f00000003ffc007f
  | 1, 7 => 0x1c000703f618fff0001fffc0000fc7e3e7c7807998fc7ffe600000000ff8fc79f88b8e60fff0061fffc0078fc0e061ffffffffe38ff9800707187
  | 1, 8 => 0xfff0067fffc0018e3f1f9fc0740787fff1c19fffc00000381c18387b8667fc7ffe7c787ff98fffffffc00c0780000ff800003ff80000038000007180
  | 1, 9 => 0xfc7e3e7fffc79ffe3f1f9fc07c0607000e3800003f9800070000077470181c7006607840018e3fff9fc003ff80000038000007180fc7e3e7c7847998
  | 1, 10 => 0xfff0067fffc007f1ff007e00000000fc0ffe03f83f9f8fff007ffffc007f000fffe0003fff8000ff860003ff80fff0001fffc0060fff1c1800000000
  | 1, 11 => 0x1ff00183ffc006700000003ffbfe7f1fffffe3fffffffe000001f8000000ffffffffffc0000e3fff9e0000000000700060774001f000fc7800038e60
  | 1, 12 => 0x3f001e007c0007fc0ffe1c003ff80e000001c7740000e3f0001ff7c000000700000774701ffc7e3e7c7f4799f007038607047198fc7ffe7c003ff80
  | 1, 13 => 0xe00e381c0007980fc70001fff40000fffffffc703ff98fff007ffffc0067fffe061fffff878e00ff8000000000fff0019fffc0067e07ff87c703ff98
  | 1, 14 => 0xfc00001c0000000e001f81c0000780000fffe0003ff800001c0000738607038001838780067ffffc7800000000fff007ffffc0000000038000007180
  | 1, 15 => 0x381c18007386071c0e0603f807018e07ff87c707ff9800000003ff7f9ff0381c183f7ff7ff0000000387b86671ff007e3ffc0067000e0000703f818
  | 2, 0 => 0xfc000773fe1f1fffffe00000000e000001c0007180e00ff81c00000001f800783ff8007fff8fff9ff83fff81f80078388800600381c1838780067
  | 2, 1 => 0xfc0ffe1f883ffe0fffffffc777ff9fe00ff800000718000000003ff3f87fffffffe3f83f9f81c0e0603803f860e38ff99c003ff801c000003f83f078
  | 2, 2 => 0xfff0019fffc0000fff007fc00000001ff007e387800670000001c003ff80fc7e3e7ff87f9f81c0e06007807818e380019f8780067fff0079fffc007f
  | 2, 3 => 0x380000387800071f8e07800000000000ff9e0003ff87fff0387fffc719f0070000077400071c0e0603f83f878e381c19f87b8667e38ff9800000000
  | 2, 4 => 0xffffffe00040000e381c19ffffffffffffffe07007198e380001c00000000070386070471981c7e3e60003f980fff0001f8780000ffffffe00007180
  | 2, 5 => 0x1fffc79fffc7e3e7c78479981ff001e3ffc007f0000001fff7ffff0070386000000001c0e0603f83f878e00ff81c003ffe0fff1f9e00000000
  | 2, 6 => 0xffffffe000001801ffe3fe3ffc79fffff001ffffc007fffffffe0774001fe00e001c003f800fff0001c7740000e000001c7000000e070387c0040180
  | 2, 7 => 0xfff0001fffc0000000e0000073f8071c0e0603f8bf878000ffe60003ff981c0e0603ffff87ffff0001c00000001c700663ffc007fffffffe00800000
  | 2, 8 => 0xfffffffff8ffff81ff1c7e3fff867f038001838780067e000001c0700000e3f1c1fc07c0607e3f1f9fc0000780e00ff8000038600fffe3e600000000
  | 2, 9 => 0x1fffff7ffffffffff87bffe7e00e381c003f9800000001c78479980071f8600038600fffffffc7847998fc7e3e600000000fc00001fff00007
  | 2, 10 => 0xe00e381c0007980e00ff81f803ffe01c0e3e00000718003f1f9e3f7c0000e00fff9c003ffe0fff0001fffc000700000003f7ff7ff0381c1838038060
  | 2, 11 => 0xe000381c00001801ff007e07fc001f000ff800003ffe0000000000000000e00ff99c003ff8000703860774719f0000001ff7fffffe00ff81ff83fff8
  | 2, 12 => 0x1c000003f8380601c0ffe03f83fff8fffe061fffc0000000ffe60003ffffff8fc79f8fb8e67fffffffff83fff8e07ff87c003ff80fc0e061ff83f878
  | 2, 13 => 0xffffffffffc0007fff000000000000e3f0001c0000000e380001f87800071ffe07e00000000e00ffe1c003ff80ff80079f88800600381c1800000000
  | 2, 14 => 0xe001f81c003f780e38ff99f80bffe0fff007ffffc0078fff001ffffc007fe3fff9fff7fffffff8fff9ff8bfff8ff80001fff80000e070001c0740000
  | 2, 15 => 0xffffffe3f7ff7ff1fffc7e3fff8e7f1c000603f80007800000003fffffff0380018007800071ff00003ffc0007e3f1f9fc07c0787fff0001fffc7018
  | 3, 0 => 0x703863ff7f9ff00000000774719ffc00061ff800078ffffffe000000000000001ff83fff8e000001c00000000001c0000038600007038600700007
  | 3, 1 => 0xfc0ffe038038660fff0079fffc007fffffffe007c0007e00ff8000700007e07ff8600000000000000000000000fff0001fffc0000fff0001fffc0007
  | 3, 2 => 0xfff0001c0700007fc00001ff8000001c0e061ff83fff8fff0001fffc00001c0e0603f83f9f8fff007ffffc001fffffffff88b8e60ff8fc7800000000
  | 3, 3 => 0xe00ff81c003ff80000ffe00003ff8000000000774001f000fffe0003ff9f1ff007e3ffc0000e00ff81f88bffe00070386077c719ffff0001fffc0007
  | 3, 4 => 0xff800073ff87000038000000180ff8fc79ff8bfe781c0e06038838860ffffffe0003f980e07ff87c007ff800000000000071801ff007e3ffc007f
  | 3, 5 => 0x1fffffe7ffff0061fffc0000fffffffc0000000e00ffffc003fff80381c18380b8660000000000000000fff0001ff8c0000000ff9e0003ffff
  | 3, 6 => 0xfff80003ffe0007038607f4719f00703860774799fffffffe0003f780e001f81fffffffffc00001c78000001c000603f800078000ff800003ff87
  | 3, 7 => 0xfffffffc08409800381c1838780000fffe061fffff87f1c000003f8000001c0e0603f83fe78000fffe0003fff81ff03fe3ffc71fffc70001c0000000
  | 3, 8 => 0xfc7e3e7c7847998000ff800003ffffe00ff81c0000000fc0ffe1c083ff8003f001e3ffc007ffffe3e7fffc799803f00003f7ff078000000000700007
  | 3, 9 => 0x7c00071c700003ff78067fffff81ffffff87fc7ffe7fff7ffffffffffe00000800e000001c0000000000fffe0003ffff1c0e0603f83f878
  | 3, 10 => 0xe00ff81c003ff8003f001e3f7c007fe070007c774001ffff007e00000000fff0001fffc0007e00ff81c003ff80fff007ffffc00781ff00603ffc0078
  | 3, 11 => 0xfff1c19ffff80600071f860777f79fe38ff98387b8667e3f1f9fc00c0780fc0e3e1ff83f9f8e000001c0000000ff8fff83ffbfe7fe000001ff800000
  | 3, 12 => 0x1fffc719fe3f1c19c07c06070381c1800780607ff8fc7800000000e381f99f87b87e71c7e3e63f87f9f8ff8fc01f88b8e00fffe3e600000000
  | 3, 13 => 0x1c0ffe03f83fff8fff0387fffc00001c000003f807018ffffc79fffffe7fffffffe3ffbfe7ffffffffffff8667fffff81ffffff801c0e061ff8bfe78
  | 3, 14 => 0xfffffffc00079801f8fc603ffbfe78ffffffe38780067fc0ffe03f83f878fffffe1fffffff8e3fff9e3f7ff7fffff1f9ffffff7fffff1c19fffc0607
  | 3, 15 => 0xfc0e3e1ff83f9f8038001838780067fffff81fffc0000fc0ffe1ff83f878007038600740187fff1c01ffff866003f1f9e387b86670381c183fff867f
  | 4, 0 => 0xe071f87c774779ffff1c01ffff8600fc7e3e7c7840000e07ff860777f79ffff0001fffc7998e00ff81c777ff9fe07ff860774719fffffffe3ff7f9ff
  | 4, 1 => 0xfffffffc0038e00e07ff87c7740000fff0001ffff80600381f98387bf7e7ff8fc79c0038e001ffe07e3f83f878fff0381fffc71801c0e0600783f818
  | 4, 2 => 0x1c0e06007007018ffffffffffff878e38ff81f87bffe0e381f99c0780787fffffffc003f800fffffffffffff800001f9e00000787e38fc19f87b8e67
  | 4, 3 => 0x381c183f7bf67ffc7e061c78478181f800783ffc007fe3f1f9e00000000fc0e3e1c7807998007038600000000fffe06007747018e381f99f87bf7e7
  | 4, 4 => 0xe07ff87c077ff87fff1f81fffc0780e3f039fc07c0187fc7e3e7c0007980e070387c774719f00000000003fffffffff87fffc719ffffffffff7fffff
  | 4, 5 => 0xfffff87ffffff801fffffe3f7ff7fffc7e3e607807818ffffffffffbffff00000000000007ffc7e3e60704719800703863f77f1ff1f800003ff8701f
  | 4, 6 => 0xffffffe0003ff80ffffffffffc719fff8fc783f83f878038fc18387bfe671c0e06007807818fff0001ffffff80fffffffffffff9fffffffe38038060
  | 4, 7 => 0x380000000000000380000071801c0e0603f800000e38fc19f80b8e601c703e607f4719fffffffe0700701803f1f9e0774719f000007e0000007f
  | 4, 8 => 0x1f81c783ffb867ffffffffffff86001c7e3e63f83f878fc7ffe600000000fffe06000000000e381c19f88b8e60fffff87ffffff9f1f8fc783f83f878
  | 4, 9 => 0x1f8fc783ff3f87f03fff9e3f7fffff1c0e0603f807818e071c01c77786071c0e060380380601c0e0003f83f800fff1c19ffff8660ffffffe00780607
  | 4, 10 => 0x3f1c1e3f7f867f1ff1c7e000000000381c18380b86600380000387b80600381c18380b8660fffff8000000000007038607740000ffffc19fffffe67
  | 4, 11 => 0xffffc79fffc0000e38ff99ff7bfffffff1c19fffc0600fff1c19fffc0007ff8fc78380b8660ffffffffffffff80000000000000001c7e3e607847998
  | 4, 12 => 0xfff0387fffff1ffe3f1f81c07c0780ffffffe3f77f1ff03f1f9e077c779ffff0001ffff86671c7ffe63ff7ffff0000001c0080600ffffffe38780007
  | 4, 13 => 0xe3e600007998fffe3e7fffc719ffffe3e7fffff9ff007038607007018fc70387c7847198038ff98387bffe7fff1f9fffff8667ffffffe380b8660
  | 4, 14 => 0x7998ffffffe388388601c7e3e607f4799f1ff007e38fc0067ffffffe0003f8001fffffe3ffbfe7f0000001ffff8e7fe3f0387c07c0187
  | 4, 15 => 0x3803803f1e00381c18387bffff007e3860777f99fff8fc7800000000007000600040000e38ff99c07bff87fff0001fffff878fc0e061c7847998
  | 5, 0 => 0x70380077471801c000603f8070780381c19f8fb8e67ffffffe387b8600000000007840018e3f1f9e387b8667038ff98387bffe7e00ff800003f800
  | 5, 1 => 0x1c777ff9ffffffffffffffff1ff007e3f800078fffe061ffff8860fffe001fffff8001c7e3e60774719ffff0387fffc0187e00e001c003f800
  | 5, 2 => 0x1c700663ff4007f000006600000018e3f1f9e00740187ffffffe00740187e00e381c0007980fffff99ffffffe71c7e0663f87f878fff0001ffff8067
  | 5, 3 => 0xe071f87c777f79f0381f9800007180e00ff81c0038e00e07ff81c777ff871f80079f88b8e601f8fc78387b8667fc0e061ff83f87803f1f9e0777f79f
  | 5, 4 => 0xffffc61fffffe780000000000000000070387c777ff9ffc7e3e60774719f1ff007e3f8c00780381c19f87bffe7fffe061c003f800e38ff98387bfe67
  | 5, 5 => 0xe3f1f9fc07c0000fffffffc0038600e00ff81f87bffe7000fffe00038fe7fc0ffe1c783ff98e00ff81c787ff9803f1f9e007c078703f039e077c719f
  | 5, 6 => 0xff8fc79c0880e00fff1f9ffffc0000fff0386000000000000001c08008001c0e0603f83ffff1ff1c7e387b8667fc7e067c7840818ffffffff803ffe0
  | 5, 7 => 0x7038607047198ff8e061f88b88600000001fffff8780381f9e387b87e703f1f9e3f7c719f1c7e3e63ff400001c7e0603ff7f87f03f1f983f7ff7e7
  | 5, 8 => 0x700007000e0600000080003f039e3f7c71fffff1f87fffff79ffff1c19ffff8600ffffc01ffff8e000000001ffffff80fffff81ffffff98
  | 5, 9 => 0x1c0e06007807818ffffc79ffff8e60fc7ffe7c777ff9f1f8fc780770701fffffffe387b8060000001e00000007038fc78387b8e67e07e387c7047998
  | 5, 10 => 0xe00ff81c773ff9f1c0e0603f80007803f1f9e3f7bf67f1f8fc783ffbf878e07e387c774799f0381c18387b8660fff1c01ffff8607ffffffe38880060
  | 5, 11 => 0xffffff9ffffffffffffffffffc70180000000000007870071f863f77f7ffffffffe00738607ffffffffffff9ffe07ff87c777ff801f8fc78388b8e60
  | 5, 12 => 0xe38e001f87bf860fc0ffe1fff3ffff03f03863f7ff1ffe3fff9ff87bffe7000000000038000fff1c1807740007ffffffe387bf7e7fffffffc073ff87
  | 5, 13 => 0xfffffffc0007180e07e387c777f99ffff1c19c0038600fc703e7c7840198fc0fc61f8838e60ffffffe38738067ffffffe3f800078e00e381c003f980
  | 5, 14 => 0xffffffe3ff3f87f000e3e60003fffffffe061fffc08001c0fc783f83fe78e38ff99f87b8667fffffe1ffffff80ffffffffffffffffc01c01ff838660
  | 5, 15 => 0xe00ff9fc003ff870001c1800000600ffffc79fffff8780001f9e0003ffffffffffffffff800e00ff81c003ffffffffffe000079981c0fc603ff3fe7f
  | 6, 0 => 0x1c00060008000000000001ff8ffff8fc0ffe1ff800000ffffffe00000787fffff9fffffffff000000000700007fffffe1fffff878ffffffe3fffffff
  | 6, 1 => 0xffffffe0777f99fffffffffffff7ffe07ff87c073ff87
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6ff7ffef66ff7d6009048a097092afffffffe24424054f249681d2adbf82909848b09f09aaff2d968bdbfdbfaf9d2e9753f93f8796ff7ffef66ff7d6
  | 0, 1 => 0xf24ff80091240294b95cdab97b96ef24f27ae4f74f3bf6f67ff4ff3ff7fb6ff7ffe244240546247f80d22ff782ffffffff6efffd66ff7ffeff7ff7ff
  | 0, 2 => 0x6dfe0002d2ff62d168ac06c07860db697e2d52407dffffffe64464154fff9201fffd2d00f24ff81d2afff822944a5079179169fff9201f6ed2d00
  | 0, 3 => 0xb9da35b6bd4696d24f27af94c94c14d6bd82f9ddb0c3db46a32546846910f24ff81d2afff820d269743f13f079f249201d2ad2d00db0d851b08b0c40
  | 0, 4 => 0xbd6eff57fb7fbfb4625ca4942b9692bdfefff7ff7fbff04221240f10f0399d2e9753683f85024f27ae4f74f3bf9d2e974240240504b95cdab97b96ef
  | 0, 5 => 0x90485039139069fff968bfffdbfafff6fff5ffbffffb29427d06224f3c2fffffff3fd3f87d9d2e9753f93f87924f27ae4664f396dfbfdfe24424054
  | 0, 6 => 0xffffffebd7bd6ff4b95cda206292c69d2e974e42e47d2ffffffe2d72d2fffff9251fffd2d40ffffffee46e47d60994cda397392efd20fd8192abfe82
  | 0, 7 => 0x9100029fff9201fffd2d0004b25ae0f70f2bf00000011b91b829900e9011283f8004b95cdab97b96ef24627a44f34f3bb0000001dbbdbfab
  | 0, 8 => 0x4b95cda204200444b95cdab97b96ef4b95cdab97b96ef4b95cdb62c629440db007e2d50007d9dbedff3ff3faff6f67b74f60f6550ffffffea46a46d6
  | 0, 9 => 0x990e9513b93f8694205c80902b968224f27ae4f74f3bff6f9201dffd2d0024f27ae4f74f3bf909e90b12c3f804ffffffe2462d2d6ffffffebd7bd6ff
  | 0, 10 => 0x900800100800800f2dff8bdbffffafffffffff6efffd662d120ac04c0504fff920bfffd2d040d2697424024050ffffffeb46bd6d64b95cda297292ef
  | 0, 11 => 0x9d2e9753f93f879dfbfdffb6ebfed6f2d968bd2edbf864b05cd0b93b96eb9d2e9753f93f879db0d851b08b0c40f249681d2ad2f82f249681dbbdbfab
  | 0, 12 => 0xbdfefff7ff7fbff04225a40f30f2bb4b95cdab06b96c6ff6fff424024050fffffffbffbfeff20d278a4b74f3afff6fff46f36f3fb24f27ae04404014
  | 0, 13 => 0x46231248f18f4399d2e975bfbbfefb4b95cdab97b96ef0000001db9d2d29b9defdb7bf7fbefff69201ffbd2d00fffffff24c24854ffffffe24424054
  | 0, 14 => 0x9dbedfe2d72d2ff24f27ae4f74f3bff249201d2adbf82ffffffe2d52407df249201dbbd2d29f2d920bd2ed2d049dbe97f3fd3f87dbdfeffe24424054
  | 0, 15 => 0x9d2edf53fb3fafbfff9201fffd2d29ffffffe24424054ffffffe2d72d2ffdf2fdf5bfbbfefbdfbfdffbffbfeff9dbedfe24424054f249681dbbdbfab
  | 1, 0 => 0x2040201dbbdbfabfffdedbffffbfeff24b781d2adff82f24ffa5d2afff92000000190890c0062d168ac06c0786fbdffdbfbffffef9dbedff3ff3faff
  | 1, 1 => 0xfff925bfffd2d6d0db007e2d50007dffffffe6f76f3fffbd9201fbfd2d00fb4ffd1f2afffc20000480002092820000000c02c0782f669201d6ad2d00
  | 1, 2 => 0xf24ff81d2afff82fffffffffffffffdb9d85bb0cb0c440904cd0393392eb9dbe97f3fd3f87d099485a3953906dffffffff6efffd6f66ffa5dfbfffbb
  | 1, 3 => 0xbdfa37f6fd4697d0006dda0002d2eff24ff81d2afff820006dae0002d2bffb4ffd1f2afffc2d20d801908b0c0000000005b35b3abffffffea44a4454
  | 1, 4 => 0xfb49201f2ad2d00dfbfdffbffbfefff24ff81d2afff829d2e9753f93f87924f232e4f54613dfffb7aebd79d6bfb46a32546846910b46a32546846910
  | 1, 5 => 0xf6f9201d6ed2d009d2e975bfbbfefb00000011b91b829ff6fff5ffbffffbfff9201fffd2d00f24de81d2afbf8242010008008040024f27ae4f74f3bf
  | 1, 6 => 0x6df40002d2fbff6fff5ffbffffbfff922ffffd2d3d0db002e2d50003dfb49201f2ad2d00f6fffafdfffffbfdfbd87fbddb0c7d000000009100029
  | 1, 7 => 0x4627da49f3bf6bbfff9681fffdbf82b46a32546846910ffffffe24424054db0dcd1b0ab9ec2fff9275fffd2d799008001dbbdbfabfbdffda6b76f3ef
  | 1, 8 => 0xfff9225fffd2d1062d168ac06c0786fffdedbffff2d444b95cdab97b96eff66ffa5d6afff92ffffffee44e45540006d800002d28220427804224f382
  | 1, 9 => 0xb46a3254f94693962d168ac06c0786b04ef8152a7fb8224f23244f74f139042002404000010f2dff8bd2efff8620d278a4264f386b46a32546846910
  | 1, 10 => 0xfff927ffffd2d7d0db007e24400054ff6fff57fb7fbfbfff927ffffd2d7d0006974000240500006dae0002d296fff9201fffd2d00fffdeda24420044
  | 1, 11 => 0xdb005a2d50006d00000019bb9beabffffffffffffffffb49201fbbd2d00fffffffffff6d54ffffffe2442405404b002e0d50003d000485000020040
  | 1, 12 => 0x9000a00400004ff6fff5f6afffd2f249201dbbd2d00fff9201fffd2d0024f27ae4f74f3bfb4fa7af4ff4fbbf246232446046110ffffffff6efffd6
  | 1, 13 => 0xb04a30142846900fff9201fffd2d00ffffffffffffffffff927ffffd2d7dffffb75fffffd79f24ff8000024000fff96dbfffdbfeff6fffafdfffffbf
  | 1, 14 => 0xff69201f6ad2d006241680c02c07820006dfe0002d2d64295c8a997b96af4b9105ab979046dffffffe24424054fff927ffffd2d5424627a44624f392
  | 1, 15 => 0x4b95cdab97b96ef9d2e9753f93f879f66ffa5d6afff9200000015bb5bbab4b95cdafb7fb7ef0000000993996ab0db007e2d50007d942e9251f93f839
  | 2, 0 => 0xd6bfdaf9ffbfebfffffffe24424054f249201d2adbf82f24ff81d2af6d000db007e2d50007dfffffffffffffff0900050200000404b95cda2952006d
  | 2, 1 => 0xfb4ffd1f2afffc2ffffffffffffffff24ff804226f38200000011bb1baabfffffff7ff7fbff9d2e9753f93f879fbdffdbf2efffc69d2e9753f93f879
  | 2, 2 => 0xfff9201fffd2d00fff927ff6ed2d540db007e2d50007d0000001d2adbf82bd6eb757f97f979942a12506806810fbd925bfbfd2d6dfff9251fffd2d69
  | 2, 3 => 0x4b9148ab97996af9dbe97e244240540006d8a0002d286fffb7affffdffbf24f068a4f74b3af9d2e9753f93f879fbddedbfbffbfeffbdffda20424044
  | 2, 4 => 0xffffffe244240544201001dbbdbfabffffffe6f76f3fffbd9201f2ed2d0024627a44624f392bdfefff76e7fbd6fff9201fffd2d00ffffffe6666f3d6
  | 2, 5 => 0x14b942929b46a7a546a4fb920db007e2d50007d0000001dbbdbfab2df6ffe244240549dbedff3fd3f87df24ff81d2afff82ffffffe24424054
  | 2, 6 => 0xffffffe244240540db217e2d50407dfff920bfffd2d2dffffffe2d52407df24ff81d2afff82fff9201fffd2d00f669201dfbd2d00204020040040100
  | 2, 7 => 0xfff9201fffdbd29909ed8b1bf3faaf9d2e9753f93f8790006da40002d2929d2e9753f93f879fff968bf6edbf8604200240d100039ffffffe24424054
  | 2, 8 => 0xff6fb75f68f6d504fb5cfebd7b96ff099005a2950006df2d9201dbfd2d00429100a8048040462d168ac06c0786f24ff80902bd682ffffffe24424054
  | 2, 9 => 0x1dbbdbfabffffffffffffffff24ff81d2afff8200000014284290066f7fae946bd696fffffff66c66954b46a32404004010fff968bfffdbfaf
  | 2, 10 => 0xb04a78142a4fb82fb4ffd1fbbfffebbd6eff46626f3d26ff7ffeff7f6554f24ffd1d2afffc2fff9201fffdbfab0000000db3db7ab4b95cda3953906d
  | 2, 11 => 0xf249681d2ad2f8204b002e044000140006dd00002d2eb009048a00609286f24ff81d2afff8224f27ae4f74f3bf0000001dbbdbfabf24ff81dbbfffab
  | 2, 12 => 0x9d2c8513f93b869ff6fff5ffbffffbffffb75ffff6d500006dfe0002d2ffdb9dcdbb9fb9eefffffffffffffffff6fffafd6efff96ff6fff5ffbffffb
  | 2, 13 => 0xffffffffffffffffff968a24400004f2d9201d2ed2d00fbd968bfbfdbfaf9dbe97e24424054f24ff81d2afff82fb49251f2ad2d404fb7dfe24424054
  | 2, 14 => 0xf24ff81d2afff82fb4ffd1f2afffc2fff927ffffd2d7dfff927ffffd2d7dfffffffffffffffff6fff5ffbffffbfff9201fffd2d00f2d9201d2ed2d00
  | 2, 15 => 0xffffffeff7ff7ff0db487e2d52007d0d200742d1000790000001dbbdbfab009000a004000040db000a2d50002d62d168ac06c0786fffb325fffdfd39
  | 3, 0 => 0x24f27af5ff5fbbf00000004b34b3abff69275ffbd2d79ffffffe2d52d07d0000001dbbdbfabf249201dbbdbd294205c80993b96ab24f27ae0d70d2bf
  | 3, 1 => 0xff6fff4bd3bd6fbfff927ffffd2d7dffffffe24424054f2dff8a0972d2aff6fffae0442401490080011b91b829fff9201fffd2d00fff920bfffd2d2d
  | 3, 2 => 0xfff968bfffdbfafff69681ffbdbfab9d2e975ffbffffbfff968bfffd2d049d2e9757fb7fbfbfff922ffffd2d14fffffffb4cb4c54db0d85020020040
  | 3, 3 => 0xf24ff81d2afff820006df40002d2d20000000091000290006dfe0002d2ff0db007e2d500054f24ff81d2afff8224f27ae4f74f3bffff968bfffd2f86
  | 3, 4 => 0x96d8a0972d2af204068040240382df2f975bf9bfc79990c85130830840fffffff76e7fbd6f24ff81d2afff8200000004224b3820db007e2d50007d
  | 3, 5 => 0x1dbbdbfabfff9201fffd2d00ffffffe24424054f24fff5d2afffd24b05cd0b02b96c20000480093092abff69201f68d2d000006dfe0002d2ff
  | 3, 6 => 0x6dd00002d2c224f27ae4f74f3bf24f27ae4f74f3bfffffffef66ff7d66241681dbbdbfabf669201d6ad2d009d280753f9128790006d8a0002d2af
  | 3, 7 => 0xfffffff64c649544b95cdab97b0444fffffffffffffff9d280013f91b8299d2e9753f93f8790006dfe0002d2ff2df27fe6f74f3fff669201d6ad2d00
  | 3, 8 => 0xb46a325468469100006d800002d2abf24ff81d2afff82f24ff81d2afff82009000a0950002dfffb325fffd6d106ff7b74ff7ff579009000a0950002d
  | 3, 9 => 0xbdfcedb7ff7bbeffffff8bffffffaffffffffffffffffffffffe24424054f2d968bd2ed2d040006dfe0002d2ff9d2e9753f93f879
  | 3, 10 => 0xf2dff8bd2efff860db007e2d50007df6f922fdffd2d3dfff927e24400054fff9201fffd2d00f24ff81dbbfffabfff9275fffd2d500db00742d500079
  | 3, 11 => 0xfffdedbffffbd6d66f7faedf7ff7bffbdffdab97bd6ef6241200c00c0500bd6eb757f97f979000000000000000fffffffbffbfefff249201dbbd2d00
  | 3, 12 => 0x1dbbdbfab62d168ac06c0786429148a80680686df2f974240240506bd5edaf97f97efbd6eb757f97f979db0d801b08b0c00fffb32424404010
  | 3, 13 => 0x9d2edf53f93fafbfffb7affffd6d149d2a1253f91f839ffffffffffffffffffffffbffbfeffffffffffffffffffffff81ffffff829d2e975bf9bfc79
  | 3, 14 => 0xfffffff66c66954dfbfdf5bffbfefbffffffe2d52407dff6fff53f93f879ffffff5fffffffbffffffeff7ff7ffffffffffffffffffff968bfffd2f86
  | 3, 15 => 0xff6fff5ffbffffb09904da297092effffff81ffff6d00ff6fff5ffbffd7920d068a40640386fffded1ffffbfeb6ff7ffebd7bd6ff4b95cdab97b96ef
  | 4, 0 => 0x66f37aecf7cf7bffffde81ffffbf82b46a32546846910f6fffaedf7ff7bffff9201fffd2d00f24ff81dbbfffabf6fffae4f76f3bffffffff7ff7fbff
  | 4, 1 => 0xfffffffb4cb4c54f6fffafdfff6d14fffda51ffffbd696bd7fdafb7ff7efdb0d851b08b0c409dbe97f3fd3f87dfffb781fffdff82942e9251683f810
  | 4, 2 => 0x9d2e9742f12f079ffffffffffffd7dfbdffd1fbffffeb62d168ac06c0786ffffffff6effd54fffffffffffffd6000048a00000286db9dcdbb9fb9eef
  | 4, 3 => 0x4fb7dfebf7bf6ffb46a3254684691009000502910006962d168a00400004b46a32546846910246232404004010ffffb746f76f179fbdffdbfbffffef
  | 4, 4 => 0xf2dff8bd2efff86fff9681fffd2f8220d020a40440104b46a3254684691024f27ae4f74f3bf0000000000092abfffffafffffffbffffffffffffffff
  | 4, 5 => 0xfffffafffffff96ffffffeff7ff7ffb46a32506806810fffffffffffffff000000000000029b46a324460461102df6ffe7f77f3ffdfbb5afbff9febf
  | 4, 6 => 0xffffffe2442d2d6fffffffffffffffdf2f9753f93f879db9fddbbbfbfeef9d2e97526826850fff9201fffdbf82fffffffffffffffffffffe3d53d07d
  | 4, 7 => 0x2042780000040002042300420461009d2e9753f936850db0d851b08b0c4024f27ae4f74f3bfffffffe2f52f07d6ff7ffe6f76f3ff000007e0000007d
  | 4, 8 => 0x4fb5cfebd7b96fffffffffffffffd6bdfefff3fd3f87df66ffa404024010ffffb7424424050420100190890c00fffffafffffffbfdfbfdff3fd3f87d
  | 4, 9 => 0xdfbfdff3ff3fafffffffffffffffff9d2a1253f916810f6fde8bdfffbfaf9d2e9743d13d0799d2e9013f93f800fffda51ffff2d40ffffffea46a46d6
  | 4, 10 => 0x4fb5cfebd7b96ff4fb5cfe244200544b05850b00b04404b95850b97b94694b05850b91b9469fffff802442400024f27ae4f746114fffffdbffffffef
  | 4, 11 => 0xfffda51ffff2d40ffffffffffffffffff9201fffd2d00fffdedbffffbfefdb0d850b00b0440fffffffffffffff000000009109029b46a32546846910
  | 4, 12 => 0xfffffffffffffff62d1680c06c0782ffffffe7f77f3ff66f37aecf7cf7bffff9201fffdbfabfffffffffffffff000000080080400ffffffebd7bd6ff
  | 4, 13 => 0x212400004010ffffffffffffffffffffffffffffff24f27ae0f50f03db46a32546846910fbdffdbfbffffeffffffffffffffffffffffeb44b4454
  | 4, 14 => 0xfffffff34c34854b4fa7af4ff4fbbf099005a20400044fffffff36c3f854fffffffbffbfeff000000199990c2962d168ac06c0786
  | 4, 15 => 0x2946fd07b37f3eb4b95cdab97b96efb4fefaf5ff7fbbfdb9dcda20420044000000000000000f2dff8bd2efff86fff9201fffdbd29900800142842900
  | 5, 0 => 0x24f27804f74f3820d221742f10f0794b95cdbb9fb9eefffffffebd7bd6d60000000000000006bd5edab97b96ef4b97ddab97bd6eff24ff811283f800
  | 5, 1 => 0x1dbbdbfabfffffffffffffff0db007e2d50007dfffda51ffff2d40ffffb01fffffd00bdfeffe6f76f3fffff968bfffd2f86f24fb01d2affd00
  | 5, 2 => 0xdb007e2d50007d00000240000001062d168a40640386ffffffe646643d6f24b301d2ad6d00fffffdbffffffef9d2e9753f93f879fffdedbffffbfef
  | 5, 3 => 0xf6fffafdfffffbf6bd7fda6266f3c6f24ff81908b4c00f6fff8bdfffffaf0900051b0890c40dfbfdfebd7bd6ff9d2e9753f93f8796ff7ffeff7ff7ff
  | 5, 4 => 0xffffff5fffffffb009048a0040000424f27afdffdffbfb4fa7ae4f74f3bf0d20074240000504b95cdbfbffbfefffffb75f6effd50fbdffdbbbfbfeef
  | 5, 5 => 0x62d168ac06c0504ffffffff6efffd6f24ff81dbbfffab0004cda000202c6f66ffa5d6afff92f24ff81d2afff8262d168ac06c078624f27ae4f74f3bf
  | 5, 6 => 0xd20900180880c00fff968bfffd2d04fffb7ae244040140000001008008009d2e9753f93fafb4fb5cfebd7b96ff942802504800810fffffffffffffff
  | 5, 7 => 0x24f27ae46446114db0d851b08b0c400000001dbbdbd294b95cdab97b96ef6ff7ffeff7ff7ffbdfefff7ff76954bdfefff7ff7fbff6ff7fdaff7ff7ef
  | 5, 8 => 0x9048a006002860000000000000002df27fe6f74f3fffffffafffffffbffffdedbffffbfc6fffda01ffff2d000000001dbbdbf82fffffa5ffffffbb
  | 5, 9 => 0x942a1250f90f839fffda51ffff2d40fffffffffffffffdfbfdfe2f72f2ffffffffebd7bd47d000000a000000044b95cdab97b96efb46a32546846910
  | 5, 10 => 0xf6fffafdfffffbf9d2e9742d1240796ff7ffebf7bf6ffdfbfdffbffbfc7db4fa7af4ff4fbbf4b95850b97b0440fffde8bffffbfafffffffe24424054
  | 5, 11 => 0xfffffffffffffffffffffffffffd7d0000000000002826ff7ffeff7ff7ffffffffebd7bd6ffffffffffffffffff6fffafdfffff96db0d851b08b0c40
  | 5, 12 => 0xfbdfb51fbfffd69fffffffffffffff6ff7ffeff7ff7fffffffffffffffff000480010039000fffdeda6f76b3efffffffeff7ff7fffffffffffffffff
  | 5, 13 => 0xffffffff6efffd6f6fffafdfffffbffffdedbf6efbfc6246022444040110db0d851b08b0c40ffffffe3d73d2ffffffffe2d52407db04eb015287f900
  | 5, 14 => 0xfffffff3ff3faff00021240000d2bbfff9201fffd2d009d2e9753f93f879fbdffdbfbffffefffffff5ffffffd2fffffffffffffffff6ded1ffbfbfeb
  | 5, 15 => 0xf24ff8bd2afff86000000000000000ffffffffffffd7d000048a000092afffffffffffffd54f24ff81d2afffabffffffe24424054dfbfdffbffbfeff
  | 6, 0 => 0x1d28d2d00ff6fff5ffbf6d50ffffffe244242d6fffffffffffffff0000000093092abffffff5fffffd79fffffffffffffff
  | 6, 1 => 0xfffffff7ff7fbffffffffffffffffff6fffafdfffffbf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 779 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 779 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 779 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 779 then wireAt i else 0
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
  | 5 => 50
  | 6 => 1149
  | 7 => 2479
  | 8 => 457
  | 9 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf0fffc05e5e1719bde5f1871dd1a5b1cd8a61d79c2cf689fc1f6bcedbf2c57fabd326c6daf0a66109f5a21809f36a40598eb215d9617042c937792e68f63edd78b0492338a7a71238399cd647d4f84c87ae116ac716888b767332564647d01536103c8125f24d97254451b03534558fd533a6e04528834974c69477c4c37d7ea4ba9d3944567df304350554f3eb8ed403cb17fbd393eb0c5304eb7681dc7811b1d306fe11a077bf218c70eb518918b741088eee00fb0432e0934b36706f786ca0395593302e354b5
  | 6, 0 => 0x89cf63d089575f8088b9c370866d5fd084a0c4a083d473808311a38081dc83407d0354107cebc16075016a5072d28c5071ebcc6071bcfcd0656511b06533b14060d1ece05eb793805e99c5505ba56ad05b67ab305ada71c05827e590567fa51055517d5052b9ea70524aa2c0504166705023f3d04ecab3104e437fd04bb4b9f047e0575045a056d043b3177040a441f03f0feef03d7bff903c1083903a9ed5e03848527036f6344035a7a4d02ed76e002d5b9ec02d338cd02cb356c02c0550b02be930f029b3eb602798c1a020999270206798801f914f501eae11801724b69012452de0090f864007821f90072cb78004c81e600247e740017740d0004ac72
  | 6, 1 => 0xfc7e1e40fb71aff0f90e7c10f7878690f1d5f8e0f1ad0ca0f055a0a0ed212710eccb7400ecb92400ecacb450eae838d0e9fc0db0e64ef480e583bc20e4057e60e33c7b90e2146200e0da96c0df575630ddc47860dc001ce0dbee7360dbd5ae70db3cbac0da501c20d8687440d6c67d90d5d20eb0d537b230d4811cd0d28d6750d26bcb40cea3ee90ce919930cce4fa70cb28f420c340a220bb916360bb518ff0b1b46340b0e61600b072f7d0b0711f60b02e4260af5221c0aa50bd80aa1a23b0a5e652c0a5a9dcf0a33c96509f9c28409d9ee1709d61b6709cf589909bf1b3309a9f76109806107097f42550962a25b0902e3b608eb11d108d7f62e08c070ee
  | 6, 2 => 0x1728727c171e529516b8822d16ae515a167d670d165f326e1658ec56163ee168160be5361603466915e6266715e4d57e1567b7fc15630d9015572c4b153315f2150644ff14e4974614d312bc14c27d3214b3ba6d1461d1371447a38e143374ec1406a84a13fff6f813fe5e0b13f347dc13e23a6c138e6ebe12e2b22b12dfd35512a8906c12a6a55e129fea291291f051129110941263f20b1242351f12271dc9121d4155120e687411f78c2411f6914211dc864b11ca8787119856801182c6e9116923371123dc551116f45910fafe6d10ee966510de114410ba1090104da59710241e6c10229977101627ee1003753c0ff7dbf40ff22df30fe9993b0fd44d10
  | 6, 3 => 0x1ef13df41ed94ad01ed2190f1ec054711eae38ee1e999afe1e8df7c81e6c75601e06cafd1dd5b05c1dca59811daf23d21d948dd71d7aa26b1d7550671d0b1fe51cf976941cb356241cad8ac71ca4a20d1ca22e891c89f04f1c6c63ea1c660f9a1c539f7b1c4dd6ad1c232deb1c0b1db81baf58401b9b26881b88be5b1afd64681af080381ae554351ae042511a99807e1a81704b1a755d051a6fab5a1a47e4021a3d0b5f1a0fe768197e5ef6196ca7cb19623c73194947e1190faf9618b71c4c1872e42318667dc9185ae160185ac1ca184f26fd183e6d18183d5a6b182be3b6181e362d17ff43ac17ba9f9317ace86d17a38c3d17a33090177bc7091765f31f
  | 6, 4 => 0x2b3803542b34cc652b26ee8a2ae81eed2ad82ba32ab3b9702aab34452a6a52732a2651ed29e8541f29c9f8452918f40b2913085d2907379628aa1930288899a128494a8f27c25d42279ca96f274e03bb26e26c0a264570c0260517d525fe2e6a25f932c425cf1dbf25b82b1c25aa8fe525a853a92566403b253f8be52521cbcd24fc96af24f7fe9d24df4e522417a42e23fc7f8523fb88a323ee2dc123c45ba723a8da942356c7972315db4222d6a05b22ad82bc2293695e227c8dde22732fee223a78942227bc8a21f924cf21f40ce021e29fbb218040402108263920d921aa20d3d93220a6edd1207cbea61fe205301fde28751fd984db1fbf64811f6f43ca
  | 6, 5 => 0x374712233741077036e0087d36d19d76368f74dd3674a908364134b4362366d035ff710d35e35c66354bb6223543c16a35389f973529f46934c6df3d34bd92e334ab51283473f85c340c055d33e6ad8433ca98a3339a36b63390e85733350c0532ccdf363204226431ff90e931d548db31c55c7d31c3c45131ad60fd312e9bb2311d8ece30f7aa123074a71e306c9a9a305b38533017f0302fbb48fa2fac02022f8244462f81c2292f46033e2f0df2ea2f097c482eee73662ece18e22eaac7592dfd47482d7859662d4ed0932d2654322cf6feb62ca7cc942c9968c82c6ef2492c05dd8b2bfaf85b2bf0eb492bbfb2762bbcb1412bafd2de2bae7fae2ba9cc6c
  | 6, 6 => 0x4115f0e04114be0b40ff6bcc40f6c30b40d0036e40c8f13b40a05ecd40957cd94057c94e400060ed3fb9c1a73f7a954a3f5963d63f2e210f3efa0a7b3ee9bd373e5979943e51fe3b3e48272c3e2094463e1d34483df7c99c3de6e0fa3d6e69073d5382e53d5352743d2b01b03d22d0e43ceda32a3cccca933cc117773c5d338d3c5a5e5c3c4b6e9c3c394efb3bdee5473bc853703bc2caa43b9c4ab03b98f02f3b9858393b5f91763b124a5b3a7cd14d3a5bb01c3a2a2cb739fb5db839ecfd3339ec9a3e39d7878039c18569399e3c5c39368b3738f62a6038ddb53a38c4d4b338b4082838805f0f3860a14c381aa4aa37ffebec37ff5c8b37951a8f37535a45
  | 6, 7 => 0x4cc6026d4c6848e34c26e7084c17e98e4bad87894b7caab04b782b254b4d31944b3060ba4b294c914b0267a54a84dea54a1e474449b26d724971ec70495a00d74918550748f63de748f4bdb448ec849148e6319848deb89248a662ee48766c38482f8177481c120247dece7c47a7018747855bb047741cc44713a0d84701570d46e5db5146b97580466e9d314654f8f04646f56146384078462409c246175dfc45eb319d45bb24084564426c45431c2e4503f0ff44e3171544bf0eff449342e14487986f446607d3443e78e943b89a5d43a5743a43a4ce57439b78cd430ee41142b448c742535d77421e5f3741fabde641940152417c5d42416a81ed4160c317
  | 6, 8 => 0x574d9fa9571c289c56b6a1cf569d4e59565b5541564852af56023d4a55fba6e955e2737255b1823655a88e4555a0523855994fd15594f79c55920f65557784d6556b24e955571e5d552376a754f08c2954b8be015479aefb545f8ef6543154da542eed29542c78b153f8fe3a53e1bf8a5386221d5375396853465784532cafce5306af2e52fdcbfd52ddba0b521d1fb45216040d52138bae51e0094351b94e75515ad6975159675a514d96cf5105873b50fcb6f250fbe2dd50e9b62c504882b7501d33574faa861b4f8a3cb44f85d0be4efc4d434ecd1a174e875dd94e838fd64e7d4c254e76c0754e6012484dfdded34dbe32b34d9fe35d4d9f88fe4d556cbf
  | 6, 9 => 0x653d59ad6502095264f83f64649a01cd648c06136474c8806440749a64201dfd641d25ff63eedb5963acb755637be9d1636075f1632c3492632b41c663137e3d6307a40662d8cb5d62a0bad1626ae22c6255549161cb43eb61a85c256185f9e16162e5a9612b321260f42652607fa1ba603a4a8f603714e25fba76215f16df6a5f114b5f5effee5c5e29836f5e22d9805dba89105da858db5d7ec6a05d6eca4c5d03b9ec5c9256ed5c58948f5c3bab525bbeb98d5bb189255b81d3a75b79ff9e5af01df55ae8e21d5ab5244a5a5c0a245a2cc3f45a1567d95a12d7a259de547c599395ba595e0331593e7dbb58fc9e5258bcfd2358000af757f3176f574e865e
  | 6, 10 => 0x70c44dfb70a11b927077a2a8702e54de7020915d701d6163700af3c46ff442ca6fd531076faa5d7f6f043d436ee8d5556ee52a416ed9c95b6e53b9cb6e4d8bd16e498cfc6e4806806e3aee816dabb6136d9615106d601cda6cad05f76c9f13a56c226d9b6bf0de9e6b7971ad6aba7bd46aaee4486a53a82a69ddf4ba69c4a3f969904ec96977216969627b626913c5ee68d44f1068ac6e2968a4704b68a03869689eda76689495456882a5f46821124f6813b77b680a94f067f691a067ea1ea167b29c49677ea6c86776bbee674790886732891c670ae7d86705ed8c66edd0ee668cd2c666427f576623e6df661467a165f991eb65a76f75657221566545e780
  | 6, 11 => 0x7f472a9d7f39b5777ef826717ef0964a7ee125037e5f1b2a7e3c1c8b7e11cbcd7dcaccc77d72cdc97d39201b7cec024a7cd889d67cd5b69e7cbc3cff7cb729807cb0de5c7bd167e57bcc9cb17bac1da57b2006ad7b17e4bc7aad135f7a497f7c7a3b1f977a2752307a2269da79cd3ffc790b959e78c7d28f7891b1e4788fd51f782415f177ea519077c4858f77837e867714822c7706196e76c4582a764d3db575ba1a6a753d587e74f85ed974eb51bb74c21ba873d674a473d481a07379dab373706ce4736c3eab735a914172f9122672ef6dca72b0ab217268d74a7201c1f971fdf45571fa4e7b71cf94e371bd763571b375d8713a3683713057bf70fa58cb
  | 6, 12 => 0x8b7197cc8b4987898a19a66b89f90dfe894cf45b88f90f0688dc7bf188c5b79a8842110688272ad88822b284881ae44f87b161568779fbe08770b8de874611ab8727610186fdd75186eb824d868ff3298683db86864aef5b8622955485c6267685b83d688577d885856c4721856a29a6851d501b84fccbd184e743358498e7e7848722f68485fe9884689b4d844096a3842712f88409e61483f7869883a8d224835f2945835550748341e6cc832e4de482e41c9182c13d1182435b528239d59e8228b278821ce0a281ba68ab819d82478103242c80eff747808661d7806fdaf280565904804b9e5b800509957fee2b407fd1c8247f91f7df7f85c0f17f60f139
  | 6, 13 => 0x9e50829f9e41297f9d561d1a9d4805bb9cf1c6669c7ae5fd9c12144c9bf51f509bdb3bed9bc4b6d99b6beeb09b60a3da9af18e7a9adcb3129adb719a9a62429e99fcfa179957eba898e615e398d2e51b975ad3cd972a7c9e969929af9665f1a596350a4a960d6e469602e23c95fffe0695ed34d695e8281895ab19329593b8689547b21e952250039511974f944b7002942722f894135e4593e880a793d611bd933a628493193ded9309a0c3930492c392f9ae4292e3d44c92c2b72492be360892bc908b91eede5d91cee3bc915e54989154bfea906a6495902d5b0c8fe9c3bb8f15972c8edd14538ecdc8208e2109548d846af98d71ad8a8d5541328d2a1b62
  | 6, 14 => 0xb152b547b151ff50b0b62913b06e2521b0499080afd73875afc57384af84d962af5aa227af58ea2faf31d045aeb1faadae6d575aae52e5ffae4cba87add359e0ad31129cad17eba2aca1b679ac1e7f52abe06131ab66b3b5ab3fb4afab2d125caa7770b6aa66539aa9c20269a9b1273ca993f50da93db95ba8cc5a0fa89a1b07a89118d0a87024eaa8359b7fa7c43dcca79a5a4ba76b4f4da727728ea6c6a8afa6c30677a6977242a5f76dbda505e7f2a4e0bce2a473adeca46b4488a41cad35a41302f0a409ce84a3031d48a1fd5b0da0d7918aa0a87d9da08d943ca073ada09fbda1009f6861d19f67cab99f64b6dd9f0b38759ed629319ebf81e39e7a1f26
  | 6, 15 => 0xc77b2eadc72b1105c6fa342cc6dc1b3dc5ce23eac517f35dc51439cec4d6fbcac4d02e0ac448c592c42c3441c4229849c40c756cc3769d6cc30fb161c2c72fccc2c2898fc2814172c269577ec20f8903c1f300f3c174145cc14789eec1438dfbc0f31a46c0cd3770c08cab48c062c9cfc0391225bfce20dabf8eb4d8bf2988b0bebeb753bebd2cbbbe2ebef3bd6bb6a7bce4ffc7bcbc907cbc99a729bbc765d8bba463c7ba7793f7ba5fe039b9653685b7c8f818b75e26bbb6c5d4eeb6c22164b57a6f57b574c2ceb553771cb50f9dfab507b3fdb4cd5038b41532b5b2f6302eb2a00218b242d147b22b98efb2010860b1e173a9b1c586fdb171046ab160e5e2
  | 6, 16 => 0xdd2ac910dcc9e4eedb2f1a2adafbfccedadebe0ada814efcda80df53da7d77d8d9840131d96a2915d8ec4d9dd8e2057ad89de4a6d80b9a8dd7eecd68d7d064fbd7494b7bd70f62e6d67c7d24d5ede292d5727fa9d4b57c8fd47b4ca1d43a869fd3dc1b95d34f909bd2b65212d1a22e2ad1793065d0a3c9c1d07f6577d06f8158cfd29977cfa2773acf6ae6fbcf54d149cf363de9cf25d8b5cf0258fdcefa1deece513842cde52e5fcd2f9a87cd0d9aa2ccba9725cc2ddfd9cb6d1c57cb3cedb5cb0f3c3ccac0a111cab8e41ecab7d73dca921017ca7bf45cca67c116ca5c80c0ca535851c9d2b41ac9ac6cdec9995479c90a0ef3c89d7b8fc7ade4e1c77ffef9
  | 6, 17 => 0xffac2031ff59a130fd76da79fd10b396fc89b454fc5aa3eafc42960afb95b7a4fb5fc473fb59b414fad3ffe0fa2e699cf99a43e9f9963cc4f85db49af805289ff6fd12bff6c89308f6b7cdbcf635afa2f625eee7f61649e1f5dedc51f5a67af9f536cb10f3ff75e0f35c3fdff35752b0f34bcd0cf2f8e7a6f2df2004f14831f1f1218a29ef1a9e73eedb8458ee807901ee5309faee12c54dedb5bad5ec532b31ec269e66eaa25668e8e65461e8a02a3de85fd91ae77fee74e707d935e69d8a9ce4db98e8e4da54cce460b090e45b5997e3f22161e3311f07e276ac63e1ecac0ee1768741e0bf0984ded30812de6e1d31dd7a17a8
  | 7, 0 => 0x58c8cb80573298d055450540544cdf60540afd104f6fead04ec2fca04ddb57304dbe27c04d064d10499b2c104715e16046cf47e045a056d042978390405c0820402104d03fcd6e203f53a5403f28e3f03edab4903e863b503e0152903dc30aa03a7a7ad038d424b0346c6ec032ffe1802fbbdeb02f5fddb02d7e51b02d33fd402c57eb202828f6e0265ec620263fddc02463e47023e56a502210919021838510213165e020a349501dfe0b301be086c019f51af019520ef018e690b0183aeef017d5a380167dd2501349b5c0118105d00fda5aa00fb7f9100f26ece00ed4cdb0089d4c0003aa60a003a955e002f482700252651001c45a1001611440004ac72
  | 7, 1 => 0x9acb38409980d660993718c099238a4098a34cd097a53e00971ca1b096ca88509646595095537f9094b9571093db6800931d26308f2644d08cb9ce108bd92c0088c05a8088b9c370883b66b087d45640879d88b0858ef630844e06f083884a1082b9e3d0821c8800812f3e307f908f707f8a01807e60fd707e5086e07d19b7407cf1bbc07ceeabf07c8d1c207a1618d07983db6078cc032078c51520758d02607540f08075016a5074e4c28073e6337073325e0072330e406f02b1e06dc1cba06d133fa06b4747606a25d2d068d4b1306858b010682030e066f5b8a063e06790635bd6e0630021d0612365d05fa45d505f6b71805eb793805eac08505ab6a77
  | 7, 2 => 0xdb7a4650daeef0b0d9f50f50d6a41550d52e72d0d4180e80d31a8270d1a20270d16ec7b0d152e4a0ce919930cd494d50cd3e9650cd1b97c0cbb9b490cb2e1170cac17b70c9d39c50c9328990c8fcf4b0c5be1980c3b0d7b0c2d1daa0c1f09b30c1de1fe0c11c00d0c10da480c0be1630bf1fbec0bac83940bab8a350ba8a9e60b8bbf6b0b7770420b70e1e80b66943c0b619aaf0b5d6d290b49210b0b45d6cd0b2d9dd90b2284d00af1588d0ae0b64e0accf95f0ac78f9b0abbeaee0a9320a80a88be380a61674a0a5db90d0a5a9dcf0a51d1c70a49c2db0a3a77c00a2632930a200d4a09f7460b09d69a7109d41c9d09ca1cde09c8d28f09bde8e109baeccb
  | 7, 3 => 0x11f546a611e861ff11c9fc5911a20b2a119a20571194d57e1183546d1158bc8d113c00b6111756dd1100bba210f945ef10f5763010f31c5810f037ea10c9a57610c791381098793310873aff105936d41056c74b1006115e0ffd599a0fe704c20fe3bfab0fe3b2550fe10b760fd8b3870fd4c59b0fb172a50fb14d190f9f8c4e0f90e7c10f8f22d10f8a923d0f88aeee0f7d0cdf0f66eb650ef2837c0eed89e40ee047db0ed4b88e0ecd7e060e9bd6850e86711a0e7b5b730e6bfd880e68f5ce0e62c7b30e615dc80e61175a0e5b61820e4dee2b0e4468b30e41de8b0e3cb5fe0e2eaff00e26dbd90e1170b10e0b84730dfa82c30dfa5e580de1f81f0dcca99c
  | 7, 4 => 0x16a0d74d168319a41682538b1674e95d166d2f2b1658ec561656f99b1635ced6161ad83315f7f74015ef008615d61f6415c20c2115befc29159e41e5159c89ed159b56a6159b4cde1585b988156f272215522f7015303b88151d519914e6f9fa14dd730214d5f8e814c25be7147be17a146dd678146907d914445611142e49d6141a49b21411bdaa1410a821140984d71405c61e13f695b113eef65413ec0a3313e34d8013c54b9e13b4922613b478a2139e8f96134ffb8f13495b611345c7c513181fe31300569312e220cf1288b0461280b1f6127d3d8e126595bb12598b661255565b1238304e123727b51231c29f122bc8a91229b727122391de1218d9d3
  | 7, 5 => 0x1b0cee2b1af4ac181ae554351adb9ef91ad576b71ac426e21a939d131a8dde0a1a8411bb1a7cb64b1a47a0421a35d2ba1a28899f1a0fd83419f944a419f1274919e4b47719dee4d419d3606619ba77fe19b7d66c19b15e681987dcd21983ef5b198257a31972832319718b4d196afeab196926bf1968ee0f19689e57195e4838194d07b4190748be18f4e10a18f4153718e0f11418da7e6718bc18ae18baa09918b98c2018889a7a187627b3185ae160184e84e3184610391843767117d900ce17c6a0d017c2485d17bee38a17a485a01798af2817965505178f9dc81783d36c1779933a1702826616f8c3a616f738fb16f1fadc16e93f8616b303a416a13f01
  | 7, 6 => 0x20c55f8720bd10b420b45b6820a37ff7208cb324206d00e32051b98a204cfb9c1ff8840e1ff253b41fded0131fd284831fce69411fc5a0211fc1b3651f8166861f72fc451f2b4afe1f25c4b81ebc9cbe1eb906901eb42d881ea89fbe1e9a33da1e85d81f1e69adb71e3738341e2f7dc81e254cf11e2098c81e0058df1df4fadf1de721071dde85811dd9276e1dc7c5df1daa88951da1c6791d7fe65b1d714dfe1d3526381d134ea11d0c61251cb84f4c1ca1fc5c1c9476741c91f0b51c7f660e1c54452b1c35b3981c1695531c166f5f1c0b1db81c0377111bdb1f341bd07d241bc617d11bb8628c1bb7adc21bb5a1481b9b06e31b96e8611b77905d1b23c71b
  | 7, 7 => 0x253f8be52536322e25029ba324fe889724f2587324c4815c24b28a94249f72022485e17f2461748c245b4e2e2457de7a245478e6242c635c242bb241242a74e024268d4b2422aaa3241a19e723f4b53323e95a4623dff6a623d6f87323cc8ef023bebf2123a8da9423a558352380f572237b121b2379a87f2376d17e23715109234cf81e233bab09231b5ac62305e8be22f2b39022e36ade22c0922a22b12ef02299efc422804cc5225227cd224a07432232fccd222f0a67222a6a2d22272e9b221bd38f21f5914321cdfa6821c06e8b218a6456217de21421350462212bd532212934402125b167210940e42104da7b2102b3f420fb4f1320e77ce820da0450
  | 7, 8 => 0x297400f82959a0af293c0fd5293392ce292e66d9290449ee28e13c0c28e07b2128d62a6228d0b9a828cc0ea028c3a7c328acf73c28a5bcb4289b7f9328992b9b2896d58a2885da4d28788e18286eb3dd285eafc82841347c283f1c4d28327ed628318577281da14c2817f98f27e176d327d6d48b27d6091727bf8f0327b0b5e327a10094279dd7492796a49c27872db92726dd472710ba18270504e826eb9b1626e3a35526e2372a26c8b5c626c74c0626bbad5026bb68d4269d0485264ce74e262615ab2624521a262184012613f6fd25fd7cc625cd4ba525c5d19325bbaabe25a22a7f25a0c8bb259e3e1c259918d025836aef257200952549209625438452
  | 7, 9 => 0x2d94efba2d93f6742d7832fa2d6eb0c32d6782ad2d48cd4d2d40691b2d1a98902d189d522cf45da32ceec5e32ceadb072ce182462cd48a3e2cca49c02cc710002cbc57412cba5f7d2cb128462cb09bf72ca863242c9d909e2c9c92ba2c87d0ef2c60eef42c5053622c35d6762bf0eb492be582052b93415e2b8ad2742b6d142c2b67fde22b5b931b2b55b7142b42fd002b351a482b32ee6b2b32a9b92b3290202b1b2a112b112ef82aff1c0f2ae6ef722adb479b2ada82fe2ad82ba32abf74ef2ab0e0152a9ff2af2a9ac7da2a88612a2a86217f2a84a4f62a7f6c962a6a8d172a5f79ad2a5af2ea2a335b0a2a14a1692a081ba929e3d32f29c9cb492993f944
  | 7, 10 => 0x31eb022d31ceea5331bdaf9d31b30d7c318e383a315f0dca312ec51630f9ec0330f4cb8130f28d1230efd47d30ec4ec230dac11430da716d30c9794130c4844930c2219f30a94148309c69a13092a0e2307c57413074800e306461c73062345c3044b9103037a380302a880b302a0ae32ff0c8502ff00c9c2faa7f832f9ebac62f953ec82f8b8d182f7e31ac2f775b232f33f4072f2664432f14219e2f00cc402ef590472ee6a1a12ee5f83b2ee11b4d2eadb3d22ea3657f2ea15e5e2e9119ab2e65c3952e4f101d2e46958b2e43c3c12e377d7e2e2cb24b2e28a2bd2e1d68462e19d2062e1313d52e11824d2e057ee62dfd8d012df638d02dc35a212dba570b
  | 7, 11 => 0x375c328c37269d7a371fff31371be0213710213e36f914db36d40a5d369ac00b36936f6836817d7636727dff3661bf2536607174362670f835e35c6635d7765e35cc150935b6dd3635ac22d8359ae37e35907712358f846f3579dda73578c84e3574f68835747c403572de9c3564cd08353f36783535d36d350939373502d3083501728f34d143a234c730bd34bde41134bd92e334b3dda734aeaf24349161cd348ee9a334647388345c4899341c5d50341b7b7933df7b7b33c0d8fd33addc96339bda7233725b2e337098c0335987b833513a60332b6cf033102a5c32f5b1f632e2e69832c69f3432c4a66332c2068732887c6f3284d74d3247800a31f3ad76
  | 7, 12 => 0x3c7eb0e93c771e663c6a6f393c6977bf3c4b2c0a3c394efb3c2865463c1fe1e43c05e1c63bf8f7873bed95723bd23dc43bc01a9d3b9f59253b901f663b8c25f93b7827f33b62a3043b58f2743b27e9c93b22fa393b0bddbf3ad45b0d3ac40a993aa265f23a9cdd1a3a5bb01c3a5731083a46f6ad3a1fbb533a12271c39bb217a39ae918a39ad638a39956045397e7fb93977cb6c39737e13395f96ae3924d043391f6c3e3913ae5c38f9f1d038f267cf38df448338c12eb93893beba3889bf7238879a07385be21d384956683841a9a4382a570f3809d1e03805db103804043137fd8b9f37f131a537e2065137b2cada378735b637863af737808de0376cca45
  | 7, 13 => 0x40bcbb6b40b04b7940a152fa40957cd9408d53e240557fc24053abe33fd89f2f3fc6f07c3fa021c53f9fabee3f96f1e83f8b767a3f5f549d3f25e83c3f1911403f12e7d53f02c1643ef1fe203eecfcd43ee60e733ea5efe83e9204e53e682fc53e5416fa3e41d5433e4191e33e354ada3e2a98cc3e294fff3e24e9a83e22f7d83e19f81b3e0301fa3de6e0fa3de6cc3b3dc8296e3da22b0c3d82fb2c3d7b3eea3d6f2a1f3d6e98473d5db2783d4d45463d4d12c53d4cb9023d43831d3d35d18c3d1bc8603d135ef53d084ce73ce6363d3cdef75a3cdd86b93cd54ec73cc314d03cc208833cc117773cb7623b3caa0b573ca51e343ca233863c8345b73c7ebbf7
  | 7, 14 => 0x45f4fb8345d1eda145b6924c45b5059c45a4de7d4591ff1b458c1b084587ac7f457ce10245661be64559b20f453f38bf45361a9f44f4c6ba44efaef644e281d044b5620d44aae86244a55afe448b58424488eff64487986f446609b6444a90b044462f2144333198442c5ec6441fad5c441595d644016bad43fb4dfe43f9671443c11da543b89a5d43a4ce57438e2b93437f917b437e9152434d0023433b59b6432efcf84328f2a34326ac1e42fc4e1d42a809fe429bb670426dd9344258c7cf42588bbb423f8f0e41da85e541d3439141abd9d74197cdb14184918f4183d8244177f911417604ab4156fa7440ffb32940fe68b240fd5c8940e6327b40c11796
  | 7, 15 => 0x4b0d46544afcfe734ae0b3c94acc8af24ac694f44aacdde34a97a0934a553b434a4cd7ba4a4cbebc4a2198354a0a944549dcd23c49d837ae49b03c2b49a0cb71499b5245498aeb90497e8ab749731863496f5b49492571954906e25f4902b95548fdf2d748fae86848f2ec6648e7cc2148be36e948a30f4848a0c9da489e7dbe488b4d574869a69c4860daab485e935b485d290d4852601f4851f9d2483be767482f81774804f0f947fb78a847e5621747cd22e347b9f59247ae2d7e47989971479295b9477912bf47308869472f49f747124188470ecdb24704685f4702e8f446dacf1f46d9577146cfadf846bc259e46b7c89e46b1e48b464fc68b461df00c
  | 7, 16 => 0x508bf31550897608508168075073b2bb5073a025503e3f22502599395013ea85500d7a315008758d50039fe04fd1c1f34fcde3704fcc83ec4fbcef414fb750c94f961a4d4f85907a4f59dde94f47ef4c4f2308104f1c75a54f0a1a614f0819274f06e9054edbdb8e4ed160d14ecd1a174ebdb7684e83672f4e31041e4df6d1214def43ed4deb64974daa25224d7df7ce4d20604a4d121f5c4d10dd8a4d0e53624ced57874ce12a5a4ce026324cd3f7294cb2d9fd4cae6cf64ca9aba14c9ad3b34c980e0e4c8b8f134c74bef04c50a0f34c3d8b974c36b62c4c1021324bfe37d34bd2a7664bb6a0f34b9779ef4b92cec84b5a26174b550f714b36c4a04b17c214
  | 7, 17 => 0x55e3586255e2737255b28f3855af346c5582580355784b9c556da6c7555672e155440dc2550f9dbf54e42e9454bb116254920a80548cc5b5547d82545466d4b0541f4d9a53f8e5f453e05ed253bbb74d539e25065396465d538ed0be537f76e6535d66b75359b3fb5344c02b532862f05310cae852d5d4c552c31b2852b8179652b2351452996d67528b5c3a528577355270f6e4526f455b52652dd5525ccee8524746bc522087b8521c2316520a8f8351fb152a51e1ba9751db4f1a51cea8ce51a7318a51a1a35e519969a85164663951529dc45148472e5144eb74513e13e5512fe88d51128d9c51004d2d50f73d0950c1bb7d50af34d5509cfade509c9525
  | 7, 18 => 0x5af228825af1ba895aedf30a5aeb2e685ab5426b5a9cf1fb5a910ab55a715b805a656b815a64b4d15a5f46385a4238f35a3cffa55a2cc3f45a24f22f5a10c59a5a0603555a046b2659fc5fc259cb15b459bf3e13599470e7598f6cca595bb8d4590f36fe58fc5c9c58ec85ee58e3a88858d6963f58d22a7a58c7437a58c2ef5958b5a95e58a40ae158871ddb5878ed4058612ef158543af75843ca845822534a58224c155813abce57db40a85789f01b57607d9f57594607573ee142571af9ba5718f8f757106ce85702d8b156e6cad456cabbf056ac9100569e151f5679d043565a3d7756570833563d6c9d5638135156337c84560409b255eaa36555e7a0d6
  | 7, 19 => 0x60d6c19560d3573560cfe67b607ce25b605ea918605a53ac603fd012603482b5602ebcf1602bde88601f1bfc601b34c36016a8c96013f4555fecffb25fe54eea5fcd3a315fb248ea5faa2c4f5f6c6cfc5f4c913f5f48864b5f455d895f3975ba5f1e84675f0fe0325ed1d7c75eca5fea5eb355125e7b8a525e7afffb5e4e7aea5e2b0c335e14227d5e0ae56f5dfc82eb5dd9aa5b5da496675d995c535d8fa1b45d4631575d37c7f85d186c365d1815015d03ad0b5d00d2a15cff8ca15cf0a9455cd503df5cb2738c5c47f1045c4617e25c2c90b25bef74535bdb091e5bcd8fcd5b8b47325b850fbb5b799ad45b60eb4b5b3254e55b1b4a615b10def85b04eb6c
  | 7, 20 => 0x66a9da6a6684c085667cc29c6678e44966759eef66704cbc6653a3d96640f86d663f9b8666290ad66625159d65fdfdb165f1537665e93dc065dd7ad365dd2eef659ce0e7658d857565847ddc656b230a655eb546655e0be1655258d66539ae4664f83f6464d9641d64bb1a6864b7656c649f79ed6483cd406438425e63d8096f63d45e7463cbc1f163a5592a639d7a816397fc726354dce7634dbc1b62fec6b962ddcc1362d6318562a26b28628c6a88628562b1627d29de623567bb6232122c622d0e09621dad2862125aeb6205d88361f920b861f7222a61bfce04618f8ef7616d20b0615486746151516d6139bdd8610981d0610788a560feacb060e5b794
  | 7, 21 => 0x6b8f563a6b78b4ba6b6f4ef26b3804a96b2864856b024b4d6afb3f026ae8dddb6ad963c86accd4e26ac0491a6aa9d6126a9da52b6a876f156a75398c6a715e8c6a698cb76a4b76f66a3a5f1d6a38ec4f6a22bee66a0393e669da458569d4566969a77bb769904ec9698f8f776986998d697828dc6954d601690b0d3968ff83c268fcf56368fc6c4b68f8c50e68e5b1bd68ddca6368bee2ec68a3fc9b689777d8688c5c72688bcace688509b668377a74682250a36821e50d68025c1d67e36ec267d6a2c867d4e25b67d0bec567c3a34567adb0e367a5ef28679b211f677efbbb67796d5c67712c07676ca753673d759c67108e5266e015ce66c18c7966c0728d
  | 7, 22 => 0x7152b6dd71155ac47114f9d6711403f871045df270e8ab9670e541f070db175f70cf873f7096dd277095979a707dcbb8707653cd707543f1704b1802704a6590702f46e16ff442ca6fec830e6fd3bb1e6fd024f66fc2e2136fb2fb396f508a4a6f2eb18f6f1f7e7a6f172c546ecf3bf56eb17b956e97e31f6e9604b16e83e6036e6dbd796e52abef6e238d186e22d0096df1abd96dbf36646d87aff76d72199c6d567dbe6d1b550a6d147ba56d096e9e6cfd717f6cd730016cd1684b6cd163926cb455396c9f13a56c96dad26c9518756c8b68c86c4a4ff06c3d6c836c383a706bfb0bf96bf88c416bee9c076bcc8d236bb6c94b6bab9a0f6ba70ca76ba0ff15
  | 7, 23 => 0x77cbd18277c666a777c0a3b577540ede7751c4e1774bfb86773a9c7c77323623771e7005771e3820770282c076fdca5876d0c1e3769ada3276883f0f764d3db5761777c476113b677607a4ff76010ff075d4877f75c5f8b175b9f72575a33707757b653c757b5f077579e848755e163174f8aee274dd2a1a74cc570674a4fd86748c41df74898536747932367440f11774066d8f73eb773a73e4978d73d2f70573d1733373c4e757739d6ef273964a8973722950736c3eab7366785c73536d5d73286417731d845a730b5b46730b3a7572c7a5f272ba3b1172a389a772a340cd72a089e9729b2e0771faf0d171f2bb8171ebea7c71afb552717d774a71784562
  | 7, 24 => 0x7de629e77de5e2f37dd33d867dc7732a7db6488a7daf3cfa7d87c3987d6b8e997d64f10a7d601b887d347ede7d315dcf7d0fcd917cf70da37cae0eca7ca79f477ca027e27c7f02d67c3d63a27c3b9ef67c3a52057c34d6c77c2e85b57bfa4f6f7bde17317bd8a2127bac4d1a7b9acc097b52ee217b3759e07b3164647b2874407ae167547ac9b1e87a9eb29b7a6bf5b27a451b0379ff8fe979ef6f1079d94eb879c53e6079c3821679b5f001798544d4797b37ee7973262679716f92796925c9795af538794606d97941415e79059ebf78ec302a78e4f5a278e3fc5478d8d13c78ba6f2e789e7b0c7881ab0478740b527832cb757806e96477f91bf477dfd53c
  | 7, 25 => 0x8488c06e8488ae29847ce92d846d2d8784689b4d8453f5e7841e33b9841bc323841b456684013fe783facee083d678df83d33bbc83c98ea083b31a7d8352a4868341e6cc833c7e948315c732830497258302b3d682f711c782b0af5c828ac9e3826d7433824ebd76823c975a8200dc4781f9b0d781db8c7a81c8c2f4819b4b08817f758181704eb88168cc8a81573a698157242d8147aab08128f3f380e3c6c680d3e75480c5473880c5100980b1852280956617806c43f7805689e9805199b480231ba08019ed817fd996ed7f89bf0c7f4a638f7f2d59fd7f2ae24b7f2619507f21f4997f1dbf9e7f1a8fd67f177ec77ef423fe7eed37017e3c1c8b7e296a9b
  | 7, 26 => 0x8b6a2f168b69ff958b55b5f88b3b80918b3625d88b34a47b8b1d15ca8b1b39fd8ae474e18ae43ab58a7535398a65435c8a201d6f89dea0d689dcda8889d0fe8389c21aea8972fedf895abefd8945ac3a8944bb88891c294588bb83dd88ad1ada887021cd8850b28088505af7883d7e07883cc48d8838fbc38826a03488263f7987db306f87d4a50f87886c4b87835fd8877445f6874f8de9874a584a873c288b87299de48726336286b04920868acfaf8687ba568682ca868669f43a865fd91e862295548618717385fefde185f6bca685a4cbd185940efa85646c2b8562cae28521cc8f8515b8cd85079a6384fccbd184d8e40084d2c17584c8f402848eec4d
  | 7, 27 => 0x935be34393593a8c9353153f933fa5099322424092f43bb592ddd80692bb6095925becf9925aa1b3923619c0922628d291f26bdb91ce7232919509529180cfe5915a5212915985fb91248d7d911bcb6190f71f2490f2ef9690aebef79094369190880b659078869d9073a661902d5b0c90115c5b8ff3586c8fdfe3ad8fb5f9308facd3798fa40fdb8f94fa008f8b65ae8f8431c68f7bf8f38f632cd28f4ddcde8f46575b8f295bc48f0b34bc8f088a868ed6728c8ed4acb68ec614628ec351418eaf7f208ea9ee8a8e902fad8e68f6f78e3d634f8dff31bb8da850658d8425078d76345a8cfc5fa38cd297818cac4f718c7b7f7b8c5bef5b8c095adc8bd8ba18
  | 7, 28 => 0x9ae162019ad9e68b9abdc1009abae1599a9d4eb79a399e549a35c4ee9a158b9b99bb987e99b8363499b1d5d89986c4ba9960d1569937be1a9933d0029929f731992334dd990ffb6b98f75e4d98f5fe4c98a419709839f57d97fd6b5a97d861f897941ecf9785ee349781008d977abe1e9773f4429765e29c9754dd7a973e73f59738228a9737905a972d9fee9709d55196fce5c696e80c3f969c8921967edfc896134b26960d6e4695feb81b95ed34d695dce18f95bfdb0695b63cd6957c05e69556de68951f691794ffe11f94f20c5594eb139f94bdeea094ad781794a6be26949a1183949410e3947f040f9478ee58941f45fe93ee7bed93e29c449380534b
  | 7, 29 => 0xa2a0d34ba26fa34ca1e53f60a1dbf7f7a19a2cb2a18b31eea14a8c27a116a24ca1146739a101dc92a0f982e0a0c6aa12a0a63845a09f4fdaa08f5b06a068cacba0365c29a0230024a022680ca010042b9fa3366c9f5a87349f2debc79eeb90d39ed629319eb1c3c19eab00239ea9cf699e80f06c9e7937709e672afb9e60f45a9e59eb029e54cbe69e469a269e42fc499e3bb3879e36b0469e2dbe589e0e03b69e0d47ce9e0665df9dfb40999de491ff9d4e037f9d14bd429cf729b79cee05e09ce83a339cc2af719ca61f269c8456499c7ce7999c26fc249c1e45d29c0a3ca09c029e899b97daa69b9703f59b5f67d79b5bb1f19b3429579b1fbb849b0132a1
  | 7, 30 => 0xaa6547cdaa4f8b80aa0163e3a99d6bb8a9851227a930a090a927f774a8cc5a0fa8aceb64a89c906ba8866956a86f31f2a843d86da84315e6a84135a5a837e8f9a7bd96cba7ba6418a7a5713fa79f1c77a75d1072a71f544ba70aed3fa6ff0d79a6f93ceba6d91c97a6bcc43da6b0199ca6ae84b7a699bdbfa697cd48a672bf8ba632cacda61a7f4aa612076ea5ecf5e0a5dd0329a5b52466a596fabaa593fad9a51841d6a50bcd0ba50155e6a4f18a74a4d4300ea4d35194a4a77657a49c6728a497a2f7a43fb11da42a80b8a4234630a406231da3f5b011a3f3bc78a3de66afa3dc3944a3c6d6c3a3a86329a3a81ebfa36a5715a304b735a2fae475a2f4105b
  | 7, 31 => 0xb1f1e989b1e370ccb1c22c14b1a60c98b193fd03b1838f47b165918ab1612315b160e5e2b158ad0fb1514e89b14a7c74b1498684b146b474b111e9a1b0ec7e09b0e89d2fb0c54efab0b62913b0b06ff8b08bd20bb0680ef1b044ba39b03b1c5fafec201eafd73875afc57384afbbda67af9eea97af58ea2faf3a1f85af2022c0af0a244eaedd696eaec114e0aeb8f7e5aea90596ae7b7888ae732135ae448bcfae0bcf42addc392fadcd7c31adc6ba9bad81abe0ad543dbdad444677ad13ee5aaccfe86cac7974b5ac66ee6babf9e0bdabdd1220aba7945fab8b1150ab803d66ab78bb6cab7128a0ab5fb83fab06d948aacf5dd2aacb382daaadf602aa7319c3
  | 7, 32 => 0xb9e5b3fab9c6ad7bb985498cb9653685b950c380b941a5deb93a9098b8c03314b8b93da7b878db0eb839de42b7fafb32b7f96484b7c8f818b7c68080b7c03409b7a54ad1b79e7655b79ae05fb791368db6ba5908b6b71fbab68b64efb6837379b66db2f5b63e8ff7b6358400b62da85bb619f45cb5f68480b5f1eb95b5e0fc76b5ca3f2fb5c668b8b5b77e2ab58b1f69b581834bb5817e45b574c2ceb533f09fb4fddd0cb484ec52b46771ebb4603763b41b57e2b40748eeb3ef1ffcb3c9235ab3bf3320b3686ebfb35f22cfb3562109b345a3a5b341a868b320141eb3129c5ab2e61f3db2d2e266b2cbd61bb2a359d7b29fed24b299699db274a0a9b23ccd8f
  | 7, 33 => 0xc353aa7fc34759aac33155b1c3101f35c2eab7e4c2023a04c1fec366c1d02702c1ce592cc1cbd369c1959e42c18ac36bc1876da7c1009540c0e7a473c0ae4188c0ad9bb0c0aa5d7fc0a8a4f3c0a7fd53c088584ac049c8e9c02871debfd73578bfb0bb14bf9c689bbf654938bef42b84beee72e6bec8c63dbe937088be769f18be196fedbdfa0914bdc47c07bdbb02bebd7d1a02bd16353ebd015e10bcf98975bce0ee17bcc3dd08bc6689c9bc5fbe37bc1d1430bbf07120bbbb2494bb9f5d81bb6bf353bb5f66ffbb35131dbb151e4fbb067030bafab8a0bad421dfba856cedba7793f7ba5fe039ba427f45ba2b822dba1aaad3ba11faf3b9fb3ed2b9f8020c
  | 7, 34 => 0xced83503ce95b829ce6b659dce5b4dccce5aae32ce4e34aecdc8ba32cda89e8dcd6d5593cd197cd1cd18a10acd0d9aa2ccffafb3ccc274f0cca3588ecbfe47a3cbc8b130cb9c5832cb7d8f0bcb7c3922cb3a78bdcaea284fcacfa5d1ca546425ca4c27f1ca286de4c9e8e892c9c45eccc9afe55ec9a3c0f6c98e47ffc976101fc8f8b2c0c8c9026fc89d7b8fc88bdcdec81b12f1c7a0b93ec79e44c6c740ca57c72b1105c708d5a6c6faa50bc6fa342cc6d01dfac68acfd0c677c7a3c66c1ee5c62abf24c5d583d6c5b84604c5825014c5438e1ac53eb494c4cf2a05c4cca2acc49270edc46d232dc43bc065c4278cbcc421d5b9c405f0aac3d46081c3827a75
  | 7, 35 => 0xd96b5e00d95bb36bd93d87e6d8b7b395d841a5abd8316a54d8114742d7fdd228d7f17e9ad7dd9946d7d7b214d7d2038bd7c3a15ed745c6d9d71e836ad6e7a459d6e2b88bd6c7c103d6a543cfd698d3ddd5cf0959d59f3e98d59c48c2d57f7a4cd547dd01d51f7162d50993dfd4f26931d4eb7512d4e7b833d4aee5e5d45767fbd43a869fd41e742ed41890d1d4138bfad3ff0dd7d3f580b8d3d45894d3b5450fd3a2fce4d35f5289d32414ffd2f274dfd2e2b363d2d200f6d271ba71d257e8b9d23c8d64d22df939d1a0f434d194a595d1851a34d1793065d10ba971d0eed897d0b92cb0d09297b6d01426abcfffa44ecfed907acfd29977cef39fbccedaf033
  | 7, 36 => 0xe7bbb4d2e7baf5ffe767ab89e74840b9e7464db5e67043e3e6341ff9e633fc60e6318b73e5f2c308e5e1b3ece5b52918e50d18f3e50bc1f0e4db98e8e4a63fcce4a07e89e48f5f95e46f7636e4052d0ee3c3d82fe37cbfd9e319565ce28a04cae2877787e283c095e2760958e2145968e20b1b97e1e4d452e173acfee12ddecce107e125e0500651e010dfbadffb16f0dfeff946deeb28eddeb934acde97d81dde49630fddde2f58dd95649fdd09945fdd06e3d7dcf66048dccedae9dcc9e4eedc851221dc06615adbebff0fdbbe3bcedb818df6db7c6105db4ac3addb39e041db27b5cbdacbcc35dab95c9dda868036da803c01da753f05d9c9b650d9c9159d
  | 7, 37 => 0xf5967a7cf58eacb7f54a0a26f545a6acf542c7dcf541ce0bf4c930adf4a1f9dcf47849c7f41c0488f41465ddf3a1f4fef35ff755f34bcd0cf2d2bd4ef2d2b8d4f29bf981f280ddebf27b317ef205c88bf1784439f0ba83bff0b6b375f09b91cef071128bf06a7954f05ab396f057006ff04f03a7f04782b3f025679cf015890befb5a3deef201bafef1265a0ee12c54dedfd30f9edbd9b9eed200643eca4c727ec72facaec58a0dbebd032e7ebacd05deb7e1f2aeb72283ceb584f55eb49207aeb124f7feb0a72d0eb09237feac36ef1ea6a2fdcea159ccce9d0ea74e9a59219e9a4ea40e9a376e3e985868ae9099440e8b32ee1e8538ae5e818f2fae7e40de4
  | 7, 38 => 0xffc9fb9dff640b3dff002753febafb1efea4321afe971ab2fe7e7e7afe554becfddd6bbcfd93ab53fd90ee05fd76da79fcd4c3e5fcaa14ddfbe92245fbd7e007fbce720afbc7748afbc60337fb71c623fae284f3fab21684fa56b6befa4e962dfa4e329afa01bf3ef9963cc4f9294428f91b138df8e8ddedf8810e90f87e8759f874971ff833943df821a1bdf8037aa5f7f54a0af7ce2a05f7c46fa3f79f96bbf75095bbf6f4507cf6c05a35f635a2a4f5c7d184f5c74da0f59e134a
  | 8, 0 => 0x1a1b5c1a19e4b47719959b0d1983ef5b19570811194eea6e189246be186b8f5c1867ad1417c2485d17a485a0178028051773f91516ff67ae16c885cc167ebc1d161ad83314f312d4147be17a14755aa7147387c81439cce4131d3b5412d88d1712c7ac7e12b53745126f593f126595bb122bc8a911f546a611afac1a117fcfcb111d5c6110bcd6ce109989db108a262d0f970d4b0ed133ec0eb2ba8a0e532e160cd29d6b0cc838990c9500f20c5bdf350c041eab0b8daa5b0b15b62809efeca509703723092808eb08719fb807f908f70790ca2a076d9aca06d33f7405a02dba03edab490346c6ec0327c54502c7e1c6019bcd0d0132a60a0122554d011dc737
  | 8, 1 => 0x33833edf33740dd132db8bcc32c96d1e31740dfc313507a63116eaad30b17a1b30a6803d2ff1212a2ee5f83b2cbbaac62b7a0cc62b42fd002b384c952ad82ba32a9cb8fe2990644b29444417293de185292e66d9292c0d97280d857f27d93e0027928aca276f815f264ce74e2639e61125e008592563fe1925029ba3250036df24ba3ed624923197242a74e0240356ad23fc0e4423d4986c23bebf212358f6eb2238b79e2232fccd21b4474221a9023c2136416c1feb40ca1feab86f1f96edc61f505e561eaec2be1e21c84f1dbf2e791da3c2791d43fbd41d291e511d22f2e51c91f0b51c8d2d2f1c7f660e1ad3e37a1a6beff41a51558f1a3039c41a28899f
  | 8, 2 => 0x552f3dc754bb116253e9ff78532b31af526f455b52652dd552377d0751bbbb7551a2f1b55123e0195111b38450c1bb7d50a840dd506e3a1a4ef5be6c4e31041e4dcff4e94b8b4c2a4b43cfa04a93910d4a1cb69d4937a4af490e14d748be36e9479295b9470ecdb24704685f46d9577145d1eda1455fb1d044efaef644ea48904433319843fdcee4438a0115436b49e542ed440f424b4c7341a234a6412582f040fd5c89409e34a43fd242ec3f521ef63f1911403e0800243da3a9703d9f9c853d88f5423d7b1e3a3d084ce73c79d3023c05e1c63b9517d93b76d13c3a97ffb839c95bf037a8b67b375c328c368f6cac35e8537e35a833393578c84e33e83ed8
  | 8, 3 => 0x6f9675c96f1f7e7a6e3ca8b56d42739e6d16df326c8cdfa26bfb0bf96bee9c076be3cd786b58cb236af4746f6ad542766a9da52b6a314b076a0e5a8069904ec969415288690b8184685bd80f67a3692b67360e8c67108e526640f86d655e0be164bb1a686438425e6430b85d63ce023663716914630363cc621b7fc561677585611f665760f5b6426091d2585ff63ef25fecffb25f6ce3e65eec2d245ebd6c475e4e7aea5e471a635dfdbd4f5c0fa18f5bf8a09c5bcd8fcd5b919bb95ab5abb15a910ab55a5fb9955a4482815a24f22f59bf3e13595bb8d459428c4e58871ddb56cff38d567057c4564cc3ef563d6c9d562852a0560409b255fdc57d55e7a0d6
  | 8, 4 => 0x99661cd898c8770b98a7fe4397b3be8397a2ad8897941ecf96f519d9966087349629213695b97c5094ffe11f9406f9df93a06ffc93080b4c92e1305c91ffdd0791505196911bcb6190970119903af60b8ff96af68a713de38a3f96dd88f2ca4187abe5728726336285823cea855c728484d2c17584689b4d84013fe78397492683199136824ebd7681477311813745fe8128f3f380d29a39804dee4d7ed5e67c7dc3c7c37af98ef17ac297f57a7938dc79fc07f67937382478d7caf178ba6f2e76cf8eee76b73a477651891875d4877f75910ad3751d0c7d749f06a7749a204b7414985b73f742fa73be14ec739f2b3973793d24735a86ea72675a3b6fef2b26
  | 8, 5 => 0xc088584ac02871debfb0bb14bd95ab3dbc64b401bc1d1430bbe6ae2bbb32f41dba322c81b96ac126b7ba7b55b7acf0edb5bdd37bb160e5e2b03b1c5fafe37ca7afd73875af99e6ccae9fb3e9ae5dd3faacd99b96acab5189aba98afbab858806ab75d046ab2b8525aa7319c3a96bd003a92e1f67a837e8f9a6ea9da8a6d91c97a5dd0329a52b97c7a451de4ea42a80b8a4234630a3dc3944a3d3d878a304b735a26835d3a1ea2ffda1a94993a184c90da0bdc985a0643912a05927dda04f7c219f574e1a9f36c9de9e34edaf9dd97e959cf9c3bc9cee05e09c26fc249c0a3ca09c08a19f9b87d20b9b0132a19a80d3c49a7af97c9a02cdee99f9d8c3999e3acc
  | 8, 6 => 0xf542c7dcf4ed8e48f452118af3f2f90df3c7c4c5f29f8f19f29bf981f179c596f071128bf05ab396ed71f1d3ed6973f8ecf3ebfdeccf062fec58a0dbebf3dd49ebeba476eb1c83beeace13c6e9f6ba3be7baf5ffe6918e0be50d18f3e286305de0b0bd65de7c5035ddf5fcc6dccedae9dc851221dbe0235adb4ac3addb27b5cbda70651bda1ba67fd95733d7d7c3a15ed7c1c93cd6d37c15d5be2d13d4c65289d4b4a79ed3f12e28d23eabb7d20f18d0d118e234d0c3bd27d09be3c2d07db1f3cedaf033ce0e84ffcd9702facab0ad57ca965058ca94fea2ca8c625dc8bac5fac753aa54c708d5a6c68acfd0c43bc065c3827a75c33bcbb0c3101f35c08ae272
  | 8, 7 => 0xfe971ab2fbd97b37fabb6945faa3a2ccf98cef47f78cfa2ef6b00b97f6a010b9f5b49804
  | 9, 0 => 0xc43bc0658ff96af61957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x50828000004840c0086a18400003241220000000070828014021480000609804000000000006000042610000095038800000101c401881044030000000000008000000001010a20126009935040300c2212641828014c01080308a4a1a6005420081300402884098050084214c0008a400a60000424c82058c9a82018000000320405302088060000000c810400000000010000000000e326a0146000000000005
  | 1 => 0x210849000000203080000a221a4000035402200000000308000012008800006a80c40000048c520000014091000014c12480000a620a400000580c2000012a6010000006434800000000c2060000006105001a8091000014d200800000700c40000300c1200002806490000149030800000000000000058c920000192641000000043040c000019020a002108520000180011000011421480000030244000000109105
  | 2 => 0x708180114104800000001420600434022000001c869000010d018800006200c400005210120000000010828000a4348000009180400000500e2000000c60100000c5018800000b11a400000380220000298209000000000840c006a900400000080a200000048690000095310800000901840000010412000008220100000163108000060024400001500e2000002c6010000149130800006a0144000013002200
  | 3 => 0x2c26100000c00288000062814400003040c20000000090828011531080000001a0206000490d2000022a071000010d1308000007024400005010d200001a8029000000e0288000062004400005250d20000200809000001643480000031824000035500200002982010000006030800000301440000530852000021a0510000144204800000901440000454c02000011a0110000000008400000501c400000180e200
  | 4 => 0x18a07100000d5410800006089840000434122000010a2610000148414800000020820a003141220000210869000000c034800004611a400000280c2000020a8210000002310800000300440000411052000022807100001142048000005182400004310d20000004031000010140080000001882000035085200001004090000041030800006aa1040000310c5200000284290000002048800000901c400003100a200
  | 5 => 0x290029000000a130800006080c400004540c2000020a2610000006010800000900c40000028c92000022802900000c4048800006480c400001300620000298409000000a008800006a0824000053005200002888090000005010800006298840000120492000021a841000010d038800000001c200005100e20000014031000004010480000a62024000032402200001a8409000005432480000031924000000040100
  | 6 => 0x9080000000284000000082200000004c10000014601000000a43080000a221240a00000c9100000008008280012234802302088060000250412000022804900001152348000084a10400000384020000014469000008c32480000a6a00400000010d10000080091000009403880000a40824018453509300001a8201000014012480000a020a400000484c20000014201000001232480000a2192400003240e200
  | 7 => 0x148010000115008800000001a200000004910000128011000010c0188000000218200000000c10000000428800000e404800000280c4000000108100000048410000104018800000320040000000811000000002880000c1008800000020a200000088520000202091000000040040000002122000000080100000008208000000210400000018a2000000101100000004608000000320400000018020000000c1100
  | 8 => 0x144290000000010400004201c4000053509200000a80510000084048800008a00440000038c8200001900910000015018800000a024400001000a20000202011000010c03880000070824000003900200000820910000000234400000200c400004500a200001020110000000120400008601440000009052000000026880000c0038800002a81c4000020002200000a80110000041028800000121240000018c8200
  | 9 => 0xe424800008482440000029052000001c841000000a424800000710a40000048852000012a01100000d4008800004a0244000001880200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8000060f0300c1c03068300c01058280409040180e06018180600020140804018080200
  | 5, 1 => 0x28030804c02030201c020d018480203088200606
  | 6, 0 => 0x18a04e061300c4a240108c44211007c3c1d0e06c34030c80c06170000c30030b8582415
  | 6, 1 => 0x1a84c52031a0cc641f1886004001804c5e03010085c280980c5a2c018ac2603018a8521c
  | 6, 2 => 0x200fc523e1e848063c1e00c5204098947429148003003188ec3603180607439018e06e36
  | 6, 3 => 0x18848a022580c9449240644a442384c0c13018548c45148c088430186c242f2100c8203
  | 6, 4 => 0xa898060429848321329138a202030a404501093c4a4e018c00825110609a03229149844
  | 6, 5 => 0x180c06060f00cbc5d010dc30030184cb85b00168b2581815cac032a80c2403019502441
  | 6, 6 => 0x2f9a4d01d33998ca291499062600918c08130988cc4290180c006114800c05f138982412
  | 6, 7 => 0x184cda000100c2600308740629021b006332397cb41335860ca12010183a6535198881d
  | 6, 8 => 0x104c3c180c00c06030000030292680c7e7201880e26938018006f0900c2403329b80603
  | 6, 9 => 0x21dcec03149d42413018a4526c0380c24753200ce824000b04c13148a40619091cc5267
  | 6, 10 => 0x3f8600c77018480c12019f8247d3e138f62901060307a01994f21f0180c0403099e02654
  | 6, 11 => 0x2800c061f429d0265b4207006833d80c30823092c621214860be0301a04525628200ae03
  | 6, 12 => 0x471d4040301a34062401808065d46009162914a2852674480c067444128bc5f438104a86
  | 6, 13 => 0x4900ce078090607876250a49c3c0900cf0010c244ea19481fd1e8703064041823048ea03
  | 6, 14 => 0x19d026020180c06960f8a04a06001ec0c3d4a938360209a50b8030184d26031480c0450
  | 6, 15 => 0x1127426204e1ec7a3018848d69b1784d344520a640c034c174be1f14818527b4b8600603
  | 6, 16 => 0xf29146a223a8526030180d40062e8753e9e4707d0018018002675148000602489906203
  | 6, 17 => 0x18e550a60c29d2e180100c06030186026a60980c06030980c5e03128990a030304d4a91
  | 6, 18 => 0x1f0bc4c0809ab0304b0f2acbe130980806aa098994603010c404005488c24030c00c0693
  | 6, 19 => 0x3481804042080c30b05780006120c138d0035717cbe004716522291380806285688c0430
  | 6, 20 => 0x148096c290000d5e165380c865d0180d6a0251abce2251300c3eb459ac8068b0419806b1
  | 6, 21 => 0x1d04c2c135c930d6020c1117013358a4a800000a44a470180032a9298a44a5f2606d6ea7
  | 6, 22 => 0x3000c06bd09174f60023a000c030100c08bc0980976ba4100c4e03030600c6b0300d6a4f
  | 6, 23 => 0x180c00260992d80030f13406030925c26bf0c1049c31130fc4a223f00c06035f1416a33
  | 6, 24 => 0x1d15c5200098983c414c80c52180f0602a9409094cc180c0487e192730406060180c7e08
  | 6, 25 => 0xac3e040181984021280c24291a84c4a2958860dc031d06c786a0195c000313131705c
  | 6, 26 => 0x995c062460954065f0104932290fb100603148bc08534289804c35b06026b8220083029
  | 6, 27 => 0x650600803033249226491c190c73c0482e8f091f804135f31806c55f0a52604308610e00
  | 6, 28 => 0x3086082411e184300060018dc56220011813019c806260f00cca7937000ca0201008385f
  | 6, 29 => 0x18a59c87000a50212610a59e1201338522f4e0a452cd66074ce7c370ad96000087c0012
  | 6, 30 => 0x184c0c350011c041868aa852005480c0420518a4f403148183e4e271304e331cb400629
  | 6, 31 => 0x14a30002920a70dc5d6a978247b6a34c0c03568c502131a8000681018d4300203348be1d
  | 6, 32 => 0x1060249120b5cbc036280ce4291e00c06162084056020911c06670e97c26396b0a4e412
  | 6, 33 => 0x1300824d8179ec060333848262f019782602390a406470180c0661488612203000208e77
  | 6, 34 => 0x4880c0675018992a41408780402032e0046b0420450026c808526e2f8d562032f860825e
  | 6, 35 => 0x790187450030186030aa0004db62f01000600301a5c06c7409a4300213a71b429
  | 7, 0 => 0x7000914296f86026dd6e00c76cc6f2b4241827008b22909009badc018a540125480c0062
  | 7, 1 => 0x7298826130939006a90037c62df71b61bc0271061ae891486024025900804030038426dc
  | 7, 2 => 0x1b9c24573280198124480800120f394061832801cc3101aa452a03100d0ede2b8080065
  | 7, 3 => 0x9ba8c4a9003902433091ec26290904dd2006f8a46e02448982602000880c2914ba02489
  | 7, 4 => 0x2e80c304e13801b8df00009da260100c24896fa3cea001d2a5d8eb6f80c76e2013a8261e
  | 7, 5 => 0x131c826317480824f07780c52e65480d14131480c0602011b9d21277009cc03012805218
  | 7, 6 => 0x70b80060301809da130d9c9bc003f00800de093700400793c462ef0180024136fb9876ef
  | 7, 7 => 0x1d800aecc00378ce1f7abd006132bb79ba31270ece4037989400120c3a8527b148a5325f
  | 7, 8 => 0x1a25a203010080613092a45262098a55202000600069098485203280080429003d95202
  | 7, 9 => 0x7b8a5be0309008063114b3060031480c3829090080402753a800020980c62df000086089
  | 7, 10 => 0x9be09c0201b9824003d80d40627d2a426297b801f2294c9ddf0de09060005f0980c0412
  | 7, 11 => 0x7a331bcde0137caef91300024220038826dd0004dc0136615cf4000104852cc09808321e
  | 7, 12 => 0x989830a901b0074187c849e029549a404a92700c04136f37c008b310a40657270a5befb
  | 7, 13 => 0x907c04290c0c4524e0124d40df0180c3c026e00c0013503b4061354848768e400080002
  | 7, 14 => 0x1a1c4c0327008260344801cc1200094000375078524e0c009ba03010483603018a44c02
  | 7, 15 => 0x14899e8f41300c242509a1c76a0098484a2901bb4be0031074061e0100052007e06db0d7
  | 7, 16 => 0x184d12752b8ec04251dbf804de5480dfa2909bd052870c0a436d813b88047b280a43002
  | 7, 17 => 0x3a80dd2c1000c460000984cbe5d3ab7c240202009b00022b7c26040186060a97a2a5bc29
  | 7, 18 => 0x1a7000297f84c005d7080c9c031895c526209800243001b303e033a97400120180876a9
  | 7, 19 => 0x6f3e1c4cc2f8540602000a40612090c00002549edc2dc01ba4001210b6200026c281b8df
  | 7, 20 => 0x8289401040140c04250c22dbc2970809d0030d800521312c0801010180c242972be5d25d
  | 7, 21 => 0xc04c525d6c39400021eb8532ed01000042614aa4be1301000070654809125d0c280041e
  | 7, 22 => 0x1848be1f6fb7cae0327180307b8386004576b84d522914802110714980062909b9404df
  | 7, 23 => 0x14a24041e6e87c26031d84e161201801bead0104c52f7010088229018c214038491c0402
  | 7, 24 => 0x18ec00d87484d520314b6122b20113004021d801f0260980c04255b04c24037080c30dc
  | 7, 25 => 0x13ddd41f20809d01f0137036910180c06026e0091cde1d84c061300331985d002446003
  | 7, 26 => 0xf95d52021480826f009058ba034500806624989400001484c00002f2a5529e098c4048e
  | 7, 27 => 0x3113806cc0043400f71480006626e2900602010a400d872360003109809261218c300412
  | 7, 28 => 0x2e809c203018ec302901000263000000003b0186006290337c24440018806187b800062f
  | 7, 29 => 0x2eb78006214be036e50d800000301000001370b7c061309438ae033bb7c5202103780003
  | 7, 30 => 0xc4e753808040014c3cbe030d8019862010003000090ec52023100804027c0940812
  | 7, 31 => 0x3d800061270b8c52000906000397080852e15484c60120104c0600000484a006faa42602
  | 7, 32 => 0x10600402093aa205f2c8a1d2297baa430300000826307117c00127136024006f8a400e2
  | 7, 33 => 0xe476067518848e809c4404130c00804722f84c06120115dd200090c1ce00310080412
  | 7, 34 => 0x702080062120080002098a5e802148ec30031db95d4000184c04f00900c6200548000020
  | 7, 35 => 0x9808760309378f67d0c1888600010ec00317484824122e860be29328ec00290f849b0a0
  | 7, 36 => 0x9808527701801ee030eb789c290100c0d127093000d809bc1bc0200378040201b889802
  | 7, 37 => 0x6c08026122a054c403898a4c4120100852121484c4c297395c52290180806290f009944c
  | 7, 38 => 0x6604c26036f89c04038a07c261254ba80029149895a1801049d4f914988067200174ae18
  | 7, 39 => 0x1d86c04270c17c52e80d84c76f701188003101330f602012a4245f0c00e2a27750745229
  | 7, 40 => 0x2d00c307b14848071700008440354aa442031db84261812b30260309894f6628b0615212
  | 7, 41 => 0x187cae2909061a20074384421209c3948a92f869e8296c0ec523b01008c4a90900c7600
  | 7, 42 => 0x7300cae020d91c522901b3052dd14ba00613018ecbe020f848261868801b0301da64c418
  | 7, 43 => 0x130ec060009461c8030004800136c00804290f0c4066073094044d018a4ea292387c3ede
  | 7, 44 => 0x438a424020184806de0c0a5b0030100c5219312a5520301848f60314800040031064261f
  | 7, 45 => 0x904c52002f2082418568a5c2036f808bcde6f808601309a0800df4c0080029003782619
  | 7, 46 => 0x130c0061f1d80c06000139c0003748083c18000c552020180dc2de01a0806006fa09bc31
  | 7, 47 => 0x5540a914808009f6584c003b14a8004004504800007080d984e01808be027c809cedc
  | 7, 48 => 0x660482ae27480d52023d800001309280241301361b0250a98826e47437c000354800621b
  | 7, 49 => 0x663ddf0de42808260314b9006006f17c26124887db0037200a32dd0c00cc45c0000004cc
  | 7, 50 => 0x90a5ba1809b31bccc6f00ccee809c6cc4de8d38426030984c263768379b00670aa5b013
  | 7, 51 => 0x11c2d81480800de09378042601a25bce314b786e030980c3c126637800026f0483e62
  | 7, 52 => 0x9a8026897080dbe1830800041201ab404573100876293d8000400002f424626f0002400
  | 7, 53 => 0x9b45be12500ec3e13000ec2402098080003503840612018c5f2296f80c00e24939a3b1c
  | 7, 54 => 0xc38406007080c4ca901381be5f0037804020137c065d0f0603edf01800623b6fa803029
  | 7, 55 => 0x132a4000366370f6020c0ec3ca90137026de010a406296f00c2602018015202018600403
  | 7, 56 => 0x998131db7c0012010a452de0000c0c000c0000413148ec60dc01a25521214b79d2c5
  | 7, 57 => 0x184806004e00c4a120184c0412128a532030186c24df72c7806470117c5212019742403
  | 7, 58 => 0x9848523900009be26019ec00f90f37caedf0f00c04797237dbc006f95030036f00e1cdf
  | 7, 59 => 0x5504826a366001e800011d5521801b30240354c7d1200548a400a90117cf612093d030f9
  | 7, 60 => 0x926400135480c3c0254848307517b782602148a5522954b7824031480000cc502a40612
  | 7, 61 => 0xe84c3a290134552006f97c5320000a404001280dd203098080412093304a5d0f8083613
  | 7, 62 => 0x1974001f010a452e40118998df54801cee909895ca02730003ac05004804626fc385200
  | 7, 63 => 0x71939bee400176420214aa5da030100c4ae51484c00a9018a4be290d8a5be18000a4064e
  | 7, 64 => 0x548a4f61214b3052df14989520301808040313194c40091aa5bd22002a5c80301879225d
  | 7, 65 => 0x995c04006617c06290133000026c2a44c290105800a000418244e148ecba3b54b7d1200
  | 7, 66 => 0x12a4001f01009f2132380c261f148008e5f3900c76d8010a43003660a5b8126e80a4829
  | 7, 67 => 0x178e4026f04a4a0309808067b018ecba000100d98de013d052a96fb6000d8090088ed8
  | 7, 68 => 0x942a4525f938000402663e4be000c00030dd3da25e8e9178014e037117852e3004980429
  | 7, 69 => 0x1a80c2629012c452021480dee292e8084a220180c360001098827b09848601e313703e02
  | 7, 70 => 0x48be030fa48041f2b97d98f454be0041f0f8a452200180000182f86006130980806de
  | 7, 71 => 0x100003003138a4be000000c52257a00c067b0980dbc5d098004cde5c0600600090a426f7
  | 7, 72 => 0x180952000107db0296f4a452753d8a400020000c06000180c04296f09400186f80c3012
  | 7, 73 => 0x55001f2030900006f07c80254f954be404de09be4f6186e00d560363aa400020100052f9
  | 7, 74 => 0x987006020980d98df0f80030296f17c000314808bc7b1480c3000010a4523b1b80dbcf9
  | 7, 75 => 0xc00152030037dbea96637d9802098a440021498940021db7cc218010a404293d88004a0
  | 7, 76 => 0x660083eb80000198006f33006025480c00160197c00df5480c26de01b31be036eb843ecc
  | 7, 77 => 0x43806036f43800df1480800dd0100dbc03
  | 8, 0 => 0x728ec00031d80d9803003b406e95484ddaed7004c06296c0005229148080629018080003
  | 8, 1 => 0x14800040014808522900000522909800522914b75be0014b745202708a47629010ec0402
  | 8, 2 => 0x6c00052037400004290c001f2187100024f77800006290180830000104d5229000600400
  | 8, 3 => 0x104826e114801c22973b85bc02010a404290986052000004df2036c00052026c00804f4
  | 8, 4 => 0x13a00402003a004e8013a4c4f00104824f0018a400f0010a5c402003785202011885229
  | 8, 5 => 0x52000100052037200852a973a25ce027380800290900804df010ec5202003940000
  | 8, 6 => 0x54b319800002a4002914aa42602720080029310482629010a5e829090091202000005202
  | 8, 7 => 0x852df1480c520214b9940296c0a5ba29000a5ba136e8ec003b310ec52cc6f0019800
  | 8, 8 => 0x137804026f00852291480052e51486026007c8a5c4e1003e5c4ea313e43029710000029
  | 8, 9 => 0x139404de728085203003a404e900009d229010a406e41480804f77800004e8000a5bc00
  | 8, 10 => 0x54ba804a9148a430a90c00000df0100004a96c281b0df0137dbe0009001be18728002429
  | 8, 11 => 0x10a40403010a400000000000ed000a452001480000f414bd004f40006000e13100052cc
  | 8, 12 => 0x6600c520054809d200730a4520014809e8296f0014013010a45200098080029148080429
  | 8, 13 => 0x37d40006fa8052a001009f22971378002901b7852de000a552296e8a5d400000080400
  | 8, 14 => 0x10a5bc29098a5bedf
  | 9, 0 => 0x29148a45229
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 2 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 4 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 5 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 6 => checkCutEntry dom_27 roots_27 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 162 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 162 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1260 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 1248 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1260 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 (range_split z6_352 z6_368))) (range_split (range_split z6_384 z6_400) (range_split z6_416 (range_split z6_432 z6_448)))) (range_split (range_split (range_split z6_464 z6_480) (range_split z6_496 (range_split z6_512 z6_528))) (range_split (range_split z6_544 z6_560) (range_split z6_576 (range_split z6_592 z6_608)))))) (range_split (range_split (range_split (range_split (range_split z6_624 z6_640) (range_split z6_656 (range_split z6_672 z6_688))) (range_split (range_split z6_704 z6_720) (range_split z6_736 (range_split z6_752 z6_768)))) (range_split (range_split (range_split z6_784 z6_800) (range_split z6_816 (range_split z6_832 z6_848))) (range_split (range_split z6_864 z6_880) (range_split z6_896 (range_split z6_912 z6_928))))) (range_split (range_split (range_split (range_split z6_944 z6_960) (range_split z6_976 (range_split z6_992 z6_1008))) (range_split (range_split z6_1024 z6_1040) (range_split z6_1056 (range_split z6_1072 z6_1088)))) (range_split (range_split (range_split z6_1104 z6_1120) (range_split z6_1136 (range_split z6_1152 z6_1168))) (range_split (range_split z6_1184 z6_1200) (range_split z6_1216 (range_split z6_1232 z6_1248)))))))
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
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2211 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 2208 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2211 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528)))))) (range_split (range_split (range_split (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656))) (range_split (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))))) (range_split (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)) (range_split (range_split z7_880 z7_896) (range_split z7_912 (range_split z7_928 z7_944)))) (range_split (range_split (range_split z7_960 z7_976) (range_split z7_992 z7_1008)) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 z7_1152)) (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 z7_1216))) (range_split (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 z7_1280)) (range_split (range_split z7_1296 z7_1312) (range_split z7_1328 (range_split z7_1344 z7_1360))))) (range_split (range_split (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 z7_1424)) (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 (range_split z7_1488 z7_1504)))) (range_split (range_split (range_split z7_1520 z7_1536) (range_split z7_1552 z7_1568)) (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 (range_split z7_1632 z7_1648)))))) (range_split (range_split (range_split (range_split (range_split z7_1664 z7_1680) (range_split z7_1696 z7_1712)) (range_split (range_split z7_1728 z7_1744) (range_split z7_1760 z7_1776))) (range_split (range_split (range_split z7_1792 z7_1808) (range_split z7_1824 z7_1840)) (range_split (range_split z7_1856 z7_1872) (range_split z7_1888 (range_split z7_1904 z7_1920))))) (range_split (range_split (range_split (range_split z7_1936 z7_1952) (range_split z7_1968 z7_1984)) (range_split (range_split z7_2000 z7_2016) (range_split z7_2032 (range_split z7_2048 z7_2064)))) (range_split (range_split (range_split z7_2080 z7_2096) (range_split z7_2112 z7_2128)) (range_split (range_split z7_2144 z7_2160) (range_split z7_2176 (range_split z7_2192 z7_2208))))))))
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
private theorem z8_560 : ∀ i, 560 ≤ i → i < 566 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 560 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 566 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480)) (range_split (range_split z8_496 z8_512) (range_split z8_528 (range_split z8_544 z8_560))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 29 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 29 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (18368187167630461056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [15, 13]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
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
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_78848__k11_aux

theorem PEqualNP.Outside.V_meta_78848__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368187167630461056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368187167630461056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_78848__k11_aux.upper, PEqualNP.Outside.V_meta_78848__k11_aux.lower⟩
