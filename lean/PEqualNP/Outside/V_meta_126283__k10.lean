import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126283__k10_aux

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

def dom_9 : Nat := 0x303
def goal_9 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa
def roots_9 : List Nat := [xs256.getD 0 0, xs256.getD 3 0]

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0xcececececececececececececececececececececececececececececececece
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0x44ee44ee44ee44ee44ee44ee44ee44ee44ee44ee44ee44ee44ee44ee44ee44ee
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0xa000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0xeeee0000eeee0000eeee0000eeee0000eeee0000eeee0000eeee0000eeee
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0xc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0cccc
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0xa0a00000a0a00000a0a00000a0a00000a0a00000a0a00000a0a00000a0a
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0xaa000000aa000000aa000000aa000000aa000000aa000000aa000000aa
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xc4cec4cec4cec4cec4cec4cec4cec4cec4cec4cec4cec4cec4cec4cec4cec4ce
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xc0c0cecec0c0cecec0c0cecec0c0cecec0c0cecec0c0cecec0c0cecec0c0cece
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x44ee000044ee000044ee000044ee000044ee000044ee000044ee000044ee
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xa0000000a0000000a0000000a0000000a0000000a0000000a0000000a
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xa00aa00a000a000aa00aa00a000a000aa00aa00a000a000aa00aa00a000a000a
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xa0a00a0a00000a0aa0a00a0a00000a0aa0a00a0a00000a0aa0a00a0a00000a0a
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xc0c0c4cec0c0c4cec0c0c4cec0c0c4cec0c0c4cec0c0c4cec0c0c4cec0c0c4ce
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xe4cee4cec4cec4cee4cee4cec4cec4cee4cee4cec4cec4cee4cee4cec4cec4ce
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xe0e0cecec0c0cecee0e0cecec0c0cecee0e0cecec0c0cecee0e0cecec0c0cece
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xa0a0a00a0000000aa0a0a00a0000000aa0a0a00a0000000aa0a0a00a0000000a
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xe0e0e4cec0c0c4cee0e0e4cec0c0c4cee0e0e4cec0c0c4cee0e0e4cec0c0c4ce
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_9 : Lower dom_9 roots_9 goal_9 1 := lower_base (by decide +kernel)

namespace S_7
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (4, 6), (5, 7)]
def r1sG : List Nat := [0, 0, 4, 5]
def r2sG : List Nat := [1, 2, 6, 7]
def mpG : Nat := 0xf
def pool6G : List Nat := [5519116927233]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 2) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 2) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 3 := by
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

theorem low_7 : Lower dom_7 roots_7 goal_7 3 := S_7.noCircuit

namespace S_11
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (8, 10)]
def r1sG : List Nat := [0, 0, 8]
def r2sG : List Nat := [1, 2, 10]
def mpG : Nat := 0x7
def pool6G : List Nat := [8830587044097]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 1 => 9
  | 2 => 9
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xc29166d0929bd5187b3986b17a6cce987866584d766415a1374e0d1b20c8776e1a96db18
  | 2, 0 => 0xf1016fb9e66cc931d0e498f2ce116a8ec29166d09fa161a5767389af7041ed59183c7911
  | 3, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaf0ae00e0ca0a00ff0ce0e
  | 0, 1 => 0xf00f0ea00c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0xb02a02092872602052432022102
  | 2, 0, 0 => 0xb033b083839368330b02068283231833b833
  | 3, 0, 0 => 0xb833
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 12
  | 2 => 16
  | 3 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1000e0
  | 0, 1 => 0x900
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3662f7
  | 0, 1 => 0x9c6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 3 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 3 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 1 => 1
  | 2 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 1, 0 => 0x5f28c4a7
  | 2, 0 => 0xb4d3d6e8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_9 roots_9 1 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_9 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 9 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 9 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 9 0 = true)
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
def pairsG : List (Nat × Nat) := [(0, 1)]
def r1sG : List Nat := [0]
def r2sG : List Nat := [1]
def mpG : Nat := 0x1
def pool6G : List Nat := []
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 1 => 2
  | 2 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xbc67cb1c0b131326
  | 2, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300ccc2222cc8b030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x68882
  | 2, 0, 0 => 0x1023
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
  | 1, 0 => 0xadc4d0d2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 1, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_9 roots_9 1 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_9 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_13 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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

namespace S_19
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2)]
def r1sG : List Nat := [0, 0]
def r2sG : List Nat := [1, 2]
def mpG : Nat := 0x3
def pool6G : List Nat := []
def xsM : List Nat := roots_19.map (· &&& dom_19)
def goalM : Nat := goal_19 &&& dom_19
def NN : Nat → Nat
  | 1 => 2
  | 2 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0x5fdf737c2e733039
  | 2, 0 => 0x2468194f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000af0000e000ef000ac000c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x68882
  | 2, 0, 0 => 0xc43
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 10
  | 2 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 20 (i % 8)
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
  | 0, 0 => 0x136
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 1 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_19 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
  scr dom_19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 2) (h : RunD dom_19 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_19 roots_19 goal_19 3 := by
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

theorem low_19 : Lower dom_19 roots_19 goal_19 3 := S_19.noCircuit

namespace S_22
def pairsG : List (Nat × Nat) := [(0, 2), (4, 6), (18, 22), (20, 22)]
def r1sG : List Nat := [0, 4, 18, 20]
def r2sG : List Nat := [2, 6, 22, 22]
def mpG : Nat := 0xf
def pool6G : List Nat := [19868820832770]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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

def isoMv_21 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_21 : Lower dom_21 roots_21 goal_21 3 :=
  lower_iso isoMv_21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13

def isoMv_25 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_25 : Lower dom_25 roots_25 goal_25 3 :=
  lower_iso isoMv_25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13

namespace S_15
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (4, 6), (5, 7), (8, 10), (11, 15), (12, 14), (13, 15)]
def r1sG : List Nat := [0, 0, 4, 5, 8, 11, 12, 13]
def r2sG : List Nat := [1, 2, 6, 7, 10, 15, 14, 15]
def mpG : Nat := 0xff
def pool6G : List Nat := [5519218182657]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 2 => 2
  | 3 => 6
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb0d771835fdd2736
  | 3, 0 => 0xe77c4cca852c42e85887e2a6420323f13e060666230c852e
  | 4, 0 => 0xfd8d7772d5ebc126cebe4779b886d29cb2de3ee4a85dd04d6c159c7d1d13005016bd3049
  | 5, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333ffee00aaf0f00055f0f5f0facccc
  | 0, 1 => 0xeeeeffccaaaa00ffff00f5f5ff55ffaa
  | 0, 2 => 0x5555aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1008202
  | 3, 0, 0 => 0x16a01a4803410e66200c802990033
  | 4, 0, 0 => 0x591a74590114201b04591e0402080342c8047100d44100d4201ac4
  | 5, 0, 0 => 0x5900d4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 14
  | 3 => 19
  | 4 => 24
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xdff808cc07cfcc20
  | 0, 1 => 0xa8f0a80ff0dff7f8
  | 0, 2 => 0x57a0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ff09ec06eeedfe
  | 0, 1 => 0xfffea90ff0fef6f9
  | 0, 2 => 0x56a0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 14
  | 4 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf5c1e574f2fa9e8cdb42e9b9d85cf6eac833f49bab84eac567c4996f615f4cba5ba1f51843749b29362819ec30ccb5a01d639bc00e79aa84
  | 4, 0 => 0xf9ac9c1fdb2daeb8bae09727b37f3f5077b9f7fe6d39896757e3d3b0508a7f9140dedb7b370a2456
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2021004110000000000010610081100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x2b9000d8088
  | 4, 0 => 0x336db6db
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 1 => checkCutEntry dom_7 roots_7 3 s ws hint
  | 2 => checkCutEntry dom_13 roots_13 3 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 6 := S_15.noCircuit

namespace S_23
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (4, 6), (5, 7), (18, 22), (19, 23), (20, 22), (21, 23)]
def r1sG : List Nat := [0, 0, 4, 5, 18, 19, 20, 21]
def r2sG : List Nat := [1, 2, 6, 7, 22, 23, 22, 23]
def mpG : Nat := 0xff
def pool6G : List Nat := [5519351874049, 81957093634, 5519353189889]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 2 => 2
  | 3 => 10
  | 4 => 13
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf36a7a0cd1f124df
  | 3, 0 => 0xe1b99abaccc48c659b11465389531a636e4d47036ba07d1e44fa3b4b3e9597812d5626c61ec32cd8
  | 4, 0 => 0xdbf58b33c5a03d88b98739f5a7c90e05a628c35d9b1146538a1670c087f6a35c5053c371435130c239a42a1b35f802e9279066a0
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330033f000f0000055f00000550055f000f5cc00cc0f000a
  | 0, 1 => 0xff0000f000a0ee00eeff00faff00aa0f000fff00eeaa00aa
  | 0, 2 => 0xfa00faff00f00000ffff00cc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1048202
  | 3, 0, 0 => 0x16e0991a1359826b31cd8609ac2a349826441ccc12990233
  | 4, 0, 0 => 0x7ccc145bcc1479828479907491828402cc137850a4798234010283305114818284799a14598284
  | 5, 0, 0 => 0x798284
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 14
  | 3 => 19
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
  | 0, 0 => 0xcfcc07c057cf3030
  | 0, 1 => 0xf0c8b8fcf833f8a8
  | 0, 2 => 0xecfc0ff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fc06f056fefe01
  | 0, 1 => 0xf0f8fffdf903ffa9
  | 0, 2 => 0xfdfc0ffe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 20 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 2 => 1
  | 3 => 15
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x9e5782e5
  | 3, 0 => 0xe7f65425d5a09727c864f419ab3f2357930171b58f554a837e1dc23872c214af71f5c8ee5c6cc7045376a2555053c3714ac70c14484fa7fe3430263f
  | 4, 0 => 0xd3bc31ec947df1397ae2baa65f451fac066c47c7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x300000000010000281100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 2, 0 => 0x0
  | 3, 0 => 0x98dc2a12d1
  | 4, 0 => 0x270b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_21 roots_21 3 s ws hint
  | 1 => checkCutEntry dom_22 roots_22 3 s ws hint
  | 2 => checkCutEntry dom_19 roots_19 3 s ws hint
  | 3 => checkCutEntry dom_7 roots_7 3 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 10 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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

theorem low_27 : Lower dom_27 roots_27 goal_27 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0000, 1, 17)] (by decide +kernel) (by decide +kernel) low_11

theorem low_29 : Lower dom_29 roots_29 goal_29 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030, 1, 5)] (by decide +kernel) (by decide +kernel) low_25

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 1), (13, 45), (32, 33), (37, 45), (41, 45), (44, 45)]
def r1sG : List Nat := [0, 13, 32, 37, 41, 44]
def r2sG : List Nat := [1, 45, 33, 45, 45, 45]
def mpG : Nat := 0x3f
def pool6G : List Nat := [45256288567553, 40841062187265]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 2 => 1
  | 3 => 11
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x4b76b779
  | 3, 0 => 0xd5580f5eca69bc5dad4d4f847f130f665e6b70da50a086b83adfd52b29fcbf9d28fc764b253ce99f01e62ffb
  | 4, 0 => 0xa69388dd90d2d7507fefc1c271248e4e6d6501a257d9322048aabf4d3adfd52b3a35fac62b4b1183
  | 5, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808000008083300000000000c0c00000c0f0000000300088880000888a22200000000c0000000000111100001111
  | 0, 1 => 0x330000003300c0c0000000003330000033380000000800303000003030cccc0000000000000003333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0xd43393c393b341336a03940394334383637363534323
  | 4, 0, 0 => 0x9ea049ea34ea3849e3749e354ea32406a33094339e434ead34
  | 5, 0, 0 => 0x9ea34
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x2b0562698825
  | 0, 1 => 0x32a1d0aaf03
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xeba17affee80
  | 0, 1 => 0x3ae85ebaf81
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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
  | 2 => 2
  | 3 => 7
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x35b605ec29a8a422
  | 3, 0 => 0xbf9a4df28677728c48aabf4d35b605ec350c2b87252213bf193bf49d
  | 4, 0 => 0x3816cd20
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x0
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_45 == dom_45) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 6 := S_45.noCircuit

def isoMv_53 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_53 : Lower dom_53 roots_53 goal_53 6 :=
  lower_iso isoMv_53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00, 1, 9)] (by decide +kernel) (by decide +kernel) low_23

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (4, 6), (5, 7), (8, 10), (11, 15), (12, 14), (13, 15), (13, 45), (32, 33), (32, 34), (36, 38), (37, 39), (37, 45), (40, 42), (41, 45), (43, 47), (44, 45), (44, 46)]
def r1sG : List Nat := [0, 0, 4, 5, 8, 11, 12, 13, 13, 32, 32, 36, 37, 37, 40, 41, 43, 44, 44]
def r2sG : List Nat := [1, 2, 6, 7, 10, 15, 14, 15, 45, 33, 34, 38, 39, 45, 42, 45, 47, 45, 46]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [40841566095873, 47464405074177, 14350207287809]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 14
  | 5 => 27
  | 6 => 13
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf8692c01db329008d2ea8585cc1d044f9d22fb717463f6c06f68183b6ec2f8b5518fcd164da6b9411bc8430217df2f2d0e7a6a97059436cf
  | 5, 0 => 0xfe8a9facf3b8b91fe2acd566d9e1654ec8d17a88c5ac41f6bdf12f0babded2d6aa11eff1a9834fbfa835d8cb98fa57c19412edd99292661f7b1ed60778fd1a207167d63b683a5af262887910610028c54c29442543c98ccc40a7d96c2a6332930fa8ef620e0202b80cf263e3
  | 6, 0 => 0xfe99049ce2354b11ddfd62dfd0d157b6cec1e1d5c859f033bcaa8a54a7be4e769e01e5069836724167219c7018745f7a058fe465
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0000005500f0f00000f0f0f0500000f050555500005555ffff00000000f5f50000f5f5cccc0000ccccaa000000aa00
  | 0, 1 => 0xffff00005555f0000000f0000a0a00000a0af5000000f500aaaa000000aa00ff000000ffaaaa0000aaaaf5550000f555
  | 0, 2 => 0xf0f00000f0fffff000000ffffaa0000ffaa55ff000055ff00aa000000aaff550000ff55a0a00000a0a0ff000000ff00
  | 0, 3 => 0xfff00000fff0fa000000fa00fafa0000fafa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1863341c83147b82948182b47b82441840d41b02443056a41a02943982941a0244398244194244188204
  | 5, 0, 0 => 0x1c024ba8dc14914707048a30a41151d4c1028c29ba94700c48a38052d5198299ad8c14a94723052a30a62a51d5c14abe060a54723048a3305345
  | 5, 0, 1 => 0xeb00c54701052a33040457c0c122806e0910793052a380824518520ba8f060816d03052a33048a5
  | 6, 0, 0 => 0x1b82941c0c14818033052a51c0c149180380537500e0e0a547a8182961c0c14a98038053151c3060a587581829600cc1481403818245
  | 7, 0, 0 => 0x3818295
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80a18e73304e264e57ffc019ff7c8010181a0
  | 0, 1 => 0xffcaf80700c010641d0360100f83cd8d464fd7
  | 0, 2 => 0x38c67ff83ff8fc67e5f06011f3fdc18c47c1f0
  | 0, 3 => 0x1fe7f3c0f07b9ec
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc2a1ee7b3d4f244c56ffe01ff7faae7f3a1a0
  | 0, 1 => 0xffeade87800100fe1f0766120783dd9d4fedf6
  | 0, 2 => 0x8c27ffc3ff9fcc5e5f02413fb7d9d8d47e1f0
  | 0, 3 => 0x1fe7f3d0f07bbed
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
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
  | 3 => 4
  | 4 => 38
  | 5 => 114
  | 6 => 31
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xba2ddc4aacd9a8c08f5e9a721ba968b1
  | 4, 0 => 0xfe99049cfcb0fd0df68ad222f12d1f2debb8eb95e93e21bae603f44bd5d3b0e9d3372c56cb268844c99e37f9b5f16181b37697a6ac679c00a52fa24f930141c790fa8a378a92989589f24757879bb988754af6436dd08f2f6cc4e5e266efb993603a8d685c56c8535a88ab86532444c751d42f74515761e24441f4ab3f836c2f3357a0ef24250394226447f820428c110958a9c106e886ba
  | 5, 0 => 0x6c84bd696affe4996697ae0366782f3e661ccbc7657c7a8963c1262460e36d715fc303135f21cee65e3e476a5b78086459ec8da858fb8eb358b675d357be753e51cc92db515ca51f50dcab0f4d5fe6284cfa1b324c53e1ff497af4c9479789cd4617139e44938ae1431303274279ecc53f7bcf963f2033d53f0be1da3d9a27c93c805a783c2024113bc4c09a3b576e793b024fee396f66ea3950ebeb327887212f9f757d2f0bc5132deb890a2a156ae1294a298923ad793f22c25e281e8492181c28d2db1be856001acc804818baf7fa1523c46911dce564110e71770f49110e0a53b1a808feb66a08e11f6c05ffd22105b257e802a1645a028442af00d48175
  | 5, 1 => 0xffaf36c6ff4a6646fdcf4d87fd9016dbfc3972b8f9556e12de89143fda357d87d83b303fd8200327d4f25b19d2bfa201d1e1678bcfbfaba4c8d18a2cc7510272c6c2144bc05a22a9bfb9d16bb7de9662b6929e85b4aabccab2794ddcb14b2a27aec15f88ac88f470aa5426cca617fd35a576e134a3ae2370a352bff9a0aefc809fbe80ec9cb743a796bc7b989602177c932d726e9082ffe29036a4b78a1b0e40897abd02879bb9887fec20777edb1cf57c1ba1ea79521790754af64373c7e8867163d0fb6ce020e0
  | 6, 0 => 0xfd188c86ec19ac9ce9475e4ddb303c9fd975ad84d91a4a0dd37ae575cb56f506b610816da2db35a496aaf78586a435238151f4be7f3856a27bde9db27247e48c6f36f0fe6bca2ef0578aea253f42ac8c3c6da0a33c08d0233bc75c353b576e793357a0ef2c66de4114f99a1c14de6d040bf0396e058847cc05616d1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10818000002840c0000080206000000e10000000640800000001840c000001420000000841030000040880000803048000000102204000400e200001a201100000c8304800000101440000008c02000000464100000022008000048804400000400a200000146010000081300800000000420400000000000010060100000c0304800000110840600000000028a8046418025402300c00000000000214028c0300
  | 1 => 0x3244000000182200000008010300000600800000020040000000000060000002100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0xc2040
  | 4, 0 => 0x1553cc50d4d305244f40410804f38d30b24a1092051c6144
  | 4, 1 => 0x10f592348
  | 5, 0 => 0x7e28a162079b11b21a7187de04161d11c11a21b609699617
  | 5, 1 => 0x6418db6c88df8a52046247881048040636a27d861b118104
  | 5, 2 => 0x2248e611e6db04406080471b6229195db20411b718124619
  | 5, 3 => 0x6181206dd7636d875b8a582065b
  | 6, 0 => 0x8848108221861221221221848221861844848208844108
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 1 => checkCutEntry dom_7 roots_7 3 s ws hint
  | 2 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 3 => checkCutEntry dom_45 roots_45 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 27 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 27 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 13 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 0 = true)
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

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (4, 6), (5, 7), (18, 22), (19, 23), (20, 22), (21, 23), (21, 53), (32, 33), (32, 34), (36, 38), (37, 39), (37, 53), (49, 53), (50, 54), (51, 55), (52, 53), (52, 54)]
def r1sG : List Nat := [0, 0, 4, 5, 18, 19, 20, 21, 21, 32, 32, 36, 37, 37, 49, 50, 51, 52, 52]
def r2sG : List Nat := [1, 2, 6, 7, 22, 23, 22, 23, 53, 33, 34, 38, 39, 53, 53, 54, 55, 53, 54]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [40841699721473, 20973183115521, 35403768135938, 40841701103105]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 11
  | 5 => 24
  | 6 => 16
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xec8b485ddeb65079c720f17cc615cce2b37b978b69fb59485cfcf7c15c409509598bf99e4996acec030d59d4
  | 5, 0 => 0xfd26ede4fb7a0dddec1dbcf6bfb70f65be053fadb2b6305ca22b8d0ea0dd3c669d685ced96fbc8008e6426ae8d8b89ce7be4219c79ebcb4579d197a0701bb13c6f972d186cf22bba5c37909240952ec218c21e8211de724a0bee6b3e01017752
  | 6, 0 => 0xfc6186b5fab4a6aeede69525bef1a836a6a84e1a9661eed3963660d1959f1d2c236d2b7b2352f7d61fde185d199d11721249c6e80ed4e76f0893e084003c1023
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f55005500550055ff000000ff0000aa00aa000a000aff000000550000f000f000f000f0cc00cc00cc00ccaa00aa00aa00aa
  | 0, 1 => 0xff00aa00ff00aaff00ff000000000f00ff000f00ffaa00aa000000aa0000ff000000ffff00ff00550055f0000000f00000ff0000000f0000
  | 0, 2 => 0xfa000000fa0000f000a000f000a0a000a000a000a0ff00ff000000fffa00aa00fa00aafa00fa00fa00faaa000000aa0000ff00ff000f000f
  | 0, 3 => 0xff00f000ff00f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2882c4408204284874704cd45242641058b4524204404074188264288244188204
  | 5, 0, 0 => 0x704113aba490816051040ae2d820573c418ab8a131d5c20996ae124265038206a38b20d55451040b428820574d2102ba420c5605080eae7a4205
  | 5, 0, 1 => 0x39213239210195c5484caec24205a08205aa8a20995d71040ae080eb5
  | 6, 0, 0 => 0x38a20995c5104066714410559d8288206001c90811c51040767164208180e2a4205038a101d40e1040b50384104540e1242057144102d9c5104116714490819cf288206
  | 7, 0, 0 => 0xe288205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38c67a395fe0f817020f80a18e730c018171a8
  | 0, 1 => 0xfe3f1ff800ff1f9700807c1fff95f00e07c030
  | 0, 2 => 0xe83c18c72018c47fe0fee3d1de7b0a0d07fe33
  | 0, 3 => 0x7f9fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc072315bf0f837301fc2a1fe7f2ce7f373a9
  | 0, 1 => 0xfe7f3ffc000f07b730903c1fffd5bf0f87e100
  | 0, 2 => 0xfc3e1fc7e1b8d47ff0ffe7f3feff5b0d07ff03
  | 0, 3 => 0x7f9fc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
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
  | 3 => 2
  | 4 => 36
  | 5 => 122
  | 6 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xed50af8c4a5c141b
  | 4, 0 => 0xfa0e4362f16c481be36e3b47db46c08eda859db7d88a0811cb1c30a2ab496161a8e361d8a6a84e1a9d33653c90a67e8d8f298ddd855d6f2884dc081f8062b4ce7efc08e7761569c874aa6890713c49966f972d186f599d1a6e8458bf6d9cc7f868d6815a68155e836442aa0b4f73f8bd415a95f140689c12368dbaa8271d0b5613da4f3511df8a7e039718a6023a295c
  | 5, 0 => 0x7e36a1b87c83fed27be66a8f765cb8277550029974ada41f6ee6e9a46cd760c96b7acde4689635f1682baec968111a2b674ff75461a0e7735e8dfc2a5888469257e7e50a5681392354cac1974eae918e4e2c26c548c179d24525f71143c190a93f9a8ebf3a27dec338b8a46d38395290367929d435c853792c6206e829f8461229e41504291eadd5288066f3287d691d2866334e272081ff271f425724f153d5232f9b7d231567d8225f19f821b5d50c1fa0885f1eb04cea1c1e3d291abda9cc195f817418dae4161774382f130f2e171257e1901196beb9111a234f0f9a4e9e09b478de099a4539062565c003e81d4b02d1b1770174c22d014eb0a2008d8dcb
  | 5, 1 => 0xffe45ed5f81c7296f78c8e74f3b20506f215dc5df20524ffeeabfc54e575ff56e5371376e2a8d418e28bf070d9bf5998d647c573d6128b22d32e1961d2929e20d24826b1d18f9ef8d1756b53ce008bdac9d9e863c7bf84efc05e1876baf36b83b6422687abbb8992aa87ced8aa83fa32a81174c1a66abe1ca655bdbca5e2e6eba542467ea52812d9a4bdde15a393dc61a1b333609fcf2ae39cd8d85c9b722c759ab258a497cdab029727560295618d2e92b57b1f8f1cbef18f028b4c8e5b9c1a8e4168758db26d248d86df228cef9b7d8b8dabd38acc88fc854ca4e8848b821182ce919d7fc925a9
  | 6, 0 => 0xf7570b67f150752ed8f9f269d1cd36f1d0a1e235cb373542bf98b147ba2e0454aaf62263a5e2e6eba5a556eda3f876e69d33653c8c2a344e82092a6e6e21827567d0cec255bbd1f454055a6844608fe23ed527902932dee327b801ee2659db2811927a6110d1578a0322b61c
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x60030440800030818000a103000042040020040c00050810000e102001802040020440800010818008410300190204c00288082464101304c02020000000508304809900110102802202091084068130080804641012048020280990404c13208080000002320c9202409904048400880c000000080000000
  | 1 => 0x40081000c9102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x40
  | 4, 0 => 0x4503cd0023cd00738d3422cc00b2860892030471850040c2
  | 4, 1 => 0x49134b
  | 5, 0 => 0x4cf75371551a75c05b6945195134c15133c16585d3595513
  | 5, 1 => 0x6cf4c555c51e3d33d56d30404d34cf7595134cf50f04f514
  | 5, 2 => 0x3db15415f65850f5c14d350001401d7196195936975134c5
  | 5, 3 => 0x4d379b51b01785b014140694019617153513814
  | 6, 0 => 0xf7df7df3df3df7df7cf3cf7cf3cf7cf7cf7df3cf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_19 roots_19 3 s ws hint
  | 1 => checkCutEntry dom_7 roots_7 3 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 3 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 4 => checkCutEntry dom_22 roots_22 3 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := (range_split z5_0 z5_16)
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

theorem low_61 : Lower dom_61 roots_61 goal_61 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3300330033003300, 1, 9)] (by decide +kernel) (by decide +kernel) low_53

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (4, 6), (5, 7), (8, 10), (11, 15), (12, 14), (13, 15), (13, 45), (18, 22), (19, 23), (20, 22), (21, 23), (21, 53), (26, 30), (27, 31), (28, 30), (29, 31), (29, 61), (32, 33), (32, 34), (36, 38), (37, 39), (37, 45), (37, 53), (40, 42), (41, 45), (43, 47), (44, 45), (44, 46), (49, 53), (50, 54), (51, 55), (52, 53), (52, 54), (57, 61), (58, 62), (59, 63), (60, 61), (60, 62)]
def r1sG : List Nat := [0, 0, 4, 5, 8, 11, 12, 13, 13, 18, 19, 20, 21, 21, 26, 27, 28, 29, 29, 32, 32, 36, 37, 37, 37, 40, 41, 43, 44, 44, 49, 50, 51, 52, 52, 57, 58, 59, 60, 60]
def r2sG : List Nat := [1, 2, 6, 7, 10, 15, 14, 15, 45, 22, 23, 22, 23, 53, 30, 31, 30, 31, 61, 33, 34, 38, 39, 45, 53, 42, 45, 47, 45, 46, 53, 54, 55, 53, 54, 61, 62, 63, 61, 62]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [5520025594369, 62917965840641, 64021755724289, 56295126862337, 47464673509633, 32011381507585]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 9
  | 3 => 78
  | 4 => 398
  | 5 => 877
  | 6 => 597
  | 7 => 175
  | 8 => 20
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf7c13b9df18558e0eac7d0cdbfe0418fbc4494dca97aac6b78c206a3771f3da939517393
  | 3, 0 => 0xb64a1978b1fcf304b15a19adb081e3a3af798fe4a9897b55a8fcb81fa719c8e6a709b123a3510456a1ee102ba044fa6d9cafa7739b1c45e09ae134959a5d889b973a915a960c3f8895f1990a8df055758b67175788f0b01e7e3ed48f7cceed8d74612d2e741ad563733065137167a8286f45076c6f14807f6c238785643ede396065859e5fca91345e2f77085bb65ff0569bac7853e34e66521e0902463ec6e4413514a2412dc5ba3c6f91103ae1b9b837335b883347e7ca32da79302a990a3e284aa0d023fbbeba22962842226d519b2182ff862064ff5a1e4678481d89f33d165e7335113d45f50d3178640bfa28b7088742bb05285e6c04ed4d2101e36d70
  | 3, 1 => 0xf90d82f0f899e969ede83686ea86e3e4e2624c29e0970954defb59a2de4283a0db0e78c7d6731bdbc424021ec173d1cdc0608fdfbbb0be28
  | 4, 0 => 0x2c5185fc2c30c0462bc1aa1f2b7224162b50278b2b4e2ff42b3d46032a6baff62a16eb2429eeb11629c7f1cf286b589f25c84fd3242c62a32367254b231d66462259c8ee202c2d16201fd7371f5c51dd1d31e5731d1914b01cf208801c9e94331ba72e5917528864174bde85172c8f8316eee2e615c7905014d6084114b9faa41468edf0144bdd7813f5309b13949cb913038728122291b911c97989117d9632114861741129fff710b0d7200f806b750f0445ab0ecc3e4e0d0b43040cfb2ecf0c3144ac0b7a68aa0ad0512c0925eab6090d9e000907d4f108f1cd4b07c0b11d073f9543053c4c91050b3d81031c70490278aaef026fa18900f6708e0016ef27
  | 4, 1 => 0x601bb24d5f9fe42b5f6d30e55efe37615e18c9be5e03ec015d22188a5ced19305beb7e825b742eef59f023af59e5d04b592de392588afa215854c944582bf29d5802821b567b969154c6bcc35358c7c052e1244352c5dafb5189fa465085e4c74fe2ea684fa5f1674e33d4c54e2794204d94ebcd4d3a8d7d4c588c7e4c13064d4bd5f10a4b8cadde495a9b89476fdf9b46c4f7c04499e1b743172ebb426c156841e1180941b8c9b93ea149c63cbbe6c03c072e8e3ba99e0c39d6aef0389fa68038580ea836aca60b35f072ae35823b703490fac43461939d34395c7833a59a3033317c3032c5357d32a8cc5031a1c0013023dbcf2e40fbb82d9f941f2cb42c98
  | 4, 2 => 0x8867018f883e999087a22511873e8c3c86bfd3758651010b85515ead8533b21f84a46f9684848e13834abf2082f373da82435b9381f6165b81d6c759817da5058179d9fd811c7d3d7f2f6c717d5be7f77d28639c7d14ca197c6105fe7beee8f67ac1ccbf7a70c27a7a05996278af2509777d457e764e150a75fb26fd75503ce3754b13ab74c79ae5743f302873c3c6d573aaf64f7399ad7e7387189a72ec2c4072adecb5722e321271e8b4d571da8725713e9be8708bc84c7058001a6f6ae47d6ec76ff26ea668466db4ad816ac6bbbd6a9c05776a4e9508691ce0756860ad18681139dd663227476569f5896514ff7e64602b2c644bef2861ecd7a36173c866
  | 4, 3 => 0xb24d745eb1ef65d1b18452e7af9ae5a7af99e509af071a51af01740daef4e570ae8486b0adf81375ad64f8e6ad27710cac63f4eeac60c52aab348bd4aa3465dca8b3f2d2a8b2f314a7f32578a7af6da4a79f568ca5c50150a58f7784a4c8657aa4a43a96a3e125a3a3885dc4a3482b1fa28019fea1523545a07ece7d9f5943289e9ae8389e4d1b789e0d2ed29ddbb4069da324069bf768b09b890d749989bbe69951b79398abc1259849cbf596daf81c94eaa5c194ea8d1a936fb663930ecc0b92c565279193d51b917500f2913a1dea91173d3290a7c180907a9df8907219f5905275ac8f73dd258f1d536b8cb0e1bb8bce9acc8a6e1c67891ac82488f27eef
  | 4, 4 => 0xd476f603d43a707bd3b758bfd360b5afd14f6a25d11458dad0ff6636cf85fa36cea45292ce77a2c8cd7246f1cd2b425bcb9bb467caeb229ccaa90f76ca9c12deca750f6dc8fed436c8713752c82a48bbc7fd30d8c780437bc6e69006c6b43888c5180741c4900821c40312cdc383bfb4c33022a7c2dd7e14c29860aac23b8d44c0d9c785c09c0e72c09b3d3bbfc4343cbfaa0389bee0669cbeae06f1bde43af9bd9d45cdbd4e96edbcd225a9bca3a600bc7b48abbb3eb3b0bb1315d8bad8eed8ba60a529b90c1fb6b8f269f1b8b758a6b7a7c180b708eb9db6df5be2b5f6ea40b484ca3fb4671419b40adb14b35d095db34ea7b7b308f87cb27a4d47b2766b04
  | 4, 5 => 0xf3156d57f2be9409f2071936f0ade42ef0ad2bdcf03693c8ef45ebd9eeabc53deea7cda5ed9dabb0ec27dcdbebc0c199eb91c90fea2ccf10e9ed4e92e9b2be9ce85028a6e8195a95e7bb9406e7724a8de6e4412be694aa9be621009ae604b813e58d236ce51afa50e4b8c953e4977132e3595cdfe34e78e2e2bf9282e2861d49e1af9907e0f84ce0e0f2f41ee03c2f62e03c181cded2b555deb9c58dde9c33b5de44989bde43e554dd69c307dd60ab1ddcd869e8dcd6d9acdb4f1f85daac2246d9d3cd0cd9c2d73ed8faf70dd8a8102dd834e10bd8213470d7acb12dd7520220d73150fbd6ccfb3ed6b8b3eed6901e65d67068c5d6375d20d5f74dd1d4a9d1cc
  | 4, 6 => 0xfdb903e1fd6a54fdfc7cf80cfc6ffb74f9fe3151f9e2a320f8eae90bf81ac880f7df15b8f77e78d0f6ebefd7f6e65422f3c0aac0f3af87e0
  | 5, 0 => 0xfb042920f5f7c530f29e0a50eef84e10ed317e10e36a75d0e1e81860ddfd5720dc46d6d0dc15daf0db551d00d66170a0d21404c0ced4dff0ce30bb10cd8cfed0c8db0ce0c8b9c400c369d6e0c02c4d70bf5fe220bd31e860bb84dfe0a3c73160a30c8bc09bea841099daa7c08c6a4410892b14007d5b30607bd8501076662e607633ba50700aa7c06f9fc9e06d4100106748cb10606552005f2fac705e0677505da6f0e05a969c6055bd4b9050b3d3404ed366904abbfea048eca8e0427904304095d5a03fc307003eb30a203d8c2670376fb5303458f44033ba4e40300091302a7098f028bad0a018d4be50175adae015a55690065d85400479e4f000b8ef8
  | 5, 1 => 0x22a98a2c2289720b21dde7fe21b3be83213b97ce210ffba520ece20520dbe23720cd58a620cc9f21203640d91f73e6f61f6e64bb1f165aeb1edd67ab1e29efdd1da182411d7d432f1d75ceb01d17a3861bb3dfd11aa89b901aa726d71a5612341a380cec1a355f181a29de581a2487b51a11a8a519d91831197f84c018d5a8a318771ad8185c6749183bd989181a751d17b06f4817476d541745211c173e848f16bbf0cf16a3591e165f16641633b6d816115d8f155a10b015387b7a150cfe7d14ffc75414f10f2a14f0eec714d14926147fc094145ec0ae1411186013d75031138148f31304fd5c125cf8ba11a8afc1117448a110982cd20fcdd9180fc2b0cd
  | 5, 2 => 0x31aecf85317473bc30f29c2830ded59e307e6569305e7d97303d430030375512300f72c02fdb03df2fa5d8a42ea77fbd2e9961562e964b072e8681f82e771b7e2d8b66c42cb252132c53e9502c4c13212c10a6212bec69e82bde55e22bbaf27b2baba45e2b85eedd2b60b4172b3956492b2c32ee2ae4e3872a7250b42a3c844e2a07f2e82a04d09429e071dd29ddff94299aef7b2945e09d28be6d9828abff5d282b9eae27e183762763070d27116dd7270c3a3e266c8530265e852a25f1700e25470dba25000a0124fa9ae424f863ab24f4667424a1b047240e3fe42409076a23dd79b023cd489d23a23701236a0abc235bb9f8232cf720232c858722c9e3d4
  | 5, 3 => 0x44cad11844b710604493d030447f78c244573c3744463c694405ac6243dd2f2943da4eda42a821a142368da4420360cc41f84c4f40ac49fa4092e89640430af33f8a2e063f40a2aa3edca4603ecc3f023e8f27d73e6aebe03da211363d709e983d3960d33d343ef73d1639903ce228163c08a5153bc7778b3b89dc1d3b7d58cf3b7190d93b1c8e543a37c1e639e89ed039d79f0239b3658e39a08b4a398f536b39549d4d3948b19f38fd3fc6382cfeeb37cc015c378f01bf378d2df9376caf9e37676d3337565fe837025a3a36f5daa436d5f5ed36ce282b354d18de34d3f1a93448eabd3362f6fc333ec20f332bb97433249e5a32d08ec232afb950325adfb7
  | 5, 4 => 0x5b7fd96c5b5b9d755ad32e5c5a24f08c5a1a002d59e5d04b59df37c559b56c0c599be6d15964f5a358802306585b435a580f275857f0a2a157d8612b56f93c7956634f4e5639633455a853c95587eafe553a1e3e549dcc6a547951e45479159a539695ce535686e3530bae58528429b5524366af51b5b042517e96f6512e1fa750dc48c550947bda50222dc5501dbc944ffe17054f9bc80e4f7cc52d4f3c0ab84e79e1204e560cd24e48d5a94e2192e94de34dbd4dc1bf214cdf5ab94c574a924bad00c74b88daab4a5cb929493b1f1348f18004487eebb64857653e47452dfb473f787246c994d5468ba11045e02cff45b63022453f0c77452b8d6e450d572f
  | 5, 5 => 0x6a9c8c256a8ec54b6a3baa7d6a347bef69f5fb4269e4401e695ebef6693a7724693667186919795f690bfbfd689423156870b08a6859bd1167d2dc7a67d0810f67866a81674d6abe66df0a886687e86d66518f8a663d428a6633583765fc837265f5da5965952176656f9d4b64ffa20a64fb732d64f4b2b364c76b4464a9c26c63fcf92063f24d2863ccf74062810a8562218e9a61d1944561b9ffc4613a11506139c967612f5549611b967e61067edc60f17c9160b65e21608467756065166d5fa2308e5f875ddb5ee595dd5ee3eabe5ee0283e5e99c7e45e4918565e29f9a15de3fa715dbfee875d0000765cc01baa5cb3c8f05c4354be5bf5375f5b9cce25
  | 5, 6 => 0x810ff34e8077047c80768e00804927897f60e1227f3dd4677eea339e7e7811e87e6d46417da396b97d62a5ef7d153e657cc307c87c39290d7b9324b27b54dbe77af015937acc2d6c7a70c27a7a1d256d7a0d6f917a01d7907965f31a790d160277413b20771d8ddc769e526a767d565c75ff9dd875af85bb759b09b77582119b747b96377440e105743b99b373fd2f3a73d9ce3973814f2a724a732a71af530f717e7e41717e47d7714da7ef70f480b0706db5c7704bb55b702b3905700921a66fe58a746f3c86bd6f189f686eaef8f46e8e8f786df5ee636daa65f66d1f68976ce3ed066cd4e9f16c7125966c076b236b7703546b71cd056b69baf56af7ddda
  | 5, 7 => 0x903cf7eb8fb980248f9939c48f1d536b8eddd0418ec16b4a8ec108a98ebf36568e1a65938e04d54c8ddc03748dc91ff58dba9f088db9fe048da5b6b48d7ce2ee8d5fdf288ccf27008c7e94548c5f61dd8c5e422f8c4383098bfabd688b4db8708b2f3d6c8b2773418aab0fda8a4db8758a3f931b8a25571a89f9772089bf7a8d8993d63b892172de88f16796885a6c8a884bba178816dbe9876e11e1875bd394873d3eef872c5c12872bbce6871a2c0c8718cf4286ad289f8639c9c285d0a6bc85aad246855a126f85516699852d780184cebf8b83dbdb0983992f09835b744e832152ae8310a93882c3507582c16a3782a2b7f181d82562815877e9814ef663
  | 5, 8 => 0xa714db17a6b78856a6a4b0cda63413f3a60a7dfaa5e78cb7a5d37221a594d06ba58a3a63a528774ea438fb6ea3ea549ca39dda34a37d8a44a36e5430a21e2996a209f2d0a1fdc794a1eb4d3ba1d87683a18c6598a182f306a119d1d6a006731d9f977b109f64907a9f5021e69f27deca9e7cc2469e5f4d539de641829d8a0b6d9d81ad619d1401ec9d0e03609c2784af9ba160fb9b2248f09aa9350b9a423a049a2ca16299d3b9069850c02a97dff6e497dd07ea9754484097291ae29702a6ef96fe212695238d09950e8ea694bb8d9b9478c7b2946b9f09944dade393f5773093e3207893505e9f92f77a66928bbb4c924c8fb1923c224b91e4e7d59050fb33
  | 5, 9 => 0xbae70a06bad227abbaad811ab9f18fceb9c60214b965adb5b8921290b82e0c81b8239b95b7e37354b7c95239b79db26bb6daa345b6777a72b5eb78f6b5afc39fb57e60a3b4d226c9b4c3f49db4b5caaab4b21a07b430cf7db3b5a7efb3abf7b4b379bf82b3590040b2cf75d1b2ac626fb29a3f51b1a5822fb0e8137fb0d65fd4aff9ddf1aff1dfbbafe886d5afd7ebd1af721cfdaf24cecbae93cc49ae83f66aadb74a66adb68948ad8fbeeaad141babacf689d3ac6e5216ac44ab10ac3698deab877817ab6725b9aaf586e1aa863be7a9db37e9a9ab96cfa95b0dfea9565466a9501372a946dd49a8f41bfca8e9e1aba8e64f82a83d5d5da7d10e74a74fe571
  | 5, 10 => 0xcf821e7ccf5df403cf27341dcee5c82acdcb58b9cdaf5143cd553802cc8e6c9dcb3b3d7eca9cc957ca4c6864ca3be223ca044b38c9bb12d4c9b04ad2c9429eb5c91250e0c90d26bec8a03010c8840629c79757e9c755da2dc6fe87b4c6fc848cc6db248cc670f81ac66d06d5c64705fbc5ca9830c5a9556dc5731511c51a79acc45cce8cc3fb1c80c3ab7748c39a2191c38804a5c31e4772c31b3896c3125f9ac2f0b5fbc2676b70c24bd03dc22af88fc1ba5cb0c1493c7bc1341e0cc12e1ac6c08f1e73c0806b8abfa9ef97bf8377dfbf3d9745bf363a07bf33c7bebef45419be670581bde3653fbbf26162bbc38be9bbbfd7bebb19e661bb03a461bae89265
  | 5, 11 => 0xdce3d2bddcb55299dcb229b5dc754c13dc61eac6dc3dc114dc28e518dc1f5cffdc187dc0dbdd6c75dbc6caabdb929b5edb196569daba3818dab6197bda542811da44f946d9edd72bd9d540ecd9c246f8d9c03f23d9bbef07d96d212bd9507a00d94b6231d8efdd18d8da9bd1d87f34aad867dfb3d7fd5456d7f455f6d781d060d6ec618dd6d9f352d6c634e9d67b918fd6782c3ed672dc62d5ed2edfd5877d58d555a4ffd53c2c72d4c0d113d48e6400d485bfc8d477b03bd4725825d470b772d41d3c88d3e44f30d3a93de5d337549ed31ae860d2ed4c99d2c1bedfd2604595d21e9024d1f9e747d13cf810d0e05a17d0b7c445d0a5ca21d09ca949cfd0ab00
  | 5, 12 => 0xf028f686f0155568ef9f17cbef96f475ef8cdd29ef45116eeedb05abeec1c836ee2b7631ed8a20cbed736d06ec3296d3ebaf5556ea765510e9eb9cc5e9b75beae9b5096fe979f824e8f13077e86ddd20e839ac65e836ec6de7f51853e7e184f5e7d0f6c0e78949eee776f156e76d3f9ee76a1b89e75ff199e6d7a277e6c4d129e650f4cde5ea1284e5ca08e9e590e1a5e577f5efe4ac0f66e3f36e87e2fd6090e2ea480be2e6120ee289e0e9e23d2a51e158b2bce14d4bb2e103edeae0bd1375e09314b4e077233de02cb91ce01f44a9dfd6e157df8f7affdf845615df7fbf3cdf1358f4dee09631ddf9f082ddef7f05ddb89dd5dd26f088dd26946cdd13b871
  | 5, 13 => 0xffc08df4ff1ce004feddf961fea3ae6dfe9f063dfe496451fe4593e9fe441fa4fe2c0afafdb3a733fd5a042dfd07c709fcfaaa37fcf6c787fccbe6d1fca332e8fc5e53e5fc040a89fbcde9b0fb884944fb490a36f9b5f356f99c5cd2f8955e95f80a16fef79db318f6476c89f5bade97f582d53ef56cb69bf560353ef530ffdcf5137d05f4c8b0a2f4751047f3dd1322f36fc72ff321e128f2c797ccf2b9c5bcf1483e95f129425ff112608ef0b58975f086d3ba
  | 6, 0 => 0x1e9e8b601e3884141df565bf1de8e6291db034b41d9fed111c82243c1c6792ed1be875f31ae9fbe61a19563919c39a471969c6bf192df72f18a1db0a181bbe8b181b10ba17fa59e217e5a7ad14f616c01441f30a134291ff12d1616712ab902c122c61ce11d7ef0c1167fde2112f8fd310fafe6d10f7dc19108dfb00107ba8270f94cf780f2c55f30f1eaa330e5612920e3e819b0e3bb11e0d4692c40c97034a0bb8d4ac0b94bbcc09bb9c91093fb63808a6ca0808a2b30807a7523607a03b54076b11d407051b390669c7f3062fee98060966700535d86f05287e49050e95af04fa3f9504948dc6047075af040aaf0b02da4195022ab21b011ce9dd0104b42a
  | 6, 1 => 0x3aab765a3a48771439feb9dd39f3a38d394afc1538f3a25e3817207b3773f1c037411565372bc1713715394a3710c81936f63146368ed393362ad72d35bd9f70356f194a34d65942347da6f434727d5a335e311832384d2c32274d5e31f34f68314fc4ae30d3a0192ffa18c82fea10782fd910aa2f47ade82f3a80fe2f2981302d7eac952d2c84582d1ad0ad2cf8feae2ce07b6c2c53e9502c3e4eca2b86dbb52b445d062b1a71c82ad6f0d42a1155c52a0db01d2987b4df28ebeb2e28eb57d4286b81072846179727e1837626875ac4262222c525f6380d25cfafe5235e285c23570c8422e4340222706454226a089221aaea81212acd6b1f1b63b01ebfdf40
  | 6, 2 => 0x56f375e3569f04a5562b742b55b192045588cf8355819afd5569c50c54d9400954d5f21854ac4da0542a3bbc53fcbe2653d6f88b52b51916526a0ed9524ce47a50e906c750ca51385051ca7b503e5a8f500349444f4757f84f1bca3e4ec38c944e7affd94e6ad6154e4076434de7daba4dd6daec4d2663bc4cb93dc44c4ce16a4c1a32c54ad0233e48c49fca47eea87b47a969a6475821f2472755b34726c68146a682ea45dc9cc345d333c3440eaeaa43d2ad9f43a6d4754342f88d428371aa420f0909419812a041506a694080d9014073c63d404b4f0b400f99b43f15a0bf3ea5db9c3dfecd893cbda9823c2ecbf23c2404613bd67d603bb090d53b01015b
  | 6, 3 => 0x71c9f19e711aed51710d7dbf70b28612700210b16fd7b06b6f7e33746f3ec59c6eddc44e6eb654ff6d4a1e206ccb44936c7da07b6bb0f7636b30ded56a7d07df6a715ab46a145e3369e42c2a69cd786569bc789768bd765a689284f5684b836e68296a2066e6e0b7667b89e2665adee265f271736515ef9064a44d2c644a03d0643b9054642a908663e14d5a63b6134d632c349262e7a50562ab002c61e32118606dc5226058fe9f5f2eb8e45e9c81a65e62eee85e3446a55dd26f2e5d915def5ced20135ce07c305c8e153c5c30ecb65b9cce255b33ec8a5b2ea5385b0453ff59ae5b17595b54d658432c1b5840b37457d70c37572124a8571024da56fa8a54
  | 6, 4 => 0x88b602fc887ad221880cdd5b87f2197e87e929f886be29fa86ad2a2c8642a48d861aea4f857dba2b855258d885452eeb84ecbc9f8474b8e68417906084010ee5831a90348205b9898197e50a80a8159a8079e38580706180802fa17b801d33407fb5b9ae7f999b0d7ed4e65c7ed302697e42dcf37e1c26677df369a47d8fa9547d81b73d7d5a099b7ce4fdea7cc86c177cbfe3b37c9940f27c1a99537c10df667be361d07bd2cc687b8918747ae81f467ae6a9cf7ade46727a9db96a7a9a6980799754a6797ec6d17938d303792f2dd0792cbc2679219e4b7709776675dd035174cf0ef974adaa8d74ad0989749fe16e7498c239738699c57206e92771d40ccc
  | 6, 5 => 0xa0e4e6c3a08568daa071eff09fb9e6c59f8690e69ece87bb9e764cb49e3cdf929e14e9459dcdaeca9d9312259d3df7939d2053109cbccecf9c55ff2b9bd16fc59b23db0299aa55e799920917998d4ad698e7d050983a4e789815743097bbf10996caf75696c4171a96bd3c9896b01d93967c7dc5962fc58c95e0bab5949d0f8493d0d583939f2c7b92685ce5921d5b1691b41c0f91a31c419159d2b39131fc0c903a8f20900dafa98fe727818f5a32308ec419f98e07e69c8de2f4e38daa93db8d5fdf288c87dbf08c1b82d38b07e54c8b047cde8ad151f68ac5ae698a9640ab8a1e78cc89da4f5f89aec1a5896e52108932db4c88fe3f1588fdcd7c88fcfe55
  | 6, 6 => 0xbb6563aabb4ec7deb9fbaafcb978afd0b96eb89eb946b0c0b9214571b7389c5db733b028b6f891beb6ad90bab665c3cfb642aa2fb631aa61b61c0fdbb58c0903b579a136b4e7f90db4d226c9b4aca29eb3e6c7bfb27c8940b18fd4dcb0f756bdb0f104edafc69e06af6d3b04ae8a636eadce3011ace62858ac6009baac0d8531abb4de8eabb174f4aa9e82cdaa9e3d6baa1152f7a9d6f457a977ccaaa95a76f5a8dd5ffca8272991a8164525a8015856a7ff6354a7e25c62a7dd1587a78229f8a68ea7f8a6768364a5c80871a51878f7a5060abca4d670c4a4a443a8a4772391a3dad1bda3cec7a3a34690bea2ccae43a16357d6a11b53dfa113f32aa0edd649
  | 6, 7 => 0xda19884dd7ba5b6cd70860edd6696165d65c4ea1d5e8b0c0d5dc8df9d5b4d3bbd4e12b77d4b61d38d4326c8ad3c166f5d35bf486d2a260dbd2426d8bd125dd45d0d320f9d0864071cf338479ce84e14cce604b23ce5d270ecde3b5d8cdb5173bcd729080cd20b99ecc6b0174cc582264cc5243b8cbecca1acbb56b4dcb17fcf8caa2e108ca91e13ac951cb5cc949fb80c84bbe41c7dbd7ccc7b01efac7a39d12c616e36bc5d3a1b6c4e28a8ac460b4e4c43ca2d5c4085a6cc406c3f6c3ef2980c3c5d2b3c3a85e1ec3789f06c2092a8cc0aefa8cc08aad42bfa294b3bf8029eebf7fb406bf33c7bebe54096bbe516afbbe503e6bbcdbcde2bcca846ebc48d77f
  | 6, 8 => 0xf4121eaef2ab5983f2689602f209911af0d5a196f0c4a1c8f0bff859f0bfdfc6f0b1659ff08d8e10f041a013efb9afc6ef7ab8b6ef651e30ef46aafaef377e91eec8be8bee546ff9edf3b601ed679836eccd7a93ec9c2465eb8f2b5eeb813c55eb1a9bc8eafc68dfe9b112a9e9a409a1e947174ee8617682e7a2aca4e6fc7586e647d5f5e626714ce60feb89e5d104e6e57384bee56c185ee53c6fd6e4e3c646e4d893eee4b12818e4ad092ce456debce3682fc8e33915e7e2e50af0e23c15bbe15f537ae0b8aba2df9ead91df17f2adde53d5edddfe709ddcadea1cdc5fc220dc240b61dc1bb3cddbe1693adbbbbc27db04e757da6c42bfda631f59da286b4a
  | 6, 9 => 0xff6a265dff2ee50eff0d80a2ff0630d8fe8220e7fe133e84fdaefc54fcd3eee4fca332e8fbe41aaffafd9058fac56575f9c6bf25f9b4686df7994cc0f78b3857f6b5bc52f6a34e17f651e06af56ba847f4ee9b60
  | 7, 0 => 0x58bcfd23575ef2b656713ef95615416255a96084556cf3eb55119db153a9d1955223ea5a516466394f85907a4f1c75a54e9c78ea4a026ac849dab08a4621c46943e02b98435961484323f83b404e605b3eca17bc3ca49d893c5cd0913bcc4b8e356e0b5e33ac494932761b3a31c32ec32ee1b4002a36041224f1d90e22c988e521f40ce01ec41a3a1d47e1a81d1de2b21c13f2241c02f2561b70b2791b6588df16ed244d163ab96d14ef6337141f8fdd140ddc3213ec0a33123ac61411c9fc59107ac0640ed48efb0e7766750d7a66490a5133e10a4a180909d73f87071fb9c80670b57b064337e50557d8db052b8f9904338c780355f04502e9db2401dd076b
  | 7, 1 => 0xb4712bdab4659c05b413c523b3f4538ab34b2de9b2a876d2ae96a897ad70d8e4ad440a17ac272790abd45145ab2fae5aaa6baa8ba8fc3611a8985a29a77db8c7a54349f0a4ae5f18a039bc459deb9d439a1c14dc97e410729353153f8f0950aa8ef463db8c0b847c8bf916418b974f2d8ac1d32889bfb9c8888801688507f4ca84135e9583490ab0809d616c7f2d59fd7f087fb57db0481d7b901b097ac3e1087a923800764d3db5760e73cc711184516f10fe2d6ee525036bbf298f6bb216cb6b0a9be568f8c50e679b211f6722ad0067103ec564894ca36482b4d9644d152063d8096f63b2ef38618d7505608a602b6014a9d05d319ff65b92ecf35a18a3d9
  | 7, 2 => 0xfeffb783feaa4057fb7112acfb34fe8ffa359d84f9db42bef99e9bb1f83d6d2ff687dafdf38a0ecfef042341ed477b1aebed4b1ae5f93c5de3963e6de1f09bdde16ffaefdf4ab4fcdd44ebefdb3264edd8fc9c9fd7b2eb4bd62a8a16d35495b3d10658ffd056c985d03a22d3cf548207cdef810bcc669043cbd6d1cbcbcb9f73cbb0407ecac4e174ca5b3b4dca2c216cc9d81675c7abb727c2d474bfc11b76cfbedd7d09bead66f1bb4c0037bb25780fbab4727ab7c62c7eb7794bf6
  | 8, 0 => 0xf92dd199f56a71faee12c54de5f2c308df3078b4d8af2972d43a869fba47a138b749d50aa5d0888e9437159c8f8b65ae829d43445d017f513e51fe3b3d084ce7358f846f2f71dd06196926bf043aed2d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f5f0f0f0f5eeeeeeeeeeeeeeeef1f1f1d1d1d1d1d1f0f0f0d0c0c0c0c0f1f1f1f1f1f1f1f1eeeeeeccccccccccf0f0f0c0d0d0d0c01111111111111111
  | 0, 1 => 0xf0f0f0c0c0c0c0c0eeeeee00eeeeee00f0f0f0f0f0f0f0f00000005500000055f0f0f0c0f0f0f0c0eeeeeeeecccccceef0f0f0d0d0d0d0d00f0f0f0a0f0f0f0a
  | 0, 2 => 0x3333333333333333ffffffaaffffffaaecececccccccccccaaaaaa00aaaaaa0055555555555555550f0f0f0f0f0f0f0feeeeeecceeeeeeccaaaaaaaaaaaaaaaa
  | 0, 3 => 0xffffffccffffffcceeeeeeeececececeaaaaaaaa00000022ffffff5555555555e0e0e0e0e0e0e0e0ccccccccccccccccf0f0f000f0f0f000aaaaaaaa000000aa
  | 0, 4 => 0xf0f0f0f0c0c0c0c0f0f0f050c0c0c040ffffffeeffffffeeeeeeeeeeccccccccffffff0000000000e0e0e0eee0e0e0eeffffffcccccccccc0f0f0f000f0f0f00
  | 0, 5 => 0xddddddddddddddddaaaaaaaa0000000af0f0f055f0f0f055aaaaaaaa00000000eeeeeeee000000eeffffffcccfcfcfcc0f0f0f0f3f3f3f3faaaaaa0000000000
  | 0, 6 => 0x55555555ffffff55ffffffddccccccccfafafafaeaeaeaeaf0f0f000d0d0d0001111113311111133ffffccccffffccccff55ff55ff55ff55e0e0e0e0c0c0c0c0
  | 0, 7 => 0xaaaaaaaa0a0a0a0afafafafafafafafaffffffdddddddddd0000003333333333e0e0e0c0c0c0c0c0ffffff00ffffff00000000aa000000aaf0f0f0a0f0f0f0a0
  | 0, 8 => 0xaaaaaa8888888888f1f1f111f1f1f111ffffff55ffffff55fcfcfcccccccccccffffff1111111111f0f0f0fff0f0f0ffffffffccddddddcceeeeeecccecececc
  | 0, 9 => 0x505050fa505050faffffffff00000000ffffffcc55555544ffffffff000000aaaaaaaa5500000055eeeeeeee000000000000003300000033000000ff000000ff
  | 0, 10 => 0xffffff00eeeeee00f0f0f0f0c0c0c0f0ccccccffccccccfff5f5f5f555555555ffffffffddddddddffffff11ffffff11e0e0e000e0e0e00000000000ffffffcc
  | 0, 11 => 0xf0000000f0ffffff000f0f0f00fafafa00fafafa00ffffffffcccccccce0e0e0c0e0e0e0c0f5f5f55555555555000000fa000000faffffff00dddddd00
  | 0, 12 => 0xffffffff000000fffafafa00eaeaea00ffff5555ffff5555ffccffccffccffccffffffcc000000000f0f0fff0f0f0ffff0f0f000c0c0c000000000ff333333ff
  | 0, 13 => 0xaaaaaa55aaaaaa55ff00ff00ff00ff00555555aa555555aaaaaaaaaa88888888000000ffaaaaaafff0f0f0f000000000ffffffff00000055ffffffff05050505
  | 0, 14 => 0xaaaaaa000a0a0a00eeeeee00cccccc00ffffffcc0f0f0f0cf5f5f50055555500f0f0f0c000000000ffffffff55555555f0f0f0f3f0f0f0f3ffffff0011111100
  | 0, 15 => 0xaaaaaa00888888000f0f0faa0f0f0faaf0f0f0f0d0d0d0d0a0a0a0aa000000aaf0f0f010f0f0f01000000000ffffff00fafafaf0fafafaf0ffffffff55555500
  | 1, 0 => 0xf0f0f00000000000f0f0f00ff0f0f00fffffff0003030300ffffffff00000033ffffffff0000000fffffff0055555500555555005555550000000000ffffffaa
  | 1, 1 => 0xfffffff0fffffff0f0f0f050f0f0f050000000fff0f0f0ffa5a5a5a5a5a5a5a500000000ffffffff0f0f0f0c0f0f0f0cccccccccffffffccf0f0f0ffc0c0c0cc
  | 1, 2 => 0xffffffff11111111ffff0000ffff0000aaaaaaaa02020202ffffff5500000000555555ff555555ff55555555f5f5f5f5ffffff0505050505ffffff0005050500
  | 1, 3 => 0x11111133333333330e0e0e0e0e0e0e0eeeeeeeee0e0e0e0effffff05ffffff05ffffff000a0a0a00ffffff1100000000cccccceecccccceef1f1f100f1f1f100
  | 1, 4 => 0xffddffddffddffddffffffaa00000000cececececececece00000000333333331111111133333333ffffff00aaaaaa00ffffff5500000055ffffff0f0000000f
  | 1, 5 => 0xffffff55cccccc44aaaaaaaa888888aaf0f0f0faf0f0f0faaaaaaaff000000ff0f0f0faf0f0f0fafffffff00cccccc00fcfcfc00cccccc00000000ee000000ee
  | 1, 6 => 0xfcfcfcfccccccccceeeeeecc00000000a0a0a0000000000000000000aaaaaaaac4c4c4c4c4c4c4c4afafaf05afafaf05eeeeee00000000000f0f0f3f0f0f0f3f
  | 1, 7 => 0xffffff0affffff0aaaaaaa88aaaaaa88ffffffffaaaaaaaaffffffff50505050ffffffff0f0f0f0faaaaaafaaaaaaafaf0f0f0f0e0e0e0e0ffffffffffffffcc
  | 1, 8 => 0x505050505050505ffffffff0f0f0f00f0f0f0f0f0f0f000111111ff111111fffffffffcfffffffcffff1111ffff1111ffffffffffffff00f5f5f555f5f5f555
  | 1, 9 => 0xfffffff0ffffffc0fafafafa00000000fcfcfcccfcfcfcccf0f0f0f050505050ffffffcceeeeeeccffffffff0a0a0a0a00000000eeeeeeeea0a0a0a0a0a0a0a0
  | 1, 10 => 0xfcfcfcfc00000000afafafaaafafafaaffffffff555555fffffffffafffffffaf5f5f500f5f5f500ff11ff11ff11ff11fff0ff50fff0ff50fcfcfc00fcfcfc00
  | 1, 11 => 0xfffffff000000000ffffffffccccccffffffffffeeeeeeeef0f0f0f0f0f0f0c000000000fffffff0e0e0e0e000000000fcfcfcfcfcfcfcfcffffffee00000000
  | 1, 12 => 0xf0f0f0ff000000ff050505ff050505fff5f5f5f5f5f5f5f50000000033333300ff05ff05ff05ff05fefefeccfefefeccaaaaaaa0aaaaaaa000000000fafafafa
  | 1, 13 => 0xaaaaaaffaaaaaaff000000005555555550505050505050500a0a0a0a0a0a0a0afafafaaafafafaaa00000000f0f0f0f0aaaaaaff000000000303030333333333
  | 1, 14 => 0xffff0505ffff0505ffffffff000000f0ffffff50ffffff50ffffffff0303030300000000aaaaaa00fefefe00fefefe00fefefefe00000000a8a8a8a888888888
  | 1, 15 => 0x1f1f1f1f1f1f1f1f00000000fcfcfcfca0a0a0a000000000a0a0a0aaa0a0a0aafffffff0ccccccc0fffffffffcfcfcfcfafafa0000000000ffffffffffffffaa
  | 2, 0 => 0xccccccccfcfcfcfc5555555577777777f5f5f5f500000000aaaaaaaaffffffaaffffffaacccccc88fefefefefefefefeffffff00fafafa00fafafafac8c8c8c8
  | 2, 1 => 0xf0000000f0000000022222222f0f0f0f0000000f0f0f0f0ff00000000fafafac8fafafac8fffff050fffff050f0f0f0e0f0f0f0e0a0a0a000a0a0a000
  | 2, 2 => 0xff00ff00ff55ff55fffffffff0f0f0f0ffff0000ffffaaaafffffffffafafafaf050f050f050f050ffffff00ffffffaafffffffc00000000cccccccceeeeeeee
  | 2, 3 => 0xffffffffaaaaaa00ff00ff00ffaaffaaffffffa0ffffffa0aaaaaaaaaaaaaa00ff0aff0aff0aff0affff0a0affff0a0afffffffffffffff000000000000000ff
  | 2, 4 => 0xa8a8a8a8a8a8a8a8f0f05050f0f05050ffff5050ffff5050ff50ff50ff50ff500303030303030303ecececececececec
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x160a2048008040820380880a0620280080800201808802002
  | 3, 0, 0 => 0x1282c4862311068c420610183c0c1330c8082661905068c3e0d0f1864341d30e06c346190c05cc2c0d0a983c0c1430104c2460f08840c1e06071834040c3
  | 3, 0, 1 => 0xc8905e60007800834280418581e06300868266190d0b8c162409982c34183168685861915868c540d03183c2000308840526070d0a0c4e1109989834133
  | 3, 0, 2 => 0x10864006040d04cc421b0018c0343930b02c4861f0f048c4200091858700230c8686e61f06828c6c0d0018d44e1131a0bc34627080ccc2c270898c862303
  | 3, 0, 3 => 0x2186c3462121018c820d00183c0c0031080c0c6401f848c7c270898a80c1231e8340060d000f0c0c3b0a182c341d31080c006111d840c0c0e1d98e81e003
  | 3, 0, 4 => 0x1a1a2598941e06320040246030d0a0c8c4a0d18341449307818906340d04cc1a4700184460103208340c6460d0b0c8a300d191032003
  | 4, 0, 0 => 0x2a0643410429864341041d034342e406828344841d1103206429034941a427094a21a40f8581a24405868205041d01c342c427034344f4270682808412864342c4268343410426064341040f82c48104
  | 4, 0, 1 => 0x10834aa1042e0342213427058b61a4000841a00318068201442d0643410406868585942c034341342b89c3410427114361a42711834104108581a06421834341041288c361a42b15434104190c41a244
  | 4, 0, 2 => 0x3309c34104329901a244270bc34624318682612427068006241d1843413406868266040f834341d406868305f41d034482f4068687e4842f0340c1a40d060244842b068204842e89c341040786820484
  | 4, 0, 3 => 0x686434184191b81a1e427034346d4118402e2040b064346c41d0343437406868266b435064261743486434104068ac344842e068266241d0340c4743406434104338642017412864941a42289c34104
  | 4, 0, 4 => 0x31864341340689034394068b02e3940680820484059cc341343906826624119c434104191b8601341d0347e1742714434134319c4341040b034344741d0685808438034341040f834343f427034346f4
  | 4, 0, 5 => 0xf834041043c834041043c064341340d0fcee1240d040524840f8f81a244108341c1041386826484119083413407868201440f834ec1042c03434104069d8341343a868201243a034341341186c34134
  | 4, 0, 6 => 0xc8682080406868206b40b034347f411818342040d0b02439427068207e42e09c221042e034203341d1f45e1a41d034347c4271ec34004108e81a0042e0581a1140c928341340c8402e7a4338640c1a4
  | 4, 0, 7 => 0x4202c3410439068206243502c34134068a0261740009c221034186434104068686e484329b8601a4118e034134068081c1042f0402e12441034341043382c341040e0343481410868202040786820134
  | 4, 0, 8 => 0x31868208a41184c2e124350645e1a435064340041180c341040ca243410422834481a42283458174440682048406890204940ca1c261743a034341040f89020124108340c00427218341044283434104
  | 4, 0, 9 => 0x6868500c4478841a0640c818347a40d04028294272382617406868208d42711834004270e8348c40c84c2e8b415034341040b08c361a42183434004298645e1a40b0340414411868208a41386828134
  | 4, 0, 10 => 0x6868f84844a0342617406890221040f8644810413868209340003c3413341034261740d0a0261240c890341341d034341840c8b0261741d0343492448834341042f0343413448034341040b034ec1a4
  | 4, 0, 11 => 0x2700c1c1a41d03c0c104118642617406a64342c42726034004271180c1a422868581241282c342c4218340c1a40c868205044b864341044b1901a1e41d034349540d0fc244842f018341241d0343c1a4
  | 4, 0, 12 => 0x108340c4840e034261740b03c341044e034342c438034340044d868201241b03434134270b4341040c868580c42700c3414427068266244d034340040d040ee1242e0f81a114068683a4941d0c034134
  | 4, 0, 13 => 0xc8682018422864342c44a068261241d0fc2e12406840289f427068289e41086826124272600c1a441068261241d09c221040f8687e124191b83c1240c8685013427038349e439064261741d0353a1a4
  | 4, 0, 14 => 0xb09c341440ca1c5e1a40c86826a4405868268b441034201740ca1c340040f83420a345109c341041287c1a244380340c1a4069543418450834341042c0345e1a450034341044b0c4601a40686850004
  | 4, 0, 15 => 0x4106434134118bc34124010ec2014453064341342729428124058685813411868001240d0fc281240e068261241a89c341441f03404144000e81e063128841a0640684420a4433864341342e04420124
  | 4, 1, 0 => 0xc8685800454834341341083422104108340c0e41d03c341344a064341342709c221040c8bc348b410864341342706c34a840b064481a41181c341040b064581740c868008b411868262044b29c1a244
  | 4, 1, 1 => 0x27144340042e2383413406868263c4108340c144410345e1a41d1f43413439064201740686858a8430868201340c8bc342c40e034201741182c341341d00c342c455068261243182c341341190820174
  | 4, 1, 2 => 0x6869583941d068589e43902c341341d0343017411864340040e064341340689c221041186c34004270e8441a44106820124270645e00400064341832e064221042706826ab40f834341840b0e8601a4
  | 4, 1, 3 => 0x1d034341d4550643413457834341340c868267a4068440410406818040e43a83434104410340c1a420834341340f834481341180c340040104028124108e80c124118645e1a41d03434ae41d2b4342c4
  | 4, 1, 4 => 0x118345e0040e06820124220643413455034221042701c3414406818041441d868201441d034141a42683434134270640c2f4390645e1a42703434b2406ac434004108340c1342e184341342706826b04
  | 4, 1, 5 => 0x1d0687e2042f068261242a064341341180c0c1a429864341340692834a842706c3439427148361a411868200840d040248d41d00c941a4420643410415068201242704c2e6240c928340042716c34134
  | 4, 1, 6 => 0xb02c342c429034342c4109083410427065661342d06434134390640c1a44b8643400418068204841f09c341441d068301240e0340c1a4108e8320641d06924124108e80c1b4119080c1a40018434133
  | 4, 1, 7 => 0x5b834221040e064341040c868d81341d0340c3c413868203940b0e0342842f0342017410834200045b864341344b1903c1241d078341240b0356c1a40b03434b540c86826b441d128349e41d06826294
  | 4, 1, 8 => 0x1d274341242e044b6104068695c4845686858484068602e48420834341044b8640c1a41d034561a42289c34134138442014427088344840b184341040695434ae43902c34104
  | 5, 0, 0 => 0x2e0e84e1a09a800460d0985d09c0d0a04c2ea0d03128341450689c34100a28e81a100b9e952c311386820a671d0340c1a55b83434102429382c190805d44a1f0686858a00108340c104108e834100928e832060d22d4f03a0686826a190d040268b5
  | 5, 0, 1 => 0xc868202c09aaf0740d0d04d4460d0306826abb06868201451d018361a16283434103612141a0e5886820a4e0686974485270e972060d2994dc0d120695704e0c86820a4e0686830485329b81a2c0baa3c460d0d04d4b8450686820a3a0692834135
  | 5, 0, 2 => 0x27300321a09a938322f0d0414005e0d0402484e068682649510834341009a9397e0d0d04149c3a0186820a963203420a352707c3413092a081a1a0804d49c190d04000a3a0686820a352706434105f2af474270d041474190306858aa61d0340c1a5
  | 5, 0, 3 => 0x1d018941a092a594e0d0d0b149cc30c86820a3a0686820805270f81a1a49a93874062886949c112d86820a0d01068201451d0643410522939846e0d86941a1a0992116a1f3502c3410527034341054299c1a100b9215823a1386820a4e0c86826485
  | 5, 0, 4 => 0x11864341009a800741a080a51063a0686820a4e21068264850f83434105a283434100a1e9474230306c34a4e1d314341352703434106229382c3a0d8695824e0c81834a4e0684126175270e8341045280074270d04d0ce0d0d06090a4e1d04c2e125
  | 5, 0, 5 => 0x650e81a1a082858460d0805d49c3a0d0413ca3a0686820c95000650e1a09a1381a1a001214746a0c86826ac237034342c5270e834c863a834d40e0d04149c550d04024a5c0c86820135630e834100928e84619030695540d0d04028a0d0d0b026485
  | 5, 0, 6 => 0x5d8e81a060d29383e710d04149c5d0d04190a3a670340c1a54b0c41a4a0d29399a190d04d4004506868588211d064341052703434140629381a2f0d1214740d6606826a96370347e1751d03420175a293874ad0d0414b83a0d04040a4e6583434105
  | 5, 0, 7 => 0x11834341324283434ac081214ca6e0d0b024a3a069a8340051d035121a0828e9541a08049400230d04c2484e0d0502612539064341009a8f81a1a0a0a14741a08048f4a4e68034341351183434100028e87c0d0d1b1474a90686820acf1d09c34105
  | 5, 0, 8 => 0x270f81a0e0d29381a110d04d586230686820a161d09c3410500064341345a0e81a6a1786949c966906c34a1f06868268b52e03434132428e81a065886941a100a0a02eac33183434105273441a1a09a8009c0b0d04d09c1f0c86826a3a0686858395
  | 5, 0, 9 => 0x1d35c1a1a09a970743e0d32149c3a0d35824a670d040244851d034261745ab54740d0d04149c3a0c84c2ea3a0c818941a5298e81a2f0d29c8740d0d041474062506c34a4e6a064341052734c1a1a0828e81a1a080f140000108340c6002723834134
  | 5, 0, 10 => 0x4b3481a1a1629c9040d0d04d49c3e0686828a000c868581340b0650e1a082b603e0d0d04149c3a5284024a16069a83414555034341009a9e0740d0d04143e0d0d0b026a3a0d0407e1251d0340c1a3d297074b90d04149c160c81834a3a1a89c34105
  | 5, 0, 11 => 0x1d034481a09a8009c19178690740d1604c2ea0010834341341d03434106da938ba0d0d04d4740d0336834a0d2a868208b527364321a09a9384a0d0d2f956e0d0d04028a00410343413427068209309299c1a1a0817d4004e0c868008720686826485
  | 5, 0, 12 => 0x60970321a082938a40d0d0414741a0804968a3a0686820e054b1b8fa2f0d2938361a0812142c230d04024a6706818344850f8e81a24082801280d0d04d1be3a0686826ade1d034341054b1901a2409ab7474270d0414b83a6e06820a3e2e834342c5
  | 5, 0, 13 => 0x1d0343410282800b8190d04d12e3a0686820a00118643413427064341409a939c40d0d04149c190d041c2a4e06818349350b064341045a939440d0805d43e230686826ac237034941a527300321a082834aa1a080b149c160586820a1f3183434135
  | 5, 0, 14 => 0x1701a1108219c1a190d0414741a081b024a3a22064341051d08c1a130ba834d4100b92149c0b0d04092a161d034941a5270341c1a0029382c0d0a05d49c1f0d040c4ad41183434105108e81a06082a59c60d0d0b14646e068687ea3a5b86820125
  | 5, 0, 15 => 0x3907c1a1a09a834221a080a1474e50686858abb0d040244850008c1a1a0021381a1a0a0014b8aa0686826a3a0686820e45000701a1a09a13874100b9894ce0d0d04072a1f06a1c341051d0340c1a5a2858321a080b1434100a0a024a16118340c1a5
  | 5, 1, 0 => 0x272b434102428340c1a0a0a14e43a0684c2ea9618834481a542034341024aa58620d1605d4003a3086820800118345e1a41d034342c0628e8bc1a080494741a0984916a236c83434135001c8321a09a0842c0d0d0414460d2a86820a4e0706820125
  | 5, 1, 1 => 0x2e034341409a801540d0d04d0003a0d0fc2484e1d068001251d06434105a28e81a1a083a14b8160c86820a3a73834341054b3481a4a0d28581a1a1612142c230c86820a4e3c864341051d06858130929381a1a08399582aa0686820a630686820485
  | 5, 1, 2 => 0x2707c841a082939441a0804943e0b0d04116a3a0686820185228e81a1a162834342c240e549c3a0386820a3a5b86434105270e834131029388a0d0d20549c3a1786824a32370f81a2451d0650e1a09a9384a190d04141a1a7484090a3e6703434145
  | 5, 1, 3 => 0x1d08c34130929a83410091215761f0d04024a4e0b06828125270e03410242801040d0d04109c963706918a7206868204852707c3410452b60740d0306949ceb0c86826a0d0d04090ea52715c1a1a0829c9040d0d041474190d040d8a4e0686426175
  | 5, 1, 4 => 0x4b1b81a1a4928e8321a09a2d41a0e0d04116a00191b8601041d03434135229701a1a0824d49c160684434a3a0686820475270682812762938740b0d04d43e0b0d04058a4e0706c341052e0e83413092b781a550d04149c3a210402ea4e2e83434105
  | 5, 1, 5 => 0x27064341077288cf20d0d04149c1b0d04028a000680820144338e81a1a09a8e87c270d04149cd40686828a4e0686820335069283410242939440d030694b8270d04090a4e068682059500084740d03213874e50d3b549c3a4706826abb1d0402e125
  | 5, 1, 6 => 0x1288c1a1a0829c8741a09849474190d0b026aa61d03434135069a80c1a2428341c1a080b14740d0d041e0a4e03038a21a51298c1a1a0828002c190d0b112c310d0b024ade068682048527064341340a859540d0d04149c0d0d3bc72a1f0b034342c5
  | 5, 1, 7 => 0xf88c161a08293874060d18942c3a068b02ea4e0d040266251d034340045a8c8620d0d0b149c3a1386826a3a41034341354b1b81a1a4aa93874190d00143e630586820a3e069a8341454b1b81a1e0d29387c5d0d32149c8f0c8402ea4e1d06c34005
  | 5, 1, 8 => 0x4b1b8601a09a939e40d030694001c068682081f0686820ea5270e8061a002a50740d0d04d400270d0409080011908341041d0345e1a45a93820170912157a4e0c86826a4e1d0645e1a51d3c41a060d2884740d0d04d41a6a080502ea161d034481a5
  | 5, 1, 9 => 0x1d08c321a09a8e81a100bba94740d1786858a1606868288b5118341c1a082834d41a081254646e1204024a1f350682012560938321a09aaec34100a0494740d0d0b000a0039064341042707c701a08285846380d0414740d0d041e6a720f83434105
  | 5, 1, 10 => 0x270e81a2f00288c1a1a09a054003a068683085c1d03422105270f81a140baa58dc0d4e8694740d1386826a4e0c86820c751d1a82017092939ea0d0d04d5e83a0686820a4e5f86820125270e870100ba97074190d04d4e43a068402eab81d09c34105
  | 5, 1, 11 => 0x738343410242b38ba0d0d04149c0d2a86826a721d06434135270e8341004293832060d001474230686800af737034342c50e0e81a1a09aa3c460d0805d5ec0d0d04090a6532034342c55d8e81a1a09a8e99c0d0d04d41a06072c434a160686858145
  | 5, 1, 12 => 0x2ebe41a1a08283434100a3a949c250683834a4e068402e3954b1b87e1709293874420306943e0d0d040a0af82706434105650e834100929383e0d2a8414740d0d040c0a4e0681834a852707c34105828e8460d1786949c3a0181834a3a06868207f5
  | 5, 1, 13 => 0x27058321a09a9381a060d31142c230686828a6a0d040281255d8e80c1a092ae09c0b0d04149c820686826a0d0d040304852707d8a1a082858741a1604941a4a0706820ad70686820485270e034100a283420172422d4b8a20686820a4e0c8402e485
  | 5, 1, 14 => 0x338e81a1a08293874c50805d41a6a0886820a4e2283426175270941a1a0a2834d4060706949c0d0586826a4e0586820be51f034342c2428e9540d0d04d43e6a0c86820a3a06868267a5478e84e1a0829702c0d0d05149c710d04092afa1d09c34105
  | 5, 1, 15 => 0x1d1a832100ba9391e19030694b83a0d040c4a00270682662411834341063ab50740d0d0b141a240d04090a4e06a38341352e09c34100a2834202c0b92149c3a030693ca4e210402e4851d0340c1a64a938740d030bd4e43a068bc34afb1d03434105
  | 5, 2, 0 => 0x270f834140929382c380d0514460d0306800a4e03068244851d2081a1a082994dc270d04d5083a0686820a6706868264852e138321a09a834d4060d05149c16068697ca721d068201254b1901a1a1fa8e81a4a0d00149cc30586820adf0686820485
  | 5, 2, 1 => 0x390e81a060d28e81a020805152e3a0686800a3a0681834ea51183420172429387c0d08869400270d0402884e068645e1a5271481a1a00293820140b8494b84e0684420a3a2a034341352e834d41a0829381a190d0014a63a0686826a4e6683434135
  | 5, 2, 2 => 0x1d03434107f283434107e92149c1a0804892a3a069d834105001781a1a08207c7c0d0d0b14740d0d04d68ab82e06434105271141a1a76a858460d0d04d49c5b0d04028a3a350183412539138321a09a938740d5984d49c3a1c01834a4e1d03434fc5
  | 5, 2, 3 => 0x1d0f81a2c0ba8ea000d0d0415be1f0686820a32370687e12511834341040a9383e0b0d04d52c6e3e86826a3a5b834341354788c1a060d293874060d3fd5763a0d04040a5c06864341350d040244845a9382c1a0818952c6e0186858a4e0d04024395
  | 5, 2, 4 => 0x390e8321a082b18740d0d041434101604890a8f1083434105274081a0e0d2870740d0d04149caa0686826a4e2e83420175271143413092a58c83e068914740d0d1b026a0d0d040504852e0e8841a0828e84e1a081214743e0689034a4e8083434105
  | 5, 2, 5 => 0x270f8321a0a2a58dc1a1627949c251d06c34a971d0340c1a52710834102fa9381a0e0d04d41a060d12116a720686434135270640c1a242938ca6e0d8696063a0686820a4e0681834395271481a060d29380c1b0d1214000d0d060908df1d03420175
  | 5, 2, 6 => 0x5c2a81a1a0829382c190d0414b88f0c86820a4e1d3140c1a50018c1a1a09a00074300d04109c0d0d0518ea0d080502e8b5191b81a1051a8e81a1a821e949c19080502ea4e41034341051d01836da0d2939ca190d04d49d020686828a3e06868288b5
  | 5, 2, 7 => 0x27064341024a938161a0812149c060706824a1f0d040248b52e0682012242894740d0d0b14461a0804890a3e06868581451d1a832060d2930740d0d0414d4190d04026a4e22834201751d1a80c1b0d299c1a550d04141a060d0b090a4e2101834485
  | 5, 2, 8 => 0x1d03434101faa58620d0d1b14ca6e1386820a3a0805c248b50f8343410142938740d0d3594ce0d0d04090a790686820285273ac1a1a0a28e81a107e85d41a1a0812148a0d0d040928b50689034100a2938321a080e541a10160502ea4e0886820125
  | 5, 2, 9 => 0x4b1b8064a0d28594c190d041475050686826aa60686820485118340c1a2428e8a80d0d04141a1a080b092a4e21068203952e0e8701a08294c740d0d04149c450c86826a161d0e0342c527018341409287c34101604949c3a06a9420a4e1f06990485
  | 5, 2, 10 => 0x318581a1a082a58c824080494460d080502ea2106868204851d09034100929384a19030694b83e0686828a4e0f868202051d04058170929384e1a0812149c3e0c86826a4e2e86820125118f81a1a0a287c32870d04141a6a0d04c90abd1d034346c5
  | 5, 2, 11 => 0x2707e121a0829381a1a7e1214c60d0d04092a1f1186820125270581a1a842938ae0d0306943e630d04024a4e1d0402e2051d0650e100ba8e81b070d04152c6e0d24824a8f55034341051d03434108329c89c190d04149c3a0d04cc4a4e0c84026175
  | 5, 2, 12 => 0x6f8e81a060d293832110d04149c190303834a4e1d034341854b1b83c1a09287c321a0822d4b8190d04090a4e03038361a52e03434101ca9382c0d0d24d49c5d0681834a9637128349e511834341024aa58dc1a098a5434100a04916a4e1f03434be5
  | 5, 2, 13 => 0x2703426172428340c4a0d12149d0a0686826a4e06a64341050689c3410242800ce190d041046420686820a670f83434105270e8e21a0828e84e1a0805141a110d04116a4e2286820125068181c1a45a8e846100b84949c3a8106c34a4e1282c34105
  | 5, 2, 14 => 0xf864341016287d4c0d0d0415760d0d04090a7206864341052e0e98a1a082938741b0d04d49c060d86828a5c22834341356703434102429701a11080516180d0d04090a3a0c8402e8b52742c1a1a082a5862270d04d434101605024a4e0f8f834c85
  | 5, 2, 15 => 0x27394321a0829a0740d0d0414006a0c868268840f83434105191b81a2409a88c7c0d0d04d43e0d3986820a3a2f034341050684434101628340c0e0d0b143e0d3506826a0d03068288b5338e81a100ba970841a0812149c190306828a251d034941a5
  | 5, 3, 0 => 0x1d064481a082939380d0d04149c1f6e06820a5d06868208b51d064202c0ba938321a0803149c450681834aa61d034201751183420130ba8e81a1a084394ce3a0686830a3a81034342c50008c34101020361a1a0812144a230681834a4e1d0f990175
  | 5, 3, 1 => 0xf98c321a08283422b60d0414740d03069faa230d04028125000e81a1a1fa258dc9d0d04942c0d0d05050a4e1d1083413506818342c0a2800740f0d04103e0b3986820a161d034346c51d034d4130ba938322f0d04d4d23a0686820a3a0686858c75
  | 5, 3, 2 => 0x11834221a08288c1a060706941a1a0805148a4e0b0341c1a55503434102428001a1a160e501a6a2a86820a1f11864341052702c34100a2938321a0843d4ba0d0d04058abb1d068261251d018341245a8343410241e94740d0d06090a5c0d04028125
  | 5, 3, 3 => 0x5d87c1a1a082b74740d0d1b143ece0686820a4e0d0417c12527034aa1024a98c740d0d04d49c8f0c86826a3a03068581250013832130ba1388a190d041474230c8402ea6706868201451d09c341009ab049c190805d4460d0d3bc20a4c0686820485
  | 5, 3, 4 => 0x1d036201a08288c1a1a08031474ce068402ea232e834341051d068201252293874060d08149c1a0984890a4e13868201451d0650e060d28650e1a0804d4b8570686820a4e4b0c4361a5270640c1a09a858d4190d0414740d0d2b020a230681834145
  | 5, 3, 5 => 0x4b190343f0928340c4a070694e43a0686826a3a1181834125118682013092939a60d0d04d6240d0d04168a3a0686826ea50007c1a24082139e40d0d04149c0d0d04cbea671d068201258887c1a1a082970ba0d0d0415763a068402ea210686820145
  | 5, 3, 6 => 0x5c0c868201451d018361a45a8ea040d2506942ca60686828a000c868207a41d1a83413092a58dc0d120bd49c0b0d04026a0d0d04090b450f83434103d288c1a1a0843d49c3a1c06826a4e1d4240c1a5
  | 6, 0, 0 => 0x270f81a1a080518001f069a8341052e058740d0d04192c641f034342c64b1b87c0d0d1b182c3a1183434106270340c1a0812189c3a3c8343410600138741b0d04157696370340c1a65c1383e0d0d04192c6e670340c1a62723c1a1a081218004e068402e4854b1b81acc0d04d92c6e068402eb46
  | 6, 0, 1 => 0x1d034d4060d04189c3a550343410629a58dc0d1786992c6e03128361a62730c3e0d0d0418004e1d10834105478e81a6a0d0418003a069a8201752707c740b0d04192c6e069a85e1a62e0e81a190d0418004e06864341354b1b81a6a0d00189c251d034341062707c1a1a082f9800323703448105
  | 6, 0, 2 => 0x270c8dc1a098498ce4e06868204864b1b81a2c0985d89c3a06838341066e970740d0d04189c3a1f0682012627258dca508049800bb1d068201254b1b834101f8498b896372e4341062705874380d04192c6e1a89c341064b1b9ae0d0d04d8b896370f834c864b1b81a130ba2d8740d0d04028286
  | 6, 0, 3 => 0x4b19034100922d89c3a1f0340c1a64b1b83410092d192c6e0686820e0600034d41a0805149c16068643410600058740d0d0b14004e0c81834105270e81a1a09a0589c3a0686820ee6001391e190d0415ba963709c34106000009c190805d09c8f0f834341064b1b81a240d04d89c0d2a86820486
  | 6, 0, 4 => 0x60938740d0d04d8004e1d0e034105001c8740d0d0414003a0686820ea5270e9440d0d04192c640d040581264b1b834103604997a4e1d034341368a138740d0d04189c3a0681834c864b1b96e1a080498646e0686820b46272581b130d04d92e9637034341060013834100912149c8f1d03420176
  | 6, 0, 5 => 0x4b1b834130922d89c3a81034341061d0f81a1a0822d89c3a06868206c68a9b81a1a082d18004e1f03434145270e87c190d04192c6e72834342c61d034d41a0812189c0d0303834106270e81a1a098498004e068183448527058740d0d0518003a350682012527194dc0d0985d92c6e0681834b46
  | 6, 0, 6 => 0x1383e1a0804952c6e0d0b026126000e81a6a030694743e06868202c6272594e0d0d04d800230681834105270340c1a080518646e06868268b639258dc0d0985da2c4e0686820486270e81a1a0831d8008f11834341052723c1a1a080518005c1d09c3410500000460d0805d0004e0684028175
  | 6, 0, 7 => 0x270e9d60d0d0419f04e1d0343410627258dc2f0d04989c1f0682c34106191b81a1a1604d8000d0d040908b500138321a081214004e0686820395001381a1a0812549c1f068682048600258dc1a1f84949c963706800126270e81a1a0846192c6e0686820e86270e81a060d00189c968b83434106
  | 6, 0, 8 => 0x1d08c7c0d0d04183e3a069a834106000009c190306909c161d034341364b1901a6a0d04d8000d0d0405848500138841a081214004e1d31434105001388a0d0d04d49c3a0306820126270e81a100b92189c96320f834c8627194dc0d0d3b5800001d09c341042723c741a080498004e1d0402e125
  | 6, 0, 9 => 0x13834100a0494b84e1d034341364b1b87c270d0418b83a0686820c8627258dce50d3b597696370402e1268b1383e0d0d04189c3a06868208162723c740d0306989c6537068261264b1b81a1a09a9189cd90686820486270e81a190d04d8b89637068261262e0e87c0d0d0418003a3506434105
  | 6, 0, 10 => 0x4b1b81a1a0022d89c250f8343410627258dc270d04d8004e0684434105001381a06070694001f06868208b5001701a1a0812149c963706c340061d3641a6a0d0418004e0f8643410539258dc1a098498002306868204852703434100a12192c6e0686820f068b138740d0805da324e1d03434106
  | 6, 0, 11 => 0x5c170740d0d0418001f06868202c527468dc1a0804989c3a0306c34106478e81a1a0822d89c963700c3400639138740d0d04d8003a068402e8b55da58c80d0d04189c8f1d0643410627194dc0d0805d8004e1d064201754b1b81a2f0d22d8e43237034341364b1b9e20d0306989c3a0d04024206
  | 6, 0, 12 => 0xe81a240d04151e3a06868202c639258dc0d0805d8003a068405817500138ba0d0d04152c6e068402eea64b1b81a2f0d0b192c31069a834136270e83410091218003a1f034342c51d034d41a0805192c6e06868580061d0340c1a0822d80000118340c1a4001381a060d05149c3a0c81834106
  | 6, 0, 13 => 0x7c460d0d04149c1f0686820146271e41a1a080519769637034341364b1b99c0d0d04d8004e1d018341250007cc60d0d04149c96370345e0062725a360d0d04192c6e0689c341361d0340c1a080b189c96538343410600258c80d1204152c6e350402e1268b1381a1a080519e8963703434106
  | 6, 0, 14 => 0x270e87c1a08321994963706820126001388a0d0d0414003a1183420175270e81a100a05d976323706820126270e9ca0d0d04d89c963700c0c1a6270e81a1a09bb589c3a1f0343414627308dc0d0d041800002e064341040003434100a22d4004e0c86820145270e81a060d12189c0d0d04026486
  | 6, 0, 15 => 0xe834100922d49c653706820126273641a1a080519f4963709c341062707c741a0804989c3a06868211c6270e81a1a083b197696370183412627258c81a098498740d35068201360003434101605147423068183410627258620d0985d8b88f1d034341067d170740d0d04191e3a1183434106
  | 6, 1, 0 => 0x6e938740d0d0418e496370682012627114740d0d04d92c6e06928340064b1901a1a082d18003a0d04058125270e8840d0d0418b865370343413627258dc060d27992c6e0681834c9627258dc0d030bda2c4e1d0340c1a639258dc0d178698740d0d040908b6270e81a1a080e589c3a0686820496
  | 6, 1, 1 => 0xe832870d04149c3a1f03434136270e9b21a0804989c966903434106000e81a060d22d4646e0686820ea6001701a1a0805149c65370340c1a60013874190306940000550343410400138321a0804d42ca61d034341060008c1a1a080514740d0d040584862707c1a1a0804d8004e1d018361a5
  | 6, 1, 2 => 0x4b1b81a060d3a989c3a0686990136270f8ba0d0d0418e44e1d03434106270e99a190d04197a4e0686820486270e81a100985d8740d031283410627258620d0d3b58646e350682012600138741a0808152c6e2a0343413627094740d030698a6963703434136390c8dc0d0d0418b83a0686820a46
  | 6, 1, 3 => 0x4b1901a1a09a2d8742306868204864b1b81a1a09ad18005c1d06820125270343410091218003a1186820125270e834100a04992c31069a8341064b1b8d4060d0499824e068682048627258dc0d5984d89c3a6803434106001381a1a082f94e496370340c1a6000e81a060d0b152e963703434006
  | 6, 1, 4 => 0x19c740d0d04152c6e5b8343413627258dc060d3fd89c3a06869de10627259c60d0d04189c3a0684434106000e8321a0822d49c3a068181c1a6000e81a1a0829143e3a06868208b62e0e81a1a0812189c961886826126001381a1a099214004e1d02c341052707c74190d04192c6e0686820fe6
  | 6, 1, 5 => 0x270e9ca0d0d0418003a069a83413527474740d0d0418003a0c868202c5000e8460d0306949c3a06818341460008c1a1a0804d43e3a06868202c62703434102417d92c6406868581364b1b81a1a3604d8004e1d0f834c854b1b87c0d1206992c6e1f03458176270c8620d0d04d92c6e8003434106
  | 6, 1, 6 => 0x258dc300d04162c5c1d0343410627258620d0d32192c6e0306db41a64b4781a1a082d189c3a068bc341362e0e81a270d04189c9618834201764ba58dc0d0306997a4e0f834341061d3641a1a0822d800211d03434105270e81a1a0803189c3a2e83434106270e9b2190d0418004e1d09c34105
  | 6, 1, 7 => 0x27034321a081218740d0d040288b6000009c190d04d0003a1186434105001383e0d0d04d43e3a1183434106270e81a1a0843d89c1f06868201261d3641a1a080b192c6e35018361a6270581a1a0812183e631d03434106270e8341009849800c127064341055e938740d0805d9824e0f83434106
  | 6, 1, 8 => 0x8f938740d0d04192c6e0805c248b62723c740d0d04d8004e1d03426175000e81a062506952c6e06841fa176000e81a270d04149c451d03434106270343410240e589c3a068402e1264b0c41a1a09a2d89c3a810340c1a660938740d0805d8b865370343410627194c80d0d04d8005c1d06434105
  | 6, 1, 9 => 0x1381a550d041474236c834341064b1ba0a0d0d04d92c3106868581364b1b8a80d0d0418b83a550343410639258c80d0d04d8a6963703434106271081a1a0812189c96370354a106270e81a060d04d800bb1d034341050b0e81a6a0d0418b84e06868204861d03434101605192c6e06868203f6
  | 6, 1, 10 => 0x1d08c1a1a0805189c0d0d04028126001382c190d04149c9618868201262707c2c0d0d0419824e06868201464b1b81b070d04192c6e0686821066270e81a1a0848589c96188345e1a6191b87c0d0d0b192c6e12068201264b1b8202c0b84991edf1d03434106270e81b200d04197a9637034346c6
  | 6, 1, 11 => 0x27258dd020d86989c161d03434c862707c1a1a0812589c161d034201762e258620d0d04d97a4e1d06820126270c8620d0d04189c1f068643410600194dc0d0d0b14740d0d040268b62e0e81a1a080518003a550343410500000460d0d04d0004e0686828135270e8321a0804d8003a06868207a5
  | 6, 1, 12 => 0x270e81a1a099218d0963703434106270e81a2f0d0418004e1d0682612527258dc1b0d04d89c3a068682000627258620d03069976963206820126270e81a1a082f980067068682048560938741a0804989c3a75864341061d03434101604d89c0d0d3bc20486270e81a190805d9704e1d03434106
  | 6, 1, 13 => 0x58460d0d04149c16068682014627308dc0d0d0019824e1d0340c1a64b1b81a6a0985d8646e0d040248b64b1b81a1a1631d8b83a06868206c62730c740d0d04192c6e06868210e64b1ba040d0d0b189c96538345e1a65e938740d030698e496188343413627258dc3e6405d8004e0686820935
  | 6, 1, 14 => 0xe96e0d0d0415f44e1d03434106191b834101604992c3106868208b65da58dc1a0984992c6e03068248b627034321a0805189cf737034341061d0f99c0d0d0418b83a068682013600258dc0d0d0fd4003a0686820b4527194c80d0d041874230686820136270e81a060d04989c968d86820126
  | 6, 1, 15 => 0x2707c740d0d04d8e43a06868201366ea58dc0d0d1b189c161d068201264b190d41a080498000d0d040282854b0c41a1a080b192c6e03068581262e1381a1a080518e4963203434106000e81a1a081b162c4e1d034341364b1901a1a083a992c6e13868201365e93874190d0418004e0f82c34105
  | 6, 2, 0 => 0x27058740d030698b84e1d0682012627259a40d0d00189c0d0d041904862725a440d0d04d89cd41d034341065da58dc0d0805d92c6e06c40341064b1b99c0d0805d89cc2370340c1a6000e81a1a09a2d52c6e0d04024a460013874190d04d49c3e0686820486001381a0e0d04149c3a0d04024ec6
  | 6, 2, 1 => 0x270e81a550d0418ce4e1d034341064b1b80c1b0d22d92c6e81034941a600138740d0d00149c32370f834c864b1b8d41a09849874d96b834341061d0f81a6a0d04189c3a068640c1a62e258620d0d04189c0d0c86820136270e81a060d8698003a0686858135270e81a1a0829192c6e0686826ea6
  | 6, 2, 2 => 0x5ea58dc270d0419825c1d034341065e258dc0d0d04d92c6e0306c342c627258dcb90306989d23370343413600139440d0d04149d1a37034341064b1b81a4a0d04d8b8963709c34136191b81a6a0d04d89c0d08868201462e2f4740d0d0418004e1d0345e1a5270e81a1a0808189c3a6c83434136
  | 6, 2, 3 => 0x271b81b240d04d89c963700c3410627259a40d030698005c1d03434135000e8460d0d04d49c3a06868281362707c7c0d0d0418b83a068682012600034d41a0812149c3a0686820e160b0e81a1a0822d92c6e0686820a36001382c0d0d05149c161d0643410639258620d0d0419ba4e1d0340c1a6
  | 6, 2, 4 => 0x5d8c8dc0d0d04189c963706990c76270e99a0d0d041800721d0343413500258dc1a080a549c3a068419017600258620d0d0b14ce3a06868204862e13874190d04182c3a06868202c600258dc270d04d49c963704c2e1264b1b80c4a0d04989c3a1f034201762707c1a1a083218004e1d06820625
  | 6, 2, 5 => 0x19496370343410627258dc1a0827992c6e0686820c96270e81a1a0849589c3a0686820936
  | 7, 0, 0 => 0x258dc6a0d04024c0039258dc0d0d041800001d03434101628012c6e0686820ea65e9392c6e0686826f1427258dc0d0d041c9c96370340c1a643800003a06868208b500138ca6e0686820c000013874190d0414004e0f8e81a1a0831392c6e1f0340c1a7001392c640686826c4e191b81a1a08321c9c963203434100939392c6e0686820ee7
  | 7, 0, 1 => 0x1392c6e0805c24c0027258620d0d04d800002e0e81a1a0829392c6e06818340070000074230686820a00270e81a1a080518009637034d4060d3258dc3e06868202c727258dc0d0d0418ee002e258dc270d0418003237034d41a0831392c6e81034341074b1b87c0d0d04116e4e4b1b81a1a081b1c004e1d3641a1a0831392c6e0686826127
  | 7, 0, 2 => 0x258dc0d1206820c00270c8dc1a080498009637034202c0bb0012c6e1f034342c64b1b81a060d04116e4e4b1b80c1b0d041ce44e4b1b81a1a09b8012c6e068402e8b64b1b9b20d3506820f1627258dc0d0805dc004e1d034341009b1709c9637034341372e258dc0d0d04190e5c4b1b87c0d0d041c9c9637018341009380000963709c34105
  | 7, 0, 3 => 0x258dc1a0804916c0000138740d0d04d49c963703434107638009c3a06868201264b1b81a6a0d04026e4e4b1907c0d0d041e2c4e191b81a1a083801824e1d034341067d1712c6e0686820e4e4b1b87c1a08321c9c96373941a1a09b9392c6e0686826ed7002f49c3a0686820c0027258620d0d0418004e4b1b80c1a093258dc0d03068202c7
  | 7, 0, 4 => 0x258dc0d0306858c4e4b1b81a1a6404dce44e4b1b81a1a0839392c6e06840261774b1b81a062506820e00191b81a1a080b18b8963703434105239392c6e1f0343413727258dcd90d04024e004b1b81a060d22d8004e4b1b80c1b0d33749c96370343410700258dc1a080b024c00191b81a1a0822da2c4e4b1b81a060d39392c640686820c87
  | 7, 0, 5 => 0x27258dc1a0804c24ebd27258dc0d0805de2c5c4b1b81a1a0839392c6e068bc341372e258dc0d1386820e96373641a1a0822dc004e4b1b84e1a0831392c6e728343410700258dc0d3506826c0027258dc3e0d3218005c270e81a1a0830012c6e0686820a4600138740d0c86820c002e258dc1a080498004e0b0e81a1a0830012c64069a834106
  | 7, 0, 6 => 0x4b1b81a1a080b026ebd270c8dc0d0d041d7a4e4b1b83410093a58dc0d0d040268b7001392c640d04024c4e4b1b81a1a08485c9c9637036401a0839392c6e0681834137002ed2c6e0686820c0027258dc0d0985d80096370340c4a0d30012c6e0689c3410627258dc0d0805c24e4e4b1ba040d03069c9c3237034341009ba58dcd906868202c7
  | 7, 0, 7 => 0x9c0d0d04090a96370f99c0d0d041cb89637034341009b8012c6406868208b600258dc0d0d04168c4e4b1b81a060d049cb8963703434103638009c32370343413600138740d0d04190c4e191b81a1a08049e2c4e4b1901a1a083af49c96370340c1a727258dc0d1786820e0027258dc1a098498004e1d0f81a1a0831392c6e0686820007
  | 7, 0, 8 => 0x4b1b87c0d3506820e00000009c190d041000002707c1a1a0829392c6e06818361a700258dc0d0d0b026c4e4b1b81a1a08291cb84e4b1b834100938012c6e06868268b627258dc1a08049d8e00000e81a6a0d0414e49637034341009b8012c6406868202c600258dc0d0d040d8d1627258dc0d0d04dc0096372dc1a1a0833e89c963703434107
  | 7, 0, 9 => 0x27258dc0d083202ee00001381a1a0805149c9632034341009b9392c6e1f0342017700138ca6e0686826c002e258dc0d0d04d8b896370343410093b749c96370340c1a700138740d0306820c002723c740d0d04180000270e81a100ba9717a963703434107001392c6e068bc34c4e4b1b9b20d0d04dc004e4b1b81a1a003258dcd96b83434107
  | 7, 0, 10 => 0x8b138740d0d04189c32370f81a1a083af49c9632034341076e9712c6e0686820e4e4b1b87c1a08049c9c9618834341009b80176963706820126000009c3a0681834a9637034d4060d041c009637034d4100bb0009c3a0686820486000009c3a0d04024a0027258dc1b0d04189c9637034341092b800e4963703434136
  | 8, 0, 0 => 0x1392c6e0681834c00270c8dc0d0d0418004e4b1b834100931392c6e0681834107001392c6e068402ec004b1b81a6a0d04189c963703434106439392c6e1f03434107000009c3a0686820a5c27258dc0d0d041c004e4b1b81a1a09b1392c6e06868201275e9392c6e0686820e0027258c80d0d04189c9637034341009b800b8963703434106
  | 8, 0, 1 => 0x27258dcd90686820e004b1b81a1a080b18009637034341045b4589c963703434107
  | 9, 0, 0 => 0x9c963703434106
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
  | 0, 0 => 0xc631ff39cf39cdc6f7a8c632390857c630200000c633ff39df39cc00c620c630010840c632390857
  | 0, 1 => 0xc63000000039cc06f7a0c631e739cc0000380007c6300739c039cdc0c628c63021084439ce00c630
  | 0, 2 => 0xce77ff39dfffffc7fff8318800c620294c06b5a0d6b2394a5739ce18c63339cc06f7a0294dc6b5a8
  | 0, 3 => 0xfffe07fff039cdc0c620294dc00008fffe394a570001c63188318800c620c6300739c0294dc00008
  | 0, 4 => 0xc631e00000c630200000ffffc7fff839cdc0c620fffe0000000001c63188fffe00c62039ce00c630
  | 0, 5 => 0xf7ba39ce77294dc00000c6303f39c7294dc0000039cdc00008fffe00c63039ce1fffff294c000000
  | 0, 6 => 0xd6b23ffff7fffe38c620ef7de6b5a8c630010840c633f9085fffc807fe20febe3fcbf70001c00000
  | 0, 7 => 0x294dc08420ef7de7bdecfffe39ce770001ff39df0000000000fffe07fff00001c00008c631c739c8
  | 0, 8 => 0x294c008420c6323f39d7fffe3ffff7f7b800c620fffe390857c631ff39cffffe01ce7039cc00c620
  | 0, 9 => 0xc631e1084cfffff80000fffe014a50fffff80008294c38000739cdc000000001f8000f0001f8000f
  | 0, 10 => 0xfffe06f7a0c631e0000c3189f8c62fd6b3f94a57fffff9ce77fffe3ffff70000063180000007fff0
  | 0, 11 => 0x1e0000cfffe00c630ef7c07bde0fffff8c6200000063180d6b2394a570001e0000cfffe01ce70
  | 0, 12 => 0xfffff8000fef7c06b5a0fff23ffe57f9be07c7f0fffe00000039cff8c63fc6300000000001ff39df
  | 0, 13 => 0x294c3eb5a7f83e07c1f0d6b3c14a58294dc084200001feb5afc631e00000fffff80007fffff84213
  | 0, 14 => 0x294c00842039cc00c620fffe00c630d6b2014a50c630000000fffff94a57c631ff39cffffe010850
  | 0, 15 => 0x294c00842039cfc0c638c631e108440001c00008c6302739c4000007fff0ef7de7bdecfffff94a50
  | 1, 0 => 0xc630000000c6301f39c3fffe000010fffff8000ffffff80003fffe014a50d6b2014a50000007fff8
  | 1, 1 => 0xffffe7fffcc6302739c40001ff39cf1083de739b000007ffff39ce00c630318807fff0c631f80000
  | 1, 2 => 0xfffff90857ffc007fe00294dc00000fffe380000d6b3f94a5fd6b23f7bdffffe184213fffe004210
  | 1, 3 => 0xc633ff39df39cc00c62039cdc0c620fffe1ffff3fffe008420fffe3800003189c0c628c6320739d0
  | 1, 4 => 0xffbe3fcff7ffffc0000039cc00c62000000739dfc6323f39dffffe06b5a0fffe380007fffe180003
  | 1, 5 => 0xfffe38c620294dc08428c631e739cc294df8000f39cfd8c63bfffe00c620f7b800c6200001c00008
  | 1, 6 => 0xf7b9e0c62039cc0000000000000000000006b5a8108000420039ce1ef7b339cc00000039cff8c63f
  | 1, 7 => 0xfffe07fff0294c06b5a0fffffeb5a8fffff90844fffff8c633294de6b5acc631e63188fffffffff0
  | 1, 8 => 0x1082184213fffff8c630c631e739c0c633f9085fffffe7fffcfff23ffe57fffffffff0d6b23f7bd7
  | 1, 9 => 0xffffe7fff0ef7de00000f7b807ffe0c631e10844fffe06f7a0fffff88420000006f7a80001c63188
  | 1, 10 => 0xf7b9e0000039cfc6f7b8fffff94a5fffffe7fffcd6b2077bd0fe3e3fc9f7fe3e27f9f4f7b807ffe0
  | 1, 11 => 0xffffe00000fffff8c62ffffffef7a8c631e739c0000007fffc0001c00000f7b9e7ffecffffc00000
  | 1, 12 => 0xc631f8000f1083f8421fd6b3ff7bdf00000739d0f8be1fc3f3fffc07ffe0294dc6b5a8000007bdec
  | 1, 13 => 0x294dfeb5af0000014a57c630210844294c008420ef7dc7bde800000739cc294df8000008461f39df
  | 1, 14 => 0xffc21ffe13fffff8000cfffe27fff4fffff80013000006b5a0fffc07ffe0fffde000002109c08420
  | 1, 15 => 0xfffe39ce77000007ffec0001c000000001c63188ffffe0c620ffffffffecef7c000000fffffffff8
  | 2, 0 => 0x318807ffecd6b23f7bdfd6b3f80000294dc7fff8ffffc0c620fffde7ffecfffe07bde0ef7de08420
  | 2, 1 => 0x1800030000063188c631e0000cc631f80000ef7c07bde0fff027ffc4c631c739c80000063180
  | 2, 2 => 0xf83e07cbf7ffffff39ccffc007ffa8ffffffbdecc6302709c4fffe07fff8ffffe00000318806f7a8
  | 2, 3 => 0xfffffeb5a0f83e07f5f8ffffc7fff8294dc6b5a0f97e07c5f0ffcc07fe20fffffffffc000000000f
  | 2, 4 => 0x2109c6b5a8c630273844fff027fe44fe3e27c9f408461800133189c6f7a8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffdf7ffeefffffffffffffde7ffecfffde7ffecfffde7ffecfffff7fffefffde7ffec0000000000
  | 0, 1 => 0xfffde7ffecffff87fff0fffde7ffec0000300006fffde7ffecfffffffffffffde7ffec0002080011
  | 0, 2 => 0x4a558c2101ffffcffff9fffff7fffe6b5d86b5a094a2314a560002180013fffff7fffe6b5dceb5a9
  | 0, 3 => 0xfffff7fffeffffffffff6b5dcc2101ffffb56b56fffde7ffecb5aa73defefffd87ffe06b5dcc2109
  | 0, 4 => 0xfffde7ffecfffda7ffe4fffffffffffffffffffeffff842100fffdffffeffffff7fffe0002000010
  | 0, 5 => 0xb5aa73defe6b5dcc2101fffdb7ffe66b5dcc2100fffffc210ffffff7fffe00021800136b5d842100
  | 0, 6 => 0x94a233def6fffff7fffefffdefffedfffd87ffe00000080001ffeb77fefefcbeb7cbf6fffde7ffec
  | 0, 7 => 0x6b5dcc2101fffdefffedfffff7fffe0000080001fffde7ffecffff87fff00000480009fffdc7ffe8
  | 0, 8 => 0x6b5dc6b5a8fffd87ffe0ffffb7fff6fffff7fffeffff842100fffdffffeffffff7fffefffff7fffe
  | 0, 9 => 0x94a0694a4dfffffc2100fffff56b56fffffc21096b5db42106fffffc21000000080001000078000f
  | 0, 10 => 0xffff87fff0fffde7ffecb5aa7bdefffffff56b56fffffffffeffff87fff0fffd87ffe0000003defe
  | 0, 11 => 0x60000cffff842110fffd87ffe0fffffffffefffde7ffecffffb56b56000068000dffff87fff0
  | 0, 12 => 0xfffffc210ffffd87ffe0ffe337fe56fdbef7dffefffff42100000278001ffffd87ffe0000078000f
  | 0, 13 => 0x6b5db6b5a6f83e87c1f094a2494a596b5dceb5a800007a94affffde42100fffffc2106fffffc2112
  | 0, 14 => 0x6b5d842100ffff87fff0fffff42112ffff856b50fffde42100fffffd6b56fffdefffedffff842100
  | 0, 15 => 0x6b5d86b5a00002480019fffde7ffec6b5dcc2109fffd87ffe0000003def0fffde7ffecfffffd6b50
  | 1, 0 => 0xfffd842100fffd9fffe3ffff842100fffffc2101fffffc2103ffff856b5094a2014a50000003def9
  | 1, 1 => 0xffffe7fffcfffda7ffe400007bdeef6b5fd6b5ba000003deff0002100012b5aa73defefffdffffee
  | 1, 2 => 0xfffffc2100ffc107fe006b5dcc2101ffffb4210094a2794a5f94a233defeffff942112ffff842110
  | 1, 3 => 0x800010002180013fffffc2113ffff97fff2ffff842100ffff842100b5aa7bdefffffd87ffe0
  | 1, 4 => 0xfdbef7dffeffffcc2100b5aa7bdeff00000000010000000001ffff86b5a0ffffb42106ffff9c2103
  | 1, 5 => 0xffffb7fff66b5dceb5a9fffdefffed6b5dfc210f000258001bffff87fff0ffff87fff0000078000f
  | 1, 6 => 0xfffff7fffefffff421006b5d84210000000294a9b5aa73defe6b5f96b5b2ffff8421000002180013
  | 1, 7 => 0xffff8ffff16b5dc6b5a8fffffeb5a9fffffd6b44fffffc21136b5deeb5adfffde7ffecfffffffffe
  | 1, 8 => 0x2100012fffffc2110fffde7ffe0000078000ffffff7fffeffc107fe00fffffffff0ffffb7fff6
  | 1, 9 => 0xffffe7fffcfffdec2100fffff7fffefffde56b44fffff7fffefffffc2101000003deff6b5dc6b5a8
  | 1, 10 => 0xfffff421006b5fceb5b9fffffd6b5fffffeffffdffff87fff0f83e87c1f0ffffa7fff4ffff87fff0
  | 1, 11 => 0xffffe42100fffffffffffffffffffffffde7ffec000003defcfffde42100fffff7fffefffffc2100
  | 1, 12 => 0xfffdfc210f000278001ffffff7fffe0000000000f83e97c1f2fffff7fffe6b5dc6b5a8000003deed
  | 1, 13 => 0x6b5dfeb5af0000014a5694a0214a440000080001fffdcfffe9000003deec6b5dfc21000000080001
  | 1, 14 => 0xffc317fe12fffffc210cffffa7fff4fffffc210100000294a0ffff87fff0fffffc21006b5dc6b5a8
  | 1, 15 => 0x2180013000003defe6b5dc421006b5dceb5a9ffffe7fffcfffffffffefffd842100fffffffff9
  | 2, 0 => 0xb5aa73defe94a2314a57fffff421006b5dcffff9ffffcffff8ffffffffffffff87ffe0fffdefffec
  | 2, 1 => 0x1800030000000001fffde4210cfffdfc2100fffde7ffecfffda7ffe4fffde7ffec6b5d86b5a0
  | 2, 2 => 0xf83e87cbf6ffffffffecffc107fea9ffffffffedfcbca7cbe4ffff87fff9fffff42100b5aa73deff
  | 2, 3 => 0xfffffeb5a0f83e87d5f9ffffc7fff86b5dceb5a0f83e8fc1f1ffc10ffe01fffffffffc000000000f
  | 2, 4 => 0x6b5dc6b5a8ffe127fe44ffe127fe44fcbea7cbf40000080001fffff7fffe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 294 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 294 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 294 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 294 then wireAt i else 0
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
  | 2 => 10
  | 3 => 87
  | 4 => 724
  | 5 => 1525
  | 6 => 1529
  | 7 => 676
  | 8 => 38
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xf5be78a8c00e2845ad443fd4a1ecde8275002a51729479a568badf504c1b5c042e97202408886119
  | 3, 0 => 0xc898577cc84047f1c383bfb4c25d0a29c1c22243c0fd8f60b9d39994b22f232fb145fa59ad376106a8ff5797a8c1859ca8531aa79e7980529ddd0ae59d0fda0998b8eea19736931f924a633686fb826a81d9fd06812322af7dc107097c44796a7409a2b37388a115717e55d96ad670366a99b19c6455c1266198258e5edb6c105e18c9be55d75acc54b9c94d54b4bf8c4cc15014493b255a47da145a431b58803ebb855e3c57bf5839c0e16834db84b633c59349303fa38a2e21950c2bf19ced2b1bc2322935ddbe265e852a22e7d2a1219e09811fc50ad61d3656a413ff49d413bc0cb00e174de50dc46dd70d34f4740b0017da0aacebc80980d42e0388d5a8
  | 3, 1 => 0xff4a8444ff26ba9df9e2f40bf98e75c5f8a7ae17f70a6f6ff486ba48e2861d49df1495a1dd6dd8d2dc21c945db1b27b3d726193ad59fe47dd3b8f3a9d1cfe3b9cf7c5744cca3fda7cc07597dcb5658cdcace505aca90a23fc91b5b73
  | 4, 0 => 0x196ac70e1969c6bf181d269a181804fa17b06f4817a4099c16dcc6a816ce970615f53754156b1f9e14f10f2a14bff3cd13afc691139fc9ef13998223131748721308a8fb12d2401312b09b1b118947c31144b12010982cd210495ef60fe3e9bb0ec8aeae0e9227c70e2d76e60de27c900dc46dd70d12fbf70cbe74820cab24470c369d6e0c16f1660bfb1a3e0ba385c70b0ce4b00acc23980aa3c2e00a471b4609bb02d609a21bad097794ab092566c908c3b0cc0849374108152a3a07f07a4307713a420767978406f6627906ea55d3065bd2c3060f305405d1ddbd04be7f39040c2ec703ae52da026ba04801ea55be01c5fa7f01b48d770189cabb00ffa2b3
  | 4, 1 => 0x2ea77fbd2e8af3292e2ffef32db0e63c2d845e822d7b9e9b2d6725f62cf2de052cd7c8f22c858f9b2c4c13212b8aaa682b4091892b1ecc5b2b0db03e2a4b170729daa04129d0f96829d010af293881aa2899f2332894024b2892bc76286af9a927f3936b27a48b6927405109270cedbc27027c3f265c1d272659398f25fd89aa25f1700e25c8696d25325a3925295940250cfe7323e991fb23cc9b96232cf72022f4593a221f0caf2216947921e1ed97217ba0bb212462f62093a0b62029c7c02017d5851ee00c2a1eb9c7e21e886e8b1e6f8f211e19f1801d3039c21ccd636f1c4a51d81b7dae6e1af7769c1aa726d71a5194981a00dd7f19d2ade2197a0c40
  | 4, 2 => 0x44863260445c0770444aad9a43da4eda4356558843123fdb42eebfd642e3fd7f422aac9941506a6940d1aa8840beb8dc3fe26fe73f8df8a03ede1a7d3ecddbd13ebb855e3e7fb3d53e43fd163d1e989b3cf8e3f73cf830363c8301ae3c81616f3bf76fea3bd67d603b95a1333b4d71eb3b4caf6d3afd9bcc3ae7da3e39c886af392852a238baa4c6384b29e337fcc51037e318ea3742b9f7363d514735f4c7e635eeaf5b35c9203a34d319c4348027ea341e6efb33e9df3c33bf84bc33560f9e3353d9d6324c43e13220b0ac321b0c1731f4997f318b128e317473bc30ded59e309f984f2ffbcde42fea9fb12fe6c87c2fa1950d2f4770f62f3a80fe2edd0623
  | 4, 3 => 0x574825cc572124a85677871455e0c6d155955e5855566dd45506425d54902eb1544084f153e4890c53d252d953b1634c5376520153562dbd53273533531659e15241c2b15206e4ee51df0f7851d9a17b512fc09c51054bfd50d57f0d50ce613550947bda507b989e507960205032b70250222dc55013a7b64ef4a81a4eb75dfa4e82cdee4e6b47ae4dee171f4daba2294c599c0f4c2b32934c1efef74b53e3914ae7390f4a8dbf7549f8187049e964f649addfaf48603ba8485bd6bd4857653e483bac604831431e4830590e47f0f69b47a0f8224770021247452dfb46d9ff7046d9d69946bbfefc4635c72a45b6302245b49dd34500391644efad3344e9a46f
  | 4, 4 => 0x6daa65f66d1f68976d1a5ed66ce045d76cc79f636c1fe5846c0e43d26bdce10e6b974d876b8ed86f6adfb7976971d5e4691dea906829582567f064e566b47f7b665adee26640498d662d4e5d662aa0c065d18b3b659521766526ef5e64ee18aa64be2687642d0a99633cdb926324a5df62aa956b6294481a62810a856231a9d3619fc1dd618a1812615bf873612d725760fdbd365fcf4b525f7dd3275f55089e5ea1478a5e8717385e51b3135e3575e75e22c0845e03860b5da531425d943d655d53afd15d18ad5a5cc9631c5c2d83925c1d262c5bde61b05bad6b045ab1cdab5a832d975a58023d59e1e93c58bfcb0258bbcb3c58863bf95826267a578a63af
  | 4, 5 => 0x8345b9778344613282c23cd08234aa3981a4e512816da853815a0d6d806c4d838008d7de7f72c15a7f2df9fd7ed53eea7e985bdf7e54aa6f7e458eb07d5c59907d45357c7d45158b7c599f607c51bf497c4008397c3eb6ae7bd2cc687b8a9cbf7b4419527a7e0d817a2b4dd479fdc4d8799162a3796d5f5e7950403a794e7cc578f9d50e78c0463a78bccfaa780a6f8077d6cc6677ac894c771f9102759fa848759e80c57550abfc7498ec177457d17773f37ac373d55a4773cf5cc0739a274b73457e05731af022731864e872bb07aa729f6b69729479a57258ddd772184ffe71f718b970f480b070e67d616f7f826a6f561d416f37bdb06f189f686f152ff8
  | 4, 6 => 0x9ee946dd9e4e021b9e2500429dc408b09d94a7589d5458989c68c8109bbdf99b9b962ac99b2ba25f9aa9350b9a43bfd098aec54898aba0a3984f07f2984745b6982626ce97ce4112979d15db9758b971974ba42e964f78dc963b93db961e08259610eb7f94feb43c9210c27891c49605919fed5d913aa4109132154b910fdbc99108bd0090a84617907f036e8e7b2c208dfe8baa8da6cd6a8d6cae6a8d1d13088cf02c638b37c2d68b0b49898ac20d5b8a9139158a6ce9588a3c87ef89936179896fce4788d6149588c42956888fbb54885bc6528810a895880c30c08766f00f871c886486839bd285c5545b85993ee885929432851ba24f841011b383d2a9ff
  | 4, 7 => 0xb7ff1cddb7ef50f7b75df52ab745f171b6f3f3dab6796871b642aa2fb61aecc7b537f74bb52a57f1b48a008eb46e1e17b42f7aecb3ddce81b3785c66b2ed97d9b277b344b2296d7db2232b99b21ab2c5b16636d2b098d2a6affb129eaf92d022af465571ae7c5ae2ae008d5eadf1f282adab5c4facfcd7e1ac5acdcbac44ab10ab94f1d1aa86bbf2aa73e692aa5af79faa0479cba9c7d91fa91a88c6a9191ac1a8e7746ca8bb817ba7fce845a7c0e666a73cf6dba72d3984a72a1ce9a62c9702a4cbee4ea3fe96c8a39142c1a277f2dda26e5210a24734eca1d6c30ba19ab09ea18c6598a18bd91aa15ad295a12b2e38a071eff09f932cf69f7aca2c9f6121b4
  | 4, 8 => 0xd0edc63ecfb76c0acf821327cef9d832cef4c362ce33b416ccf53421cc992323cc1f1220cbd64dafcbb0407ecb5d8d30cb35b040ca61f39dca4245fcc9d9d887c98499b0c9727cc4c94b7f60c931205cc91b5b73c8ef89bcc842766fc8216f88c74799ffc70efc33c6cfea87c6b0f962c5e119bec5d60502c5cbccddc5a9c706c54c2647c51e3fddc4657ac8c453ea08c4188757c278f054c1e1596abfd1d63fbfb14fa4bf9a159abf681eeebf48cb35bef367a6bedffdffbea83db7be7e15acbdf78f29bdd79584bd53de3fbd13ec9dbccd0683bc961933bc8c8bfbbbc47d5fbb63ec37ba850e9cba5ba3f9b965d2b0b93e363fb8f70130b8f67f73b88ee9c1
  | 4, 9 => 0xe836ec6de7b879e9e77148eee69d08a7e67d043ee63e37c5e62a1fd8e626ff26e5e29061e577f5efe53a81e9e4ada79de4a4233ee40d2624e3f3a7bae34a8fe1e2b4c1c4e285fc8fe2473c2be22bd601e1c400e8e196ffa6e180fabde140bed9e0a89256e0808d16e0622cece048b89bdff06a95dfbfb90bdf6de618df3d6450ded0fc28de445f21de16fcd0ddb89dd5dd8bc4ecdd144422dd114ca4dd0ce93fdcc5a7c5dcc287d4dcbe3f31dca1508fdc280daddba879f6db623feddad93635d9c3a37dd9437a25d7e12545d7d46884d6cd9c42d68fe028d672dc62d5207650d4e35551d4dcd2a6d489e6a0d4417175d3a3aff6d2ce7b0bd1efb6f2d0fad9a8
  | 4, 10 => 0xfa6328a5f9d68348f96a3458f8891222f8854743f8649447f858b1acf81bab2bf77a34ebf77011f8f6d8a79cf6bc3062f6a2bc24f69bddbef674b8e8f6514755f5f7239cf5be449ff5710676f558423df5499618f4eb7732f4e6bfc5f47a22f3f466052cf370edcbf328bab2f2aee105f2555f2ef21127e5f11f6a4cf0e40baef08d2472f08a76d5f027d851f017e054efca8590ef923a96ef90494ceee50589ee242484ee1bcea2edeb4a81edd86138eda72f9eed4a69b8ecbfbaedecad5981ec9db57debda5f00ebb2de79eb69e5d6eb5d934beb1cf00aeaeb73bdea4b790cea3fea0cea1eb72ae9ee368ce9dda93ce93a5136e8e68d7be88efc09e862bb4c
  | 4, 11 => 0xffe8225aff78c109ff338b64ff14bddefef5a94dfeb4b27dfe9f063dfe16b71bfdf21dc0fd4304ccfcc9f8fbfc7fba31fc6dc2e6fc6bfd7afc663adbfc586dadfc31ca66fc2a74c5fbb075ecfb4d48d9
  | 5, 0 => 0xbb92ebb0ba707c30b704f380b6490f30b43c1330b417da20b3c18580b12f6680b0182b20ae9bdbd0aaf098d0aa489530a9731680a5545fe0a42b5ab0a3d396f0a33222b099055d40973bfd7096f332308c4b9b408b008f308623fb208152a3a080d073207854f2f07714ce807704808071fb9c806fc762d06ee6ed806ba038b064a3146064337e5063b5dda0630c66005eb817a05ea72d405725f71056bcca304fa3f9504b4081e0461c51804461396041f4a1004111c9b03dce73b03c098f80381f224035adb0a03575ce00325a08d032146ce02f168aa02b27f1c028d1b6d01bd792601b065bc018f419001359e5f00d3b6390056a1fb00470f4f002f6345
  | 5, 1 => 0x181a02af181804fa178c64aa1735dd8d16d186d9168e003416858dba163f2e181610e6ab15adced1158a7019157419fe156c2d9c156b1f9e154507e4150fc34a14d8624614c8688713fb4e2713e4875d13dca8b41385531e137453501315cf0a12ab902c1221b171120dc9581193935a11582cc411557be51144b12011314fef1130bfcf1105d3c910c6dfd010c404ed10b69a4c10001da40ffaffcc0fd4bc660f4e7b7e0f2f11910f286c5c0f223de50ecde3950e7766750e3bb11e0e11b0380df312520dc46dd70db1e0f00d8f8fff0d8a604d0d80b5990d7a21330d78ac2b0d4fa00f0d0251760c82611e0c80dfbf0c5683890c50477e0c35a1320bd94bf7
  | 5, 2 => 0x20412e21203b6f4f202bb1411ff106891fb70cce1faaae601f975b031f77d5ff1f610d591f4bd37b1f371aa51ef86db31ef1775e1edf63861e9973111e8ca73a1e886b571e6911f81e636b7f1e564fc91dcb2d471d98d7a61d5b37b61d47e1a81d4569c41d37c0e41d361d9c1d3522741cfe95c51cd4642f1cd2db571cbc55c31c82243c1c6f88cd1c5a0aba1c4b73e21c13f2241bae3be71b9996431b88804b1b3455611b2c8ef81b1a0d5f1a99c9301a91eea21a746f3b1a6a7d541a446d931a327f5719e61e33199bfed019993dab191f860818fe4d0218fabf2918ef887318e628b118d89dbc189bc62e18695630184b953c1848fb39182a683918283f05
  | 5, 3 => 0x2bafab322ba74cf72b7d0b282b2ada0f2b1d6e3c2a9b03532a9922c62a6ad2c82a5a4f532a42454f29f3030b29c3eb9529287947292733c52911469028f6bc9728d0e1102896f2002878d440284a384928461797283e026f2832b2b8282db2f928286805281ca59a27cf652327a9d61a2726362426c283f626a6d82526875ac4262e87d225f11fbe25a4e7f924f084532481c0bc2435c72a2403872123de596923d3af2323c5943d23b2ccc323a8dd7923296a4123205a4e231c16a222c988e52299e5132274edf5225c567f222017ae21ebf2cb21e345cc21de6b05216d4e61215508792151aedc213f45532123b70320e45dcd209f5e30207732b5204dedf3
  | 5, 4 => 0x36178fde35f853e23578bbd93560c4dd3532917634eece8e34e8f52034cb202734c19af134b21065347e06c6339fc859338dab6d332d0aff3305243532fe806032a5211532a51e6e328d1002328084d5325a14883244b31d321c2e21316b10473144e2ab31335c2d312ed525312625043117e72430b5a9de308914b22ffbcde42ff432362fea10782f8a4cee2f884d632f69f7ea2f5ad32f2f4a75062f47ade82f396e862f2e74ca2ec042b22ea0a7352e5980502e13be642df6c3802deb91282d9b22ee2d25ad502cfc763f2cf2de052ce044282ca07d592c7b2d022c7abc812c783bd32c68db1e2c12ef7a2c0fe8572c05edba2bf8082a2bf7c0452bb261b3
  | 5, 5 => 0x410e51e140fd7e9140a888b2407f16d3407d6a3b407bbed6400f99b43fc3175b3fa294f03f9c631b3f74ac493f64dda43f4396623f17f88a3ea5db9c3e3fb98a3e3605ed3e098b2a3de5ec7b3d0879b83cfa15663ccb00793c8301ae3c71763e3c22f6c13bff3c4e3bd67d603bc895c63bbb847a3b3c721d3b16d6a93adf02973ab420e53a7b19c13a68bb973a478ce13a312f4a3a2d2f843a0bb87039d2dd003931fda4392412293921acff390c22c338ba8fb8384a7bcb3847904638404cb7383f7e4b37e2560737b62c983773f1c0376f0d4e376ea42337534c68373ffd69371eaaf937179c853715394a3708e18f367f2ff9367c95f63628ff00361afcc3
  | 5, 6 => 0x4a9aa26b4a8dbf754a7beae34a7740f44a33dc3449d29675499da0f0492e48a44890e115488609b94871a0044830590e48192e12481254eb47d6c38047d2020e47cb505b479548dd47951e21478711c747342e2d47047bcd46df9a1a46c6073046bbfefc4686641d46734ae4465f7cf2465857be45e6ec1e457feffd45682ee64544be98450eac45450a28c544eb8e70444d6fb74443117644108d9243b9ab4043a6fc7d4394df9143668f934364bade435655884313312742f4021a42eebfd642d9bc5f42cc082f428ee8454269008e424be741420cfa22420bcd924200e35a41c8c26941b3a3cb4179fd464176196a4170330b4155e85b414a64d9413a795a
  | 5, 7 => 0x56f22dc156e6ce3e56cdd5e1569740815685072a5665036a56598ffe55c0a67e55bb3a3655aa008455734f2f553cd749553597e35506425d54bea17a54b64d7e53e2bf0753d252d953c1530b53baaae8532ebd9552ff2cba52d933f752cac0c652b3c5d652aafc6151e2d9535189ff8d51714d5a512fc09c510234be50afbcd6503e5a8f503975d6500349444fde2df64fc94cb14fbf7e814fa859414f98a3694f7145894f4aca864f1f2cae4ee64e054e6ad6154e1b360a4e184a854de7daba4d54e5074d4b97244d21ddc54d18f9d84c7cf7cd4c4759214c03d1794bd7a8874bbb95ad4bb3d8564b9abe234b84b5634b5cdae14b48c9af4ad235984ab23784
  | 5, 8 => 0x6419e58063ddf70e63a29d2563965f366342ff84627e1893625cca3f624f39dc624db20c6238e26c61d48bb86192a2c86155e06c61556fa26105693f608ef5756013e8e85ff993145f7330105ed9d0645ea1478a5e0913fa5e03860b5df00b905de9e8515d65d8605d6406415d54f0445ced20135cc2c2945c77ddfe5c52ded45c2911fd5c1d262c5c10e70a5bb7a65d5b75ea935b0c639a5afc61dd5ae326345a8472ee5a6b39565a141c8e5a11eb0559e21bd859e147d159ae6c1159ad9451598ea561596e4f81595b54d6593749d258f0fc8c58ebce0158ea243e58ae7a4758a7ccb258981fe6583f532d581830fe5792bd44575ef2b657322c95571024da
  | 5, 9 => 0x70eca8f570e9895570c5b5f07077016c7052d5767011a1e26f9a57fe6f7bec876f7332ab6f351fff6f21a32b6f1465a86f03b41a6edd3d446eb8391c6e7cd6a36e231f4d6e100d6c6dd810946db7a14e6d0e68c96cc6ae846cbb9dc86cba21d06c6a09be6c2d1ab86c07a5646bf7313c6bd07ba96b77e4006b02f5586a97c6d96a5b043e6a21192e6a0b43446a09ab6d6a0364a769f5042169e42c2a69d54ec7699a9089684687516785d56c676ccc85674b814e67457f1c6703f87a66e8156466b9a47666aa13006691cd8f668afffb667d443365d7684f65d03d3365caf5c96547b83d6486515c6485fa72647e3c34647909ab647471bf643b9054641ffa81
  | 5, 10 => 0x7b55da847b34aee87b2455b37ae615617ad9e4c17aaa05d27aa6d8957a9a69807a49cf3279cdb35f79b374297996b51e797111e4795619a779120e817902a0a878e6a81278a1a3357878de0b7823d3e57802a58177cadc0677bb485b776f4c1877694e8f775d4f85771bb2e47715f91576ecba5a76dbcc9076ad8e60769252867692341f763f8192762dcde7760bfbe875e40ac6750dbdbd74eb1d9674665e9374575a407447e40c73e9ee0e73b42b85739a274b7392d8b2738294fa73729dc1736db8fb735a40c97327b62c7320ad577309a0e972e443ec72dfe97472ccddca728dd7317285ac41727c6c3c72264978721a7fde72184ffe718d35647184449a
  | 5, 11 => 0x84ecbc9f841790608411336f83fe1b9083e0e86683be73948356818c834d1ccd83289f8b830c14e68305683882de91dc82b3e47b826b96a68241dfd5823ac3fd82372d3581c7eb7b8143c930813c2fe980fccc7780eac69580c8be91807e3590807b27d780733463803eefcf801e232280092e808003de847ff1d36d7fda991b7f9f87d07f7fabec7f511d097f3c0f037ed4e65c7ec1de2f7e38e5e67e349cc57dfbfef97de94cef7dc006e07dbed5727dbaf8987d90a42e7d857a947d81b73d7d40653f7d1c3b8d7d0134297ceeb63d7cedeb8f7ce6cdea7ca545247c79c8f37c4fd3797c0330e77bdaf7a57bd2cc687bd1501d7b910e547b8918747b6cf969
  | 5, 12 => 0x8dc22cbc8d8c029a8d3a541d8d18d4078cedb5538cc941fd8c907de38c8dcfcf8c895e9f8c55f5c78c2989208c103bd18bdcb6278bcdeed98bc2b8038b92c5308b70f7118b68324a8b46e01d8b2206438b1945cc8af0ab5d8aec17698aeb65f78abb71488aab81738a6144a48a3c87ef89baa84d899003a1898b28c6897cb6198964e2ec88fe3f1588e7bc2d8892005f888dbc238874f4ce886a15c788547924884b49ac87e7dc6e87df250487adf3438766f00f875a804c874f38808729cf108721b9e88710ba1a8703900f86f2714986bd633486b43b2186ac63668647bbab8613300c8605c4ba85b97029852d99d28520b6dc8512a5458505da3e84fa9ba6
  | 5, 13 => 0x9973d90e9943563099343ef1992c2e8d98b0d8f298967d72981366e39805eff198051aec97a5cc27978dfd13976d8fdc9724f45796c3e0ee96b01d93962a671695f104d395d9e8bf95cc3afe955fdea495453b299519d96994ec7d2594824a649426366c940da7f7940a7aa7940146e893a6124593a40f1c92e83a4592be27a292af30f49283e3919220b71591fa59b191d01e1d91bf6b4391a20a5c9159d2b39157d591913db3a89131929a912015d4910fdbc9910c5e4e9101a5b590d462c690be4fc190bdc3cc90a846179041ce99903a45239039c3bb8fc9428b8fbea1b28f8bace08f09f0aa8e7de6f98e654a408e38987c8e07c1358dd3a2178dd298a8
  | 5, 14 => 0xa4daaae9a4c9aba4a4c9ab1ba4b0828fa4a443a8a487040ba4606c9da4588ae6a361348fa3545199a2ca2beca2bbc264a2b66518a2973eb5a26e5210a220522ba2091d5fa1d6c30ba1cde34da181cc50a1562955a11df762a0ea0971a0c1659ca0bbab1ea0ba591da08c2b87a02818dda00bc01f9fa4ddf99f8291209f66b6fa9f5c483b9f57803a9e9bccbd9e70ee759e29569d9df958389df7e0d09dec3d439de8586a9dbccf859d1dce5b9d00de399ce285029cd5507f9cd45d699c4437029c245c569c1e450c9bbff7509b9126049ade08fc9a94484e9a6242b99a5bee0f9a5380869a15d44f9a1018a799e4b8d499c15c0699a1c48a998f2dd3998a411e
  | 5, 15 => 0xaf5afb5daf559fd3aebee7baaebad87aae2f447eae2d1eb2ad5f5a38ad00fb3cace13f50acd4789bacc88e1bacc078f3acab4765ac98e4fdac5c223fac16953eabefa03babe3f710abb4de8eab9cf53dab7fa05cab5307f2ab33c077ab3098e3ab0f4335aaaa6032aaa6a654aa9b485caa9afec0aa523a50aa36a80caa2d4f65aa15bd78a9b3dab7a99be3cba958592da8e9f160a8ceeccca86ab180a85625a7a841b61ea82169cba80c6d12a8015856a7b25ffea7a53247a79ec8d1a7900fd7a779a3c4a733da72a72d3984a70f40d9a706b33ba6852b1fa679933ba62465efa6001d4da5fa807ca5f3796aa5b48c67a543e9f0a514be43a50dbc7ea4e7d7d3
  | 5, 16 => 0xb973ca79b906b97eb8f67f73b8eaada5b8e7a1d6b8e575edb89130aeb88ee9c1b867df51b8580506b8517d2eb838f19fb807928bb7fa4cbcb7f5cefab7b0b4c6b767d9aeb7123151b665cd83b665c3cfb65ba604b5de41cdb58c0903b55c6f5ab52a6a22b4f85684b4d6002bb4a668ebb495497db4712bdab44d7c85b443dc0fb43950c3b4346887b4260cbbb4203ac8b418fb21b41825a0b4146523b3b3ceecb3900519b38709dab378b658b36868b3b30bd572b2e0759fb2232b99b1f51695b1f046ecb1c2dd22b176a74bb13c675ab1309bf3b1252b86b0fcf8e6b0e3e1a1b0a8cef2b0a12b46b064866dafc0527aafbd3585afadd254afad739caf7614e8
  | 5, 17 => 0xc4c891acc4bbf429c4921038c45179bac40b0000c406bddcc4058cacc3fa911bc3f143acc3ef2980c39b3462c3981743c3945c14c35896d9c34e14f1c3285220c324f7c6c2c207b0c2aa51e0c25d9c20c21ea690c1f9e776c1cb5c7ec1c5a8ecc1bcc677c1b4b14fc1505a9bc12cf664c0d2d352c050dad0c0507e3fc028f64fc01c74a0c0176adfbff07b4cbfc09af2bfac73f9bf61446bbef9cef4bedd7d09bece728fbe9112f7be7e4d87be77c6ccbe5bb39abdb2dea8bd6cc694bd51ac16bd4fca48bd4a5e03bca48932bc9996ffbc5cf15abbf66844bb871609bb6ddd1fbb249837bb152021bb0dcd5fbaeae1e4ba9d1915ba5ba3f9b9fd86e4b9d788e6
  | 5, 18 => 0xce9d720ece6a41a5ce62e7bece61eaedce582c25ce4cd4fbcdc9c96ecd650e9acd2a8d9accabbd56cc8a1ed7cc7d89decc6b0174cc64257ecc60b96fcc595a16cc582264cc3f2e90cc20847ecbe9bce5cbda9000cbb0407ecbacf693cba2d330cb9a6bf5cb7e1fbccb740030cb68e727cb18b6c3caefc3f0cadee222cacdbbedcac4e174caa2e108caa2660eca81d65cca7ffecdca7969f4c9efc109c9d41f94c9bbc995c99d9de1c99ce811c98c52a9c955122dc930307ac9274a73c865900fc853efc1c7b1b106c786f7a5c7763c6ec70d2199c6d14c53c6a2a68ec62e6e50c610eb1fc5e5fabbc5de847ac5d2e0edc53e78dac5278a7cc4e781e3c4cf7f56
  | 5, 19 => 0xd84b2a17d841a6dfd827769dd8222a84d81c8a7cd7f58bbfd7d7ff0dd7c328bcd6c79e70d6b7c556d68c5ab5d5e98a05d5e8b0c0d5ab9fbfd5825d3bd5569ae7d5155a58d508bdd9d5069ffcd4fe2714d4e677edd4bf6bbdd4a29cf1d4a24948d43a5df7d4326c8ad41ae286d41a0731d40318d3d3a3aff6d38398e7d34b11abd3317606d2edbe32d2a642e0d28d49fed269ceb1d24616fcd1ebb3c9d1d116a1d1bd5017d18dcf5bd177f9d5d13f702fd13c0565d125dd45d111c2afd0eaa0a0d0dd4949d0d320f9d07fc59fd056c985d0337258d019b7aecfd99900cfa85f68cfa6f454cf5caec9cf34ae08cf186dbdcefdf0b0cefc96a9cebb67e4ceafc6ad
  | 5, 20 => 0xe128716ae0e97102e0918a82e08e429ce061582ae02d8233e021ae0edff06134dfd039d2dfc33224dfc31acddf8ee6acdf8bcd13df89a45edf85499edf6da250df5d9afedf42c2c6ded7bbc3de631d7dde56a8abde112df7dde6f431ddd9596eddb603d2dda79e07dd870b48dd014977dcc4adb4dcbc049adc7ab7e8dc69ba72dc546ee8dc317f7edc1a9414dbfb08cddbe80ee5dbc8b563db7b5a1fdb7842e0db77923adb0e381ddad93635dad416d4dac71949da994bebda631f59da456adfda26db19d9f8dd01d9ee34c6d9dbba3fd9864894d97e20f9d9642715d8ec3817d8cbc163d8a830c4d899566dd88c4f9fd87d4a65d87b0c1fd86d0728d8681e46
  | 5, 21 => 0xecb62300ec5cbeeaec5bd9a4ebf30a35ebdfab7deb8f2b5eeb7c5960eb6e7107eb0b71c1eb01d176eae8f8f3eaade7a8ea5fdae6ea1702fae9f897d9e9986614e96ed83be94aac45e93a5136e915a927e9157479e90db372e8dd6143e8c1bc5be8bd0d45e8ac38dbe89384c5e8617682e7e1f68ee7473e70e727e67fe6bea778e6809a1de67d043ee675843be6751465e65e6a76e6516666e63238cae607c963e568fc65e543e21ae469a3d4e4662a90e44a7044e43afbe4e428e664e3ea1bcee3c4cbb8e3b8c434e33915e7e3031a13e2d2ed39e2bd5321e2a38171e277ad2ee25695c5e2293937e223073ee1cea898e1c030ebe180fabde16ffaefe1589283
  | 5, 22 => 0xf4ee9b60f4c4722ef488e523f420ed77f3cfd39ff3b7ae70f3b2eeb2f3a55dcaf3a1dca1f38976daf380c6fdf37ef40df37947bbf33ca03af339c29bf32f2d7ef2e9f191f2bf90fdf2b48cfcf2ab4af8f271e426f2687a06f25dc9e9f24b7227f1bac33ef1ab5763f172f653f15fc6a7f14c145ef117ba66f1145590f0f66441f0f012c1f0e9bf3ef0e1d56af0ae0e5bf098f0a6f07ffba0f05c5987f04bec8deff79558efa1a532ef2d3753eee9c7d6eec980e7eea75c8aeea5b5fdee9c7ba2ee751b6aee66a2aeee5aa309ee3de9a9ee2ce9dbee1907f6ee00b962edb740e2eda95948ed477b1aed401727ed2da8ecece1c4ddecd10ccbeccbe1d8ecc940ca
  | 5, 23 => 0xfff3cba8ffd5859dffbea2b7ff78c109ff3f927afe9e6900fe9d1767fe8d61fffe8c9e70fe0a7c14fdc1a28bfdb498dffd924369fd1cec23fd121d1cfcef6183fc9d583ffc8a7316fc7070d1fc0a6c27fc00d4b7fbe41aaffbc36c8dfbb075ecfb39b6a4fac56575fabbedb6fa8ce68afa63ddaffa3828c0fa040227f96e64cff95e9d7ff953dce1f8f6ab77f8b3aff4f88743aff83d6d2ff83cda14f83540a7f7eb19b3f78b3857f71e05f1f6bfea5cf6b3fdaef6b2cf67f6a05ef0f5f92592f5e56675f5d6d969f5c2784ef5be4f5bf57306f4
  | 6, 0 => 0x76a3e3a0740f978073439a6072c37f0071ebcc60718331806e4120e0670b57b065f93050646c28706416a7c063edf000630c5f605eb793805ca30a40598ab57058a951705810d2f057fb2bf056b0d110565955605615fa305495b4e0530aae704f262f504e2924204a89199047ca95c043aed2d0405a80703f1a14a03d0636c03c398b40369fa9303552af3034974aa034592de033c60d90301794a02f0d43f02d338cd0271b829022760e602161a400200e1ab01f6cdcd01e896fd01e2382701d045a501ba37ed01add9cb0162875001377918012efadf012695dd00c7ea7a0084b00c00845f98007d3c6c0073dcca003e0bbf00380af6002cacfe0012918d
  | 6, 1 => 0x135be6a31347a8001344de6f132bec1813115dd91305faff12c9a22a11e167d3117b2fc8114d5ad8113550d4111b48b210d6ef02109d42dc1068952810222f10101ba3370ffa424c0fd884570fbc3ec70f8eb4710f8522ac0f310df40f1f3e670f093c530ed48efb0ec214200e44f8140dbf8aff0d7a66490d1429d60cc2b9be0c27c1900c16c1c20bda5acd0ba0dac30b7562550b5c18b50b541b320b49aa7a0ae7e3660ad193b10ab401920aa28b4b0a89bb260a27e7370a0778440a002cf909c1b9d5097f4255097e0706094d0d15093aef850905867808defe500887ad0d08497536082a1dbb0816162107f604e407f07a43078fb7a3078459ab077c11a2
  | 6, 2 => 0x1e58e5ba1e4d301b1e2a08331dfbed141dc63eb81da6a73c1d774fe61d0e08481cfe78c01cb7f88f1c4a55d91be1da131bdc203c1bce87a81b7c33e31b7a5ef31b4cd9551a8361fc1a5c9e461a4ac66f1a2016841a11db9019bd042019a55216195579ee193c3ca218d79b9118cd807b18c133bb18a1f77718917f9418836164187f1159187e67b518729be3185e1bcc18372413182f8341181d4a4517ee41ed17b0df041787b506177a9dd217734fe417729eb217315ac317304e85167d5873167b58e8166032d6165c8824165bdebe16541029163ab96d161ff92c15ff4f9d15f62e5d15e9a9cd15b202f5152c4352149db8041458dda81418b8d513c9772d
  | 6, 3 => 0x2c05dd8b2c017f0c2bde99f52bd7933a2ba9181b2b38bd242b3018542b14ecb92a9692222a6adae02a57c6632a4452b82a410c0329bf13b429947d75292d13082884112e285c234b284cca4a284533b4283e026f282d84df27ef374e27dba8cd27d9abbb276f0342276eca5b26e5072726bb47ca26b622e0263e9ca22618d46625c57df725268f5824a9d25f2498b3e6247f245e23ed20eb23d86ba723d3af232369732c2363292b23132e3322c988e522a6f5ce227fb629225101ac21b44af321b2f1742123b703210e1bf42104769e20aa82512047652620171dae2014b8841fd5a3fc1fa76a351f506f3c1f4ecfbd1f3289d01ee2ebae1ec41a3a1ea9381d
  | 6, 4 => 0x370d4d5a36f3128e36e1ee5036d1397b35dcccae35823129357064a434c6b34034b6323934b2106534a7fb5e347ced3934640179345c6ebd340c055d33daec2633357e1a32be52e332ba0a99329bc222329818b032761b3a3259fc2f323bd53432008a2931c90d2931c6809b316f16ee314194a1313700c03105544631050b9e30ec2a2230e9feb830c5a1fa30ac81b43084bfb530341d6c302b1b4e30250aa23007fae52ff258ac2faba18e2f8ea5fb2f8a41a32f71dd062f65e0d12f0aa1722f0560702eea1fd22eaf42e42ea84b212e41a82b2dc3a2552db8bd692db1341a2da389fc2d8483e62d6656692d4f6d062d47d4242d1957f72d0c54cc2c5b3a6b
  | 6, 5 => 0x422b9234422508f841ddae2341c9e20c41c6404c41a8740e418dd5684181476141777e734171a9464118fc9040d19f5740c1ffcc40650b5f404e605b404969473fd129013f97a7633f7d1b763f59f38e3f553ae83f4be5e43f0b3c833e832efd3e735cb03e6a3ca63e51fe3b3e4282683e3c3a5e3d9470b13d893c783d8337053d3209773cf1310f3cea3cd63cb3b2033c8301ae3c5f9ebe3c3bedf23c147d313bffa80b3b856aec3b3ff1483add07ab3ac5a44a3ab7b46f3a760c483a34dc653a20d44e39f6d3fc39df606639b1313539a6d15b39485204391e2d4838b6fcb93847fd7638256ec9380246e137bf304d37ad6894378bca19372c9e7e3716c0b7
  | 6, 6 => 0x4ee18fa94ea516404e6b47ae4ddb20e94db6a6024d704fb84d24cf014d24b39b4d0203e74ce93b0f4c3ac3c24c3100eb4c2b32934c1e92b04bbccb9c4bb7247c4b7147b94b3259c04b0cf1054ade5a0e4ab453ea4ab237844a9c955e4a993d914a95a8aa4a943b914a56d0d44a1d4cf94a026ac849f0f5dd49a5c57f49a00472499c33ba497cb5a54977f7c3494fd5c44932a5124926b5104899c9b04865bfc6481b77484812b4bd47eb6a7f47ab7327477a04a746bab8f7468c48ae45f6f37045e6ec1e4560dbfa44eff87744e31715444c279643e02b9843b644c3437826e343668f9343347cac4303a43d42eebfd642cafe9042b0ef4042a2c54f423b5b54
  | 6, 7 => 0x5a4d4c4e5a41914b5a1ac1b15a0a5104597e4a5759264a0458ec8b5b585907565857a885584d30d8582605bb581ac11657ce9d90578a63af57617b265745e0fb57258dfa571185e356b21c84566f838d56154162560053ca55f546e3558a2da6557f5c91557159c555464376553c00f3552e77ce55034bc255023c2354ca945354ca777a54aaacd354991a74547c7bae544f971e544c135d542533df53b9ba0953b79f14538fbbc5538bf79953115f1c52ff7b5d52a254c051ed12b951daa47e51ba10ae5178dd6a5107b5a250fcb6f250cb9dbb509f321e507743e4506be5ec5032b7024fdf72b24fa6fc934f5a6fd74f28f6bd4f1ca9f74f19e04a4f08de64
  | 6, 8 => 0x648c92986443b91b6410c46763f43fae63d9d96f634cf6e16343bb8462e6d2a662e69bc962b5130262ad943162a8e978621b800f618d7505613cdab7612ef5ae60aa9b69609f8a34605adc2560486dea6042a3c66019e8a96000e6515ff44c555fe6a6d65fe64bec5fcbad5d5fb4db715f726dc35f4b38215f24cd995f16df6a5ef5b1065eb927d35e7d129d5e71f8f65e66a68a5e4f913e5e25d62b5df820a75de36efc5dbc61a85d5c804c5d5b9bbe5d54d8925ce587035cdd95e85c7a379c5c11fea25bda7d1f5bc18fd05bc01f385bb6ae6a5b8628b65b7406d15b4dc34e5b4294515b3aef915b0f4bc15b0c25c35ac8f4145a85e4375a791dab5a626444
  | 6, 9 => 0x6e3d51666e1eae1c6dff34176de3db126dde1d586dc805dd6db1f2b26d48baf76d40830a6d19a2926d08329a6d0490da6c4ca26f6c34e8b96be43f456bc406c96baa68286b77266a6b7222506b6871146b3ddf536b0a9be56b0167e96ab50f936a91e72b6a498d116a1235de69ff206b69a9ef5969904ec96974567b6967eb0b69533a19694f9230692a38ba6921b28068b84301689eda76684733c46846ca4667b8600567772902675b6b3c67112ea7670c881e661766a5660bb39465e2d79e65d9ece265b4e9b4658297b76579562f657474fa656f7fd8656ee7d0655d956e65481c3b6526ef5e6515d9bc64ef0a7e64ee53b464d0e08064b1e0f764a0b75a
  | 6, 10 => 0x7a38ec4779e27b8e79db45ca79a0b4587976ef16796c4bf67961abfa78ef2fea78734632784a37a47840547578249e1f77eba8ed77c76e4b772f1992772d50a87715f91576b1ad377676c6d8755e396875564e4c7548b66075300ff7752f466b74e90b4d746abb4c7464cfc57419cff9740bdf8c73e0c0d87380db54737c6a24737c5ca47370aa587359f688735267217349f420731f651672daa30872aa17e272592772725227b4722f281471e224f471de717c718aa5b6711e7d8d710d58ba710c9fe070be408b70830f26706fc19e7029defe70268df3701c39856ff7ece76ff02cf26fc7ff896f4507cc6f43fcf06efa09de6ef495516eaac2436e9cb3f2
  | 6, 11 => 0x83822e07835c35b98356818c8311509183103f5182f9f12e82e71c8182a5ac24829d43448284318982771924824e470382378d0781ba33e88162bb06815ebcb88107064c8103242c80f98ac480ab2f3380a23af18094d00f8076a51f8073565a8060e81f80420fc28031db5980240ebf801009e77fff210b7fefa5537fc97a917fc409ec7fa7a22f7fa1e4517f46c4c27ef8fb767ec9998c7e78e3fe7e7055447e1784857e0684b77df986fa7de94cef7ddb12777dd7e6017da7babb7d74fa817d68889c7d4b8dba7d1d729b7cea82c67c3be9b67bdf88aa7bdd82ac7bb594727b7956747b717ca67b4af47e7b32c04e7af802c67ae61f077ab4ba787aa2911b
  | 6, 12 => 0x8ee28e858eb02b828e8f081c8e83e6ba8e725f848e26e5f78e2523348e236ec98e1f488b8e024c5e8dc2b77a8d4439188d3235368ced8c018ccafa828c8c0cb28c1584278c00ff9f8bdae3588bba63a28b974f2d8b866bf28b6e36028afedf508af32bff8ae435ad8adcb2af8ad9dab48a8f8d228a8af92e8a519ddb8a0a542789de04e289db54f989cec5d188ed5e9788b0a29c8864a7b7885da751882c72f588290ca4881d533b880e400c8801132287daefff87b9eaef879a85928780fd1c874f3798874752008731dbcb86f92df18697e97e86396a27862496c98604fe9385cc621c855994168557446b854e5c468535593584cc5ff98408a2fd83be7394
  | 6, 13 => 0x9922190e991661229911e12f98c01ef498b5e8a7987666639869b2d0981d93ee97af7624979436cb9723cc689617cd33958b4da69570bdb9954993d295422ca8953f9b7695361044952250039500463c94d3f6f794cb17039489e1e393b38478938584529367baae935dca14934f2dc49312104f9309a0c392f6b09392e80b9392d511ab92557b27924ad8ac92481e8091e8638e91d01e1d91c638fb91ba34829199b1d9918e0a45917c4a279148d2e59129b3919121282c9113dddf9112e78990ad385e90a96f1590857e2090304c028fea0b5a8fd08c078fcb549d8fb8c4298f95338a8f79fe768f74cfb88f6c35538f4be6f88f1caa578f1475508ef463db
  | 6, 14 => 0xa3f6d802a3ed7a50a3d12017a3bbbadca3b64390a3a3d9b0a39902b1a34fd1cea2d9c1ada2c0b485a296fa28a21a1d1ea2102d77a200d8e4a1de28c2a1b5005aa1a60776a190249aa1896327a1755e4fa153fa1aa144a119a118f062a0b5e7eca0b065cea03327dda002773f9fde38669fa8e6f79f67cab99f2bfd249f283e9c9eed58419ede2adc9e7e623a9e7b79159e31fd9a9ddfb5f09d7b1b0a9d6407ef9d1ecbc39d00bb7c9c82001a9c481b699bb551fa9bb2b9089b9126049b80288b9b6995939b5a8a139b4a03ce9b27740c9b0b31259ad0a5d19acefdca9ac146b29aa875a29aa6da719a3cdd369a00616199fc4d6d99d8868299d27186997f147c
  | 6, 15 => 0xae7a07f8ae0cd59aae0ad301adc8f520ad9fd22dad897d08ad803063ad6f3095ad4bf448ad40cc1bace56478aca10b94ac451088ac340d59ac2dfe5cac227d08ac142108ac02f422abb4f5adab5137f2ab4f6ab2ab108e8fab0df03daaf89831aaeb2637aa5dbcceaa4ba25eaa1e30b1a9a12b0ca93a4f87a91f3f57a8f94926a8a6d92aa85c2568a838429ba828d354a81d779ca81a11e3a80dea1ca80ab269a7f6ad91a7e36707a7b2ffc7a79b68e5a78dbdd2a777799ba6e386d1a6dd46a1a6cf5ee2a6bf7766a6ae6cdea6ab49f7a65f87a8a62441a1a5d0888ea5bfeaeda56fdc20a568398da4f1c4b7a4e97b5aa4bc745ba4b545d0a4acb5aba4a14780
  | 6, 16 => 0xb7c62c7eb7bc51e7b78e6104b75b4782b749d50ab743a4c1b73c469db7390df6b7328aa2b6ecff02b6d44b89b6aa0120b6a78110b699ffd9b6930ab5b686bea0b657965ab6205a17b607c8a3b58ff299b58af7b6b574c2ceb53fe080b4f8f8dbb4f77edab4c201a3b4abb32db4a19ba5b44ffd55b3af8b3eb34b2de9b2ff0641b2b1414cb2a00218b28e818db28d890eb28d777ab2670bb5b25ce461b25bf2acb24ead91b242d2e4b2225422b221e6fab1ced957b1b5697bb1705a00b16c7579b1441548b1164a17b10ab2aab0e07b05b0b13b60b090a966b08cacd4b050f5d3afe7b6ccafb3d215afa08e99af8d49edaf6596c9af4f83fdaf46fb46af328422
  | 6, 17 => 0xc0ce6221c09e976cc05829f7c0507b35c03ca2c3c0151c31bfd0573fbfc09af2bfbd76e4bf9ef494bf61e8f5bf48cb35bf217106bf1a8222becb0a92beb90397be93f34abe44abafbe3611fcbded8182bdbaa9f5bd7806c4bd462f5abd28d052bd022278bcf80b4bbce2a463bccf5b1cbc9eab44bc6b0468bbfca04fbbf9ab81bbf13299bba480ecbb9554cdbb719250bb61a1d5bb2d697cbb25780fbb1cdfc7bb0d12b6bae31557bac9ea01ba949ddbba5ba3f9ba539a30ba0abab5b9de6b70b9d39e8db98d8a12b9805583b96b9d0cb9007d4ab8f9a753b8f98b33b8c42226b8aa7becb8683e8db80a3c48b7f5ce37b7f2d746b7ea703fb7e59616b7d054ce
  | 6, 18 => 0xca9083c2ca88bf3dca85d2b2ca2c216cca0eb196c9e50fb1c9c5f8bec949a14ac93a9dc4c933bb65c92b44c3c8f07122c8a6db47c8897092c85246a6c8428493c83d4dc7c80a8f14c802f5cdc7e9128dc7d9c888c7d96678c7c050a8c75463afc744158dc72a1d05c6be7919c63bc52cc61d4f36c61c598ac610b044c5d796d4c5133493c4ffac94c4e01518c4c891acc4b488dac48b39f0c481a6bec4776313c45908e7c42a308fc41b8996c3f26607c3dd32a2c3c7fa0dc3bc53e5c3ac2ab9c330bfd1c3248b03c2b94e82c29d9c4ec2940a89c2748c74c26b4e65c2477e67c23ae89fc1e2f117c1e22effc1c72259c1790861c168b7a4c14ebd0cc13d0596
  | 6, 19 => 0xd4f22b45d4ab0312d4995e8cd47d3f94d43a869fd3ad3bf3d3a95889d39ccd5cd33876a8d31eef6ed2d1c9e1d2b65212d2a3e3d7d290422dd2722b00d2421cc3d22b4061d21b972fd21a6187d1e8306fd114908ed10a0e7fd0f1b7e3d0ddbfbcd0ac4faed06b4963d06626b0d03db7cad02ede41d027cbe8d000bef7cfeb0639cfdf5c60cfdc8b39cfb7f639cfa9f353cf548207cf418630cf28a52acefa0b6aceedf0f1ce8e225cce3a49f5cdf4b5a6cdedf35acdcf5bd2cdcaa0f3cd9fe2b8cd74fbe3cd6e68d0cd681feacd646e7dcd2c30decd25444fcd1526e2cd029b64ccd45b73cccc8a9eccbd146ecc631584cb7048adcb69fc21cacfa906caab1e27
  | 6, 20 => 0xdff06a95dfe9b6fcdf9bd708df84bc1edf83f4c6df653e09df363f3ddf3078b4df131b76dee996a9de43b0b0de03ffacdd846967dd716e24dd63aefcdcde2284dcc9e4eedc7c286adc74d112dc6795a0dc3cff1bdc22322fdc1c47aadbf99c90db962ee8db3264eddad0f174dab603a7da98694fda97b7e6da884c1dda769c1bda5a5ac9da4fba54da29768eda07a48ed9fd3848d9c01ce8d9bb3603d9b29c82d96d950cd96867bad950d56ed8c239dfd8af2972d82c4819d80d915cd7fe104bd7d4e0efd7c2f610d78489b0d773401dd7730725d74fc636d727fa7ed660aba2d66035dcd6484961d617c7f6d5dcd35bd59f3171d58e9e06d58675d7d4f3c4e7
  | 6, 21 => 0xea485357ea3b865bea291820ea2064d7e9d6c6a2e9c7510ce9b79b0ee98443dce9726feee95e0499e918fde8e8ab1722e8821dd7e85a0860e81327cae7f1e0ade7d59b1de7c6c1bee74804e4e6e2d17ae6b1ae3ce65fcc48e6546e50e6536152e64f7d85e64df43be6447c58e5984971e58f84f7e542f83be541aa8ee5117f21e4dc1614e4ca180de4854eeee39f2e66e3963e6de38c408de323e6a4e3038371e2fd77ace2ef0554e2ea272de2a38171e27f19f5e21ac341e219894fe2067e34e1ef6493e1c9bdf2e1c1513be1a29812e1a1b5eae1625649e15240b6e1426ec0e13e415ee1025bb3e0ead649e0de093ee0c6e272e07b4dc7e0551cf8e0305efa
  | 6, 22 => 0xf64d0fc0f6436489f6418703f615496af59dd1eef585ad9ef56a71faf4fbad49f4dd8d7cf4929433f421cbc3f3f57c7ef3c9a136f39374b1f34a29a0f3498f0ef27f4f9bf26422c5f1cc055df1ab5763f1a30c32f155be5df13044f4f10f47bbf0ea8dc1f0b17c78f062188af038ea50efe3320aefc00a22efa703a7efa31478ef8bf042ef554b37ef042341eeac3313ee64586dee35b93cee13701dee12c54dee066d8fed2e695fed2465baed23d1e5ed208075ec9aa4e8ec65be9fec5ed828ec40f0a9ec1903a0ec10d439ebed4b1aebdce7faebc264a6ebae9db7eb92ce63eae3ed3aeaaef5b2ea8ccb1fea8a1116ea843ff8ea7aae33ea6761c5ea5b301e
  | 6, 23 => 0xff8c10b4ff5f7397ff5b8913fee9bdcffe70fa14fe28e912fdcc9ce0fdc4925efda4bc6dfd977f69fd895fc9fd6ad5ccfd5fb166fd455a84fd03f230fca0da56fc7d7b9efc7a55f3fc672583fc381369fc02cecffbf1c7fdfbeda581fb6b201bfb2a5f25fb17f0eafaeb215efae0af42fad792e2facfb439fab629d6fa9f2120fa90ea50fa65adacfa539259f9f5fb7ff9e83ecaf9e2cc39f9dbc29cf99e9bb1f914bcf6f908f181f8a741d5f89b5e56f88078e9f842eb21f82c034cf827f878f8245b74f7e56070f79096fdf7735251f7682c13f718e08ef70efb9df68f97b6f6570751
  | 7, 0 => 0x19b15e68196926bf194d07b418bc18ae18b98c201877a3171862227317a40f2d169ead131681b18016811ae01658ec56159b56a61579d6e914c25be7147be17a1444561114352eb41412925b13b478a21387a9d512a155e412766fe6122bc8a911f546a61191b1e01157a490106602d21000623e0f4142b50f310df40edcd7070edbf9e70ecd7e060eccb7400de1f81f0dd0f89d0d7862cc0d31a8270cbae5ae0b8bbf6b0ad13d330a6ce67f09dedc1809d69a7108afbeb20801277907852a5a0737ed1e06c8af81059994e10545f51c0544cdf604d4576d0499b2c104008a6d03cabac203a5f4b302cb099501c0cf2f00f26ece00ccee94007bfa2a002f4827
  | 7, 1 => 0x31b30d7c319de39331701ec53150d6fa31438387313507a63108813230bf5dbd2ffd69612fc81c1b2f75dc922ee5f83b2ce9fef52c9d909e2c2bbc8a2b5379482ad2a9b42aa950482aa4095a29f7564d29a772d929667be1292e66d928b3923e28a5bcb4288a2e342880e0ed280c081526f8d6fa26f479f926c74c062668afb325db464a25211cc723d9aee42326239722f2b39022e30d8e2232fccd216845b420c3fe2c20bd10b4207787b82039fdd7201138cd1f601c511f33cd0c1f18d2c61eb180c41dbda0291dad523a1d26fbc01d0c61251c1160c61c02e4e51bd38e271b9b06e31b22957d1ae554351a93f4c61a28899f19d77d6819c3701b19c2d805
  | 7, 2 => 0x48be36e9485c142b47c09368479da6ee479295b94788a667472d13a346f3f1d646e757da46d9577146cd9c5045d1eda1452bb7f644aae862443331984422c4e743cfd02242b0eb2342a809fe419ad8b2419260b7417604ab40fd5c893fd89f2f3f1911403f14e4603ecde4943d628f123d607a933d32d0403d084ce73ca8ff913c394efb3c2af9bb3c153f903c0c48d03bbd9fd83b8c25f93a478ce13a0064ae39dbea50399835713922a460376a4f6936df2b51369a6943366d394b36496b5d3627b04f35ef337535db239335c89bc935a9aa7935958136358af98e3578c84e34bd92e3347e06c63387c5c432b9d019326a887e325683a631c1895d31bd3e1b
  | 7, 3 => 0x5fecffb25fe64bec5ee65ec95ed2ab605e810ced5e4e7aea5dfca3715d984cbd5d3edab75c7fe52f5c7dc4e75bffbf115b69bf095b53dfd65b1760205ad310425ab5abb15a910ab559d31add597ff8b9595bb8d45901f2e357c46348575dd378571cea8356c7b29455e7a0d655daf933555e780a54f23f9c54bb1162545c920b53e4bf65539a73d9538b1ad852bef5e252652dd55264f30151f4736e51d26b815169512f511c8af0510cb0e1509f8ca3509cfade50429db55015e3964fb0e21d4eb1e7524e4f535d4dbe06b74cfebf194cccf8674c8d80f44c8364a34c6505a34c50a0f34c42c72c4c034b734c02950f4be8d2df4b36c4a04b0d46544ae5bac3
  | 7, 4 => 0x7670aa4e761caa9c75f2a47875a3370774e4160d74da844874bb06337437449d73ba132f7359c7d67278be207239d8cd71e3fb2171cfbe3471cce63971ca993c70f150466f7a8d556f36b6b86f1f7e7a6f014b916ef5715c6ee55b736ecdfb846e6a20686db5f55b6d7263e76d6359866cb455396bbf6b7e6bb673cc6afb3f026a75398c6a498d1169904ec96941528868866d45684cac42679e3ab8673df8996724e6de67108e5266c315d265f604fd655e0be1654357416535248a64f1090064bb1a686438425e6430b85d63ff7f4763dabd5762ec404962a89ff7626c61f9626aef0c61b3740a61b0ce8d61356e3460c081b7606aaea560546a1f6013f455
  | 7, 5 => 0x8b992cb38b33f1af8a1d4ea2895dd9a188c8f860889ee77a8828e6b787d517c587aae0e187263362868b6671861a5c81860a001b860744a285cf5b4385b3ccb185a3bc0f857f3777855ede98852f6aa284fccbd184d2c17584013fe783f3378c83b31a7d838b816682843189824ebd7681fea26d81f06d1281c3b15681669c63812fe8bb8128f3f380e8968d80cb92078077f71980292f757f129df97dd7bdf57d2b63477c3a52057bb594727baa367a7b3302f57ae54d217a98c0657a6d1da77a67474b7a5ac6337a1fe03779db1718794886ac78f4f69078e4f5a2787e65d277e48d2577d5519e7799289e776f5179770282c076b0ffbe76abcfae768e6365
  | 7, 6 => 0xa888922ba86c13e6a85bc329a7de7870a68498dba67110dca64e8b36a6183f77a5f30b06a5ef21d7a51206f1a4aa9c84a3ac4ce7a37ea8d1a258df4ea10a5eb9a0c6aa12a0275bdb9f55f5239ee8d9bc9e90b7af9cee05e09c82001a9c26fc249bea8a5f9bca85189b94a72a9b63f5489b4c7f429b384ec69b2c66e99b0132a19ae5ef729a385a6c99ca9ecb9941b9169914f27f98fd6fd798b9baf898a953c097228fd395da27c2956af0e495546bd094ffe11f94ea21509492ddb29460030e93ffe5d593d86ffd93bf864e92b579909242763790dec3a290c0e84590943691902d5b0c8fcae3268ef731fc8ed4acb68e96f8e18e6a85208d44af8b8c1ee608
  | 7, 7 => 0xbf75efa6bf42ed9bbf36d5aebf0f5fd6bed51344bdf4d4f6bda29274bd4fdec7bc79815cbc58e120bb9f4a6ebb6e9c90bb318130bb214498ba8fd8e1ba421ab1ba2b822dba11faf3b9ee7c10b9653685b9534e08b8db3bf4b6498d71b5f8321ab5e0fc76b58fee69b4e018a8b492f31bb40e899fb40c0b47b401a675b3aa32ebb3a2f845b37fd05db2c1d4feb24f2404b22c729db19e29acb1838f47b1447d4bb1295a81b0bd8805b08dc948b0049811afe37ca7af99e6ccaf359018af0a244eaeaf7316ae3841bcae08364cadf62d26abd3209dabb1a6e8aba7945fab7128a0ab07cb1faac32e09aabb0592aa7319c3a9aea5d2a99d0106a8aceb64a889de48
  | 7, 8 => 0xdae1e332dabcacbbda5a94e6da067d68d99d6794d98ea32ed90e7f38d88a44d6d848c9e2d7fdd228d7c5a81ed747a248d64ef1c4d6363344d4ed6f8dd3984a92d358ca24d2df04a2d2c7c583d2a1a93cd271ba71d1c77aa0d0c9d227d0bc3a17d0774f61d0657b73cff609b7cf352890cedaf033ce16f6e3cd7d2942cd52d7cdcc39a4bbcc2059facad7f953caccec61ca1c7b6ac9b9c9a3c98e47ffc972257ac90dcec6c8e27018c8de18bcc8a2587dc8357a45c77e7691c724aea6c66c1ee5c63fb68ec58557c3c5825014c478a8efc460699cc3d12e09c3827a75c3753fb4c3254894c2621cf6c2157f87c18ac36bc169a7a0c088584ac060a091c026c9e4
  | 7, 9 => 0xef96d1c2ef30b695eeca28f2ee82c328ee18b783edbb678dedb87e68edacebaced98e6d4ed95a377ed6bfb6dec7b5624ec674e0dec663512ec58a0dbec23b66cec01c0ebeb8ecbc3eb7c0bb4eb5f51f7eb406b8feac36ef1ea5d0618ea483678ea0c031de9e3dfc4e9d243d8e9877a69e8f3ed30e8dba282e7baf5ffe7311744e72b167be6eaac2be6527f1ce62165e5e4bfa865e45de151e4386609e27a972be2760958e183f5d5e180fabde08821eae0637ff5e00a1c14dfea03bbdf9a4d5adf8e4de3df3e7096df38964edf35f6a6df1b03fddec06ac0ddef91daddba2f26ddb2f137dda3d69adc9a6785dc604a5adc52138adc06615adb7c6105db27b5cb
  | 7, 10 => 0xff37a300ff123350fee14d72feb99d2afe777aaafdf4a2a0fda9c5a0fd533e5bfd2dc956fd1304b1fce97b37fcd4c3e5fcbe9363fc68aba3fc4e4806fbadfa39fb6d2ecffaa3a2ccf8f9194ef8ec2452f8a2ddc1f8a2bf0bf80adb2cf75ba0adf5b500def542c7dcf4720bf3f3c7c120f37b9e55f3181916f267177bf2218e7ff1dccc71f115e762f071128bef975975
  | 8, 0 => 0xfe971ab2f9554771f61649e1eab44034e8e0e302c7c050a8c708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430b40748eeb3136853b158ad0fb03b1c5fa4234630a0e187958ff96af68302b3d677cbd18269904ec962a89ff75df820a74e31041e46d9577144efaef6448b58423ef2c9303ddfa6723ba4536029b5cb38242a74e01957081117a485a0167ebc1d0bc672780b486ca2
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xe430a8600480f416111432500400c22286498080000404c9200000006480c4060060545434c10002c28064980800000000000500208a01926020051548434c1000a0a286498080000008c92030009020a1a6080046140324c0638a200464a008010d05841304002808a1926030d2641610501000000000000371114008c94010028a8a1926020010500324c0c00000000000180000404c92032421a0b0828080034441214c0c006482420981f111832402401c22828a192802000000000000800000000000017118500c9401
  | 1 => 0x868824080005802434c1000a0a9086982000c90590430100000000000100052002434c1000a40828698200118510c9301003280121a6080032402410c04000b21a409820018c4540a3070028a86902608005610d028c1000000226490180000000c910300000a221a4080045002324c04002c20064980800025150d30400228a09926029d06016435013b02081486a02750c90090440100000648824060050545434c1000c019282180800003240220300310a2a1a60800000c900880000000000000200000104c9203
  | 2 => 0x32864a086020002940434c118a4c0aa802038011832402301001908a80460e006550c008c1c008c190011838010d254413040000020a1a408000000632480c00ac0148698200000000000090013020a1a6080005548434c1000c2192011808010c01802307003188a80460e0041016324c0400c002c86982001400190d304003008690260800000d120480c000000a6490180000140c020a003106a8046160016402434c1000a20046498080002450c9301000000121a4080056441434c1000208148698200000000c9100
  | 3 => 0x4a21926020020545434c10000500c86982000180590d304001320121a60800454c8008c1c000020064900800415210d3040000c0121a6080052141434c10000d19282180801484344130400288a0992602000000232480000ac8048698200118354023070002c64a08602006150c008c1c008602c2098380144454c930100000688044060043441028c100020a80869820010d25041304003106a80460e00048c8008c1c00c022a0518380180434483040002c0521a6080026416434c1000a028286982000410090d304
  | 4 => 0x32a86882608006210d008c10000d2286498080144450c930100004868906080063505028c1000caa1a409820001a32002307000820b21a608006210d104c10000322864980801490090d304002820521a608000014032480400000a88010080118100c9301003008a81c60e000000031440c000022864900800002440220300014868826080052145434c1000a228a64980801410190d3040029a0520a6080005806434c1000a400c86982000065010d30400102a021a608000080a434c1000c0a1a209820018d45402304
  | 5 => 0x8a81440e000000020440c000022a64900800005250d20400000829924020001948434c10000002c64900801804344130400000a2a1a408000000604881c0000000608818000032002207000000521a4080041002324c04000028086902000003250120100000201924020000002310834000002c8690200000018c920100000a219240200000c941080400a429286982000000190d204000140121a6080032504100c04008a19220180800005210d204000900b21a6080056041434c100082192011808010d20441304
  | 6 => 0x2900120a6160000948414c2c00000aa801058000043406204001928200c6020000000300428000000464900800002150d20400000a420a40e000010d028810000002886902000981550030700000011884140000948414c1c000028a6490080059400c530b0000009192402000010502881c0000282869020000032500201000000121840e0000141324804004c0aa80185800004344820400000821924020050148434c10000022a01102000000000000c000006482440200000c9100804000019201100801804540a30b
  | 7 => 0x4a421a608000014132081c008012a01185800060590d30400292a420a616000010000882c0000000800808000025041207000006480c4020060548414c2c008c9aa01182000025010d304000b28018a60e00000003004340000200011038000035402204000002aa0040e0006948414c1c000021a409020000000041103000000101440e0006944324c0400001a8209038000043485204000000b208402000014d414810004021a4098200000514c8207000000120840200400d5008c1c000d29082985801003540230b
  | 8 => 0x288091926020040548414c1c00002082010080000048c020700310a0a1a6080000114100804000021803103801015210530b00000648824020052141414c1c0000290629038000041002201000000000001a000000632081c0000210031038009443441304002900b21a6080062105204c2c000001c01103801884148130700034a421a6080041144324c0400a4a908298380016450c930100000868044080052002414c1c000021801103801485050530b0000080992402000010d10081000a02886498080144058c9301
  | 9 => 0xc202000011421481c000018a011058000040402207000002082440e000010802882c000002c82903800004000620b000008a8044160000000324404000020062905800000010d104000004a024416000014041482c00000000908080000400412070000000208202000008020482c0000128209058000020081207000002081440e000010020482c0000000070850000000048104002800521a608000004103881c00a22006498080181521053070000c0521a60800200d5008c2c000019282900800d54000230b
  | 10 => 0x8001440e000009500881c000002c20905800000000a104000000a02440e0000000104410000001482903800004204120b0000020a10416000011500881c000000001081800004540a20b0000000000014000010020481c000018a01103800004208520b00000030044160000000018428000018a09103800003540220b000008a082416000004102882c000000409105800005210520b000000110a40e000000a00881c0000000030820000000908207000000000000200000d500881c00000000108680000400c5207
  | 11 => 0x2a80440e000000001840c000001409103800003150820b0000080082416000009510482c000002c20903800000280220b000000008020200000003104280000082091058000004802207000008a102416000000241482c0000000010838000041006201000000008021a000000a01881c000000000003800000000210100000a020a40e000011420481c000000c01103800004504120700000000042080000000414410000020003103800000280620b000008480440e000005500882c000028a84103800000000610d
  | 12 => 0x8a882416000009500882c000021005103800000188120b00000000042140000000314410000000c40903800000190920b0000000102208000010002882c000001420905800000004010a0000000000016000000620081c000000042881800000090820b0000003210416000000231481c000010a05105800000188020b0000084102416000010500881c000028a84105800000501220b0000001082416000001641482c000000c091058000042081207000000018821a0000000038434000020a051058000001908207
  | 13 => 0xa0a0a416000008110482c000021042903800004200220b0000003202416000009404881c000010220903800000080a20b0000020a12416000000a20482c000000482903800002010d204000004008240e00000c520481c000001482905800005250520b0000040082416000000004841c0000014409038000031480207000000520a408000010810481c000001462902000004008520b0000062814416000001210482c0000000050838000010508207000000910a416000000204881c000018a84103800000281220b
  | 14 => 0x20a1240e000014141481c000018a4010580000424c5207000000a014416000010110481c000002420903800000088520b000008a10a416000009510481c00000146290380000404c5207000004281440e000000a40481c000020a40905800004044120b000008a88240e000000642481c00000146290580000414812070000084a0a416000000a10481c0000014809058000020105207000004020a416000000000842c000029282903800000488120b000000320240e000000001841c000002440903800003141220b
  | 15 => 0x20220e000000031442c00000008008380000001081070000000082216000000001842c00000008408580000008412070000080804416000000003841c000018a80905800003140a2070000003014416000010941481c000021001103800000088120b0000082804416000010141481c000000440903800000090520400000848044160000000000038000018a011020000020002207000000301440e00000c520482c00001000110580000400852070000080a0a41600000c542482c000002442903800000480220b
  | 16 => 0x10a20e000000042441c000000042885800000010910b0000000202216000000040042c000000082885800000000a10b000000010020e000000020441c000000020883800000001210b0000000100216000000041441c000000062883800000008110b
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 2, 0 => 0x1c05014060140400c0200400
  | 3, 0 => 0x5c09034020581505013048020080902411008100080203c0903809024090340c0240902c0a02408
  | 3, 1 => 0x140903420050200600d024110300907c1e0601d03415050090241c0301b06811008190340104818
  | 3, 2 => 0x180841d0602a0a4140a00906027024260242509023088020080c08021
  | 4, 0 => 0xd0120cc2702409060270b409094180c831008090343006c140500d0400109c2f0b82d0242c0242b
  | 4, 1 => 0x50020503e0e8090f43c080090ec3a024140e4020e020008200dc36094270d40d008020742e05018
  | 4, 2 => 0x11c210c0091180d060450041011021008180042109c0910c4206031080410341805018034400fc09
  | 4, 3 => 0x13c090b00913802060210244d0e80913009074090842d09024024140084b008091280d1244802418
  | 4, 4 => 0x8550080903418150210e80200453148090242708c091144d0842e1444407402034010741814027
  | 4, 5 => 0x8240605a0845816409024020240b160550245615c02158090e801084091583b06009050260840d
  | 4, 6 => 0x1900908401008630b8141886108418060091805f0805e004271744017018060010245b0b8180601d
  | 4, 7 => 0x606d0605d1b0180246b0206a02417094121a414024141a00219c270600911030008661941400809
  | 4, 8 => 0x1c4090240200823080091c0510d84514409090090906f0b8301b8020240105c30084360041d00809
  | 4, 9 => 0x1380d008780d8020340d0080d0b0010c0020082002409008271dc76024751d073090021bc7206018
  | 4, 10 => 0x24240600d1f87d008240847c0345c1700d02421024140243a1ec010342109c7a114021e43d06072
  | 4, 11 => 0x200142083a204090ec0202418114090b8090240902421200141fc0d004190243a034150c02109c57
  | 4, 12 => 0x8850e0090e8141204d03409008201bc0921009008450c4020483b034830240d034090080210002
  | 4, 13 => 0x8440040d060142283a0242105c0900889034880240921c0904409004210e02e0b8090080200486
  | 4, 14 => 0x15c09060380088e1188d02402230800085e03410050090600202446024360c0560503a1988b00409
  | 4, 15 => 0x2543b0c068060272500124c9209c911141802c8d060021a48e00816114090080b18c180ec900048f
  | 4, 16 => 0x900d06018268140b801008140602117009050090e0451585d2644a084181d4012603a0340925c96
  | 4, 17 => 0x8181a01418876054091140202414060020844e02420024510840126c0d0f44500809050140b838
  | 4, 18 => 0xc0090243b0348a2740906009034200ec14080090241806808008020340200818060010081d0089c
  | 4, 19 => 0x60a027c0d254090240d0506508009278090ec751fc09024091dc44084431207306009084090043a
  | 4, 20 => 0x24091583000818008450080928c010ec3000809060092145d02409008180243b1c809288a105025
  | 4, 21 => 0x2420060092283f06030024a505c300080906015024090e0231587b00830024181b03d0240929009
  | 4, 22 => 0x249c00830004a70ec0d06018008090600d0502d0840929815
  | 5, 0 => 0x60b42ccb2024092c4b02bcae020ad234561b0ac10c1803430004ab06c0927002290092a8a92a018
  | 5, 1 => 0xc0ba23465024b902402060b80340902443244aa234b70f8180c0301000224809100272d8a42d456
  | 5, 2 => 0x2f80d060910083f024020c0bd060a8024b1034562ac092f0b12903b06c2c008a8234452ec8d06014
  | 5, 3 => 0x2c443060aa2a8ab0247330caa2ecc10ec09308c10ec27290ac0c08d248c02fc30008210047810c57
  | 5, 4 => 0x33420330ab32c56248570c0b7328b71a8c9024aa020092dc093200d31cc6314b715c8d034c42cc14
  | 5, 5 => 0xc0b12a0cc0c0c42483b0c0ac290c4060ab1e0aa34009060aa060cf008ce008b3024090c014060ab
  | 5, 6 => 0x4963347930001084d302421248ab0243f10cd22ac3b060d133009024302e48d290210ec213203f
  | 5, 7 => 0x2b430300180c06509c090fc27358430345710c090c0a42e4300c0c20605702492354d415c0d2b0c4
  | 5, 8 => 0x84bc2b03b3600d084d7034cd084270ecc802409304c719c212ac1809c09334302cc152340209c30
  | 5, 9 => 0x10c200e827310aa0fc302ac21024761e0c1060ab034432348d02468234432c4ad0c0a40603036402
  | 5, 10 => 0x603b2ac213640103409034cf10c09024022ac923702136c180ec090340d2ac090243f15421368d9
  | 5, 11 => 0x37c7c08ccf0ec79034d92acb32b4020082306009378c4340450eccd08427374022a840024182c4ab
  | 5, 12 => 0x38ca42b4433140906ce202420024aa08409084a4034543840909c0d060a23700902492380ab0603b
  | 5, 13 => 0x24cd03409158cc39c09024ab060010083f1e401060a8034e6060e51e0ab004302a8b92ace40503b
  | 5, 14 => 0x2488d3a43b06040060d106002024e82ac3f234ad234652bcdc114c82ac4330030024ab2e43f034ab
  | 5, 15 => 0x3a827234d0024090c03034802234180080931cab23409034e315c3b110d02bc43008430200902409
  | 5, 16 => 0x2348d0500906092034ef2bc093b8b90241b060b9034213b409194e23b0b1008a4008432f4eb23492
  | 5, 17 => 0x31c090c009138ed0ecab0b88d2342110c8d244f2024d02ac090840d024cf060183c402330773c021
  | 5, 18 => 0x3c8ab3d0b3024ca06018234023103000801008d92ace3050090c0213cca41e43b358aa0340923492
  | 5, 19 => 0x2ac0d0603a10cd50243f3500d10c30024a8024301948d36430034400c018024303b4272ace239c18
  | 5, 20 => 0x24020240202492234090344005018084af0243b3d4302a80d0608d24801084d13600909c21008e7
  | 5, 21 => 0x290e11c4183c843324f80ec43208c70c018024472acab024f7310b91fcaa3548d060b12c4de004f6
  | 5, 22 => 0x248c43e830034c7024cd304ad300300e802024a43e4022a818024302a8a8034092f88d114142d07f
  | 5, 23 => 0x24879348aa350fe30ca83dcd9290fd024fc10ced2a827004fb024e00c0140602e248c10349223492
  | 5, 24 => 0x368ab0600938c013b8093cc8d3c0020243b10c0923492060022341824843008df0843b334ff2c4b9
  | 5, 25 => 0x502e0fd031e43a300aa1e4091c402408b30ec023c83000409051010ec30400090c0a8050aa0043b
  | 5, 26 => 0xe8ac35001024bc0b9050c02e0c0562a0010243b36504008170ec0d06030324ab024300603002401
  | 5, 27 => 0x8d2310cd0603b024aa0ec18024ca0245723443024ad158301941409c183cc3f10cb7008b13dc0d
  | 5, 28 => 0x18c090c03b0eca42480203492040cf008b90ecb52ac4029107348300ec010040d0ec02418d902445
  | 5, 29 => 0x234a4248182a90a0fc7921c61290a805109024022a0090080d034300080f368654200d118af00401
  | 5, 30 => 0x2f507334f30241833409008540c0bf0341803409024432ccaa31018008180243b0c01800879340aa
  | 5, 31 => 0xb80d41802364572ad0c2e48d0ecc33b50b33caa084ab2e4a82ac3b15cbc3dc181e4da3089730830
  | 5, 32 => 0x24300603b060792accc0c03f2ac090ec0215c8d2343b2a8140c0302dce3034f7234b12b4092dcc4
  | 5, 33 => 0x602715c0d0c021024020610f2dc303fc30194de084ab3008d06002310022b4f30850e0090d10c09
  | 5, 34 => 0x34200c0092ccb93591109caa024561d82738c21060094400d228182ac0d0840d3b4e00fc09024c0
  | 5, 35 => 0x448b9034012acab0c08d03418194a43b030060180c0c2008ab428ed008e70ec8d2341830018188a4
  | 5, 36 => 0x2accd0fca8060c30fc92005132ac8d024020c0403088e3a01805009008c42dc62248020ecc933ca8
  | 5, 37 => 0x10c89020092ac30334ad00809234090240908402310790240d3491210ca80c0cf2a8dc050a408409
  | 5, 38 => 0x809248792acc32e4792340d0089605115024182a8aa084b63b8ac450182bc21008da060b12c418
  | 5, 39 => 0x2341845c18060a433c4531cab008e22c4ac324c74585633079100010ec7935879034ed3e4020fc01
  | 5, 40 => 0x3430004ab290090c03015cb9024d60091924809024f20088d03402060302aca4460a40603f2a809
  | 5, 41 => 0x24142ac0940c4b0611b024180248d10c1b0e08d0240d2351a2dc092ac090840d084302a8b10243b
  | 5, 42 => 0x3c0022e4ed09c0910009008ed234b10040b00818310b710c842a809474c42a8b10c0c92cc2147009
  | 5, 43 => 0x15c3010cde008b138030334ab24892060af4780d2e8a8004c42acd9244950048d2ccc1024400248d
  | 5, 44 => 0x352231c9106121034e10240d480c40fcab0248d0841802409060022cc09024eb364cc06c3a2a91f
  | 5, 45 => 0xec09159252908d0fc3f2a05732124024ad06043008cc061230603f2a80924809234090c001024a4
  | 5, 46 => 0x24122a8dc3c0a4248b1024022e402350c323443498c70041438c18290b92e8010c0433101806009
  | 5, 47 => 0x127024c3008a82acf32340d2e8e72acac0e08d080de0603b45c09
  | 6, 0 => 0x3e0d94d9383e1372ad364b136025364d9354d1334c8094c5304bd2e4b4304b12b0252a3b4cf4a528
  | 6, 1 => 0x4a021025465154450d42504215013f4f8214f4180c13c4bd3b2bc184bd340253a4c8094e4dd02534
  | 6, 2 => 0x2418549515414f4d14b5214e239485354c52d4a3e5494d1484fcf93e43051d2e35c090247936809
  | 6, 3 => 0x25395794c5755c4e54056d5a3b1593e8ce0c00d2d8c55613f0253450d5710d56555542cc2154d30
  | 6, 4 => 0x5a13644d673e0ef35c303154859965061485693f0253653d6458cd740d625855d5808d5495f4bc8e
  | 6, 5 => 0x5bd6e4ad5a35d363e96c311345112f5b4094d8bf520c44ecec5b148060ef5ad36589402496a5a52c
  | 6, 6 => 0x5b5424a4ac5d8095d409334dd4c52f4e1725a1304b4214d974505734c5672bd7202530514d75c570
  | 6, 7 => 0x5b4da59d7c515345ed7a5e4f94bcf94dc014c409598f15e1394d809025484d9773e52f2916c2ed59
  | 6, 8 => 0x3e4303e4bf025854c56d6118331d366096d31181568d72c4d95a569085686017f4bcd75f9375f409
  | 6, 9 => 0xc1313c8093e1464b53f4a82110cd757c21515380c0d9025884b5713655a61d170c0c7505864a8d7
  | 6, 10 => 0x64c09648090853235cdd10d6c4d0ef645904c98f5958e635485dd8c0c021374b64ecab62d3862989
  | 6, 11 => 0x6314924818558b94d1995dd2f4d1982fd3665d5456d96595300240159d6d5b14c519950c0ab52994
  | 6, 12 => 0x10cfa2b4095219c5719a5b0090056b5843066d36025394bd31584f910d76025596680935c185a136
  | 6, 13 => 0x51162025434f4096819f678093e54f0254b5215d4bd464bd3d3ac024b0020259d54cf85c55655532
  | 6, 14 => 0x84094d996084c44cc0168d5a3c136514a45b0f96012f2e55c658183659b024d7639a263976551a1
  | 6, 15 => 0x25a74bcb3584185e4f84dd724d1a62fc095d5674e95f3c534694184b5a44dd663112d3b15b08534
  | 6, 16 => 0x857b311ad0edac6ad930843035d6b061485adaa5217f5eda94d14031c093c0016a1776397702536
  | 6, 17 => 0x688ac0252f025b12fd376c9b16c12f55cf8025af4d1345a5683b57c0c13635dae2dc185ed8f0253f
  | 6, 18 => 0x4d0304bdb86dd64530ab509724d96c061b64d1374d12f6d58608536530a8024093e16c6d1b302542
  | 6, 19 => 0x669794d8dd60c3b4b57c35dbb06156520183c5936e9640c0094b4f94d92e35d316bd6c0c16d521b9
  | 6, 20 => 0x2e5884fd6c2dda163c0d5acab6fd4e0257f025be5fc094bc094d13455948571bd2b4016f04367579
  | 6, 21 => 0x24d74fdaa4fd55521543e1c164c09624095ec094d0092c48e520cd0095666cd7599c050cf94bcf9
  | 6, 22 => 0x35d4b5499a4bd2d70cf1234920c13463d544bd485094659d424e8ec061c20c1354c9b54d95a6d40d
  | 6, 23 => 0x4d1544d0015e5490c0305b421614b30096b5c4d73e40935d365216c0614f52cd74d16e6014871141
  | 6, 24 => 0x2b1c84e1342f1695c43f60d53100a84d97e56d2f0252a55d2a5ddc72fdc65592f345560093671409
  | 6, 25 => 0x4d0d9061cd731674dcf85212f72c574c4094cd5d584d74bd294bd2d5643f061ca4d1344bcdd3e9c9
  | 6, 26 => 0x4d0300616c4bc09310ad3e57773c185dd370ed3f53148529b54d0b94e9364d1625acb9739c700409
  | 6, 27 => 0x5c9362b583025344bd4b0253f689d1521930858035d6c5b1d04d96d3e5315303b529313692f50936
  | 6, 28 => 0x256c548f174c3044d785b59d5c560291cd4d0f074956290093e4304d5574c8f931dba2d8c702558
  | 6, 29 => 0x760d76693733d7f025c62acd73e1483bd9775d9375821755a1595642b579248304d9d4035a002409
  | 6, 30 => 0x509c04b542084212ddca690306200935cc40259e025962b4ab7693608536645682cd4c7654855801
  | 6, 31 => 0x5b8d85d9db2a0b9084186d4014d96d5919a624014c135060304d92d1e4094c575024024d136238a4
  | 6, 32 => 0x59d67521340252f5f0214d0f95aced5dd7b77531521835580977143558a415d353b1322dcd75ddba
  | 6, 33 => 0x4bd86061345b8bc7800977d7d44c2168543581de025823c5b170193024092a001511365558f084f9
  | 6, 34 => 0x3e4183e4b75355c3e58565cfa2f586025dd78d360c0d73e52f025e24fcf9235b1784c735d765592f
  | 6, 35 => 0x57537025e53e15d4b8093e12a79021025434c4b13e95f4d8a44bcf24b9a42dd2e4d4924fc924d8f9
  | 6, 36 => 0x520d74d8ab2ccef35d344f56e025e84d936589e7374095017e2a138025a1521d90c15c1e53479990
  | 6, 37 => 0x2cd7754967024d84bd2f4c1e5529b42b1ed2d8ac7b00164d957ad805b5433c960085ea614d72c5e9
  | 6, 38 => 0x754b1521655b139025372b193004092fd2a315334e0d765def328015656854972568304b5ee5ac30
  | 6, 39 => 0x84090052c5b8b14d9364d9344c54f52d484d1484a99e690b32ad7750cd75dd823bd457c14c5b16d
  | 6, 40 => 0x60023e56735cd70c0f94d9314bdf175534681374bcf264d7c50c0d6252b520a42fc215514f15d5c
  | 6, 41 => 0x85314b4b34d19644d790854c4bd3f2d96c5203f08543539767c92f4bd9b55d424bcf85683024934
  | 6, 42 => 0x5959d4fdcd558a45597550d483e12f33ccf7cd520c1ba698ab060304bc302ad820252d735344b531
  | 6, 43 => 0x54d695a0431e4d7534301e56d5ed2f550f24d18f4fd2f60c184c4ac539900c0da234ef7557d7d5f4
  | 6, 44 => 0xc0017d8ab005b13e17d5515c2fce34d15f10d43599344ad7764cb94d92b2912f334d73b0570257b
  | 6, 45 => 0x4a56e025454b9b5085f835d527dcd933c304c9435e17e0ec09599364bd400c1d56193b601a45e009
  | 6, 46 => 0x3e4305213f0252f7013452c3062142641342fc09085364f4a44d9480c15a3e1302356535c8d4d809
  | 6, 47 => 0x1864d0ab535894bc574bcda4e5ea0c1b14d9314bd430256c5dd6c6152c5656c
  | 7, 0 => 0x801a550dfa7180950d9a4fd4350dff7e94350dae54d777ec215c5fe50dfc7edfd7f1c27edfa7e543
  | 7, 1 => 0x5b1715b143026054bd344bd4344c2150dc270a0470a02669c680d71808217e9f96957150e0150dfd
  | 7, 2 => 0x7edf97fa0159d43086005b6078056d025934da036960880a09802066960a59e09821f90260781606
  | 7, 3 => 0x6951382202819a57f96d7f6018320850e0c44da5821678260b8154350dfb6b94308421815fc82143
  | 7, 4 => 0x8605829fb08543084097edfb7ed6c805fa81e05806076b9fb805f954d93810095b5c6695fc819fb
  | 7, 5 => 0x8100980c21085fc54c0950dae816086ba048120e70a0d695fa5b5c60860d0855380821815fd69605
  | 7, 6 => 0x7f1fd821f9025fd50e038260554e050240982a008094382421085717f60a515ae80a0a44d436ba09
  | 7, 7 => 0x695348260d7ed934d93664d13816058060281a0964dc6805c264dc25c60f08609085fe6954302603
  | 7, 8 => 0x84215b55c81d4350d34085fa50df970a0c805fd719fa64e08819c67080980a0264e02695f9815c6
  | 7, 9 => 0x695fe6956c025348295a80d438399a7e821085538160c6b821005fb7094344d6680a04719438160b
  | 7, 10 => 0x4be088152f8254382e0450e0b4d9537e6016b9fb804097f143025fe5c60d7f1f95c5fa81e0250dfd
  | 7, 11 => 0x70a077f9c25c603839c683809821717fa0164e0f64d7180a0a718098220082209085a57f9fd02605
  | 7, 12 => 0x83df97ec2165dc6719137f6055c60e085c651608825437fe0950dc68082150dae7ee0881421815fb
  | 7, 13 => 0x83cf9085fa826026960c8097150c09825fd82a0a025537ed2f50e045c5ae5157150e0f5c5a57f204
  | 7, 14 => 0x70a0544e027f809572058256d7fa0a0853f4fd6d7ee047fdfb50dfa571c244e0150d6d7f608811a5
  | 7, 15 => 0x5c5fc7f9438260e7196656a085c6028097150e0e50c214d8218355c061664fe0a82dfb50dfc82543
  | 7, 16 => 0x7e5435c60a50dfd695314c40959a08025fd7f1fb815c28319a8255a64e0483dae7fc09085ae50dae
  | 7, 17 => 0x80d3183171825c68020250d6d7fdff80a00829fb59dfb809436b9433e5c2024f983593821c683d3f
  | 7, 18 => 0x4c6010860a5680950e0469421085717f1717f143025a57f943025a5086037e91354dfe8256d5b608
  | 7, 19 => 0x54d6d5b4f971a065c5a57f20d815f97f57150c215b6038260b718215b1437f94382a0250c2102421
  | 7, 20 => 0x719fa7f543821437f16d7fdf96b9fa64e08825c68160964c0982da564d6d0859381e0170821085fe
  | 7, 21 => 0x809c202602
  | 8, 0 => 0x5b56d64d6d64d935b5935b5935b54364d6d5b56d50d930842150d4364d6d5b59364d935b5935b56d
  | 8, 1 => 0x85935b56d64d6d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 4 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 2 => checkCutEntry dom_25 roots_25 3 s ws hint
  | 3 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 4 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 5 => checkCutEntry dom_22 roots_22 3 s ws hint
  | 6 => checkCutEntry dom_7 roots_7 3 s ws hint
  | 7 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 8 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 9 => checkCutEntry dom_21 roots_21 3 s ws hint
  | 10 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 11 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 12 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 13 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 14 => checkCutEntry dom_15 roots_15 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 9 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 9 0 = true)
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
private theorem z3_64 : ∀ i, 64 ≤ i → i < 78 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 14 64 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 78 → Z 3 i = true := (range_split (range_split z3_0 z3_16) (range_split z3_32 (range_split z3_48 z3_64)))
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
private theorem z4_384 : ∀ i, 384 ≤ i → i < 398 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 384 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 398 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80))) (range_split (range_split z4_96 (range_split z4_112 z4_128)) (range_split z4_144 (range_split z4_160 z4_176)))) (range_split (range_split (range_split z4_192 (range_split z4_208 z4_224)) (range_split z4_240 (range_split z4_256 z4_272))) (range_split (range_split z4_288 (range_split z4_304 z4_320)) (range_split (range_split z4_336 z4_352) (range_split z4_368 z4_384)))))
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
private theorem z5_864 : ∀ i, 864 ≤ i → i < 877 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 864 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 877 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304))) (range_split (range_split z5_320 (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 z5_416))))) (range_split (range_split (range_split (range_split z5_432 (range_split z5_448 z5_464)) (range_split (range_split z5_480 z5_496) (range_split z5_512 z5_528))) (range_split (range_split z5_544 (range_split z5_560 z5_576)) (range_split (range_split z5_592 z5_608) (range_split z5_624 z5_640)))) (range_split (range_split (range_split z5_656 (range_split z5_672 z5_688)) (range_split (range_split z5_704 z5_720) (range_split z5_736 z5_752))) (range_split (range_split z5_768 (range_split z5_784 z5_800)) (range_split (range_split z5_816 z5_832) (range_split z5_848 z5_864))))))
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
private theorem z6_592 : ∀ i, 592 ≤ i → i < 597 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 592 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 597 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432)))) (range_split (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))))))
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
private theorem z7_160 : ∀ i, 160 ≤ i → i < 175 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 160 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 175 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 20 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 20 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 6 → Bool) : Bool := (16204203035927299278 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [11]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [14, 12]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_126283__k10_aux

theorem PEqualNP.Outside.V_meta_126283__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204203035927299278 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204203035927299278 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126283__k10_aux.upper, PEqualNP.Outside.V_meta_126283__k10_aux.lower⟩
