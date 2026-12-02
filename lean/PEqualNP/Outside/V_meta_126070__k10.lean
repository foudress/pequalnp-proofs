import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126070__k10_aux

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

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x7070808070708080707080807070808070708080707080807070808070708080
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x7c70cc807c70cc807c70cc807c70cc807c70cc807c70cc807c70cc807c70cc80
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x4c004c00cc80cc804c004c00cc80cc804c004c00cc80cc804c004c00cc80cc80
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x7070000070708080707000007070808070700000707080807070000070708080
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x7c704c007c70cc807c704c007c70cc807c704c007c70cc807c704c007c70cc80
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_23
def pairsG : List (Nat × Nat) := [(3, 7), (4, 20), (5, 7), (5, 21), (6, 7), (6, 22), (23, 7), (16, 20), (17, 21), (18, 22), (23, 21), (23, 22)]
def r1sG : List Nat := [3, 4, 5, 5, 6, 6, 23, 16, 17, 18, 23, 23]
def r2sG : List Nat := [7, 20, 7, 21, 7, 22, 7, 20, 21, 22, 21, 22]
def mpG : Nat := 0xfff
def pool6G : List Nat := [25387938878484]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x38fdb5aa
  | 4, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00ccaa00aaff0000f000f0880088
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x4634
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe71d4dfc0c7ec41
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa7555dfaafff055
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 5 := by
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

theorem low_23 : Lower dom_23 roots_23 goal_23 5 := S_23.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(2, 10), (3, 7), (3, 11), (4, 20), (5, 7), (5, 21), (6, 7), (6, 14), (6, 22), (23, 7), (8, 10), (9, 11), (12, 14), (12, 28), (13, 15), (13, 29), (31, 15), (16, 20), (17, 21), (18, 22), (18, 26), (19, 27), (23, 21), (23, 22), (24, 26), (24, 28), (25, 27), (25, 29), (31, 27), (31, 29), (31, 30)]
def r1sG : List Nat := [2, 3, 3, 4, 5, 5, 6, 6, 6, 23, 8, 9, 12, 12, 13, 13, 31, 16, 17, 18, 18, 19, 23, 23, 24, 24, 25, 25, 31, 31, 31]
def r2sG : List Nat := [10, 7, 11, 20, 7, 21, 7, 14, 22, 7, 10, 11, 14, 28, 15, 29, 15, 20, 21, 22, 26, 27, 21, 22, 26, 28, 27, 29, 27, 29, 30]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [34218525198858]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 3
  | 4 => 24
  | 5 => 84
  | 6 => 30
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd2dac478b3a7ac3472ca0bbe
  | 4, 0 => 0xf45b9ea1dfd4f072c06279cfbb13e272b5e8e27c9be0ca2e9b03b54896edd2cd8956b0f3828176717f8f897d65e283de6267c8b25d48eefb5b05eb765b0329b852b220433fe5a92c3fd45de331463e62200861e018d9dfbc0a8bb30b05f9280d
  | 5, 0 => 0xb9aca26cb833ffb7b41bdfa3af39eb00a9e72701a72ba3f5a4249164a3a4acb0a29677269faf90669bc8334f96edd2cd939e7c7192b4184b9225d9bc906efd648f9570a78c33a7a0887f5fa97f95d5887f482aa17f26f0c77ddddbc87dae4e12718fceed6e13755c6aba946b678271715e2e0e30599be9b2584d6a3b52b9fb645193853b4f6731104e744b384aa0e6ac492843f7472e25f745c91360433f0970396f441137a3a632338dc3b72f8b23d22e3f09212d0c83e02c11b0282b5cd23929590b15281ec72627b9bfe1266f74b72515df9720d450ba1c2f7a67197f5c5c1806b9a714e17f6b142c985d12b3f5a808417fda083a5e5507b7eebd004cc024
  | 5, 1 => 0xffd187deff07b99cf9e8dfe5f9777f19f3f45547f2c4d105f14c2e50eea19148ee324607e05b7550de2a5e55dd1c28cbdc94bc9bdba82cccd8f0e129cde62f4ccdde437dcd39c9f0c80e0e6cbf55ea1a
  | 6, 0 => 0xea902df2e39fa026e269044ac3e14ac6b98e8086b96ea3a2b762f0afb41bdfa3aacb8ff0a78f0814974979bd92b4184b8fd54a877f5dffb97f26f0c77dae4e1262f72036599be9b2564c9356338dc3b72c356191258c480e21a8620b202fbf561f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00cccccccca0a0a0a0cc00cc0080808080f0f00000cc80cc80aaaaaaaa
  | 0, 1 => 0xee00ee00ffa0ffa0f0f0f0f0888888885f5f5f5ff0f0a0a0aaaa000033333333
  | 0, 2 => 0xc0c0c0c0ccc0ccc0fff0ff000f0f0f0f00ff00fffafa0000aaa0aaa0ffff0000
  | 0, 3 => 0xcc88cc88fff0fff055555555a8a8a8a8aaaaa0a00000ffff777777770f0fffff
  | 0, 4 => 0xfcfc0000fcfcfcfcaa88aa88ffffcccccccc00000000f0f000cc00ccff33ff33
  | 0, 5 => 0xffff0f0f44444444fff00000fafafafabbbbbbbbeeeeeeee50505050aaaa8888
  | 0, 6 => 0xffffff00ffccffccffaaffaaffffaaaafffff0f0f0f0c0c0afafafaf
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x204530840cc20403
  | 4, 0, 0 => 0x845c041c258045421854404314408615341d218541c2191440d040440d3cc4382185434210c408610541c218b41ca18941c214841c21834
  | 4, 0, 1 => 0x1c219b4382180434431a440d045440d119440d10341c615841c21854
  | 5, 0, 0 => 0x1cd086755038d18551cd00869501cd7c054060144d5e1c2180554d0860150346105540d18431501cd19d51cd185694734631a54073462d501cd199541534601501cd19c5
  | 5, 0, 1 => 0x40734695501c675453461006950346153540d18c4d641cd8c0540708615501cd19151c2180154734601851cd0860147346022540d18085503440085420346014040d10c4
  | 5, 0, 2 => 0x407b0615501cd1ab540735d214d1804da540736a31501cd1855407346a5501cd18c540d1170147086014540735601501cd1a8540d0084d501c601451e734601501e65c05
  | 5, 0, 3 => 0x40718551501c631451cd180695034611d51cd19d69473420085407c4601501cd1b05bc7346015080d0085407346b9401c218541cd08615501cd00851cd086316d1cd1805
  | 5, 0, 4 => 0x40610051501cd148540734c214718051a54073460d5034675354071b0516f1c601454073466d470865c05cc7346254d086100540d10031501c0214540e34601721c21805
  | 5, 0, 5 => 0x40736b214d08601351d234601501ca1805
  | 6, 0, 0 => 0x101cd18550101cd18c540734601a60101c6014540734601460073421805407b0d18064351cd1806407346005640734600c60101cd18054073468c060101cd19d540736a18064341cd180641e1cd1806
  | 6, 0, 1 => 0x1034601359101cd180640734218064073465c06cd01cd1806010346100540734601d600734601a5d901cd1806c901cd180640798d18060101cd008540734600964073460086
  | 7, 0, 0 => 0x101cd1805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe03f801c3e40f1f860e11870010000e1820401c304080386081007ce5ca36
  | 0, 1 => 0xf8039001ff07f8c3860f9fc70e102061e7c7b9fc30708c3e7281000f06fc38
  | 0, 2 => 0xe1820781c3040f03fe0ff000f3e0c0701fc07fff3940803e60e5187fff0200
  | 0, 3 => 0xe1c2040dff07ffe018d1ae4f0e1c236f9cb84600003f7fc78f7efc8f3efdff
  | 0, 4 => 0xe1f20401c3e7cfffe70e5037fff03c7e1f204000003c7e007c01e3ff07fc38
  | 0, 5 => 0xfffe1c0e00600707fe081007ce5fbfeffcffc7df3f72fdc00018e47ce50206
  | 0, 6 => 0x1fffff803ffcffe3ffe5fe36ffff946dffffcfe386081e07fffce37
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe63f90b56e57f5d422e13955315c85000284a5ab3a84a2a98af6bbc65ca76
  | 0, 1 => 0xfa63b90bfdd7fbdf567f9fd14214a56af747b1bab3f8de9e3240102a46a028
  | 0, 2 => 0x8112a7a556e57f5fffffed695300c05019c06f5fbba84a1e32e53b7ffea128
  | 0, 3 => 0xaa62bdaffffffffe1cd1ac4bc65ca7678cb84e400057b5f5ef5ad495315ed7
  | 0, 4 => 0xfffd4251fffffffde10e52b7fffffffab70020000054b4804401a97f77fcad
  | 0, 5 => 0xfffd5a5b06605607fff50947eeffbfe7ccfd4fdf7f77fde14518c43c65ca76
  | 0, 6 => 0x1fffff6b7fdcffebff75fef7ffffd6fdffffcfeb567f9fd3d75ce77
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 55 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 55 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 55 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 55 then wireAt i else 0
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
  | 4 => 4
  | 5 => 12
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff420962ea4fd5e0b529a1d12b5cd239
  | 5, 0 => 0xea902df2e0c3f1acd33acc35ce52c4fab96ea3a29acea376989ce8d78b2aac9d7861a7495f84236f1f16380d0fbbc75d
  | 6, 0 => 0xd5d7a2ceceef23169dcd98c6569c8b9034b0cb8f
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x208040100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4
  | 5, 0 => 0xaaaaa8
  | 6, 0 => 0x2aa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 84 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 84 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 30 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 30 → Z 6 i = true := (range_split z6_0 z6_16)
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

namespace S_47
def pairsG : List (Nat × Nat) := [(2, 10), (3, 7), (3, 11), (5, 7), (6, 7), (6, 14), (39, 7), (8, 10), (9, 11), (12, 14), (13, 15), (47, 15), (34, 42), (35, 43), (38, 46), (40, 42), (41, 43), (47, 43), (44, 46), (47, 46)]
def r1sG : List Nat := [2, 3, 3, 5, 6, 6, 39, 8, 9, 12, 13, 47, 34, 35, 38, 40, 41, 47, 44, 47]
def r2sG : List Nat := [10, 7, 11, 7, 7, 14, 7, 10, 11, 14, 15, 15, 42, 43, 46, 42, 43, 43, 46, 46]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [51879699155466]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2c071b5
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f0aaaa0000aaaaffff00000000ff000000ff00cccc0000cccca0a00000a0a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x354c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe4e78b2d4eff840f8f80a7877a0c48
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc4e7a32d5eff000fffa5fffff00c5a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 6 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 6 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(3, 7), (4, 20), (5, 7), (5, 21), (6, 7), (6, 22), (23, 7), (39, 7), (16, 20), (17, 21), (18, 22), (23, 21), (23, 22), (36, 52), (37, 53), (38, 54), (48, 52), (49, 53), (50, 54), (55, 53), (55, 54)]
def r1sG : List Nat := [3, 4, 5, 5, 6, 6, 23, 39, 16, 17, 18, 23, 23, 36, 37, 38, 48, 49, 50, 55, 55]
def r2sG : List Nat := [7, 20, 7, 21, 7, 22, 7, 7, 20, 21, 22, 21, 22, 52, 53, 54, 52, 53, 54, 53, 54]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [60710286791700]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x15d4cca4
  | 4, 0 => 0xec1815cbd5b8428ad59e0ee5cbe8288188e6bd1d150f65750f7eddd5
  | 5, 0 => 0x582dfdfa56811df339ccfebc236d2b7b2352f7d6199d117211927a610eb976a6
  | 6, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x77007700770077ff000000ff0000f000f000f000f0c000c000c000c0aa00aa00aa00aaff00ff00000000f0000000f0000080008000800080
  | 0, 1 => 0xcc00cc00cc00cc33003300330033ff00ff00ff00000f000f000f000f0000ff000000ff88008800880088
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0xb6584268a42589425184265742650421434
  | 5, 0, 0 => 0x26584265385b65d3526d3a525d395251d352653c5265435
  | 6, 0, 0 => 0x265d35
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f39f7c7d031f1fd898f0d2d66ff820303081818c0
  | 0, 1 => 0x3939e23630efffe01c1c041c17f818c1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff957ffcabfffff494f55256eff8003ffe54000d5
  | 0, 1 => 0x2929eab6b0afff95000000001aa000d5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 21 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 21 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
  | 4 => 4
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xda0318fdc31c6e992582d0a206507177
  | 5, 0 => 0xa5e2e6eb54055a6827b801ee10d1578a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 7 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 7 := S_55.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 10), (3, 7), (3, 11), (4, 20), (5, 7), (5, 21), (6, 7), (6, 14), (6, 22), (23, 7), (39, 7), (8, 10), (9, 11), (12, 14), (12, 28), (13, 15), (13, 29), (31, 15), (47, 15), (16, 20), (17, 21), (18, 22), (18, 26), (19, 27), (23, 21), (23, 22), (24, 26), (24, 28), (25, 27), (25, 29), (31, 27), (31, 29), (31, 30), (34, 42), (35, 43), (36, 52), (37, 53), (38, 46), (38, 54), (40, 42), (41, 43), (47, 43), (44, 46), (44, 60), (45, 61), (47, 46), (48, 52), (49, 53), (50, 54), (50, 58), (51, 59), (55, 53), (55, 54), (56, 58), (56, 60), (57, 59), (57, 61), (63, 59), (63, 61), (63, 62)]
def r1sG : List Nat := [2, 3, 3, 4, 5, 5, 6, 6, 6, 23, 39, 8, 9, 12, 12, 13, 13, 31, 47, 16, 17, 18, 18, 19, 23, 23, 24, 24, 25, 25, 31, 31, 31, 34, 35, 36, 37, 38, 38, 40, 41, 47, 44, 44, 45, 47, 48, 49, 50, 50, 51, 55, 55, 56, 56, 57, 57, 63, 63, 63]
def r2sG : List Nat := [10, 7, 11, 20, 7, 21, 7, 14, 22, 7, 7, 10, 11, 14, 28, 15, 29, 15, 15, 20, 21, 22, 26, 27, 21, 22, 26, 28, 27, 29, 27, 29, 30, 42, 43, 52, 53, 46, 54, 42, 43, 43, 46, 60, 61, 46, 52, 53, 54, 58, 59, 53, 54, 58, 60, 59, 61, 59, 61, 62]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [69540873112074]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 4
  | 4 => 41
  | 5 => 269
  | 6 => 939
  | 7 => 433
  | 8 => 30
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa000353a751f0a8c328f56b52b5b27cb
  | 4, 0 => 0xf33d74e8ec5ba57ae8d71770e659514edc932881d3ae6bd9c77c33bec34c5254c0a6cabbba19fb7eae58370ea1544c7da02aad5f97d894469772d5e296fb0e7e941b23b893484c9f8ee369c5858af48b80c2066c7e986779796f92bf6f413f186c66f7db6100b2e95f095e6a5910f30c57fe10b5577a329452d7264f4b1e1882432dd7c1421792273ed0c7391dc754651cd7598c1832987b171fb3d9111c5a1d10e5e71c
  | 5, 0 => 0x447607e841c2841b3fb9702f3e3c3b2b3dd3f9833dcf4fe73bf09678399c6c89399690fc3828b69f37a1ee61360735fc35dbb85134e4904e34705339345ed79f34281b90340bfc8533324ac9323e870331ea48ae31dc30e630d6ac27305ddbd22fe88d172a7235882a4c3bb4281ae8b024cf8fe42491e7d02455da172217dc98218310361ccfe8a91ab9736c1a0787ed1a077bf219e5f7da190d99bb18fe8e6417e988f1171fb3d9162d6b7f14fb0cac13d7a3fe131d12720df941f40d213aee0ca3b5de0c7b9ce10bd902ff0b68df090b40f9b80a716f9e08f941da08aa6e2307dbcd880672cb480618b95b046fbdf901b93ce5019576bc0096843800484e69
  | 5, 1 => 0x7d6353977cf54e4f7c4772047b2e9d237a4a93ff76f6d88176cdbcba7292540270385f63701c40586f58b4bd6eb501ee6e8547226ce531596cd5a4936c6374bb6c271b486bf49c2d6b6fd8296ab90d256a0153b269fe92a6697bb573694f149468992e7e685f19bb681c56036818b3a067026e06653fbb90625f61c16180d91d60e7bf0e60c65c7f605f6e835c6da74b59df37c55910f30c58d911f558cdf48d58933f335873539157f75cc357e994e155794c1d551ba167536685ab52b61333523956c7506f72f64ed986154e500a794bf7f9ca4aab99064a0ad5454a030960495c93a748d2f73848640a7b471b771b464fb64745f33cec45064a5144fa0ed5
  | 5, 2 => 0xb98e30f5b7eeb80ab71b0b51b6e32cf9b652b4bfb5c34d58b5bbe371b4703d0bb434601db3ce45a4b3786d82b2e1489ab09d74c2b060fa49afb2e8d1aea1454fae182d03ac69b4d7ab3b5063a759cefda6fb1154a61465fda2ff1743a15de5eea0f34066a0d299eca0c952249f51c3b99e87c4429e7141869e6ba5379a5cf52599bd4bea991dc0c598c8a24097e1fa2f97d68f72971619e896c3d19a96a5d8b194f624f894e9bebb93192d68922f8e29904a41de8ca30aa08c9e0a828bc759548bac47548a5887688a3fa6fe89780ddd887cb16d86855cee85e23ce084bba89183b7b9df8216b1f380d518a87fed7a217f50095e7f19bfd37e0596517e016e09
  | 5, 3 => 0xf3c6625bf244e259f236dc5df00763aeee573c5aed1a00cdec60f829ebc8d452eb15d3f4eab72498e9fa4134e7e8365ae7586366e734528ee6fd2a07e5c53b20e3f75e57e2066dade1564b3ce04c9763df694bb5dd1a5b1cdc4ec7fadbf53a19dbea7146dae29739da6f1a3ada6e8154d7046f30d3ff461ad3251811d2d48dc6d284ff95d2621707d2591df8d1f03df2d112b4bad0fc0300d0432543cfe9f366cf166268cccc80b8ccacd26dcc9c6a32cb86cae5c85734fec8373744c7c95a57c721524dc513e1bbc4aeb1b7c27e7ec6c1deb954c0dae254bfc7fdb2bf90ce13bf5492cabe5c5f65be1f7cbebdf78692bde07280bb69e175bae0112bbac8ff47
  | 5, 4 => 0xffca25f1ff30347efbd0dfedfb91f944fb7f7028fb60d640fb2a6a5dfa6cf807fa07b8fbf9498194f51f2996f4e9ded4f4b1b6c3
  | 6, 0 => 0xd15d59f0ca4f57c0c991db30c86d19d0b830a520b760dc10b591b5f0b1419d90b07ab9a0b0530bd0af31bda0ae911b20ae7c9e50ae213d90ab2a5cf0a5c79050a5388710a3edfed0a3dd6820a2922f609edd58509c4cc4209b2dc29099008e7098ff46d0979a5d30933dd3c09213d8508c071760892ea8308497536082a1dbb070b6e2706da61a006b6b9590646878705cb649f05a60b080524aa2c0515f12404f262f504a8471c04721a4604547ac40453fbed0439f23503f54c9103413e1502e770c802d338cd02cb43c002729ba8026aed28021284da01b93ce501763e66016a1125013b890c011ce9dd00ea61a600d6de48009fa69c00968b5f0091deba
  | 6, 1 => 0x1fa3d4321fa1c3a41f8d306c1ec4c6df1eb325f81de9d7361de8a87b1d9058311d817d661d7e9edc1d6a5e5d1d21fe5f1ceeaed11bba40231bb968751bac78411b972a501b7a5ef31afe55331ad39eb51ac9352a1a1170bb1a00311a19d4ac31196a0dfb1932068f19084dea18c510ff18917f94185ae160184ec8a01832a995176408fa15eae97115a0f4cd157dee6c153cb616151bf90214f69f6b14d0213d14ab877814861a63146dd678145e7f49145b541c1418220213a7d65e1345e0f4133fdf231291d278122c61ce1223cd301212edd91182c6e91141785710baa588104494740ff03ee00feca8e60fd089db0f39231c0eb86ff00d4c25cf0d1f7707
  | 6, 2 => 0x32f45bef32a7507032998b1f327f6bf2322057b631b8f861314fc4ae309887f3303692892fe2e0532f4e6eb32f2da6c72f1dec322ec950132e70df342e3934a52e346ced2d63f26a2d4df9072d47d4242c9221e72c6003b82c5b3a6b2bc998c72b8ad2742b7ac2912acaf3562abc0c982a410c03298caa25296c5440293d524028cd60352866bf5627e213f727bf8f03278b2dca26a9b7e2266a576826288e0a2611ef1a26057a5825b515bc24fac72624ec15a824a70702246acbab23ca24ee23a8da94235fdf7023582dc022b577c8224760fe21d7edd521bc88db213eb0b5212acd6b210a657020ee466520e5fe2620d35b4c204bb21f201ddecc1faf4e61
  | 6, 3 => 0x43b3b11743b0570243a5743a43a1de0c439437f7433f457e42d567a842a5c75142835d0c42062ded41c6c27541c60a9e4170ec1940d60fc5408a4408407b06a4405ee79940496947402f62f53fbe63c13f6c1b733f4e228a3f11611b3eb42bfa3e12c7723dbe9c8c3d9603653d883b833d2718ad3d1009e13cc5e1b93ca4f86c3b3a508c3b1a2d2a3ad7d8023a842e223a75cc833a4139e73a3a69b539df60663948520439458c5f38d7945e38650d423828b69f381df49837ce3a6937a5734f376bb66436d9930836874aba3672ba243641940935823129354b547935300fe534b9efcf346fa32d344a616533f79b6533eeb11b33c91f573395cf30336ba6b9
  | 6, 4 => 0x53b2278f538a35da5304457a52d4b8f5522cd75c51fa8b77518ce16f514abf8d507c18da4fd63c634fcc0b1b4f8a3cb44f41aba14f19e04a4ee555754ebcafd64e967e4e4e4076434de1bf624d8440ef4d578b594d0203e74ce69ba94ce697c84cd8cfe64cd391e84c4ad1124c3100eb4bf58ccf4bd0eb074b5882384b2870a74b0a9aa64afccd1e4af290644ab096b74a993d914a65285f4a5305234a4de9fd4a42829849a9112849a5c57f499b52454940b5f6492e3a004926b5104872a69447edb25c47a969a647989971475821f24730387a47198b5f465d31f045f33cec45d7df1d4592286c4516d08944d2c58c449e3eac4487dde1447607e843f88eab
  | 6, 5 => 0x661766a565bfd90d65bee7416539ae4664818a936475762d63b6134d63885b046371492062a77408629abba06261cfa96218058a61d3179b61b265a1612ef5ae611c9e3a61113cc260a462ac605add0760524168602bb2d3602b50d25ff7ae685fc4a3aa5fc3552a5f7c47355f691a1e5f16df6a5efafe985e642d4a5e3129805da62f275d915def5cea777a5c8e153c5c83831c5c37300c5bbb23a85ba4dd8f5ad8fd485aabee995a86b4fa59fa0c75599316fb599310b75909442258ebe6a8589b9a1a585b32aa57ec45ed57c889975798a8b857498f28573e46bf5697767c562b742b5627b54e557f5c91557b785e557784d6548e85c35467015e53bebeac
  | 6, 6 => 0x7753326e7736eea3760b20f275f9f5b775d3fbe3758c4baf7574ca9175551c4675300ff7750a937674e4160d74c7f70274bf13df7492632173e89d1d73d21ef673cb755b730b9cca72e6433372214a3d7183ab2f715db15b713584bc7127bcda7109148f7086eda070385f63701c3985701370f86ff4f70f6ff14a9a6fc99c266fa51e8b6f2dc9df6f1ccebb6f19fe846eaf552a6eaa49506df384186d3049b76ce2bb5c6cc76c076c1448fb6b38251d6b26c89f6b0bb80b6a74f2846a4ef8b06a206cae6a145e3369e1156069d7495d6921b280689eda7668992e7e6811ca1f67fb8f0367d9eb7967a1484c678e3272670fc65466fae65966e4cb6d66c7c697
  | 6, 7 => 0x8655f82c8625f8e4862496c98613cc8c85d1b7bf85c3efdd85bc2eb185048bb884f9390c84f711d384c9277b849fcae68492bb1f8478c23d83176413820143b2815a7dfc81414c05812efbb88095214780861d00805510797fe70b317f6ccde87f5d02fb7eed42a27ee2e3f17ee0f02f7ec2ff147e7554e07dffe98d7de83b6e7daa935a7d80a0d17d6b27ea7d384bf87cc86c177c2a65757c12411a7bebb02d7be59c017bdfce387badea667ba061757b8d33b37b7cd79f7b64dd5e7b0a60e07afe7e117ad62e367a67c9f27a4148977a32935a79a9ddf479a44cd9797ec6d17976ef1679200ff07903f0e57891b1e47846c68b7814c6db77beac4177a0ef12
  | 6, 8 => 0x99c7e2709952a788992c9f8b99179fc89909d0f298cd9ff198afad879857e7cc9804ecdf97680ef19743be4a96ff8633960d986095a7389d9582637995752b2c95225003951b02e39460030e9443e403935f6e71934c3598933ff55192af3c869294202a927e36f29223dc85920b188891d7069f919b94aa9180cfe590853dfe9081cf04900aa4f38fa573e08ed844d08e4e62f08e348ce58e2636518ce6acb38cd135348ccae75c8cbf29ab8c833b648c50b5c68c4af6538be8e88b8b34a47b8afd75c28af4dc708ae6d52d8ae435ad8ac8737d8a7a9db88a58178c897d0b8e88f4e13c88b1ba0b888a4536883db46387f329e7879169e887655b3e87347efa
  | 6, 9 => 0xa78229f8a76b4f4da74c96f8a6dd46a1a6b8a354a59a5c9ea52e65f8a505814da4f7cd00a4c1447ba43a431da406231da3f6d802a3bbbadca381cc34a334fe9fa2c26954a2b002d4a2a168daa28e7ac7a2753f31a2642b0fa2592026a215ee3aa1d495a1a1ad9b2ca0f67ce7a096c1e2a059fd58a03d920fa02cc4f9a015260fa011ab5a9fad54a69f6861d19f6427a59f608fe19f4c42c69f439daf9f2064d99f18498f9efdaaf79e31fd9a9dc7736f9cfd9e579c72a3fe9c3b72749c2b46129c2645f49c18e74f9be0a61d9ba14a299b5a8a139b52b2589b3c76da9b27dcd09ae36f199adf26369aafff8f9a4e0a259a482b1f9a2ec3229a1340a199cb321b
  | 6, 10 => 0xbdca9c5bbda35685bda06875bd462f5abd1c8ce5bcf93822bcf80b4bbc11166ebbc01f92bba40087bb67b744ba31685fba26d3d4ba0e68efb9c41820b9a1b450b84baca8b72db5ffb6eb0984b6bbe3b0b6a18bcdb61fa745b5e529a9b58652d5b52dea87b50f6035b4be85ccb49765e8b4814cd8b44ffd55b356b780b1202228b0f3e942b0e62160b0841761b05441e1b0502006b001f993affdfec2aff5a17bae7a07f8ae27e6b4ade4d713adc8f520ad43ce30ad1807d2acbd3eedac637b96ac4e32baac12c789abc33861ab86983dab380702ab253e7aaab9a7a6aaab1e76aaa346bbaa4ba25ea9e53097a9bb98f1a93ece11a8cc5a0fa8255610a7ff1c7e
  | 6, 11 => 0xce8cad89ce604b23cde49ad7cdb5173bcd77d9bdcd3a31a9cd0101bcccb6957bcca51854cbfd5241cb975c33cb753a50cb5b9707cb3f63a8cb189849cb11c956cb079048ca011952c946b9f4c8eb13c6c8afae3fc88fb477c87d0e7ec803b5f7c794af50c70a293ac6feefc8c6d99631c5d23112c5bc552bc5a7dcd0c5783282c576664ec5703ba8c4f074e4c49e2c96c4962c22c48883b3c479785cc474c93ec473b45cc4596798c406c3f6c3f8787dc3b8384fc3a85e1ec372a021c3568116c34137aac3248b03c29d9c4ec28e41b3c10cd7c1c0eb8503c0c020cbc0507b35c0448186c025b034bfcadd86bfc7fdb2bfb48360bfa0b469bf54dca4bf528df6
  | 6, 12 => 0xe2017376e1fd7875e1e1596ae1d78511e1309fe6e112c699e0b0c46fe05f7a46e04da66bdfc86e54df8e4de3df722ed8dea63821de84022ade09b4f8ddfe05a2ddecd9b0dd189d12dcd06569dcb4465edcadea1cdc51961fdc0d1a39dae7f096da929287da847abfda383ba1d9edc432d9548126d951adb5d8ec8c0ad8bdf00cd8326b5dd8093b49d7df7070d7560820d7328f67d65abd9dd59f3171d54af029d4d98ad4d480d08bd403029ad3eec0f9d332154ad2fffa58d2b65212d21b972fd1ea4df1d1ddd35fd1adc1ced1a51e2fd166f4c6d02ede41d019e8fdd0122555d000bef7cf6ae6fbcf1fae03cf190985cefa0b6acef233afcedcce3cce978d00
  | 6, 13 => 0xf353e2dff302c969f2ab5339f2366c4ff204dd80f18ea91ff15207d9f0de86aef0813449f0666687f02ec572f012a667efda37b6efd88253efc05e19efb3174fefa703a7eef80020eea7e7deee138399ee026a45edff4ae2edf3b601ed3d6e13ed1e51c1ecfd23f0ec452a34ec41d777ebd7036ceb9e1ad9eb813c55eb72acb8eb03f5d0ea00eb5ee9f4f8b5e9b0ecf4e9a74710e99a2c5ee989771ce9200cc7e7d82b47e7b0aa39e7a0eca9e6e48504e6352adae5ee6b45e5da922be5da1da6e554ff06e4ec07f4e4c3e5d3e4ae5858e3efa15de3d77857e3c9a789e3879866e34e74c9e2f79f04e2d0e57ee2ad5383e28ba7d6e22f06d6e219894fe20d3b07
  | 6, 14 => 0xff99db15ff8f9f20ff6a265dff36dd8aff10f27cfebbc6acfdd88395fdaefc54fd358650fcf71076fcf212c5fc697111fc02cecffb510fc4fad3ffe0faa9aa91fa0bebf0f997bd61f990edf1f9827ca6f9401e7ef8d39dbaf83dadedf7bad5e3f7ad0e01f78b280ef780de38f7751f32f6f85452f6bd43b9f6b5bc52f5dd3d9ff5ad2c0ef58ceff3f585bf3df54d7692f528993ff4fbad49f46fc605f44ca7acf40fd99af3bb4b9ff3ad4233
  | 7, 0 => 0x24f1d90e240e55d523ca24ee23a42b1a237bfe7b22ce1c66225227cd21f40ce0216845b420bd10b41df0a8231d0c61251c7f660e1c1160c61bb0c3a11ae554351a28899f19e4b47719b15e6819728323194d07b418bc18ae189246be17c5189417c2485d1780280516ed244d16629d12159b56a6141f8fdd13cb5eb413b478a2132f5a0212895f3911f546a611c9fc59114178571077a33f106602d20feca8e60fb8102d0ed48efb0ecd7e060eccb7400de1f81f0d4e01930cf973980c56f7340b4fbde10ae213d909d73f8709213d850801277906d9735906d33f740626d891054abf390544cdf605152b6504b0d4b1038f05d202f5fddb028b04db00f26ece
  | 7, 1 => 0x48e4e5c048bd6fe8485c142b47c09368477294e6475675db470ecdb246f3f1d646e757da46cd9c5045d1eda145a5e83044d38feb4488eff643cfd02243876b20417604ab407b06a44027bccd3fd89f2f3f11611b3ed6aa253eb5e2393e518b853d7b1e3a3cec2ddc3cc117773be83f2a3b8834553a842e223a43de833a2919be3913ae5c38b8fc73386dc6753818317e37f14df1376a4f6936ce802a3661bf25356a86a33567738435031cd034d1c21a3463105d31dfadd3315f0dca3092a0e2307681d7300da5172ff00c9c2fd3ed912ee5f83b2cf45da32ceb381e2ccf19132bcffa712b61f5292ad82ba32ad2a9b42999ac2d292e66d928f2496d25720095
  | 7, 2 => 0x7011161a6e13b8366d7b8cdc6cb455396bbf6b7e6ad5427668f8c50e6874221a679e3ab86722ad00664a2e4d660e5a6c64c1724564bb1a68644d15206448c29f6438425e63ff7f4763d8096f633a6301628c80ec626c61f960c081b7606e60736013f45560124fe05fecffb25ed2ab605db7a25f5c6ed33a5bff01595b8b47325b1760205a910ab55a0f56b159ebf44c59af2fc256713ef9561e30b3560409b2557b785e555e780a54f67c9354bb116254aaa4ce545c920b5320648552c780f052b2351451d26b815166de985164663950c1bb7d509f8ca34fb0e21d4f85907a4f1c75a54e828a574d2885244cd3f7294cae6cf64c8d80f44c11abda4b36c4a0
  | 7, 3 => 0x967edfc8952bd6ec9504611494ea2150947f4d459460030e941af6919353153f92a935379244de83924276378fdd4beb8f6f46a38f0950aa8ef463db8ed4acb68e9d72eb8e82677f8dfd48df8cac4f718c97eb368c0b847c8b9a7c8c8b3625d88b33f1af8b3305c98b02f4388ac1d328895dd9a1895198f185db428985b3ccb1859d96c684fccbd184d2c17584135e9583b31a7d824f20f68128f3f380b18522804dee4d7f2d59fd7efd0f3a7b7c8fb07ac3e1087a6d1da77a5ac6337a3e2a5c7945698779200ff078e4f5a278ba6f2e77afb277776f5179770282c076bb42fd76abcfae764d3db574e4160d73ba132f739f2b3971e3fb21719204c570f15046
  | 7, 4 => 0xbe769f18be620e8cbdbc8780bd15572dbbc01f92bb67b744ba427f45ba2b822db9eea521b9534e08b7f96484b72db5ffb63bc650b5e0fc76b5c668b8b53fb63ab4800872b40dd47bb2e6205bb2554b98b2383e46b19e29acb110084db102406bb0b06ff8b01efd54af99e6ccaf359018adf473f8ab7128a0aad9bca3aa6baa8baa454a00aa014fa2a9bb98f1a99d0106a9536d8da8fc3611a888922ba837e8f9a7de7870a77db8c7a768b603a7376a35a6bea662a64e8b36a5ef21d7a59a5c9ea4072725a304b735a2753f31a048e4049f439daf9de979739c47651d9b8d905f9a7f96a99a31aaa6993e76f198fd6fd79839f57d98210bea97e41072975031b7
  | 7, 5 => 0xe604fcffe5f93c5de47a7377e44ff14fe4386609e3963e6de2e2b38ee2760958e2295a12e1f09bdde1edd638e0c63e71e061e7bddf8e4de3df890945df1b03fdddb2f137dd44ebefdcf66048db27b5cbdae1e332dac958abda288db6da067d68d98ea32ed8dedc62d80e38fad7fb8f7bd6363344d5f72ec6d41e6794d2598addd189d4a1d175aa0ed111535acff609b7cf352890cedaf033ce16f6e3ce00b9e2cdef810bcd52d7cdcb78c448cad7f953ca86cefdc98e47ffc8357a45c75b6fd1c692210fc66c1ee5c629c73fc5ee501dc5ca4838c58c5ab3c58557c3c41fa15ac3254894c11b76cfc060a091c00c52d3c001045bbf75efa6bf488357bead66f1
  | 7, 6 => 0xffcabaaeff2d1187ff18459fff0a3806fee14d72febb539efe7f2f72fe777aaafdf4a2a0fd2dc956fcf71076fc327fb3fbc9cfcffbadfa39fb6d2ecffaa3a2ccfa359d84f99e9bb1f9392866f911b28ef8ec2452f71c65bbf5fa2ad6f542c7dcf3caa704f3b2e47ff2f404dcf27fda76f1dccc71f0faa5b9f02ec572efdc7d24ef2e9b0fed6973f8ed1e51c1ece046c1eca0d884ec58a0dbec4ae460ec3c81d0eb8ecbc3eb406b8feace13c6ea982129ea5d0618e9e3dfc4e9430aa7e8a202a5e666e665
  | 8, 0 => 0xf9554771f92dd199f61649e1eab44034d43a869fc43bc065c02871deba47a138b91fed18b749d50ab03b1c5fa42346309437159c8ff96af68f8b65ae77cbd18269742fbe6356820c62a89ff744efaef6448b58423ef2c9303e51fe3b3d084ce73ba4536029b5cb38242a74e0196926bf167ebc1d0566de44
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc80cc80cc80cc80a0a0a0a0a0a00000f0f08080f0f08080cc00cc00cc00cc008888888888880000ffffffffffff0000fcf0cc00fcf0cc008080808080808080
  | 0, 1 => 0xeca0eca0eca0eca0ffffffff00000000ff00ff00ff00ff00ccccccccccccccccaaaaaaaaaaaa0000a0a0a0a0a0a0a0a0fffffffff0f00000f0f00000f0f00000
  | 0, 2 => 0xffff8888ffff88885f5f5f5f5f5f5f5f88880000888800000f0fffff0f0ffffff0f0f0f0f0f0f0f0ffff0000ffff0000f0f0f0f0f0f00000aaaaaaaaaaaaaaaa
  | 0, 3 => 0x8888808088888080f8f80000f8f80000fcf00000fcf00000fc00cc00fc00cc00337f337f337f337fec00ec00ec00ec008888888888888888c0c0c0c0c0c0c0c0
  | 0, 4 => 0xffffffff33333333fafa0000fafa0000ccc0cc00ccc0cc007f7f7f7f7f7f7f7fffa0ffa0ffa0ffa0f0f0a0a0f0f0a0a0aaaa0000aaaa0000ccc0cc80ccc0cc80
  | 0, 5 => 0xff00ff00ff00ff0f0f0f0f0f0f0f0faaaaaaaaaaaaa0a00505ffff0505ffffffffffff77777777fffff0f0fffff0f00000ffff0000ffff7777777777777777
  | 0, 6 => 0x4c4c4c4c4c4c4c4ccc88cc88cc88cc88f0f0f0f050505050ccccc0c0ccccc0c0cccc3333cccc3333c3c3c3c3c3c3c3c3b0b0b0b0b0b0b0b03333333333333333
  | 0, 7 => 0xccc0ccc0ccc0ccc0005f005f005f005f0000f0f00000f0f0aaa0aaa0aaa0aaa0ffffffff5f5f5f5fffff0f0fffff0f0fb3b3b3b3b3b3b3b35a5a5a5a5a5a5a5a
  | 0, 8 => 0x5555555555555555f0f0f0f0f0f0a0a08f8f8f8f8f8f8f8f8880888088808880ffffffff0f0f0f0fee00ee00ee00ee00fff0ffa0fff0ffa0fcfc0000fcfc0000
  | 0, 9 => 0xfffffffffafa0000f0f0f000f0f0f0008a8a8a8a8a8a8a8aaaaaa0a0aaaaa0a05f005f005f005f00ff33ff33ff33ff33ff80ff80ff80ff80000000000000ffff
  | 0, 10 => 0xffffffff88880000aaaa5555aaaa5555f0f0c0c0f0f0c0c00f0f0f0f0f0fffffa2a2a2a2a2a2a2a2fc00fc00fc00fc00a5a5a5a5a5a5a5a5aaaa8080aaaa8080
  | 0, 11 => 0xf00ff000f00ff000000000f0ffffffafafafafafafafafff0ff00fff0ff00f8f8f8f8f8f8f8f8ff00cc00ff00cc00cccc0000cccc000000cc00cc00cc00cc
  | 0, 12 => 0x9999999999999999ffffffffcccc0000f0f00f0ff0f00f0faaaaaaaaa0a00000fcfcccccfcfccccccccccccccccc00008c8c8c8c8c8c8c8cfcf0fcf0fcf0fcf0
  | 0, 13 => 0xccccccccc0c000006666666666666666ffffffffaaaa0000a0a08080a0a080803c3c3c3c3c3c3c3ccccccccc4444444455555f5f55555f5fffffffff55555555
  | 0, 14 => 0xf0f0f0f0a0a00000fafafafafafa00007070707070707070ee00cc00ee00cc003f3f3f3f3f3f3f3fa080a080a080a0800f0f5f5f0f0f5f5fecececececececec
  | 0, 15 => 0xeeeeeeeeeeeeeeeefcfcfcfcfcfcfcfc0f0f00000f0f0000c0c0c0c0c0c00000aaa8aaa8aaa8aaa8a8a8a8a8a8a8a8a8bbbbbbbbbbbbbbbbafafafafafafafaf
  | 1, 0 => 0xaaaaafafaaaaafafcccccccc0c0c0c0c3030303030303030ffffff00ffffff00ffff000fffff000f5050505050505050c8c8c8c8c8c8c8c8cccccc88cccccc88
  | 1, 1 => 0xcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0cffffffff22222222aaaaaaaa0a0a0a0af0f0f0a0f0f0f0a0ffffffff44444444ffffccccffffccccaaaa8888aaaa8888
  | 1, 2 => 0xf0a0f0a0f0a0f0a033303330333033302222222222222222ffffffff50505050a8a8a0a0a8a8a0a00000555500005555ffffffffffff0f0fffffaaaaffffaaaa
  | 1, 3 => 0xff33ff00ff33ff00ffffffff30303030ffffffff11111111dd00dd00dd00dd00aaaaaaaa22222222fff0fff0fff0fff05555444455554444babababababababa
  | 1, 4 => 0x4444444444444444fafaaaaafafaaaaa3377337733773377fff00000fff00000ccc8ccc8ccc8ccc8f0f0f0f0c0c00000ff22ff22ff22ff22ffffffffffff5555
  | 1, 5 => 0xa8a88888a8a88888aaaaa8a8aaaaa8a8bfbfbfbfbfbfbfbfababababababababeeeecccceeeeccccffffffff00550055ffaaffaaffaaffaaffff0c0cffff0c0c
  | 1, 6 => 0xff03ff03ff03ff035544554455445544aabbaabbaabbaabb000000000000ccccf5f5f5f5f5f5f5f5ffff5555ffff55555555000055550000cccfcccfcccfcccf
  | 1, 7 => 0xffffffff03030303aeaeaeaeaeaeaeaeffffffffffffcccccccccc00cccccc00ffff0a0affff0a0af5f50000f5f500000f0f3f3f0f0f3f3faa88aa88aa88aa88
  | 1, 8 => 0xffffffff0a0a0a0affffffff0c0c0c0ccf00cf00cf00cf00ffffa0a0ffffa0a0f0f0f5f5f0f0f5f50000fafa0000fafaff30ff30ff30ff300303030303030303
  | 1, 9 => 0xaaaaaaaaaaaa8888ff00ff00ff00cc00fffffffffffff0f0f0f0f0c0f0f0f0c0dddddddddddddddd0f0f0a0a0f0f0a0af0c0f0c0f0c0f0c0f0f0f3f3f0f0f3f3
  | 1, 10 => 0xff11ff11ff11ff11ff00ff33ff00ff33ffffffff00003333000000000000aaaaf0f0f0f030303030ffffc0c0ffffc0c0ffffffff00330033ffff0303ffff0303
  | 1, 11 => 0xffffffff000f000f333333333333ffff0000fff00000fff0aa80aa80aa80aa80ffffffff555500005757575757575757ffa0ff00ffa0ff00ffffffff0f0f0000
  | 1, 12 => 0xf0f00000f0fffff3333ffff33333333000033330000333f333f333f333faaafaaafaaafaaafcccc8888cccc88883322332233223322ffffffffffff3333
  | 1, 13 => 0x555f555f555f555f0f0f0c0c0f0f0c0cfff0fff0fff00000eeeeeeeeeeee0000ffffffff00000f0f0000fcfc0000fcfcf3f30000f3f30000ffccffccffccffcc
  | 1, 14 => 0xee00ee00ee00eee0e0e0e0e0e0e0e04040404040404040f0f0e0e0f0f0e0e0fcfcfcfcfcfc0000ffffffff000055555555505055555050f3f3f3f3f3f3f3f3
  | 1, 15 => 0xfafaf0f0fafaf0f0ffffffff05050505afafaaaaafafaaaaccccccc0ccccccc054545454545454545555777755557777ffaaffaaffaa00000a0a0a0a0a0a0a0a
  | 2, 0 => 0xfc00fc00fc00fcffffffffffffaaaaffffffffa0a00000000000000000f0f0ffff0505ffff0505bbbbaaaabbbbaaaaaaaaaa88aaaaaa8800ff00cc00ff00cc
  | 2, 1 => 0x333300003333cccccccc88880000ffffffff33330000ccddccddccddccddaaaaaaaa888800005550555055505550ffffffff3f3f3f3f000000005555ffff
  | 2, 2 => 0x11111111111111115577557755775577aaaabbbbaaaabbbba0a00000a0a00000ffccffccffcc0000555555555555fffff0f0f0f0f0f0c0c0000000003333ffff
  | 2, 3 => 0xff88ff88ff88ff88ffccff00ffccff00fffffafafffffafafefefefefefefefeff55ff55ff55ff55aaaaaa00aaaaaa000505050505050505aaaaaaa0aaaaaaa0
  | 2, 4 => 0xff0fff0fff0fff0ffffafffafffafffa000f000f000f000fffffffaaffffffaaffeeffeeffeeffee0000aaaa0000aaaaffffffffffffff000000cccc0000cccc
  | 2, 5 => 0xff000000fffffffcfcfffffcfcffffeeeeffffeeee0055005500550055fffffff0fffffff0eeeeaaaaeeeeaaaafffcfffcfffcfffceaeaeaeaeaeaeaea
  | 2, 6 => 0xfcfcf0f0fcfcf0f00033003300330033ffffffccffffffccffaaff00ffaaff00ffc0ffc0ffc0ffc0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x48040060803818c0a0401980802003
  | 4, 0, 0 => 0x4804261940100430104070200800407004100040b84c080340102008004070200e164070140815406814180340701c141440904c0e064090440e104070201e004070200e0a406814180b4010200e0a4
  | 4, 0, 1 => 0x708840214090440800407020400a407020081f407048020040707808004070740e0a4070701000407020141b40101408194048200e0a4070100014401004180a40702034004070200e004090440e0a4
  | 4, 0, 2 => 0x4804180a40100426194070980e0a4070204a0040904c0e0b40480430104048200800407020082441182018064
  | 5, 0, 0 => 0x70481a3208282402130604141c0d040c460a0904030142f507010322e14a8481a11060b541c0d0602858a2b0904c08195070a810040ca8382607050a541c130401050a0e0403008005070482604002848220c0202944e0d0403014a0e0908808195
  | 5, 0, 1 => 0x1d034220c0828381a081c8c1412080601014a0e0409430105070481a0c1c28381a08060dd41c120983c32a0e0084c101950704826070028001c080382901c0d130302ca0e068206c0a50104c10040ca8481a350602941c081a01020a0e0684c66105
  | 5, 0, 2 => 0x7020081000283810040c80141c410403014a0e200103010507034103f052838100c050f941c13020647aa0e098200e105070344c0a1828382407050b941c120981c78a121184c180b51d834100c05283846080382941c0d0283042a0e0904c34005
  | 5, 0, 3 => 0x7034100c0b283826040c851404120981050a020682018165090348c0c05a8382404228b941c120982836a0e0904c0e4450702018250528381a0c050514240d088fc20a170684c180b521834100c05283826082106541c080206000a0e11898180a5
  | 5, 0, 4 => 0x9034220c2628382404268b941c0d0f03014a27068201430507104440c10a8381a08260c144e120981032a0e04030144b507128100c05283824130207d41c130200052a12068d41816507124100c0528382413020a1424130206490a0e0904c0e475
  | 5, 0, 5 => 0x7034100c29a8382413210a141c402906020a0211820180a5070481a0c28a8001c080200101c120084c32a3b068201816507034100c2828383c13020654040d0402860a0d04030160a5278344c0c05283838130406541c12270fc20a0e0681418155
  | 5, 0, 6 => 0x703418160a283824130209141c080783014a570904c0819507034260c2b280824130384141c122a81032a121184c1806507034100c0028484611060414240d06028a8a0e0b84c081550b834260c01a8387413020654040d0403000a0e0401030475
  | 5, 0, 7 => 0x70481007052838245d038294240d1103016a0e2e0201816507048261a0ca8381a22108c141c122d81000a0e2d154b2105070482607082838241303865424130881032a0e13030142f50104826420ca83824131b0f141c0806028b0a0e09010002e5
  | 5, 0, 8 => 0x70041018082838460c0505141c1209810c2a0e04030982f50484c10040ca80810040c04141c0d050c028a0e04010322e507020080a00283824600382941c0806028bea0e098200e0a52184826040ca834100c0517941c260601014a0e040302c4b5
  | 5, 0, 9 => 0x9034220c0b2834100c0501941c080601098a0d04030c40a501004260c0828389408050c140408060285ea0e11820181650704838130ca838b808050c141c552c81020a0e068202c3050703418000a283810040c06541c13020a052a0e2d020180a5
  | 5, 0, 10 => 0x3304826040ca834220c050a541c010403014a0e098204a195070343c0c002808100c0202941c0d3283020a1209810161950682018640528381a630400141c121108020a0e2e02018005010340a0c0828389208060014040d0283032a020981032295
  | 5, 0, 11 => 0x1048260705284846110602941c0d04030d2a0e0981c20295070341000182838440c108bd4d00d0403014a0e0206020145070481a1333a8082e13020654240d0882860a0906820181650704808281728384608050c141c0d040303ea0e06820a6305
  | 5, 0, 12 => 0x7020840c052838440c0208541c0c050505ea0e040300e0a50704c100400283824130780141c120981c14a0e2004c0819507048100400280824040c8b941c0d0403062a120684cd428509034220c00283826420c8a541c520406020a0e1182018005
  | 5, 0, 13 => 0x3684826040ca8381a0803829424130206406a120684cd41950488c100c052838100c0b0bd4240d0883078a0e1d010322e507034100c1ca8381a08061b141c080d03014a09068201430507048021808282424130206541c1206840d6a0e0e02030105
  | 5, 0, 14 => 0x6820186f05284822040c041424133101032a0e0403008165070488419172838240d099b941c080206014a0206898180a507020080a0ca8382407080b941c520403014a120684c6c0b504834100c00283818040505141c12098108aa0e0682018245
  | 5, 0, 15 => 0x704826070b2848220c050bd41c080384014a0e040102073507034100c392834220c080f541c120984036a0e1304c0819507048020c052838100a180bd48612020645ca0e068304271507070100c05283824131286541c0d041c000a0e0904c084d5
  | 5, 1, 0 => 0x12069d8180a53404826040ca8382413021d541a080602890a020904c08005070480a040ca82410040c04141c120988020a0e04010143050704826740ca838100c000bd41c12021845ca2b0904c08285
  | 6, 0, 0 => 0x10481a133c8c181c122e830142f604834100c080b981c5c06820180a60708c260c080a581c0d09830f229600038241302001476120684c18166070e8260c080bd81c120684c185060903426350611d81c1206830f00a609034267706041804120684c14306070702608060418240d09830160a6
  | 6, 0, 1 => 0x7034fc18080a581c120981032296070e81a0c081f58240d09830f81060704c100c050bd81c122a830202f6070481a13061ed804121184c180a6218e81a0c080b9804120684c187a6070481a0c308b981c0d110302021607048021306041856120684c182860704c1010180bd81c1204030142f6
  | 6, 0, 2 => 0x721024131f84181c830684c18106000081a080602941c120981030476070481a0c410b981c120981032476010481a220604181c120684c1853607034100c050c181c121184c203060704826044084181c120684cf2306070481a1340041804120684cfe19607048a4130611d81c0d2e898180a6
  | 6, 0, 3 => 0x450481a130604181c890684cb20a60704c18102c0a581c1206954188860904c220c080bd8cc120684c20306070481a13061d581c120684c18876010481a130600181c12068141810607048b80c080b981c120681418196090341886080b981c120684c187a604834100c0c04181c120981020856
  | 6, 0, 4 => 0x703418100505181c1204030080a6090341810460b981c122e830080a6138481a10180b981c130611c5e296070481a130600181c3a0983008106070481a0c260b981c12069f8300a6070481a220604181c120688818196070481a8b060418d0120684c18196330481a130602981c1225030202e6
  | 6, 0, 5 => 0x70a81a0806065922120684c18106070342608060a181c12098301458607034260c238f581c1304030080a607048aa0c0204181a130403020486010341810170a581c900904c08196070481a8f0823991a120684c18106070481a630c04181c120983c180a60704826101816181c130401020306
  | 6, 0, 6 => 0x7048260c038418861209830202f6448481a1331041824130883008106070341819170a58000e09820081950104826420604184e0d098201810607048260408255928120684c1810609034ec130604181c120684c18936070482647180bd81c0d0983042926158481a1306041856120684c18196
  | 6, 0, 7 => 0x903426104d8c181c0d11020180a607034100c0805981c0d2004c180a6072681a080602981c2306820180a6070481a13062658041206830142e607034100c1a04181c120684c18986010481a13060f181c0d0425c18106070348013080c18041206840602e6070481a13082598240d06040162e6
  | 6, 0, 8 => 0x70481a7e081cd8040d0982018196500481a130611d81c124f84c2030607170100c0802981c1206864602e64f0481a13080c19223a0684c181064e8481a130604181c1209810202860704826040c8a181c08060405c2f60704c1804238a581c170904c081960704826420606581c1209a7018476
  | 6, 0, 9 => 0x70201818080bd8cc1206830202e6070482604238c181c8906964202e6048481a130602981c12098302c4b607048460c080b981c0d098308e146070481a0c3c8b981c0d3f10030106048481a13080c18240d09a8818106070494213080c18121304030202f6092681a110604181c1206830142e6
  | 6, 0, 10 => 0x70481a5b0602981c1209810322e601048a4130604181c3a06840602e6070481a130829581c1209810140060903426350604181c1209831042f607168260c080a581c120684c0e10621848260c0204181ca40684c1819634034260c238a581c120684d4610609034260c239218000e0688818215
  | 6, 0, 11 => 0x70481a130611181c12208881810607048b413080c181c3a068201810607048260c260bd8da120684c180a6340481a13238c181c12060405c586070201804080b98da120684c2030607224241302065804120981030106070e81a0c050b9804120981020196138481a130611d81c0d098206c106
  | 6, 0, 12 => 0x7048268f0204181c4a09840602960104c1810178a581c0d2e820180a6070481878170bd81c120611c5c2f60704826040c06581c5c0982018476072a01a130604181c122d04c180a6010481a130629d812130403008106138482610180bd81c0d098302c296070481aa60602981c122904c18196
  | 6, 0, 13 => 0x550481a130604181c120983008826070481a130b0c181c120684c18a76070495213060f18040d09830203d60703410700602981c0d20030202e6070341010050c181c0d2a82018106010481a13061e181c892d04cb2106000381a0c0505141c08060103010607048b6130206581a130618820296
  | 6, 0, 14 => 0x7034260c0c8f58860d060405c29607049344e0604181c122504c1430601048260c050bd81c121184c18166070481a13061e18240d0998820306070481a13062b181c2304030200a6010482610180bd8241306040162f6070481a13558658240d09830de106070481a4e0602981c13060645e296
  | 6, 0, 15 => 0x70482619180bd81c0d0403020006070481a13062b981c0d098311029607034100c0c80184e120981020306070481a131b11d8121206830202e6070481a13062b581c122504cf230607034800c0c0418240d098301406607048260c021318240d08830200a609034260c3102981c0d09830203d6
  | 6, 1, 0 => 0x7048260c3c8bd81c1206acc18826072c81a13062c58861206840602e600038b8080602941c122484c18006070481a13580418000e0904c082850104c1804080a581c1206010f02e6070481a131f8f181c12060108e2e6070342608062bd8d0120684c18826000381a080605941c0d0403030006
  | 6, 1, 1 => 0x72101a080602981c0d1304c180a6070481a0c051f581c120684d10306070496e130604181c3a0684c18786070481a13062d981c120684c18b5633048260c080bd8240d0983020b46070e81a130611d81c8909964202f60705c1a13060858861206830142e6070344c13080c181c1206898180a6
  | 6, 1, 2 => 0x500481a13060418d012068308e2e6070481a550611d81c0d0982860296070481a0c228b981c0d5d04c1847607048fc18080bd8041209810203060904c18040802d8da1206830202e6072901a131f84181c0d098208e3060704c18040c8a581c120683020b96070342608062e181c0d098207e106
  | 6, 1, 3 => 0x824130206541c2a06820184c60704826040c8c181c13040304a10609034260c3511d81c23098301429607034260c3d0a581c0d0983032146072241a132ca2181c120990820196070342679180a581c122d030202e6010481a13060a18860d09820181064a0481a13062098041209830080a6
  | 6, 1, 4 => 0x70481a133d0c181c120684c181f607034260c000a581c12068302c2e6010481a13060b581c120684ca630607048260c021e581c0d1103020296072ec1a0c080b981c120684c50a7634034260c080a581c120684c1828607034267f0c8a58240d0983032486070481a131f9118240d0984418476
  | 6, 1, 5 => 0x70481a22080c197e120684c18106070481a13062f98d0120684c203065e8481a133104181c123f0103010607100260c080bd8240d06188202e6070489410180b981c120684d78196010481810170bd8120d04030200a633048260c0204184e120684c18196070484613050c181c890996408106
  | 6, 1, 6 => 0x70481a0c0520981cc40684c18216070481819170bd81c1206b0c181060717026080606581c0d0983020c260704982130604181c12068309a2e6070481a131f91d81c120684c18696070481a220602981c0d0982018826070481a180830181c120684c00306340481a13060298000e0682014305
  | 6, 1, 7 => 0x70344c0c080b981c0d09820184c6000481a110602941c2a068202030604848260c080bd886120684c18786218481a130611d81c122904c30106070484613060018000e11820180a50712826080604181c1262830202e6468481a13080c181c0d3184c10196070481a7e0c1e981c0d041fc180a6
  | 6, 1, 8 => 0x70481a130ca9d98e1206830202e607034100c3c0b98041206010202e607034100c238b981c0d080c05c296000381a080600141c12069f830006070343c1306065804120684c6c106070481a0c440b984e0d0982020306070a81a080602998c120684c181060704c840c080a581c120684c18316
  | 6, 1, 9 => 0x704826cb0211d81c120683020ca607034100c0505981c0d043241810636848260c080bd8043a0684c18106070482642080c181c1206b20181060483426080611d854120684418106070e81810170bd81c120684d3030607048260c0382981c40098300810607034180a170a581c0d0983078296
  | 6, 1, 10 => 0x70481a79180b98040d09820180a6010481a550604199a120684418106070481a0a180b981c120684c78306010342608080c181a1304030200b607034100c0c11d81c0d2004c187a6000382413038414d012098308e2f6010481a5d0602981c1206010322e6070481acc0604181c1209908180a6
  | 6, 1, 11 => 0x703426080c8c181c122504c18476688481a130604181c1211830142e6070484613060f181c1206830f42e6070481a13061b181c1209868180a6073401a130604181c122e04c18476070e81a130604181c3a0684c1819600038241321065404120684c18cf6010499c1306041812120983008106
  | 6, 1, 12 => 0x9034260c083518240d09b4c18106072901a13060298ae120684c1819607148260c080a581cd2068201810607048260c0b0bd8d01206830202e6070481a7f0c8b981c120695418106070481a550606581ca40684c2030607048b4130622181c0806040142f6070481a13060e581c170684c18156
  | 6, 1, 13 => 0x70484613038418241306188202f609034260c350419b01206830202e607049ae130604184e120684c8e3060704c0818080a581c1206830002e60708c26080604181c126b04c181060704c08100c8a59aa120684c18106070342608061e581c120684c18246070e81804080b981c120684c0e0a6
  | 6, 1, 14 => 0x9034260c0815181c122904c2030607034260c538a59221206830202e607034fc080c04181c12098200819607048ba13020658d01209830084766d8481a130611d81c120684c18da6000241a08060294240d098441819601034260c238a581c126c84c180a636848260c02041876120684c18106
  | 6, 1, 15 => 0x70481a5b060018240d0983020de6218481810170bd81c130403020586010481a13238c18240d098301647607034260c3c0a581c1206954186c6010481a13062e181c1209810300a6010481a131f84181c0d0983020dd60704826040506581c120684c18af607048a4130602981c120684c18dc6
  | 6, 2, 0 => 0x704c100c238bd81c1209830203e6070481a131f86581c1221030202e6070481a130638d81c13080c05e29607048fc520c04181c1209831102f607048260c0205981c1209b8808106070481a130838581c120684d4e30607098260c080bd9c0120684c18106070201804080299be120684c18106
  | 6, 2, 1 => 0x704846130611d81c0d09830143d6070481a1338001886120684c18196070481a0c1e0b981c0d09840603d601034100c080b981ce60684c20e560904c18620204181c120684cf03060003810040c04141c120684c20e460704c180a178a581c122084c18106488e81a0c080b981c900684c42306
  | 6, 2, 2 => 0x70481a7e0c11d81c12068302c82607034100c080b981c0d04030322e607048260a180bd81c0d0983020ea607034100c0500181c12098304a106138489413060418cc120684c1847607035d213080c181c0d0988818216072241a132c91d81ce806820180a607034100c0839d920120684c180b6
  | 6, 2, 3 => 0x70481a13061858240d09bb01810607100a413060419d6120684c18106010481a130620981c120983008886070482604081cd81a1304030205e60483426080606581c1209830f42f607098260c0204181c120684c1872601034100c0c04181c12099e4602f6072901a0c080b98861206010202e6
  | 6, 2, 4 => 0x7034260c140a581c120684c18f1607035e0080604181c13060101429634048260c080bd81c12099fc322f6070481a13063bd81c120683020ee60704826cb0204181c120981c200a607048260c2396181c130403008476218e81a1306041824ed0684c181060704c100c0817d81c130204060296
  | 6, 2, 5 => 0x70480818080b981c1202040322e60704892130604181ca806830202e6010481a130613181c122484c18196070481a130620981c0d0984060146073101a08060419e4120684c1810607048a40c080b981c1209830002f600038100c050bd41c1211030202f60104894130604181c0d0403030196
  | 6, 2, 6 => 0x10481a0c238b981c12098101430607034aa0c2c84181c0d04030208e6070489413060418240d09840604860704894130606581c1247810202e60704952131f84181c120698c2619607034260c050518000e098103229513834260c080a58240d098310c10607048b8130606581c0d3f020180a6
  | 6, 2, 7 => 0x9034260c0823181c0c080b85e296138481a130c8c181c0d598201847607048260c021e981c120684c184c6070481a0c538b981c5a09820181060704826043c8c18240d7984c1810609034260c0512181c2a04030202f60703480130611d8d00d0982018476010481a0c3c0b981c120684c50306
  | 6, 2, 8 => 0x38100c0202941c0d043d81810607048440c0204184e120684c18796070481a13063d581c0d060405c3d6070481a08060598d012098300810607048267f0206581c12069741816601034260c0c8a581c1206830f02e6138481a130602981c1206bd018106072401a0c108b9824a90684c180b6
  | 6, 2, 9 => 0x10481a130c8c18240d0983016196070a824130206581c4a098202030607048180a170bd8041304030202f60717026080602981c124d25c18106070482030170bd81c5c0982020306070498213080c181c0d0403020f860703426080605981c120983008006048481a130611d81c120983020f76
  | 6, 2, 10 => 0x10481a110602981c120684c32306368481a130611d81c0c020405c2960704826340204181c1304030322f6093e41a1306041804121184c18106010481a13061e581c3a06830f02e6070342636080a581c120981042196070481a13188c181c3a068308e2e6070a8100c0204181a1304030c4106
  | 6, 2, 11 => 0x70480810180b981c120684c6c0a6330481a130606581c0d13030200a60703426080622181c890684cb219607034ba0c050a581c0d06040282e60704846130604181c121184c18196070481a13061e581a130403020646010481a7e0c04181c120684c18fa621834100c080b981c122d04c18476
  | 6, 2, 12 => 0x70481a0c7e8b981c1206830f0f86070e81a13080c181c120684c183760704934131b04181c120684df8106070481a13063ed81c0d0403014476070481a7e0c06581c1206830502e607034aa0c080a58000e0904c0e0a501048260c0816181c1206010142e609034181017121804130403008106
  | 6, 2, 13 => 0x7048267f2106581c130403008196070489413238c180412098308e2f60003824040c8b941c120983c181060700426080604181c120682014306070e81a130602984e1206830202e6070481a5d050c181c0d0606020146070481aff060299fc120684c181060105c1a1306041804170684c18196
  | 6, 2, 14 => 0x70342608061e981c9009830422f60703426083c8c181c1211820180a6070481a55060298240d09b4c2030607048465d0602981c120983021006070481a0c5f0b981c12098314e2f6070342608050c181c12069542030607048260c0c9618240d09830c44760684c220c080a581c120684c72306
  | 6, 2, 15 => 0x903426110602988612068308e2e6010481a0c0c8b981d030684c181061d8481a130602981c121184c0e0a60704c1810178f58240d0984420306072241a552c84181c120684e0430607048260c3c0bd81c2309820180a6070481a130640580412069181810607170100c080b981c9006820180a6
  | 6, 3, 0 => 0x9034260c0826d81c0d098317029607034263f080a598c1206830202e60703426080600181c0d1304c1847609034260c0841181c0d1102018106070481a1365a9d81c120684cf2956218481a0c3c0b981c0d2004c181963403426080604181c0d09820fe196070481a080600181c120683020716
  | 6, 3, 1 => 0x9034260c0817981c0d04030204c6048481a1306065a0c120684c180b60704942130604181c120983008a7621834260c080a59c0120684c2030607048a413061e981c0d31820301064f0481a1306041804120983008476828481a130602981c5c0403030106070342647180a581c0d5982018106
  | 6, 3, 2 => 0x704c18100a0bd81c1209810300060704826040800181c120981032006218481a13080c181c1306010203d609034260c0842181c120983008786070481a131f82981c1209830143e607048260c0841d81c1209830205f6010e81a0c080b981c900983008216070481a135c0c181c12068d8202e6
  | 6, 3, 3 => 0x7048260c140bd8240d098302003609034260c0c80d914120684c184760904c18101792181c120684c190a6070481af00821581c130410818106138489413080c18d0120684c18a76070e81a0c080b981c3a06830322e601048b41306041886120684c180a6450481a130629da12120684c18106
  | 6, 3, 4 => 0x1034100c0802981ca40684c183c607048b4130606581c12068881847607034100c050b981c900688818216070342608060f1a1a120684c20306070481a138604181c12098103215609034260c0842d81c120684c18456072a41a08060298000e06898180a5070341010180b98da120684c18196
  | 6, 3, 5 => 0x70481a133c86581c0d0406020306010489413080c181c12099640819609034220c080b981c0d780202030607048fc130206581c4a0983020296070481a13380658120d09820180a609034260c87041804120684c1816613848260c080bd81c0d0983104296048342608080c181c8906820180a6
  | 6, 3, 6 => 0x70341847170a581c122484c180a6073101a080602984e0d098406029607048b813080c18240d09830211064a0481a130611d81c130601020146070481a130605981c120684d0430607034260c260a581c2a068201847607034100c0c02981c0d09964210f6072ec1a130604181c0d0403014196
  | 6, 3, 7 => 0x70481a13260c181c12040103010607048260c0512d8240d0983020066070489413060298240d088303010607048260c020a18240d09830c41960904c18040812181c0d061e05c296070489413080c181c122504c3230609034260c0844981c122e04c180a601048260c0c8bd8041206c4418106
  | 6, 3, 8 => 0x70481a78180b984e120684c14306010481a130622181c120691c602e6070481a0c5c0b981c12068fc202e60704c10040c04184e120983008106070481a130613581c1304010201960704826420611d81c122d15418106070489413061e581c0d31820180a6070354c080602981c520982018106
  | 6, 3, 9 => 0x70481a130646181c120684c33176070344c130606581c120684cfe2860703426080629d8240d0983020646070481a13064598040d0983014296218481a0c0c8b984e120684cf2306070481a13064558040d0982018476010342610180a581a130604016296073101a1306451825130684c18106
  | 6, 3, 10 => 0x1ca40684c1847607034100c081cd98e120684c18106070342608061e1804120983008196090342610058c181c0d0986460296070481a0c0546581a1304030de106070481a13062218000e06820184c5
  | 7, 0, 0 => 0x3824230983014c00070481a13061e981c120684cfe0c0538001c120684cf2306070481a133f84060e00070481a13050c181c2a0684c181014b838240d09831781070003824130601032c0e0946c1a1306041c1c0d0982018180838381a130403020197010481a130604016e0e09034260c08469c1c120682018180838381a133f83020297
  | 7, 0, 1 => 0x10481a13060408ee0e09034260c3c0b9c1c120684c2021183838240d098308e2e700038240d0983000c00000381a080602941c1254834260c23b8001c120688818106070a8240d0983014e00340481a130604181c840903418101738001c120684cfe196070a8240d0984060e0e0698c260806041c1c0d5304c100c08383824e80684c18b87
  | 7, 0, 2 => 0x70481a13061e020e0e09034260c08215c1c120684c181823b838240d098306c107070481a13060648ee0e09034260c40841c1c900684c181010b838240d0983014167070481a136483020e00070a81a080604181c120684c18108cb838240d0983032297070481a13060414ee0e09036381306041c1c120684c182105383912120684c18477
  | 7, 0, 3 => 0x70481a7f060405ce0e480481a1306065c000e09034180a1730001c120684c183c6000081a130403020c0e0684c100c080c1c1cd209034260c0838001c1206840602e607034ba260983020e0e0904c1810050bdc049009034260c08383a3a120684c18107070482608060405ee0e09174260c080bdc1c5c0684c100c0838001c0d060405c296
  | 7, 0, 4 => 0x70481a130606450e0e0904c180408029c1c1709034260c0838382e120684c18197070481a0c080845ce0e09034260c08481c1c128f834260c083838251f0684c181970704826080601020e0e09174260c02041c000e52034260c083038541206830202e7000381a130403032c0e09034fc130c041c1c120684c18104ab838251e0684c18107
  | 7, 0, 5 => 0x7269480d0983020e02448481a1306041c1c1274034261018380004120684c18476072681a130403020e0e09034260c238c1c04120684c1810173838240d098307e10701049520d0983020e000704826040c0418000e0904c08100cb038240d098302122790808240d0983020e0e092681a13060f1c1ce80684c181014b838240d0983020287
  | 7, 0, 6 => 0x72c8240d098308ee0007034260c080f581c125483426360838381a7e098302029700038240d09830f0c0e448481a1306065c04120684c1818083808240d098302019700039200d0983042c0e09034260c0c8b9c000e09830202f14b038240d098301400707049520d0983032e00070481a130629d81c1274034260c053838240d0983020e77
  | 7, 0, 7 => 0x70481a130616414e0e09034fc1306029c1c3a0684c181017383988120684c18107070481a5b0983020e0e09034b61306065c1c120684cb210183838240d09a3c18107070481a7e0984060e0e0904cfe0c080bdc1c3a0903418101738001c1209830142f6070481a130606032e0e09035e01306041c000e0904c203017b008240d09830c4107
  | 7, 0, 8 => 0x7490240d0983020e0e09034100c08029c000e0684c18100a3038240d2e830200a707048260c080845ee0e0948c1a1306041c1c0d2e84c100c083838240d5984c18477070481a130611d04e0e448481a5506041c1c120698c260c083838240d5304c18107070a82413060405ee0e092681a130611dc000e09830081014b038240d09830208e7
  | 7, 0, 9 => 0x704a4c0d0983020e0e09034260c23ac5c1c120684c181092b800000e0904c081950009c240d0983020c0e09034260c083e1c1c12099fc1804083838240d099381810700038240d0983050c0e093a01a0c080b9c000e0904c1804053038240d09bd818107000481a130604090c0e0684c100c08029c000e0904c081018309c240d0983020307
  | 7, 0, 10 => 0x70481a13080c052e0e090341859080b9c1c12069f8181017380004120684c18196070481a130606460e4309034260c080b9c000e09030202e17b0001c5c098201810607034260c0811c52e0e0904c180408085c1c129383418101738381a7e2004c1810707048940d0983020e0209034260c080c1c1c2a0904c1804083838245c0684c18107
  | 7, 0, 11 => 0x38240c020405cc00070481a131b04181c120684c181087b83964120684c18107070481a7e0606020e0e48034260c080a5c1c120684c180a23b839120d09830b2107070481a13080c10ae0e090342610238c1c1c120684c18105c3838240d098301429783008240d0983020e0e0903426080611dc1c1206974260c23b839080d0982018107
  | 7, 0, 12 => 0x381a130403014c00070481a550604181c8409034260c23b838240d098881810707049340d0983032e00070342608080c181c1211834260c0838001c1206820180a6070481a13080c12ae00070481a5d060298000e1d034260c08303920120684c180a707034260c080a640e0e480481a13080c1c04124d034260c08383824133f90818107
  | 7, 0, 13 => 0x72241a130604052e0007034260c238a581c1206830f010173838240d060408e2e707034260c080b852e0e54834260c080a5c1c1206830202e14b838240d09830204c7070a81a130403020e0e0903426cb0611dc00120684c220c0830381a130604053227070481ab30983020e0e0684c107f06041c1c120684c1810413af404120684c18107
  | 7, 0, 14 => 0x704934a90983020e0e448481a1306029c04120684c181005383912120684c20307070481a13060285ce00070481a13238c181c0d09830301014b8381a13060403229707049520d0983014e00070481a13062e18000e09034263f083038240d09840602e707049520d0984060e0209034ba1306041c1c1209830b21017b838247e09830202f7
  | 7, 0, 15 => 0x70481a13061e420e0e0904c185902041c1c123f04c180408383854120684c18477070481a130606014e0007034100c080b981c120684c180a0cb838240d099c018107070481a130c04060e0e0903426100c8c1c1c1206bc02610183838240d0982018197070481a5d0983032e0e09034267f0611dc004309034260c083039201206830202e7
  | 7, 1, 0 => 0x7210240d0983032e0e0904c1810178a5c000e09128260c0830001c122e04c1810600038240d0983104c02420481a1306041c000e068201818083038244a0983020307070481a7e09830f4e0e09034272806041c1c124d034263f083838240d0983042477070481a130638820e000483426080604181c120684c181060383988120684c180a7
  | 7, 1, 1 => 0x70481a130602a28e0001034260c080a58000e090341878173039121206830202e707034260c080c052e00070481a0c238b981c1294834260c083838240d0983020737070481a13080c1cae0e09034260c0845dc0027090342610183008240d0983020487070481a13060407ae0e092a41a0c080b9c1c1209830204717b8001c120684c184c6
  | 7, 1, 2 => 0x70481a13061e460e0209034267f06041c000209034260c05303824130601020297070481a130602860e0e090351e0c080b9c0002090342610183000240d09830200b6072402413060405ee0007034260c0c8a581c12068303010173838240d06040322e707398240d0983020e0e091281a13080c1c1ce80684c100c083838240d09b2c18107
  | 7, 1, 3 => 0x72681a130604052e0e09034260c084b1c006609034260c0830001c890684cb21060003824230983020c00070481a13061e581c8909168260c083838240d099fc18197010a8240d0983020e0e069f8260806041c1d2b09034260c0838001c120684c32306000382608060405ec0e09034181017239c1c120684e540c08383824130601020477
  | 7, 1, 4 => 0x7048460d0983014e0e968481a1306041c1c120684c18340838001c120983020586070481a134b83020e000704c100c0204181c124d0342610183838240d098304219707048fc520983020e0e090341810173e1c000e09034fc1808303854120684c181970724024130601020e0e093a01a130611dd9a0209034260c0839a0240d0983020477
  | 7, 1, 5 => 0x10481a130883020e0e0904c1818080bdc1c1209830201917b83a5c120684c18107000381a400983020c0e090341810171f5c1c120684c185923b800041206830202e6070481a7e098308ee0e090341810180b9c1c890904c181017b8001c12098308e2f607240240d1103020e0e0904c1810170bdc1c120684c18100b3838249a0684c180a7
  | 7, 1, 6 => 0x70481a130404060e0e09034ba13080c1c1c1206bfc260c08383874120684c1810707034260c0802852e0e44848260c02041c000e0904c180423b038251b0684c18477070342608060408ee0e0904c1804080b9c1c120684c181044380012120684c1810607034ba130604052e0e09034260c084bdc000e09034181917303912120684c18887
  | 7, 1, 7 => 0x704a600d0983020e0e09034260c081e9c041274034260c083839200d0982018107070481a133c84060e00340481a130611d81c120684ce00c053838249a06830202e7001b4240d0983020c0e090342610050c1c1c120684caa0c0838382413060103010707048260c0204032e00070e81a0c080b981c120684c100c053838240d2e84c180a7
  | 7, 1, 8 => 0x7034260c080a47ae00070481a130605981c120684c181099b838240d0983030007070481a130604000e0e990481a1306041c1c120684c18190038001c0d04030200a6070481a130611c52e0e42034260c080a5c1c1274034260c0cb838240d098308ea77070481a133f84032e0e094c41a1306041c1c120684d560c083838242309830200a7
  | 7, 1, 9 => 0x10c240d060405cc0e09034260c2c865c1c12069f8260c0cb83920120684c1847707210249a0983020e0007048260c0c8bd81c1293834260c083838240d9a04c1810707210240d0983014e0209034fc1306041c1c120684c18190ab83908120684c20307000481a130618820c00070489413080c1800020904c181017b038241306040602f7
  | 7, 1, 10 => 0x824130601020c0e44834260806041c1c120684c1810493838240d06040142e7070481a130604078e0e0904c1804080c1c000e0684c100c23b0001c0d0984060296070342608060405ce00070481a130622181c2a09034260c263839520d098201810707398240d0984060e00070344c130604181c12068201810173838240d2e830202e7
  | 7, 1, 11 => 0x1c0d0983014296
  | 8, 0, 0 => 0x70481a5d0983020e0e092681a1306041c000e09034260c0cb00004120684c18106070481a130604060e0e09034260c0c041c1c120684c18100cb83912120684c1810700038240d098308ec0e09034260c080b9c1c1254834260c0838001c0d098201810607240240d0983020e0e09034260c0811dc1c120684c181014b8001c120983008106
  | 8, 0, 1 => 0x1c120684c1859083838240d3f04c18107000382413060405ec0e093a01a1306041c000e090341810173038240d0983020217070a8240d0983020e0e09034267f06041c000e09034260c0530001c120684c20306000381a130604052c0e420481a1306041c1c120684c1810053838240d0982018107
  | 9, 0, 0 => 0x1c120684c18106
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xe182201c3060600e183211c3060600e182201c3060600e002201c0060000e1c2205c3860600ffffffffffe0600e182201c3060200e182201c3060600
  | 0, 1 => 0xe183211c3078630ffffffe00040400fe03f81fc07f800e1f2267c3e607c7f9cb315f3960600e183211c3078630fffffffc3060600e180001c3020200
  | 0, 2 => 0xfffe205fffe06061e7cdee3cf879cfe1c0001c38202001e7fffe3cfdfdffe183e79c307e7f8fffc001fffa0200e183e79c3060600f9cb315f3979636
  | 0, 3 => 0xe1c2201c3860600e1c0001c3820200e180001c3020200e002201c00600001e7ddfe3cf9f9ffe003201c0078000e1c2205c3860606e182261c30607c0
  | 0, 4 => 0xffffffe3c1dfc38f9c8001f3920200e182201c30602001e7ddfe3cf9f9ffff83f91ff07fe30e183211c3078630f9c8001f3920200e182201c3060600
  | 0, 5 => 0x1fc07e03f807ff1e7c1863cf81807f9cb315f39786300637ffe0c6dfdffffffffe3c7dfdf9ffffe79ffffe7f80003ffe0005fdff1e3ddfa3c79f9f9
  | 0, 6 => 0x7006600e001c7e1c2205c3860606e183e78000465c8e1f2261c3e607c0e1f1d99c3e3fa38ff8e3e1ff1e1fc0e183e19c307e6381e0dd983c19f838
  | 0, 7 => 0xe182261c30607c0007c06e00f801cf0003e780005e5f8f983311f3079630ffffffe3cfc7dcffffc187fffa1a07ff8ff99ff1ffe381848d6c309071ce
  | 0, 8 => 0x634cea0c6869c9e183e79c3078630fffe387fffe1e07e182201c3060600ffffffe3cfc1c07f803301f0079000ff83f91ff07fe30e1f0001c3e20200
  | 0, 9 => 0xffffffff3960600e183e01c307e200f9ca305f3961606f9cb211f39786301e00d803c007800fe0ff99fc1ff838ff83f81ff07fe0000000000001f9ff
  | 0, 10 => 0xfffffffc3860600f9c8cebf3926bc9e182261c30607c01e7c1863cf9f9fff98b311f3179630e003e01c007e000e7b7293cf6f8e31f9ca201f3960600
  | 0, 11 => 0x7c07e00f805ff00000003cf9f9fff9cbf7df397f7feff83f81ff07fa00e1c3e7dc387e7fefe02201fc060000e1f0001c3e2020001f006603e007c7
  | 0, 12 => 0xe7c6e8dcf8e6e0efffffffc3e60600e180187c3021a07f9cb315c3060600e1f2267c3e607c7e1f2267c3e60600e1f2207c3e60607e183e79c307e7f8
  | 0, 13 => 0xe1f2267c30606001839172307191f1ffffffff3960600e182201c30606000071c1e00e1e03fe1f2266006405c10634dee0c6879cfffffffe0c6c6dc9
  | 0, 14 => 0xe183e79c3060600f9cbf7df39606000001c780001e1f8f802201f00600001e7dd9e3cf9f83fe183201c30786001e7cdee3cf879cfe1f3277c3e787f7
  | 0, 15 => 0xf9fb377f3f797f7e1f3e7fc3e7e7ff1e7c0003cf80000e182261c3060600f9c3315f3879636e1c3215c3878636ffcff9dff9ffe3effff397ffff9e37
  | 1, 0 => 0xf9cb397f3979e37e1f226600e404070001c180001e038fffff81fffffa00fffc007fffa02070000c68000061c8e1c2265c38607c6e1f2205c3e60606
  | 1, 1 => 0xfffe3e7fffe1fc7007000600e00007ffffffe30159430f9cb31430941406e183e11c307e630ffffffe006405c1fffe267fffe07c7f9ca205f3960606
  | 1, 2 => 0xe183e11c307e6301e01d983c01f838180911030119030ffffffe000465c8e1c3211c38786300000cea000069c9ffffffffffe1e07ffff315ffff9636
  | 1, 3 => 0xfe0ff81fc1ff800ffffffe0005e438ffffffe0c0c6c08e602e81cc066800f9cb31430159430ff83ff9ff07fff806340620c6801c1f9cbf1df397f63e
  | 1, 4 => 0x30062006001c1f9cb315f39796361e3ddfa3c79f9f9ff80001ff020200e1c2265c38607c6e183e79c3060600fe0bf91fc17f830ffffffffffe6fc9
  | 1, 5 => 0xe1c2205c3860606f9cb215f3978636fffff9ffffffe3fffcf395ff9f9e36f9fa267f3f607c7ffffffe006c05c9ffcbf95ff97fe36fffc007fffa0207
  | 1, 6 => 0xfe0ff81fc1ff8000630ce20c6069c1f9cf31df39f963e0000000000001c7e7b7efbcf6feff9fffccebfffa6bc906340000c680000e1fe267c3fe07c7
  | 1, 7 => 0xffffffe3c1c1c00f9fb317f3f79637ffffffffffe07c7e1f2201c3e60200fffc105fffa1206e7b4001cf6a02001e7dd9e3cf9f83ff9c3305f3879606
  | 1, 8 => 0xffffffe30941406ffffffe00e40407fe02381fc061800ffff211ffff8630e183efbc307eff90003f7c0005f5fefe03f99fc07f8381e0c1803c181800
  | 1, 9 => 0xf9cb315f3960606fe03f81fc060000fffffffffffe7f8e183e61c307e7c0e7f6eefcfee6fcf1e7c1043cf81006e183e61c307e7c0e183ff9c307fff8
  | 1, 10 => 0xfe07f89fc0ff808fe03f99fc07f838ffffffe0005fc38000000000019036e183e780005e438fffe261fffe07c0ffffffe001c0438fffc181fffa1a00
  | 1, 11 => 0xffffffe00fc04071e0dd983c19f9ff0003ff80005fdf8f983301f3079600ffffffe0c6c04001e3cdea3c7879c9ff83f81ff07fa00ffffffe3cfc0400
  | 1, 12 => 0x18600001807fffdd99fffbfa381e0c0003c1800001e7dd9e3cf9f83ff9ff317f3ff9637e1f2205c3e606061e09d903c11f830ffffffffffffe38
  | 1, 13 => 0x67ccee0cf869cf1e7c0063cf80007ff83ff9ff060600f9fb377f3f60600ffffffe00041c070003e7e0005e5ffff8c001ff1a0200fff3fe7ffe7ffc7
  | 1, 14 => 0x1f807603f007f7e183271c30787f00000060000001c0e183271c30787f0e1f3e7fc3e60600ffffffe00046dc90634c680c6861c8ff8fff9ff1ffff8
  | 1, 15 => 0xf9cbe79f397e7f8ffffffe0c6c0c01ffff315ffff9636e1f2261c3e607c00030c6a006061c90635dfa0c69f9f9ffcbf95ff960600184810430901006
  | 2, 0 => 0x1f007e03e007fffffffffffff9636fffffffc306060000000000001e1f8fffc083fffa0a01ffcf315ff9f9636f9cb305f397960601fc06603f807c7
  | 2, 1 => 0x1d980001f838e1f2267c3860600ffffffe3c1c0400e1f626fc3ee07cff9cb315c38606000600ce80c0069c8ffffffe3cfdfc3f00000000c69f9ff
  | 2, 2 => 0x604c880c086808063ccfa0c7869f9f9cbf9df397fe3ee180001c3020200fff3fe7ffe606000634cea0c69f9ffe183e79c30607c000000003c19f9ff
  | 2, 3 => 0xffc3f85ff87fe06fff3f81ffe7fa00fffff7dfffff7fef9fbf7ff3f7f7fffe37febfc6ff9c9f9cb301f397920006340820c680801f9cb311f3979630
  | 2, 4 => 0xfe7ff87fcfff807ffcbffdff97fffe007c00600f80007fffff95fffffe36fffbff7fff7fff7000331400059436ffffffffffffe000002266000405c7
  | 2, 5 => 0x7e000005ffffffe7fffffe7ffffff377ffff97f7003406a006801c9ffffff9fffffff8f9fb315f3f79636fff3fffffe7fffff9cb375f39797f6
  | 2, 6 => 0xe1f3e79c3e7e7f8000c01800180038fffffe7ffffffc7ffcbf81ff97fa00ff83fe1ff07ffc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa627a754c6bed75089010a1110020d59d859ab3fc77aaa627a754c6b885284030450800000ffffffffff94128ffffffffffff9ad000000000068652
  | 0, 1 => 0xfaeb7b7f5d7bef7ffffffe00000000fe63fa7fcc7f885ab727e756e6bfd778c9314f19100205089010a1178672fffffffab394128d59d859ab394128
  | 0, 2 => 0xfffdb5dffffd77eaf76fef5ee8798d2840000508000002a627a654c6bed7d59fc79ab3fe7fafffd859fff94128d59fc79ab39412878c9314f1979676
  | 0, 3 => 0x284000050868652fddd859fbb94128fffd859fff94128fe63fa7fcc7f885559d858ab394128fa637a7f4c7b88528403045086965681124610226a7d2
  | 0, 4 => 0xffffffea9194028fddd859fbb94128ab727e756e6b985ffffffffff979adfeebfb7fdd7fef7d59d859ab3fc77a78c9010f1910020ab727e756e6bfd7
  | 0, 5 => 0x19c0580338077a2a6038654c0180578c9314f197867202227a60446bed7fffffffaf7969a9ffffc79ffffe7fa00027a60006bed7d7bfcfbaf7969a9
  | 0, 6 => 0xab727e756e03985aa627a754c6bed7d59fc790a286188ab7246156e6a7d2ab7004156e0010081124610226a7d2548d818a91fc67a548d818a9194028
  | 0, 7 => 0xab727e756e6bfd701140480228010800024200006a6d278c9314f1979676fffffff5ee8798dfffdbdffff9592d548d818a91fc67aad56f6d5aa8718c
  | 0, 8 => 0x8736ceb0e686989d59fc79ab3fc77a2a6038654c69e57284030450869656ffffffe54c01805fa637a7f4c7b885ffffffffffffffffffd859fff94128
  | 0, 9 => 0xffffffffbb94128d59fc79ab3fe1a828403045086965678c9010f1978672ae62fa75cc07885feeffbffddff8adfe63fa7fcc7fed700000000006bed7
  | 0, 10 => 0xffffffe5080000078cb4b2f19128a1d59fc79ab3fe7fa2a6038654c6bed75089010a1178672fe63fa7fcc7f88552a9092a5578e7378c9010f1978672
  | 0, 11 => 0x652000000054c6bed7fddff7dfbbff7feffffffffffff9adfddff7dfbbff7fefe63fa7fcc7f885ab7004156e00100011004002200752
  | 0, 12 => 0x2c44b0c588ed65efffffff56e00100d59dbdfab39592d78c9314a1110020fffffffffffffffab727e756e001002a6038654c69e57fffffffffffffff
  | 0, 13 => 0xab727e702200100d3bb4f3a77129a1ffffffef19100205089010a11786727eedb9efdd9582dab727e7066029818736fef0e68798dfffffff0e686989
  | 0, 14 => 0xd59fc78a1110020fddff7dfbb94128d59fc79ab3961a8fa637a7f4c7b8857eedb9efdd9582d5001000a00786522a627a654c03885fbfb7f7f7f7bff7
  | 0, 15 => 0xfbfb7f7f7f7bff7fffffffffffffff2a6000054c0000081124610220010078c9314f197967678c9314f19796767ccdb1cf99fd67e7ae9396f5d79e77
  | 1, 0 => 0x78c9396f1979e77ab727e654c01805548d818a9194028ffffffffffff9adfffd859fff941288516c690a286188a95276552a6b7d6ab727e756e6bfd7
  | 1, 1 => 0xab727e756e6bfd72a6038654c01805ffffffea111002078c931450801004d59fc79ab3fe7fafffffff06602981fffffffffffffff78c9314f1979676
  | 1, 2 => 0xd48bc31a917e6f2548d818a91940285089010a1110020fffffff0a28618878c9010f197867200024a200002881ffffffffff9592dfffdb5dffffd77e
  | 1, 3 => 0xfeeffbffddff8adffffffea9194028ffffffe08084008ae62fa75cc6f88578c9314a1110020fffffffffffffff8736ceb0e6869897ccdb1cf99fd67e
  | 1, 4 => 0x83324e306602981fdddb5dfbbfd77e559d858ab394128fffd859fff94128ab727e756e6bfd7d59fc7902200100feebfb7fdd7f8a5ffffffffff969a9
  | 1, 5 => 0x78c9314f197967678c9314f19796767eedb9efddfde7f78c9314f1979676fbfb7f7f7f7bff7ffffffe02280108feebfb7fdd7fef7fffdbdffff9592d
  | 1, 6 => 0xfe63fa7fcc7f8858732ce30e60698178cd31cf19f967e00000000006bed7d7bfcfbaf7feffbffffcfbfff969a987348490e684108ab727e756e6bfd7
  | 1, 7 => 0xffffffe000000007ae9396f5d79e77fffffffffffffffab727e756e6b985fffdb5dfff9512cd7bd859af7941282a6038654c018057841304f0879656
  | 1, 8 => 0xffffffe50801004ffffffe54c01805aa627a754c6b885fffd859ffffc77ad59fcfbab3feffb00027240006b6d6feeffbffddff8ad000000000000000
  | 1, 9 => 0x78c9314f1979676fe63fa7fcc7f885fffffffffffe7fad59fc79ab3fe7faaf76fef5eeeffdf2a6030454c01004d513c61aa27e7d2d59fc79ab3fe7fa
  | 1, 10 => 0xfe67faffccff88dfe63fa7fcc7f885ffffffe00000000000000000069656d59fc78a9194028ffffc79ffffe7faffffffe01180028fffd859fff94128
  | 1, 11 => 0xffffffe00000000548d818a91ffeff00027a60006bed77841304f0879656fffffff0e6841088736ceb0e686989feebfb7fdd7f8a5ffffffe54c00000
  | 1, 12 => 0x38600001805fffd859fff94128548d818a9194028548d818a919402878c9314f1979676ab7034556e697565489810a9114020ffffffffff94128
  | 1, 13 => 0x8736ceb0e6869892a6038654c01805ffffffffff94128fbfb7f7f7f10120ffffffe0000180500027a60006bed7d59d859ab394128ff73fe7fee7ffd7
  | 1, 14 => 0x19805003300772d19b471a337a7f2811246102202180d59fc79ab3fe7faffffffffff94128ffffffe000028818736c690e686188d59fc79ab3fe7fa
  | 1, 15 => 0xfddfc79fbbfe7faffffffe044008017ae9314f5d79676ab727e756e6bfd78736ceb0e6869898736ceb0e686989feebfb7fdd14020284030450801004
  | 2, 0 => 0x19c0580338077afffffffffffd77effffffea111002000000000006a6d2fffd8dbfff949297ccdb1cf99fd67e78c9314f1979676019c0580338077a
  | 2, 1 => 0xab727e650800000ffffffea9194028ab767ef56eebfdf78c9314508000008736ceb0e686989ffffffefdd9582d00000010e6effdf
  | 2, 2 => 0x4048080808400887becfb0f7869a978c9314f19796765089010a1110020ff73fe7fee141008736ceb0e6effdfd59fc79ab3fe7fa0000000a91ffeff
  | 2, 3 => 0xfe63fa7fcc7fed7ff73fe7fee7f985fffff7dfffff7fefffffffffffffffff77feffeeff98d78c9314f197902402200820440080178c9314f1979676
  | 2, 4 => 0xfe63fa7fcc7f885fffffffffffffff000000000000000ffffffffffffffffffbff7fff7fff7000030400069656ffffffffffff9ad00027a60006bed7
  | 2, 5 => 0x652ffffffffffffffffffffffffffffff011404802280108ffffffffffffffffbf9355f7f79776ffffffffffffffff9db775f3b7b7f6
  | 2, 6 => 0xffffc79ffffe7fa008c01801180028ffffffffffffffffeebfb7fdd7f8a5ff73fe7fee7ffd7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 309 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 309 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 309 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 309 then wireAt i else 0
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
  | 4 => 21
  | 5 => 221
  | 6 => 837
  | 7 => 451
  | 8 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf5aa5a81e4eb163ddecf00e8dd936990b51cb144b34c02d4a2f9d70a9ba22a5d95512cd18b6b758e7bf5c3ef7118856d6f28b784535fed9e469d8ec6379b99b42d5bb8002c36180521df534004ac4f9303d04f4f
  | 5, 0 => 0x4730387a4723d526463e18f5444a743641321ab040f66bbd3e7b75e83df976aa3cbbd0283bd046c63bbe537739324c8a382855eb37d75f273551d99634bcd4343413bf6733aaa8003202a3a231eee9e23161ef1330d0a93e2d1119452c94f47e2c70e5132a89cb71293d524028d7c188287f35a025e463b025badf2225b552592519386624a32625247de394236c207d230385832300ae902187b16c218014db1ed13bea1e9ae4241e6f409b1b3742a61b33d12619c0cf4618994cdc17d1015d16b35d471453563a1141a02f1077a33f0b61c2c70a8ed47c0a3dd68209a9a1f507c7f8e807093d2d06b491d9057bfc6e02ea2e9100d665e700a4717300993710
  | 5, 1 => 0x8ad8d9628a8a3a118910ae8888cc35f687774ac1863bb369860caa11853528a38412c8388370723f823376b1821359388174894980b641ad80a0c0df7f21688a7ee2e3f17ec62aa37b8844ff7af7feca7ad6402078e3782f784dbf6e7570fd9a7468f064744c808373235df57279084071f386ad701cc7266ee14bda6e092a076d67136f6cd22f036b5d53776b49d0536ab2b30766b17d5a65bee741657d8c0564c863ff64a3dbf662a774086058f2a05f9dcd7b5f91c3125dc4fb1d5bf44cad5bd6c96759ebf44c5651aa805625ca385349ba8750704f5350340fc24f580f7e4ec3060b4c6bf33d4c1ae2234bbdc53a4ba220e34a279e144918a2a647789006
  | 5, 2 => 0xdea8b53cdcd6fba7db7cb96dd93dd81cd60401d9d5cd0b07d4de61ded3ebc992d30a5babd2f14464d1cd601dd1321081d0502b19cfbba290cefa23a7cbb2aefeca879d19ca75b370c8ff6370c8f87e6cc841630ec407f126c402d9d0c2d43e46c25597edc0b9ad7ebfb73d8cbf19ac2dbd4040ccbcab2d23bc97af02b73c1b06b59b792cb5177571b45848d3b1520e00b0ff4da4afaafb42ae939becadbfc8c4ad54996cacd2cdaeac789928a7e00065a6e80b46a693f751a5eb93eca4d96843a4c6bc0ca320d2caa1d65d89a09007ada02e4cb49ee7adcd9e93e73f9e52a45a9a7163459a714a7799dace7495b31db98d9360168c4676ce8b9a1e6c8b7dff61
  | 5, 3 => 0xfcf212c5fc128294fc083777fad1d1aafa790ce2f9418a63f89c1763f6f0aea4f6b84608f4bad5e7f47351aff1c9257bf1545172f0391e40ef45d89fee819739ed92d8dced1ba502eaf2c4d4ea0f81efea0b4cb1e88e6c7fe729ea8ce655022de39cc838e320a371e2b3a004e22f06d6e043e38d
  | 6, 0 => 0x1156c0a811465b4811418fe410fafe6d10d6ef02108dfb0010886d16107ac064105ea1590fb57c4d0f856abc0ef48abd0eec6ba10ed48efb0e1ddc420d7a66490ced96380ce919930c8310380c76b2fc0c12d1f90b7562550b63c16e0b4fbde10a762c270a5a0d1c09ea47b109ce28a609b2ad94097f42550962d24b09013c7908461754083a0ceb082452d5071833180630c5f6061c041205eb79380573298d0567fa510566de44051f8cb804fa3321046755160445ec0403e8d3c7034974aa0295662e0254cb96023e5948022ed1c2022e89e2022760e601d92c6d01cc9478019d002701766d810135a01a00dc8ce400be393e007eb388004776160045c762
  | 6, 1 => 0x26512a1825eb29f225c76fe925c57df724cb5a88249e5ee624308ed823c6143323a42b1a237bfe7b22e7c9ee225a76ca223769d321d6d258218bc20821369d9920c9dba120476526203a263f1f05ad4c1ea65d111d9c07c31d7550671d6e70a51d62fcac1d5946d41d46dda11cb701811c97840d1c05c4e21c0015e91bce87a81bcba7ce1b4bbe1f1af080381a3d0b5f19f58fc019b9c868190ed4ca18e27992185e1bcc1841966d17e5a7ad17b900e11788ef50174530d4174266f21711aeac170d28fa170095b516dd17691668c77b163ccd4b160f5d4815459a9614c746c714498cb913f21a2c13b734db138dc378135afce012e6d7151184e4d21168c5c7
  | 6, 2 => 0x3bf920853bb02c833abe3cd43ab7b46f3a34dc65396b594f39374a3b38769af437c160c637ad689437a541bb3741517d3734fcf436ed2d8536e641553595bc2234d6594234a173d8344e166f34061f063381233b333283ea323a649b3216e77831ab0b2d3187940931747fcf3116b5de30d6f4ba30955b103001770d2ff185402e7596672e59775c2e4f62622e3e0f752d7eac952cbb12112c6eff372c2307352c05dd8b2bfff8e32bde99f52b701cc32b1dc0e02ad82ba32abba3112a9c52822a77ad5e2a4abc0b2a41149b2a1cd32229ea084c29b5cb3829676491295e8b8629490ab828d427a8285367de2821884e27cf05882709954426f7b5b526d983b3
  | 6, 3 => 0x4d5d24d44cc6d1a84cb7dd044c9e5ede4c3ac3c24c2ce2ab4b2d2a544b2d11db4b225d2b4b0cf1054af0b99a4aed9eef4ae1d1054aa0170c4a70c6a14a0ed1374938518648ef7a5e4883fa03481af57148018cd947c8dc0b47a37985479a42c3478ff7a6476239784741da7547224d9e45d63c9845701e224561774a44e317154487715b446a564443df8d024319ad1e43199450431260db4307d9304283184d4215e98141bd5d994197cdb1418af8fe417ae7e740abf237408a059640710ef0405380cd404296163fea2dc83fa021c53f4b285f3f313b653f228ba93ef9071b3e8ca9a13e51fe3b3e0a297c3da13db43cb573c23c9954b73c1d2ff03c0af473
  | 6, 4 => 0x5fe464df5fa1ee0c5f85cf015f3c4a0f5ef5b1065eab043a5e91d2cc5e656a0e5e3446a55dea3a745d03b9ec5cf3f3cf5bd925105b0f4bc15aee9d645ae82afe5a9806025a3493b659cc583a59af2fc258dbfe4c58c2049758a0de185840018557d0102f57b99de157aab69857258dfa5700cb7856cad11d56c1f2db56b21c845659909c55f9f82155e2737255c65467557b17875545e9a554d7e45d547db45353c061ca53b79f1453759961536ebcb553334e99532064855262f53e51c8734e51a7fdc35166de9851667de4515a6e3950884a3e505159a950353a9e500649b54f5a6fd74eb232304e9bbcc24e90018f4e38bd404e2f66ed4d81b21c4d6f05e5
  | 6, 5 => 0x74b13bf6744fee3072eaa9b671fe05ed71a7ad4971a0c8457143569570dba58270817640701142476ff442ca6eb774166e13b8366df7992b6df02a1c6dc9b1f96d7224466c55d0e46ba2e3c56b7c881f6b6871146b2314db6aca05646a962b2469d4239069bdac7169904ec9698d9ae069742fbe6907c708682777056817ae0e681298fa67e16b2f67c1f606679095e8675d9f526718656866ea28f066d205416624a0836602b0e76602341965e88aa565e6150e65d9e5f265590a1c6452eb0d6447deb7641272976410c46763d9d96f638772796356820c6335b283632c3492630468a6628562b16280cd086190c0de618359c8606e6073600a5eb35ff88ac5
  | 6, 6 => 0x88e6a6df88d6051288d133a78851e59f88463f99881f73d3880cdd5b8786dcb98750ff1587475200861056fc85eb68b7858d28dd857ae7078577d8858563a4ab85086ed5844d31328425034683f0db0083d4bbf582f9f12e82e41c918277192481e621f581d44e07817bc21f817986fa8103242c80ffe5d98041186a801009e77fefa5537fd88f507efd0f3a7ee2a92a7ed38aac7e6c2e5c7e6b005c7e068bf87de203ef7dce44577cbb40697c94136b7c4862047c08e8a37baaca577b519ae07ad20bc57a7ca15a7a2be2bb79bb57ff7956e5b87901513c78f874f278c1b50e78b944807840547578249e1f77df2f427768eef476c467e775b0eb3a75346f6c
  | 6, 7 => 0x9c029e899bc6cc179b9ffdd59b5bb1f19b5572649b5181319b27740c9aa6da719a4ac63a9a3c86029a0f174799f25dec990dc2d4988d0e0398210bea977802679729e11296bc370a962c2e1195d47bb295c3eedb95b85ca794fb60b694fa19c394c66cf8947eebb3946f1f6a945f6d9c934f2dc49309a0c392f9ae4292b3968a91bbb223913d2d189136b6589124e26a8fd234658f80f1fe8f648a5d8f609e4a8f3e2c988ef463db8ea9a3fc8e4e66158da7185d8da3b4098d7ea7078d771d9e8cda177e8c6185ee8c4676ce8c4512118bc8ed4a8ba4dddf8b5be9dd8b4e15358b3305c98b02f4388a5e7b928a519ddb89f2d53c89cec5d189cd35bd89bd2e71
  | 6, 8 => 0xb02a2632b0041179afedb434afb68826afa4481faf7e4e4baf5aa227aef145b2aeb1faadae1c22b1adce3011adbfcf38ad975e97ad73d838ac78b9b3ac6ef4bfac514fdfaba3c0b5aa9e82cdaa7c5c56aa53f1fbaa28bfdca9629ffba94cbb4ca8ed33a1a84c9b72a826a19ea768b603a6e386d1a6bf7766a6768364a5d0888ea57e6f28a4d670c4a4c46b8ca478f6c5a44233cba417015ba35a4b36a32156bba31bb4eaa2dee76ea2d58b6ca287f992a26b989ca24ed681a1de28c2a190249aa14b3eada0fdb8f1a048e404a03c9be79f67cab99eeb47399ed629319e6c565d9dc7b8199d1b9b889d00bb7c9ccf3b6a9cae9a389c8b5c7e9c6a781f9c51c670
  | 6, 9 => 0xc5eada8dc4fd7d28c4374b3ac3df8c7fc393d79fc3409628c1fd94bec1c72259c16c8c4cc1438dfbc14196b5c13d0596c11e285ec0dd4001c03e5c87bfd21f4abf7aba95bf06a4a6be8bda16be3bf042be18f48bbde10f89bd661093bd47c05ebcfba013bc69a964bb9554cdbb2d697cb9e9ea08b9ce2fa6b9859354b9720104b9719e2ab95247afb91fed18b906c6e1b8b3345eb8835ffeb75e26bbb749d50ab6dcacbfb6db8a70b6b24ed4b67046b8b6187b80b6142983b5b4c94fb585a34cb574c2ceb573cf5eb56049b5b53b688ab44ef77eb4270414b3af8b3eb34b2de9b2fb7cc2b2a90e3cb28d777ab22f7bd1b1244fd2b102406bb09a0a08b03b1c5f
  | 6, 10 => 0xd91b677dd8c3e448d8879ee2d86832f2d83420ded80fde76d7ebcf0bd7a97615d7a2db09d757804fd67e68c5d67cc18dd66d61e3d64e688bd5e9551cd5dcd35bd5ba5b61d553d3e9d51552b6d4f23805d484d17ed43a869fd3f50986d228ce82d1f8e2cbd1800b61d1277f79d1256833d0a03cd3d094225ecfa9f353cf51676bcf352890ced9a125cec12179ceb96c1ace6a62a9cd9670cccd029b64ccb6c0abcc5529d5cc43ba15cc1fea74cba8f869cb9f62becb7a0fdfcb4b1321caeb844cca2c216cca285eb4ca19726bc955416bc8fb5bd3c8bf4a13c89b3aa8c85246a6c84bbe41c842aec0c7733f8ec7432dfdc6aebb1ec67fbef9c65e5153c5ee501d
  | 6, 11 => 0xed575de8ed575668ec9aa4e8ec6f887bec5f3719ec4883a4ec421900eb1a9bc8ea70387aea6be848e9da6489e96cba81e8197b1de7abe42de723bfc1e6f3b19ae6812e24e5fbd2b6e5c6177de5a19da1e59a4bdce5641a01e55e5784e54da7b3e542f83be53c6fd6e52683afe4f0d6f7e4db98e8e4669d50e3f4b141e3d565e1e3a2e59be3963e6de35f6977e27c6c4fe1fdc4b7e1da9663e1559b8fe0d09fc4e0114961defa87b6deb578f6de6e6ad0de556156de3eef08ddfa236fdd8b140bdd580b4fdd4101c9dd022152dcc9e4eedc891dc9dc7f4948dc76d8e5dc240b61db83d774db81b71edb0fe5b7daaaed7bda0a38ecd9fdeee2d9f7d577d978f317
  | 6, 12 => 0xfe165c89fe043ef9fdc7e00bfda28674fd73a413fd373359fd1b144efccebbc2fca0da56fc9e8bcffc5ecb6afbf1c7fdfbeb394bfb6d2ecffb3db981facfb439fa99b34efa1b5c1bf9eddb67f99e9bb1f9963cc4f98c942cf96ffaddf9668c91f95590f2f914bcf6f8dc599bf8005957f7e6dd35f7b797d3f7b627c5f7b51a05f7a7f109f760f6a9f729f22bf705f1c8f61649e1f60aceadf56a71faf5336212f524d273f5185894f4938c9ef4660f13f3a26c6ff389f601f36defc4f36d449cf2f379fef2962ebaf27c0015f13e2b22f12c9191f0faa5b9f0c1c55befcc1effef980137ef8f76c9ef8bcdfbef0249e7eef3636eeef2c035ee774f8eedc0abe7
  | 6, 13 => 0xffdd78bdffc159b2fece1411fe6faf54fe2c1ca4
  | 7, 0 => 0x2039fdd7201138cd1eb180c41dbf2e791d7d6fd81d26fbc01cdca4e31c91f0b51c75d1aa1c02e4e51bd38e271b9b06e31b92f38f1b6588df1adb28201a2efa081983ef5b196926bf193ae90618b98c2017886695169873f5168319a4167ebc1d1658ec56161a6e1f152e577a14c25be7147be17a147387c814445611140ddc3213a260fd116ab8e3107ac0641044ef601038dfc10f52f7e70e62c7b30e56808d0db6ae630db3a33c0d359d660bacb27f0b8bbf6b0ae68dfb0a5133e10a4a180909d69a71084071e007540f0806fed3e00499b2c10451cc9a0402104d03a5f4b30396e73d02c7e1c602b51b8801c0cf2f00f8abef00e84b5e007bfa2a002f4827
  | 7, 1 => 0x47e5621746bd38664621c4694541e8484514c0b444fa104944aae862432830454323f83b42a809fe41a718094133469f40fd5c89400015073ff9d5ab3eca17bc3da2639c3d084ce73cd4cbae3cb817103c5cd0913c394efb3c153f903bcc4b8e3b9517d93aefec363a9cdd1a37c160c6375c328c35958136358261573578c84e35736564356e0b5e34bd92e333ac49493387c5c433513a60325683a631c32ec331b30d7c313507a630c2219f30b17a1b30a94148308358cd2ffd69612d6782ad2c9d909e2b5379482aa9504828a5bcb426f479f926c74c0625029ba3241a19e7237a559e235a193a2358f6eb2315feea22f2b39022d42c9421da3c20212bd532
  | 7, 2 => 0x6f1f7e7a6ee55b736e84119e6e160c566c96dad26bf88c416afb3f0269904ec96986998d69415288690b0d3968e6a660679b211f673423ef67108e5267103ec56608c41365f604fd655e0be16430b85d637ad31762a89ff761b0ce8d61070404608a602b606aaea5603fd0126014a9d06001d5a75faaa4325f8e85275e4f53365cf741575ce560465bcd8fcd5ab5abb15a24f22f59bf3e1358bcfd2357f3a3ab57c46348571cea835656782a55fdc57d55e7a0d655a960845391b86c52bef5e2526f455b52652dd551529dc4509cfade50429db55015e3964e26b9014e14e5134d8180284c50a0f34c1021324c02950f4b550f7148be36e948a30f4847fed666
  | 7, 3 => 0x95546bd094ffe11f94dbd1b49492ddb291ffdd0791410175911bcb6190dec3a28eda536f8ec5c3078e6a85208d8425078b8c33598b1d15ca8a7a9a9d89e954c889bf9e3988c8f860872e521586b04c3f868acfaf861a5c8185cf5b43857f3777852f6aa2851f22be8507f4ca84613cd484013fe783490ab082e694cb82adecd8824ebd7681f06d1281c9528381c3b1568197e12a812fe8bb80cebde180cb92078077f7197dd7bdf57dc3c7c37db0481d7cc8e7197c42909f7c3a52057b3302f57a98c0657a92380079ff8fe979fc07f6794886ac7831aaa377e48d2577cffac5773a3b4c768e636575a33707742cc55d72c1bc447278be20717e297e6f36b6b8
  | 7, 4 => 0xb4659c05b40c0b47b3eb29e3b2c52d47b275c1e6b1838f47b158ad0fb14a7c74b13c8e04b0bd8805b0b62913b0316723b0049811afe37ca7af0a244eae3841bcae08364cac911da0ac584a90aba7945fab1ee052aabb0592aa7319c3a8aceb64a6ea9da8a6ac88d2a6183f77a5dd0329a5cfa42ba5b46983a54349f0a3dc3944a3bebdf8a3ac4ce7a2c6670da258df4ea0c5688aa07a6a93a039bc45a022680c9fd23c049f1d56679ee8d9bc9ec6680a9eb318869ea1cca49deb9d439dc0a26d9bea8a5f9bca85189b4c7f429b0a60c19b0132a19a6daa2d99d4553f98d247e097aac54297aa93c09794217296f519d9966e67f09668f5c095d47bb2956af0e4
  | 7, 5 => 0xd77ae2dbd71460e3d6a4388cd65b2656d4b5a9d7d4a0f089d35f5289d358ca24d2c7c583d2925225d16613ead0c9d227d0bc3a17d0774f61d0657b73cdc8ba32cc3c097fcc39a4bbcbd6d1cbcbcb9f73cbbcb7cecaccec61ca2c216cc9ad816cc972257ac93ee6dcc90dcec6c8e27018c8d430ccc82a4e78c7abb727c77e7691c6ecb69bc6b20031c66eb0c5c5825014c3cb5e91c3af3f86c3827a75c3753fb4c2d474bfc28c98a4c2157f87c18ac36bc09467eac08d2267c08ae272c0510313c026c9e4bebd2cbbbebc9721be01f3a8bc00f525bbc6218bbab4727aba6f74b5b97ac3e0b8db3bf4b7aa7e56b7794bf6b6e02c80b68c65c3b58fee69b52d978c
  | 7, 6 => 0xfee73185fe7afba7fe64aba8fd373359fc68aba3fc4e4806fbba9448fba0a51cfab21684fa02b812f9a8b337f8d80eccf8037aa5f7f3cd67f687dafdf5b500def56026ddf54e52eff50962c5f46969daf38a0ecff31b7ab4f29bf981f0e79e0ef0a9d6b2f07125e4f05ab396f0457ffeefb5a3deef9984d3eeca28f2ee9b0dd6ee82c328ee18b783edf6a642edacebacec7b5624ec663512ebf3dd49eaac3b0bea079399e9877a69e7baf5ffe78c552be7311744e72b167be5d6a3fde50d18f3e4e004dee3f184ece3412cc1e2afe6ece0637ff5de7c5035dc5b1b28db7c6105db2c04c2dab6ff36da5e734ed97c8480d7fdd228d7dfee19d7ca020fd7b87841
  | 7, 7 => 0xff731af6ff33d146ff123350
  | 8, 0 => 0xfe971ab2f56a71faee12c54de5f2c308c708d5a6c68acfd0c0a94172bc1d1430b40748eeb158ad0fa5d0888ea0e187958302b3d669904ec95d017f514e31041e481af57146d95771358f846f1957081117a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x210421006000036508200c000062080091800000000080102001880b0806000000140210804008402c4018000108510c930000000640804020031140210c0000c21aa401800010831084300002104001c600000010d10080400002104010000080059083000031080a006000046081200c00002098820180000000000810200000208804020031040028c00006aa1040180000d810440300001902a1006020032094100c04006222820180420c450084400841882a1008000032144200c061062128202004218435480400
  | 1 => 0x2000c4020000000000000000022820100000001508020100000641084020042140210c000040988201800010131040300000000b0804020042508200c00006210820180000003208020100210400806000061508200c00008aa10401800000032048201000000201440200420c4100c0000840a840180000c4200403000012a620806000032508200c00008410003180001082504030000210a021260000000040388040040a10401800000025040201002028410060000420c4200c000062128201800008531040300
  | 2 => 0x30244000000108018800000010005100000003240a20000000a0192400000005403880000001024010000000420c420000000828804000000115028800000000c05100000005008520000000001002020031508200c0000caa104018000105310403000022a620806000031054200c00000021a02100800001000a2010010a841006000060508200c00000008007100800414208030000212620806000042140324c00000019002100800000580420100000a21004020042055200c000082a1040180000c142080300
  | 3 => 0x848244000000040018800000010a0110000000008062000000000014200000004002880000002806290000000510c9200000000a81440000000000084000000108071000000000006101000008a10a40000000c942080000001aa401000000010012200000000008020200000c410080000000040910000000450c9200000008a90040000001404248000000000240808000042040200000000101c40000000d42148000000100091000000000002101000000001c20200000c40488000000290829000000000000002
  | 4 => 0x1420200000162008000000280421000000031402200000006a80c400000010131080000001aa84100000002000e200000004a0044000000000420400000002c84100000000180e200000000502440000001082108000000228409000000025012200000000000000200001014008000000212401000000003812200000004081c400000010901880000000a801100000004200a200000002a81440000000002104040000202071000000031002200000002088040000000c4210800000018a841000000020040200
  | 5 => 0x62014400000008142080000002886090000000000061000000080a1040000000c1200800000020a09100000003040620000000429084000000000048400000010003100000004150420000000608244000000015018800000001407100000002504020000000428804000000108008800000028082900000004240a200000000b08040000000c42008000000080071000000031006200000000a0244000000148404800000000405100000002000220000000001902020000000434404000010262100000004200e200
  | 6 => 0x2000440000000c9100800000010220100000004140e200000002a1004000000085200800000020220100000002140620000000428244000000084100800000008205100000005150820000000a620a40000000c9008800000020a0510000000424c4200000002090040000000d51008000000182051000000010406200000004080440000000950188000000202011000000010412200000008481c4000000084008800000012a2010000000154802000000084a1040000000c5100800000020a401000000041406200
  | 7 => 0x6490040000000c9018800000019209100000002040620000000809004000000101018800000010a621000000042041200000008280440000000810488000000108401000000040412200000004200c40000000c100880000001a8209000000042440200000004281c4000000084048800000020a84100000003140a2000000060a1040000000413108000000000800800000025402200000004281440000000c52008000000082071000000031406200000008480440000001053108000000000020808000031412200
  | 8 => 0x2088000000000c4100000000010a2000000000434400000000062880000000000e1000000000108200000000042440000000008288000000000c110000000000802000000000204400000000064880000000008010000000002022000000115100800000010a841000000030440200000004081440000001010288000000000820800000015402200000002a02440000000840288000000082011000000050508200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x81c02000080000010301408000000c0202008000000
  | 5, 0 => 0xe870361a060641013050601c090b85828150801828130903c2210078381a0c058281208
  | 5, 1 => 0xf0a056150487054211485c5027110984a1e12070321c1188842200e87038130f8443c10
  | 5, 2 => 0x48d0381419838220f190701231138c02a21178745c2d0402812090a85c38290a83c142c
  | 5, 3 => 0x1104c38271e084243b1d878363413864741d088e426151c0d06e12080b86c1a1a870380e
  | 5, 4 => 0xe03c384504110860f0a9082a410e8705c280a02818400d8245c15148d04434108fc7c3d
  | 5, 5 => 0x1a0744e132187042270f124364a0c838101e0a86c28190a890202824838383b240408e46
  | 5, 6 => 0x1c0a8543a52040b8981c0a8a0a25027938121d141346e2911024982d258a43821
  | 6, 0 => 0x351a4d067331947c643198822613017c225e08974b85b2d1647c580e0f86e572b154a853
  | 6, 1 => 0x2e980c07d369f0c27b3d1e4f0123b9d8ea3e37180c8741f1cce471381c0de6f371b4d86b
  | 6, 2 => 0x46a3116604518112883b21cf86f4314c226e3ca14f084419c47c3e30209026e401fcfc7e
  | 6, 3 => 0x4d1b8c08f4c981309729a592a943018ca693492451090301dd1e82379bcde6f1f2387c56
  | 6, 4 => 0x3d1e9367752a193699479bd488f4ba8ca662510f9426a1a2813e9e4e9813892089bd3686
  | 6, 5 => 0x381f940ae2f9dd5a6e47a44de60371bd5877529c0c0ab55261521c54288d4a7531bc1695
  | 6, 6 => 0x5b1807cb529a30fcaa50249686e320f87c8f599c5649f589812c99371b4f03e1f2c15e65
  | 6, 7 => 0x3719422bd5ba9978603020cbe8f1f2ecb4585d2d1203e1d845727138ae164544f8f964b7
  | 6, 8 => 0x631787cc562044b2b4619cd84561f1d0c45a2d980b03460aa5526e33b017ebe301d16082
  | 6, 9 => 0x2d9b8dcc91f210388e2aac9903e249cc22a21f18164bc3631cf434089c8c29340044de67
  | 6, 10 => 0x6824d0c34379b07c11302107ccf671a0c0cd08b30ac59368f838cb0898d94604b264ba7a
  | 6, 11 => 0x4d8f910a341278dca30e0447c60379bc223e1a349a2b02b070a67c569e47c783820cde60
  | 6, 12 => 0x489312ca34c98ce8d43025d206a69a6cde77492a5868e1f2313c1c1f180f66f08a247e79
  | 6, 13 => 0x309815a623b980eca529a4546601f1d0c83437994d468342b9ae5f4c2a5acad6aa6ca694
  | 6, 14 => 0x559b9546e38830a8a8371ece0dd4aac9b89008b0cdedb6d1956a6d37a19b2ae6c17cdc8c
  | 6, 15 => 0x61a99689f5b28cb28338b80c0b23137d2cde38950dcbc581f96411501bd4cad41add3eb5
  | 6, 16 => 0x8ad51e5a3b96186e647b947c1c4f980e63e7238cc01c49adc7c1c32ac162e24cb84de11
  | 6, 17 => 0x299bcc8ab2e96cd8a33a1a0aa731f070dce15fac9d0a25e980ce711f174b6bc73a4caa3e
  | 6, 18 => 0x1f0f8ca7842289465f51180d870321807c11301a0c28f491b8bc3e089e8b2ea2b3a4de8c
  | 6, 19 => 0x47a407c713bb851c5d30231046d769b8226029a2468ec2b0f8383e120f9067b413acdc60
  | 6, 20 => 0x301807c9b79181e26f48385e09e1f180c0773b260228e303bd18943e3b8f278519c5128f
  | 6, 21 => 0x8a4124b77d3e4c411541e5f0861f1b92a3e7b85deca254a4cc08636a61eaf44418928f3
  | 6, 22 => 0x4c1d8de111f1a956aa37aa1366e32bf4b2543a2555c3e4c97c22fc4bab4de9e7daad22aa
  | 6, 23 => 0x41995623e382660501800f8e25451ac9fe605e9dcdcbc302d47cfe58a9438991f2c0c06e
  | 6, 24 => 0x5918c223e4630c7c60830457eb53723cfc60552f540a670c1608b0819bc7c111f1b94c11
  | 6, 25 => 0x3004422611f2d8e06f5b982125e5f98022597094d7a7b1f42126565a41ce27151a3d0c5b
  | 6, 26 => 0x3e8536ce8bd
  | 7, 0 => 0x47a88f660298f8e89647ad8c70c3d980ed0e5e258c6965e23d1f0d862da16bc1f14dd2bc
  | 7, 1 => 0x47c30f66088a58ec3e87a7d2c763dc38c110479da1f0c37c320ab61f14cdebc4b180e90e
  | 7, 2 => 0x87c5d6cbc47a3e28763da7d2c8f47a3e2d145b27ced168a9ec7d1489a3cc10f3b448c08f
  | 7, 3 => 0x47c3e32b685c3224a35e27e30bc1f1811f19861ecc1183b0f96cbc1f3a62c8f304161860
  | 7, 4 => 0x89c3c7c60300f8f718320fa1ab61f1d87cb61f1ed1e7b863a6190f302f22712303a6290f
  | 7, 5 => 0x1f1d12d0e47a3e163e301ed1f0c3b14d791947a58e8605b2f0c0968cc2d6c7b5b43e1e63
  | 7, 6 => 0x4fc52310c1f44d470f88c14c117512596d118a1d91e633da3e206047c54ec96864514715
  | 7, 7 => 0x868f96cbc30460c07647ad87cb647c507d18301d92ca347990c06482c322e603daf0df16
  | 7, 8 => 0x302d9d2b687980f68f86461790f8928ced0c5e1d8c88f5b4611f19514307c8f47c317864
  | 7, 9 => 0x874361e7b5e1ee291437a3d1e60858f91e96884307c7b512f11f0b5b4312d1486c3cec8f
  | 7, 10 => 0x87980df121f43cc1113b462287b1f1bc7ca28823d2c6087980eca2301ecc1171f0f92d18
  | 7, 11 => 0x47980c1118ac5228768a94e31133a4321e601f25a2f0e88444ec6389c561e7b47a3cf710
  | 7, 12 => 0x5e1da1e9f5b1911e608c450f6b61f2f21e8f47c607d188b23d1e8f47c507c9647c154717
  | 7, 13 => 0x47c3cc0b6894352c605b14c7d18319da32968643d6c8f5e180c096434307c6f479bd1ebc
  | 7, 14 => 0x4311e74
  | 8, 0 => 0x3e1f0f87c3e47a3c7c3e478f87c8f1f0f87c3e1f0f87c8f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 41 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 41 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_256 : ∀ i, 256 ≤ i → i < 269 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 256 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 269 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256)))))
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
private theorem z6_928 : ∀ i, 928 ≤ i → i < 939 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 928 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 939 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)) (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448))))) (range_split (range_split (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560))) (range_split (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624)) (range_split (range_split z6_640 z6_656) (range_split z6_672 z6_688)))) (range_split (range_split (range_split z6_704 (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 z6_800))) (range_split (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864)) (range_split (range_split z6_880 z6_896) (range_split z6_912 z6_928))))))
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
private theorem z7_432 : ∀ i, 432 ≤ i → i < 433 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 432 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 433 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 30 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 30 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 6 → Bool) : Bool := (8966750423066135680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_126070__k10_aux

theorem PEqualNP.Outside.V_meta_126070__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8966750423066135680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8966750423066135680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126070__k10_aux.upper, PEqualNP.Outside.V_meta_126070__k10_aux.lower⟩
