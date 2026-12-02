import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126338__k10_aux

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

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0x30ff30ff30ff30ff30ff30ff30ff30ff30ff30ff30ff30ff30ff30ff30ff30ff
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0x33ff00ff33ff00ff33ff00ff33ff00ff33ff00ff33ff00ff33ff00ff33ff00ff
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0x33ff30ff33ff30ff33ff30ff33ff30ff33ff30ff33ff30ff33ff30ff33ff30ff
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x307f307f30ff30ff307f307f30ff30ff307f307f30ff30ff307f307f30ff30ff
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xb3ff307f33ff30ffb3ff307f33ff30ffb3ff307f33ff30ffb3ff307f33ff30ff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_14
def pairsG : List (Nat × Nat) := [(8, 0), (10, 2), (14, 6), (8, 12), (14, 12)]
def r1sG : List Nat := [8, 10, 14, 8, 14]
def r2sG : List Nat := [0, 2, 6, 12, 12]
def mpG : Nat := 0x1f
def pool6G : List Nat := [15453527212032]
def xsM : List Nat := roots_14.map (· &&& dom_14)
def goalM : Nat := goal_14 &&& dom_14
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1d70052f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154028284444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 15 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7e96
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6386
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_14 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_14 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_14 goalM u ys) : RunD dom_14 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_14 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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
  scr dom_14 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_14 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_14 roots_14 goal_14 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_14 goal_14 := by
    have h0 : isConstB dom_14 goal_14 = false := by decide +kernel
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

end S_14

theorem low_14 : Lower dom_14 roots_14 goal_14 4 := S_14.noCircuit

def isoMv_26 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_26 : Lower dom_26 roots_26 goal_26 4 :=
  lower_iso isoMv_26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14

theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050, 8, 12)] (by decide +kernel) (by decide +kernel) low_26

namespace S_47
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (10, 2), (11, 3), (14, 6), (15, 7), (39, 7), (8, 12), (9, 13), (14, 12), (15, 13), (40, 32), (41, 33), (42, 34), (39, 35), (43, 35), (39, 37), (39, 38), (46, 38), (40, 44), (41, 45), (46, 44), (47, 45)]
def r1sG : List Nat := [8, 9, 10, 11, 14, 15, 39, 8, 9, 14, 15, 40, 41, 42, 39, 43, 39, 39, 46, 40, 41, 46, 47]
def r2sG : List Nat := [0, 1, 2, 3, 6, 7, 7, 12, 13, 12, 13, 32, 33, 34, 35, 35, 37, 38, 38, 44, 45, 44, 45]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [51879698497536]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd10fb1a6293dee08
  | 4, 0 => 0xe47cace6d9980ca2a7342fd09153acf6469b7213375ff1090f55fc9a
  | 5, 0 => 0xddfd62dfcec1e1d5a3f57dad7bde9db24384b52f28b59dc2
  | 6, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0fffff00000000cc880000cc88f0f00000f0f0cc880000cc00ff000000ff00f0a00000f000cccc0000cccc
  | 0, 1 => 0xffff0000ff00333300003333ffaa0000ff00f0f00000f000aaaa0000aaaac0c00000c0c000ff000000ffaaaa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x24332103
  | 4, 0, 0 => 0x248e4d24042c0b424a84408942087462454
  | 5, 0, 0 => 0x640b95620b75024084624be5f240b5624ab5
  | 6, 0, 0 => 0x6240b5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31731fffe1033f33e674670cfccf9f2feff3a33867e67c
  | 0, 1 => 0xfffffe60660ffffffe74670a7aad59d19c01a02053d040
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1f01fffe000060347f07f0018001e01e03c83c006e07c
  | 0, 1 => 0xffff01e47e0fcebc07f0780a3aad41801c03fc3fd1d000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
  | 4 => 4
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe825c85b62aa15b9560a207919ab9fef
  | 5, 0 => 0x49b826cb3b576e792db83c570feec94e058fe465
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 7 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 7 := S_47.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (10, 2), (11, 3), (14, 6), (15, 7), (39, 7), (8, 12), (8, 24), (9, 13), (9, 25), (14, 12), (15, 13), (26, 18), (27, 19), (30, 22), (31, 23), (26, 24), (27, 25), (30, 28), (31, 29), (31, 63), (40, 32), (41, 33), (42, 34), (39, 35), (43, 35), (39, 37), (39, 38), (46, 38), (39, 55), (40, 44), (40, 56), (41, 45), (41, 57), (46, 44), (47, 45), (47, 63), (58, 50), (59, 51), (62, 54), (58, 56), (59, 57), (59, 63), (62, 60), (62, 63)]
def r1sG : List Nat := [8, 9, 10, 11, 14, 15, 39, 8, 8, 9, 9, 14, 15, 26, 27, 30, 31, 26, 27, 30, 31, 31, 40, 41, 42, 39, 43, 39, 39, 46, 39, 40, 40, 41, 41, 46, 47, 47, 58, 59, 62, 58, 59, 59, 62, 62]
def r2sG : List Nat := [0, 1, 2, 3, 6, 7, 7, 12, 24, 13, 25, 12, 13, 18, 19, 22, 23, 24, 25, 28, 29, 63, 32, 33, 34, 35, 35, 37, 38, 38, 55, 44, 56, 45, 57, 44, 45, 63, 50, 51, 54, 56, 57, 63, 60, 63]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [45282833668133]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 23
  | 5 => 363
  | 6 => 706
  | 7 => 347
  | 8 => 32
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd2d58acd
  | 4, 0 => 0xe83f45aeca91365cc7a3fc9ebd66b08bba6ad67bafa6c562aedcc475a538cff09d0ae66e748fa8f971dd28216cb1503a6baf66996194e9c65be641da4ff99eb244d2d1103a6224823474ad112de4db6326d622b81df5e05803a42fa1
  | 5, 0 => 0x2d5ac76b2d406f882b10e5bc2aaa3e9b2a465ab12a3e2d382954ac912857270c284b3b3c27ae37032780359123cddd7722c1009a20f458e120d4414e1ed6b2e31d2198131c455e411c21d25b1baa7e6e1b0acc551a2487b51961d5231908befe16ad8a9b14e7c98713e680ba13db638513bef2021304ffe812ee5bca128590b811e8142f11837c641145e7a6106a15d61064839a0fd9da170f4c77640e6188930d5872fa0d40c85c0d334f270ca3b5de0ca292f70c08a1a50be726bc0b71a47e0b3b2ace0aea79c30aba1e600a26db7c094444e908fc03e708ecf009088bbd170877c10e0795d2a60561b5df04be27b702d236f101f4c40b019242b10185651d
  | 5, 1 => 0x5873e0d6582e49fa5813f21757509c555645435855a5180950bd3e26508bbd32502722525019e9134f368aad4e93b00b4c3956c44bb38690490fbfa047a731d5468a354a46455e26463e017e45f8943245d08f1b45cb56f7459d7d4644dca95144abd7ea44a4cde5448cabae446eec31442e2ab643bca8ef42e6d732418bbd6041760d573fefa1e03e961e593e8ec49b3e5476403df035c73d9d1f3f3d5773103d4636113bd267893bd15cdc3bc5eee53b3d9865394d3fe3391dc4e6389d084f38090884377c4b01366dbc4e36382ed535ae823b3562c59334839da13469801633f3041d33b1b04c32bf38b231b8f7463066d29c2ff2a9a42f5b799f2de4db63
  | 5, 2 => 0x873fbc3a8690f19b865ef6e88657c88785f7641b84cebf8b8469f21d84344e0783fcba9f83784cc18368087c8359208582ebc92f82e51c3b8270bc7b81cb4fed81ac8a5e81a57f1680892b6c7dc006e07d1889e47a9dd1b37a8fc9467a493055799db6a57942dca678f875e0753a31257335f4ed71f701d471ae7fb070856c1d6e744f9a6c9b261c6c3c7a876c362d7e694b7b00686e56716821216867239be366e22c6666bff29765ca3948658c6d716581807963fbb06363dfd069628e2edb61ff998c5fd0c71c5f7697245f74f55a5f3d02a55ed7c2d25ea7d1c05c720ff35a4fec065a3367a459a9026b595d15b45948275e58f0fc8c58c20e7158a7b68e
  | 5, 3 => 0xaf32aa01ae53b963ae14a16cada9bd3bad710303abf07272ab679af3ab5cadfbab23472daaa67df9a9f31bcba93b91eaa8475715a823f156a7347bf4a7212546a710611ba6c74bf3a67026bba6624a58a5d75aeda2d57e87a25cb806a117f4249fd5cdd09f36a4059ec8f6ba9e9d3bf39d78676e9c86e3f09ba7eeb09b317bad9b1904c39a093b7999eee3969871d5e0984cd898971c1ed396b2a1ab961d112c95b3398a946e5dc993931813925e54269173bf1c8f2483568e349f878e1b05fc8d85a39b8c484adc8beeff6f8b3779448addde2a8a7ffb678a6bca238a5bd86f8a4a19b38a2d23c28980eab988aa004c886e07c68860532987f3c05587dc3477
  | 5, 4 => 0xe02b5522dfe468fbdb192b5fd9ebf4e8d9718bf1d94b665ad943a650d83981a8d7264ce8d5cd12bcd5a6f0c4d5041004d2b7078dd299cd05d25f8cead223785ed1980ec3d18c643cd15332bbd14e3c1acebf4a5dcea5e839ce25f759cc7c6322cc250b32cb446af8c9bf4840c95e6d33c8dfae74c84be9fdc6c8e04bc474373bc39b3462c3546450c2f3b766c2313cbec1b19112bfec9fdbbfbab1bebe64ffe7be4981f1bdec02ffbbe4febbbb01da9abafa9fe7ba346190b8dc6127b7ce68d4b789a50db7579092b6dd4a54b6c21321b4c10b62b434601db32c6353b2c41c75b228eafcb1b536a4b047b51cb0439b71af57d17faf560fc0af4026e1af36e384
  | 5, 5 => 0xff86ce04ff18959ffe52fd34fe19c9c8fdc41e9bfda99656fd0dcbbffcf1d52bfcb877d6fc8928fcfb15dc2bfafa4ab2f7f689e2f7e3f705f7a8d5fef7202c9df6993745f65619e4f5519730f5268f46f4f0f189f492cacff475d543f42d8afcf1f8d82af08f04c8f081ab7bf0163e47ef101048ee244656ee228497ee0c9bb8eda177f8ed4c51e7ec3d77dae9804c1de89c8122e7677d54e66e4caee6065ed9e57cea7ce4d9e29ae3d0c6ac
  | 6, 0 => 0x1212edd9120867ee1184e4d211837c641182c6e91168c5c7114d5ad810ee9665108dfb000fe47d070f856abc0f323d150f0a2ca10ef7b7110e7a9d0c0e1ddc420dc479fe0dbf7c9d0db0d3410da2053a0d9b8d3b0d8687440d15d59f0cce62560c76b2fc0bef7c2a0bda5acd0ba344cf0b20b91c0b163f130b1419d90ad2515e0a3edfed099716140995e03309213d8508c07176088bbd17077e2f710756736a071ebcc607183318070b6e2706fd30e406d97359062172b70603724105ff187404a75ff304721a460451cb6b03fe10b503d3c59503752fc1031706ff02d338cd02185fdf02159871021284da01680781016287500135a01a0104b42a007eb388
  | 6, 1 => 0x22261a1421f40ce021d6d25821bc88db212acd6b20b4a5ca20a75a512090380e2020e0731fa856201fa3d4321f4a28031ee19fdb1ed6b2e31ed2190f1e9e501c1e3e87891dfc4fb01de8a87b1d62fcac1d59d57f1cbb86ee1cb356241c82662b1c2fe3651c2f411c1bcaa5001bb968751b7a5ef31b4bbe1f1b0e71a31af080381ac9352a1aaedd471a81704b1a72b5351a59cb5719f58fc019ce07e619231ca3190ed4ca18daa2e41893b97218917f941861356517e5a7ad17b900e11788ef50176c3e871746a36f173fcca6170095b516dd176916cbbec0165fdb94152e577a149b041c13ee0e4913b13c8e13acbc76137c0b52136b9aa4134b12ac121740db
  | 6, 2 => 0x3715394a370a8bd536ed2d853676c75e366dbc4e3641940935823129352b95fa34e1be4134b9efcf3476152a340c055d33f3041d33eeb11b333283ea332b303233121ba332a284ca325683a6322057b631f3adf8314fc4ae313af1c6310afcac30fba975309d6e0b307c94533020be7a2f5f03a32f16dd022e766b2a2e70df342d5208e62c9221e72bc998c72b7d99b12b7ac2912ae8914e2a3e329b2a13faa3298caa252890fa70288ecc2f27fd35f927c57d6d276eca5b26caaf1426aab89b26833e65262f9faf2611ef1a24c51141246ee1062454892324308ed8241a1c8a23472d74233bb8cd230231d822a8163922a6f5ce22929d1c2285da64225a76ca
  | 6, 3 => 0x489c65b847edb25c475821f24741da754731629d46ce3cb8465d31f0464aa44845d991d245d63c98459d7d46456fc3ff4561774a4516d08944d592e4448e9c83448cabae441e71a944160fec43cfd022436c2fe44364bb7c4323f83b4319ad1e4307d930430570e4417ae7e7404969474030cc293fcd28b63fcb85333fb8988a3f97a7633f4c59223f4b285f3f12d8e73ebf5c103e12c7723e0a297c3d6f4a1e3c5d77393c5d338d3be010773bcc4b8e3bc5eee53bb02c833b84cdd53b7a7d2d3b3a508c3b1ea6523b10ae353ad7d8023a842e223a7feac33a6c1a463a34dc653a20d44e396b887c3952b44c389f11703846846c381134df37dc4a70374dca5c
  | 6, 4 => 0x5c70547a5c34234d5bdf984a5bc192365b7e003f5b45a6f85b33ec8a5aaea9d15a5ffbb35a16683a59e1e4e459dae67a59cc583a59af2fc2599310b7594b8cd85926402e589b9a1a58814a3c5840b37457498f2857258dfa571185e3570b361756d50a2756b21c84568ab0bf5640bafc558acbc4546f47945457b0ed542533df53ef9212535e6de35279314d522cd75c51683c6650e562b950aa8929505159a950353a9e4fcc0b1b4f5a6fd74e19c6964ded216a4da583094d69b8694d595cf34d0342624d0123ee4d0074fb4ce69ba94c9e5ede4c9d4a8d4c7d48184c4ad1124c17e98e4bb386904b2d2a544ae5e5554ab096b74a4de9fd4a01719e48a70b1f
  | 6, 5 => 0x6f85864d6f76f2876f6967426f3999c56f2509396e13b8366df7992b6df20a266d80c7d46c5e9d666c2261ac6bc9ccd16b5683ef6b22dae66a4a0e8869fdfe6a69d8277869d01ecc698d9ae0693d6ab268bc5f31689eda76683c46a3681f3ccf681ddbe9680ccfb76785dc5d6759b6c5670627f366a3f723657f66cf6572dd126518274a64ebaa8a64ca439b647220246424ceda6412729763fbb0636362e7d1634fc2fb628a15306242053b621ba7bc6218058a619e4b3e619c897f6186a0a0618082b2617923c061736aa561524f3b60c081b7609a33225fb77cc25fae7b465f16df6a5efafe985ecb30f95ec614295eb76ea55e7f55035e3446a55cea777a
  | 6, 6 => 0x849fcae6844515a583de888283db0476838237c8827719248238a4bb81f06d1281e621f581d44e07817f34c48148755b80f5fc9980b90464805b1845801009e77fb467af7f2faef77e15d27a7deca70b7ccf836c7c6b304c7c3bbef57c2a65757c05c1ff7ba061757b113dd27b0a60e07a98c0657a7ca15a7a5142ac79eb1b2979e743ee7983600479810d9c790f131e7901513c78ed492578a2178f7891b1e4786eb1d47851b8dd77beac4176ecc1ec7648527076454ac1758f9d59758bbca7753a3125751e132d73622e8c7325b166730ae2ca72d87a3471fe05ed716c3c1f715db15b71239b3e70c597e9706bda137054fbd9704c235d70327cbe701c3985
  | 6, 7 => 0x9f6427a59f4d72d69ec7abe19da3416e9d0ddf0d9d00bb7c9c4db9bc9b773ae19b6feb999b233eaa9ade398d9aae65d29a4a751699c7e27099b0cdfe99428cac983f162997f7722d977621a497680ef196c7f7ac95d47bb295b85ca79582637994fb60b6946e5dc9945092be9419aea4941485ff93d611bd939fad279339040592f9ae4292b3968a9223dc8590d3da678f321f6e8e07e69c8dfe21bd8d721ecb8d3cd4f28ccae75c8c833b648c3f5bb28beeff6f8b5be9dd8b02f4388aebbf738a7a9db88a45c3a88a4144b889f99f2b897d0b8e8977f5f688fcfe5588c0ccd587997d83877633dc87347efa86f92df186ba297385bc2eb18575342884fd814c
  | 6, 8 => 0xbe16b074bdf89813bda35685bc0b0027bb3a4e15b9b6ab6ab81709b5b813f03fb7a82f9eb75e26bbb749d50ab6e9d33eb698b966b64f8765b5fcf7eab5a88bbeb52fef2bb514c747b4c50afab4be85ccb4814cd8afd52dfdafac5cabaf1c30f2af189834aeb79d4daeb1faadae7a07f8ae5ffd95ade4d713ad787ecdac985ddeac70f4e6ac0f1f62ab86983dab7045a5aa53f1fbaa3d03a1a9f0cc46a93ece11a922e988a8c67552a8b13832a7b0e629a76d0905a76b4f4da750f76aa74c96f8a6d9448ea6768364a52c6487a3c6bea1a3687d34a334fe9fa2dee76ea2d57e87a29fc71ea16cd15fa14b3eada1087aaba0855a339ff195bc9f8d239f9f67cab9
  | 6, 9 => 0xdcc2a8eedc84ac5adc7f4948dc1673f5db9b2650db95a461db2c04c2da9da0cbda8377f8d9efb381d9c7449bd97adaa9d96a2915d8bdf00cd7df67fbd79366bdd77903d6d77483cad67cc18dd5b62547d59bfc3bd4a0f089d484d17ed31eb4a8d315227ad2b7078dd29de514d228ce82d222218ed1eecfdfd1adc1ced1085540d0b8b3c6d0534614cf6ae6fbccc5df92cca04516cc6b0174cba84ee2cb8df6ffca357dd0c9ccce99c9bf4840c8357b33c794af50c778a050c7432dfdc731df58c57abf6ac52d6e65c50750bec4655baac3ce2045c2b08f95c23c9c6fc0eb8503bfe78344bfc27170bf9078b3bf25c260bf06a4a6bea4f2ccbe7a5048be79a910
  | 6, 10 => 0xfe052c1afdf23737fdc41e9bfd7167a3fd29b36afcae0856fc02cecffbf9bf4dfb56395ff9433c97f9401e7ef8a85cc4f7e3f705f7aa5287f760f6a9f6f251a9f6efb8c6f61649e1f6045146f5ad2c0ef59f4fabf54beaa3f5268f46f492cacff4679fa6f3b8fe22f36b04abf2361b9ff0fc4833f0f389b3f0bcd058f09b99dcefe8e2e9ef35674bef12d323ee17d69bee05fc0ded841224ed2c726cebeace4eeaec146be9d6a909e930c122e92b2b22e8d3a1cce8b4360de7b6c98ee724b9d2e6aff9d5e5a19da1e5641a01e37d0670e2220877e200006ce1cc873be16c3bf5e1546b9ce112c699e0db6e2de0b0c46fe0a810e3ddae32cbdd71a4dadd580b4f
  | 6, 11 => 0xfe85fbaefe6faf54
  | 7, 0 => 0x20056ed91eb180c41d7d6fd81d0c61251cdca4e31c4478291c1160c61c02e4e51ae554351acafc521a5349761a2efa0819728323196939d21658ec56159b56a6152e577a14c25be714445611141f8fdd13b478a213a260fd136b9aa411417857110c8de8108cbea2107ac064106602d21038dfc10fb8102d0f88aeee0ed48efb0ecd7e060eccb7400e62c7b30de1f81f0dc479fe0db6ae630d7a66490d359d660c56f7340ae213d90a6e472509d73f8709d69a7109213d850801277907540f0806d973590626d891058c8cb80499b2c1046cf47e0451cc9a0402104d03a5f4b30396e73d02b75e6a01c0cf2f00f8abef00f26ece00e84b5e00339b29002f4827
  | 7, 1 => 0x408d4406404e605b4027bccd3ff9d5ab3fe16c1f3fd89f2f3f11611b3e51fe3b3da2639c3d32d0403cc117773c153f903bcc4b8e3ba453603b8c25f93b8834553a9cdd1a3a842e223a2919be3913ae5c386dc675376a4f693661bf2535db2393356e0b5e34bd92e333c5ae8333ac4949333c765832ba0bc3325683a631dfadd331c32ec3315f0dca30a94148301873802ffd69612f1086872eb1aa0b2d6782ad2ceb381e2cc710002c9d909e2c4612372b5379482ad2a9b428a5bcb4288ecc2f2880e0ed2862de5626f479f926c74c0626b609292566d73a24f1d90e24c4815c241a19e723a42b1a22d42c9422929d1c225227cd21f40ce0212bd53220bd10b4
  | 7, 2 => 0x6c322cc86bf88c416bbf6b7e690b0d39680ccfb7679e3ab86722ad006608c41364ca439b63d8096f62a89ff7621ba7bc60fe170c60c081b760a67754608a602b6014a9d05db7a25f5d017f515ce560465b1760205a0f56b159af2fc258bcfd23571cea835656782a557b785e555e780a54e640dd5391b86c5310cae852c780f051a4824251529dc4509f8ca34def43ed4d69b8694d2f3c8a4cf4df914cccf8674cae6cf64c9baf514c8d80f44c8364a34c50a0f34c02950f4b36c4a048a30f48487c5601481af57147fed66647e5621746e757da46cd9c504621c469452bb7f644fa104944aae8624488eff643cfd0224323f83b42a809fe417ac8314133469f
  | 7, 3 => 0x9ca6bdbc9bea8a5f9b773ae19a7f96a999fd434d993e76f197e4107297aa93c0967edfc8966e67f095d47bb294acc952939ae55b92a935379244de83924276378fe353b78f0950aa8ec5c3078cac4f718c0dbe5a8b9a7c8c8b33f1af8b02f4388ac1d32889d9e07c88c8f860878389bf868acfaf85b3ccb1857f377784fd814c83b31a7d83490ab082adecd8824f20f681f06d128130b34b8077f7197db0481d7c05c1ff7b592f407b3302f57ad078527a98c06579ff8fe977cbd182774dca7d773a3b4c770282c0768e6365764d3db57319db9a71e7969571cfa26f716c3c1f71631f6770eb6c8b6f36b6b86ee55b736e13b8366d7b8cdc6ce00edd6c96dad2
  | 7, 4 => 0xdb2c04c2dabcacbbdab6ff36d7fdd228d7b87841d5f72ec6d4a0f089d43a869fd2598addd175aa0ecff609b7cd54eb62cd52d7cdcca04516cb78c448ca2c216cc98e47ffc93ee6dcc692210fc629c73fc5f33635c58557c3c4cca2acc3d12e09c2d474bfc2157f87c0a94172c060a091bff74d00bebd2cbbbe769f18bd90d5bfbb5f66ffb7f96484b749d50ab5e0fc76b4552c9db40c0b47b2c52d47b158ad0fb0b62913aef48215ae08364cadf473f8ac911da0ab7128a0a9f0cc46a9bb98f1a99d0106a9536d8da888922ba85bc329a77db8c7a76d0905a6d9448ea5ef21d7a5d0888ea59a5c9ea32c9765a022680c9f33e81a9ee8d9bc9eb318869ce2885c
  | 7, 5 => 0xff123350fdf4a2a0fbadfa39f92dd199f8037aa5f61649e1f5b2a9a3f56026ddf303c3f4f1dccc71f0a9d6b2efb5c3ddef2e9b0feeca28f2edcb4794ece046c1ec7b5624ec4ae460eab44034eaacf0ece8b4360de6527f1ce604fcffe2760958e0637ff5e010dfbadb7c6105
  | 8, 0 => 0xf92dd199f61649e1eab44034d43a869fc68acfd0c0a94172c02871deb749d50ab158ad0fb03b1c5fa5d0888ea42346309437159c8f8b65ae8302b3d677cbd1827319db9a69904ec962a89ff75d017f514e31041e481af57144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e01a534976196926bf
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xbbbb000033330000ffff0000ffff0000ffb0ffb0ff30ff30b0b0b0b0303030303333333333333333ffff3030ffff3030ff00ff00ff00ff00b3b3b3b333333333
  | 0, 1 => 0xf0f0f0f0f0f0f0f0aaaaaaaa0000000033cc33cc33cc33cc4f4f4f4fcfcfcfcfb0a0b0a03000300030303030303030300000ffff0000ffffcccccccccccccccc
  | 0, 2 => 0xcc00cc00cc00cc000000ffcc0000ffcc9999999933333333cccccfcfcccccfcf00ff00ff00ff00ffa0a0a0a000000000005f005f00ff00fff00ff00ff00ff00f
  | 0, 3 => 0x55554444ffffcccc8c8c8c8c0c0c0c0cbbbbbbbb11111111cc33cc33cc33cc33aa55aa5500ff00ff3333303033333030c3c3c3c3c3c3c3c3ffff0033ffff0033
  | 0, 4 => 0xaaaaaaaaaaaaaaaaa0aaa0aa00000000ffaa0000ff000000babababa30303030f0a0f0a0f000f000ffffffff00000000a0a0a0a0a0a0a0a0bbaabbaa33003300
  | 0, 5 => 0xf0c0f0c0f0c0f0c0bbbbbbbb00000000ff88ff88ff00ff00ffff000033330000f0f0f0f030303030ccc0ccc0ccc0ccc08888888800000000ccccccccccccc0c0
  | 0, 6 => 0x77777777fffffffff0f0f0f0f000f000cccccccccc00cc00fcf0fcf0fcf0fcf0c0c0c0c0c0c0c0c0ccccccccccffccffbbbbbbbb333333332222222222222222
  | 0, 7 => 0xffffff00ffffff00bbaabbaa000000000f0f0f0f0f0f0f0fa8a8a8a800000000030303030303030354545454fcfcfcfcffaa0000ffaa00008080808000000000
  | 0, 8 => 0xfffff0f0fffff0f0aaaaaaaa0a0a0a0affccffccffccffcc55555555ffffffffccccc0c0ccccc0c0aaaaa0a000000000f0f0f0f0fcfcfcfcb3b3b3b3b3b3b3b3
  | 0, 9 => 0xfff00000fff00000f000f000f000f00088aa88aa00000000cc88cc88cc88cc8800cc00cc00cc00cc1111111133333333f4f4f4f4fcfcfcfcccffccffccffccff
  | 0, 10 => 0xcccccccc00000000b0b0b0b0b0b0b0b0aa88aa8800000000ffff4444ffffccccccc0ccc0cc00cc00888888888888888833333f3f33333f3ffff0fff0fff0fff0
  | 0, 11 => 0xfff00000fff0555555555555555555555050fffff0f0ffa0ffa0ff00ff005f5f5f5ffffffffffcfcfcfcfcfcfcfccc80cc80cc00cc00ffff0000ff000000
  | 0, 12 => 0xafafafaf0f0f0f0fa0a0a0a020202020333f333f333f333fffffffff333333333322332233223322aaaa00aa00000000aaaabbbb00003333cccccc88cccccc00
  | 0, 13 => 0xaaaaaaaa22222222cc88cc88cc00cc00000f000f000f000ff3f30000f3f30000bbbb0000bbbb0000ffaaffaaff00ff00aa00aa0000000000cc80cc80cc80cc80
  | 0, 14 => 0xccc8ccc8ccc0ccc0aaaa8888000000000f0a0f0a0f000f00fcccfcccfcccfccc55555555dddddddd55445544ffccffccaaaaaaaa20202020ffff0000ffff00ff
  | 0, 15 => 0xff30ff30ff30ff30aaffaaff00ff00ff00aa00aa0000000055555555ccccccccccccccccccc0ccc00f0c0f0c0f0c0f0ca0ffa0ff00ff00ffffff0c0cffff0c0c
  | 1, 0 => 0xfc00fc00fc00fc0050505050f0f0f0f044444444ccccccccbbbbbbbbbbbbbbbb0000ffff0000ff00ff33ff33ff33ff333300330033003300afaaafaa0f000f00
  | 1, 1 => 0x4f4f4f4f4f4f4f4ffffffcfcfffffcfcee00ee00cc00cc00ccddccddccffccffccccccc0ccccccc0f0fff0fff0fff0ffabababab03030303aeaeaeae0c0c0c0c
  | 1, 2 => 0xffc0ffc0ffc0ffc08880888000000000f0f5f0f5f0fff0ffaabbaabb00330033aaa0aaa000000000ffff0000ffffcccc0f000f000f000f00ffcc0000ffcc0000
  | 1, 3 => 0xf0f0f0f0f000f000033003300330033ffffffccffffffcc3333333333ff33ffeeaaeeaacc00cc00cccccccccc88cc888888808000000000f0f0f0f000000000
  | 1, 4 => 0x4c4c4c4ccccccccccccccccccccccc00f0f3f0f3f0f3f0f3ff88ff88ff88ff880055005500ff00ffa2a2a2a200000000fafafafaf0f0f0f0f3f3f3f3f3f3f3f3
  | 1, 5 => 0x33ff33ff33ff33ffffff000fffff000fff00ff0000ff00ff9999999999999999ccccc8c8ccccc0c0fffff000fffff000ff00f000ff00f0002222222200000000
  | 1, 6 => 0xcccccc00cccccc00ffff0055ffff00ffa2a2a2a2222222223322332233003300333033303330333000f000f000f000f00000ffaa0000ff00aaaaafaf00000f0f
  | 1, 7 => 0x3377337733ff33ffaaafaaaf000f000fcccfcccfcccfcccff0f0f0f0f0fff0fffefefefefcfcfcfc55505550fff0fff0b0a0b0a0b0a0b0a000000f0f00000f0f
  | 1, 8 => 0xaaaaaaaaffaaffaafafafafafafafafa55005500ff00ff00ffff00ff00000000ffeeffeeffeeffee777777777777777700000000aaaaaaaaeeeeeeeecccccccc
  | 1, 9 => 0x8888808088888080cccccc88cccccc885555555500000000fffffffff0f0f0f000000000cccccccc8c8c8c8c8c8c8c8cff00ff0000000000ffffffaaffffffaa
  | 1, 10 => 0xffffffff44444444aaaaaaaaeeeeeeee00000000ffffffffffaaffaaffaaffaaaa00aa00aa00aa00fffafffafffafffa8888888888008800aaaaafafaaaaafaf
  | 1, 11 => 0x5f5f5f5f5f5f5f5fffffaaaaffff0000ffffffffeeeeeeeeff00ff00cc00cc00c0c0c0c000000000ffffffffccccccccf0a0f0a0f0a0f0a0aaaaaaaaaa00aa00
  | 1, 12 => 0xfffff0f000000000eecceecceecceecc4444444444444444ffccffccff00ff00aa88aa88aa88aa8800000000ffccffccffffaaaa00000000aaffaaffaaffaaff
  | 1, 13 => 0xffffffff30303030ffffffff11111111333333333300330000003333000033335555444455554444ffff00ffffff00ffffffffff0f0f0f0ffafafafa00000000
  | 1, 14 => 0x5050505050505050ccc8ccc8ccc8ccc8ffa0ffa0ffa0ffa0ffffffffff00ff00fff0fff000000000fcfcfcfccccccccc33333333ffffffffffffaaaaffffaaaa
  | 1, 15 => 0x5555555555005500aaaaa0a0aaaaa0a0ffffffff55555555ffffffffffffccccafaaafaaafaaafaaaaffaaff000000000000ffaa0000ffaa3377337733773377
  | 2, 0 => 0x88888888cccccccceeeeeeeeeeeeeeee88aa88aa88aa88aaffffcc00ffffcc008080808080808080afafafafafafafaf0f0f0f0fffffffffffffffffaaaaaaaa
  | 2, 1 => 0xf3f3f3f333333333ffffffff00ff00ff00ff00ff00000000ababababababababccc0ccc000000000ffffccccffffccccffffffff00550055aaaaaaaaffffffff
  | 2, 2 => 0xc0c0c0cccccccccffffffff0f000f00ececececccccccccaaaa8888aaaa8888aabbaabbaabbaabbaaa0aaa0aaa0aaa0ecececececececec0055005500550055
  | 2, 3 => 0xffffffffcc00cc00fffcfffcfffcfffca8a8a8a8a8a8a8a81111111111111111a2a2a2a2a2a2a2a200000000f0f0f0f0cccccccc44444444ff00cc00ff00cc00
  | 2, 4 => 0xc0c0c0c0c0c0c0ceeeeeeee00000000ffeeffeeffccffccffffffff222222225500550055005500ffffffffffaaffaaffff3333ffff3333aeaeaeaeaeaeaeae
  | 2, 5 => 0xf4f4f4f4f4f4f4f4aaaaaaaaaaaa0000ffffffff00003333fffffffffffff0f0bbaabbaabbaabbaaaaaaaaaaa0a0a0a0fffffff0fffffff0fffffffffcfcfcfc
  | 2, 6 => 0xeecceeccccccccccfffffafafffff0f0f0fff0ff00000000ee00ee00ee00ee0000000000fcfcfcfcffffffff000f000f000000ff000000ff5555555544444444
  | 2, 7 => 0xffffeeeeffffcccc5550555055505550ffffc0c0ffffc0c0ffffffaaffffff0000aa00aa00aa00aaffccffcc00000000fffafffafff0fff000000000fffff0f0
  | 2, 8 => 0xffccffccccccccccaaaaaaaa88888888fffffafafffffafa0000000000ff00fffefefefefefefefeffffffffffff00003333333300000000ffffcccc00000000
  | 2, 9 => 0xff00ff00ffffffffffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x802003
  | 4, 0, 0 => 0x3c2e0e0b20000c0107855000010200c12800030042812400018100409a00002070200d00c0f0900c22a0003040100e4000181e0e06a0000c010600d000060082c0680003004000a400018020401a000020802025000010401c088000301408034
  | 4, 0, 1 => 0xc0f0e03900006078203680003004241a40001802190720000c040184d0000200848068000c03c2e0e4
  | 5, 0, 0 => 0x303c5c0309a8185a0f0b839458011589c06a060083c54295030041e2807281802041380d40c0f0409826a060782024135128044608072818020f1200d40c011183806a2203004421a5030041e08102818020f0407d40c01078203ca060083c101d5
  | 5, 0, 1 => 0x30041e3514a818100e1e84d40c010900c14a0107848060950303c103c09a8180233070ed40c010782074a39078201c135030041e171c2818020f0b8dd40c011b0d41ca220300432275030046833072818020f1903940c01078c460a06008bc2e0e5
  | 5, 0, 2 => 0x303c900e25a818020f1492940c01248201ca060792052135238180243092818020f2300d4020e018f412a062283c2e445030041e43212818024104039444060090014a0607820241151f8181e1714a8b0020f0700d40c01078f806a06008101c035
  | 5, 0, 3 => 0x820243d04a818020f2184940c010796424a011b0201c0952c0046c0807281802572b00d49e010783806a060083caa0352a0041e08222818020f2983940c01078c4a4a060083c1c5152813c9c080728181e171484d40c0f0413426a060083c980e5
  | 5, 0, 4 => 0x30041e600728880c0f0e09d40c01078a406a060090c1c3d50083c103103a8041e080717d40c011597806a0600848063d50303c104409a818020f0417540c5c2d02024a06008d81c03503004b4082da818024e1503940c5a0404826a000300408034
  | 5, 0, 5 => 0x11004106b2b2818d40f3480d40c011599806a010782062095030046808092818020f340494020f0419c12a060083ccc035030041e0e32a9900c012b00d4020f2200c12a060083c540e507838061304a818020f0718d40c0f0418826a060083c10615
  | 5, 0, 6 => 0x3004e80809293c0208070f540c01079cc06a060083c10725030041e7101a818022b3780d40c01078c406a700083c100e5030041e6701a88802082b02540c01079bc06a01079b81c0950308c100e09a8189c08071b54026c0783806a0600820243b5
  | 5, 0, 7 => 0x3004100e3d28201c3d0982540c0f2183826a060083cb60350303c240309a8181e08071e540c50079b81ca060083c400353c004100e1ea818020f3b83941e080904c12a250083cdc0e5031141e172aa8880c012b00d40c01079d806a06008201c755
  | 5, 0, 8 => 0x83c100e41a8180244018f540c01079b824a064103c1c81503038063d09a8180208400f540c7f0783806a0607820fc7d5031141e1714a818020f041f140c5c0784806a060083cf60e5031701e590728181e082304d40208220f412a060083c86445
  | 5, 0, 9 => 0x30051408092818020f4300d40c01040787aa060083c1089503004560e01a818026e070f549e0f0403826a0607820aa135030041e0844281802871983940c01248210aa01078210c0950083c980e04a818020f0421540c011582108a0600820623d5
  | 5, 0, 10 => 0x303c880309a81802080924540c010793024a01041187a0950083c520304a83c10440982552001178201ca22030051e035470180208092818020f468a540c01078501ca06078205213503020243d09a818020f4603940c0107a2c1ca061b0201c135
  | 5, 0, 11 => 0x325c1e17072818020f1525947201079301ca060083c2e555030052a080728180246018f540c0f040c426a060083c10945030041e2a49a8181e083384d4020f1881c06a0607820de135031409c2a072a40020f0700d4020f1503812a920083c100e5
  | 5, 0, 12 => 0x4e8181e170728041e310182540c450785c1ca01079bc06095030041e6e2228880c082b04d40c010783938a060083d362950303cdc0e09a818020f4d03940c01260387aa060083cdc69503004b4081c2818020f21a6540c014c15806a0607820ec135
  | 5, 0, 13 => 0x3004466e07280410291e82540c010790c52a0600a1c10125030041e080028181e0834a8d40c010781006a0607820b6135030041ea201a818020f0b8a540c015084806a22009580609503005400e052818020f240a540c01040393ea060785c1c9e5
  | 5, 0, 14 => 0x30041e173b2915200f0b83940c01150387aa01178201c0950083c0e0e01a818025a0404940c01040c408a06008a4063d548004100e1ea8880c0f1383540c01528201ca06041107a135030041e2a092819480f0b8a540c014c0504ea540083c100e5
  | 5, 0, 15 => 0x31409c0e01a960020f0700d554060082024a0600aa410125030045e0e01a818020f2611140c0f0421826a06079301c13511018200813a8041e084282540c01078c550a06009241044500820ce3d04a9409c080702540c01078214ea060083d4c0e5
  | 5, 1, 0 => 0x23818021201a8181e083c8494024e0404812a020083c1c0350083c100e0b28880c0107ab140c010790806a060083d560e50303c100e08a818020f4280d40c011880c7aa060083d26035030041e3801a8180267018f540c01078dc06a06009bc063d5
  | 5, 1, 1 => 0x30208c3d09a8041e08072c540c0f1480c26a01078b8d60354803c100e09a818020f042c140c012710c1ca180083c100e5031141e0e57a818024e0900d41e081484c12aae0083c100e5031701e590928195a0f0409d44a010783806a012d0cc1c095
  | 5, 1, 2 => 0x30041e3c01a8180208440f540c451785c1ca060083c1cb45030041e0e0d28180208428f540ca40785c1ca060083c1cb35030041e6e14a9600208070f540c010784806a060083cb20e5030041e2a2228181e2a0704d40c01078a55ea06450201cb25
  | 5, 1, 3 => 0x18020802201810291e84d4020f0b8a412a060083d6e29501005302701a8185a0f0b8a540c010401006a2203158061355b0041e080728940208070f540c6a079b8d2a060083d6a035030041c031ea9141e170702540ca10404826a06078c406135
  | 5, 1, 4 => 0x3004620401a8181e084984d40c0f040e026a060419c7a1350303c103709a8188a0f0b84940c015d82024a06178201c13500968101204a818020f042e940c500785c52a220300572035030041e0001a9e0020f040394a801078210aa060082024b85
  | 5, 1, 5 => 0x3228101209a818b80f0700d40c010782062a25078201c135030041ebd0728188a17070f548e060404826a0600af0100e5030041e4401a818020f14a0540c0f0700c26a220785c4e165030041e084028181e082104d40c012d04806a06078210a135
  | 5, 1, 6 => 0x18020f188a540c010b8a47aa01118201c095110601e1713a818020f3703940c5a1983826a4f0083c540e50303d802909a8189c080904d40c01078397ea060083c10be5
  | 6, 0, 0 => 0x320b0020f0409d8440600821943d6033241e080704d84401078204e1660303c9c080704d990060083c100e611018020f0431d844066302042136030041e080731580c8a078201c136110041e084202598806078204e1360330c020f04039844060083c2ec26030041e2701b0580c012b89c063d6
  | 6, 0, 1 => 0x112b8020f0409d800060083c105b511018020f21b3d844060083d0803611018020f6709d800060782024135110041e0e0182584406078219a1366601802981380d80c0f4c020bc13611004b4331382580c01078201ccb611018020f1080d80c45008201c3d6031a8020f37039844020083c4e036
  | 6, 0, 2 => 0x6d018020f040398000600b64100e511018020f6c00d844180083c1027603005300813ae1844062283c4eaf66b818020f0409d80c0107821acd5611019a80f6980d800062e03c1012503348020f0403980c012d03c101260300456081380d844060083c6ad1611018020f0434180c01078201c6d6
  | 6, 0, 3 => 0x320180227018f580006008ac10275030041e271480d80006040387a1351103c105e0982580c0107948520366e818020f0403984490078204e136030041e5e01b55844060083c90526030041e2a13b5580c016e03cae2760303c10272204d84406009388627603208020f0403980c0f0436c4e136
  | 6, 0, 4 => 0x31141e980b89d80c01078d44ed56030041e0813b899c206078204e136030041e2a1383980c0f043801c1360303c100e3484d844060083c2e52603004b408070f5844060096810df611019140813ac99bc060083c1c03603004b40f040f180c01078201c036009693008138258000600820883d5
  | 6, 0, 5 => 0x1100410521e825844060083c86526111600208138f580c2d0083c100e603004b4981380d9ce060083c4e0360303c100e09ac980c0107b98100e6030041e082bb9580ce40795c2e2760303c100e2204d844060797806136030041e0e0182980c0107838bc036110181e087184d84406078a84e136
  | 6, 0, 6 => 0x30041e08073b1844060083c4e1a611018020f043ad844065203c2e276750181e080704d80c5000938100e66d0181e571384d80c012d020660e603004b4980408580c0107821accb6030041ec0040a5844060083c4eb36748181e081384d81e082b89c26096030041e0e1480d80ce8078204e136
  | 6, 0, 7 => 0x23818020f21839844060089c063d6111141e17138259de060083c4e03677018020f0409d80c01078c44e03611018020f13bb584406228bc2e2762381930081384d80c010783806816030041e273780d84406078d44e13600018020f04219400060083c980e5110e4020f1380d80c01078d44e0e6
  | 6, 0, 8 => 0x32609c081384d80c010795c4eaf6110180208420f580c8a4c0204e13611004100e1e825844060083c860e60303c10571084d80cf3078204e1361f818020f040a599806078201c13603005e40f0404980c0f0409de213678018020f0700d80c6a0083c100e611018020f0900d80c0f2b89c06136
  | 6, 0, 9 => 0x30041e176d89d844060083c4ef86110181e087b84d8440600838063d611018020f3409d844060082108566030041e310700d80c01078205c03611018020f7b09d80c450083c1044603140020f0403980c45078201c136033d4020f0403980c0107838063061101802561380d9e8066483c6a276
  | 6, 0, 10 => 0x6a0041e0807025844060083c10ff60303d30081384d8440607821fc136030041e080712d9fa060083cbc0367e018020f040398440600821f63d600018020f040b95bc06008201c3d6030041e081484d80c0f043e84e136000041e081482544401078204ef967a0180236040398c8060083c105e6
  | 6, 0, 11 => 0x180208230f540c012d03c1044611018020f0bb8d80c5a078201c13600018020f1480d44406044087a13611018105e1e84d800900083c100e50303c10278084d844780083c102760083c100e1e825a00060083c1c036000181e082204d4c8060789c061360303c10210904d9e8060083c10296
  | 6, 0, 12 => 0x84818020f0409d844060083e1003603005302701829844060083dbe03611018020f043958020f2b85c4e09611018020f0441d8020f4c09c0609603350020f0700d80c0107c1810296030041e575b89d84406078220a13682018020f0403984406009681103603004b4980404980c45078202e0e6
  | 6, 0, 13 => 0x780180208070f588e060083c1029603020ae271e84d80c01078204e856870181e0813c35844060083c110c6030041e2a8589da14060083c1c0360083c10330702584458078204e1360303d30080704d80c010789c06d5600018020f1503940c010794806d56030041e0e018f584406178204e136
  | 6, 0, 14 => 0x18020f3780d4020f0409c12cb6030041f1104039844060789c06136030041e330700d80c010795c2e216030041e270700d80c0107a6042036030041e0e2900d80c015003c1c036110181e0869c419d2010409c7a096030061e0f1380d80c01078202e2960303c100e099f58c8060083c106f6
  | 6, 0, 15 => 0x30041e0807215844060782108136748180227018f580c0107821080e603114020f0b83980c500795c2e27611018020f5e89d8440f04038260960001802a104049444062285c4e3d600018020f1880d40c011a03c100e6030041e984200d844060083c551262381802982189d8440600af010276
  | 6, 1, 0 => 0x30041e0810b2d844060083cdc276030041e0813c5d844062d0cc4e136030041e572609d8440107a10d6036110181e086c04d8444f0083c542768b018020f0409d8002203004ac035030041e2701b2d80c0107c54100e611018020f8a00d844060083c1113603140020f1503980c01078201c3b6
  | 6, 1, 1 => 0x6a0e4020f040398000600820523d56f0181e080704d80c0107822325e685018020f0404980c018c03c100e611018020f040c580c0f0409c521360303c10521484d8440107a10060960303c105e09b5580cd40083c1012611018020f2200d80c013a03c100e6030041ec004039844060783806136
  | 6, 1, 2 => 0x316930081384d844060083e3a03611018020f1409d80c01078201d1c611018020f8d80d802980409c7a096033500208070f580c0107a608627611018020f21bf980c0f04038bc13611018020f3703980c0107a34100e6490041e0813b559b401078201c096030041e5713a058020f0409c131a6
  | 6, 1, 3 => 0x1101802361a89d80c820083c1c0361101802341989d80c450083c105566d018020f0700d844060083c64276030041e2701c6984406008bc2e276850180208070f58020f04038060968f818020f2b89d80c0f0403852136030041e2e1380d8c8060083c1027632018020f0414980d1e0083c100e6
  | 6, 1, 4 => 0x30041e080748d8000628138100e5780181e080704d8440607820241361101810271e84d800580083c100e500018022f0403940c450785c4ed56110180233138ed844060083e0603691018020f0403980c0107a602403690818020f0403980c012b85c4e3d6030053027018f5844060083c11206
  | 6, 1, 5 => 0x23818024e0403992401078204ecb67a018020f0403980c012d02042d561101802410409d80c0107c984e03600018020f0421540c0107820fc0e603494020f04039800060083c10935110b0020f1380d80c01078201c13692018020f1380d800060083c10385000180208338f5400060083c10375
  | 6, 1, 6 => 0x3114020f040a5800470300410125030041e571509d8d401078201c09694818020f04039844011380c7a09694018020f0403980c011a260102760300410271eb2d800060083c1c03511018020f1a97980c0107a6c100e6031141e171383980c01040387b27603170020f04039800060083c10425
  | 6, 1, 7 => 0x30041e17138a59b4060083c10126030041e17290a58a001078201c096030041e0807441844060083c9827611018020f2614980c012d260111d611018020f044ad84406079204e4b6030041e480403980c012d0201c216030053008138ed800250083c100e511018100e1e84d844060083e54036
  | 6, 1, 8 => 0x181e081484d40c01078202403635094020f0403987e060795c2e27611018020f13945a0006078201c136111409e4e0409d80c01078202e0e611018020f8900d8000600968660e503140020f0424d800060083d8029503004e8980409d80c6a0083c1c03600018024e040495fa0607820bc136
  | 6, 1, 9 => 0x110046c081382584458008d81027603350020f0411180c010785c1c29607a6010270982580cd4078201c1361101802842b00d8444f0083c4e0366d0180208070f580c012d03c1029611018020f0410180c0107820860e603140020f0700da58060083c100e603005140f0403980c503503c100e6
  | 6, 1, 10 => 0x11018032f0439584406009385427603004100e018f580c012d0204e12685018020f04111844060083e5c036850181e080704d8c8060083cbc03600018020f0404965a060083c102760303c90571384d844060083cd02160303c102709b5580c0f0414826d560303c100e1e84d844060782210136
  | 6, 1, 11 => 0x110041e081397d80c6a0083c1012600018020f040f1444060083c1130611018032f041798020f1380c12d560303c10330704d80c0f0409c1c1360303d30081084d80c0f04038a4136030041e0e6980d80c010782210cb61101802361380d91c060083c100e60303cae171384d80c0f4c09c06136
  | 6, 1, 12 => 0x1103c4e030982580c0107821c00e603140020f0404980c0f0409c26cb6110181e088a04d80cf50083c10126030041e0813ccd80c01078201c916030041e0863b5580c012d0201c12699018020f0409d802c6078201c096030041e08074c5844010782204096110180243138f580006008201c3d5
  | 6, 1, 13 => 0x110189c08139b580c01078384203611004d80f1380d9d4060083c100e6030041e082231580c016303c1c0367a018020f1a8398c8060083cde036031a80208070f5844060083e0403611018020f1399580c0107cd0100e6000188a0f0b83940c010788406d5611018020f1509da500600a6010276
  | 6, 1, 14 => 0x300514980409d80c0107cdc100e603005920f1a89d84406078223a1360325c020f0403980c010795c4e036030041e572900d8444f008204e3d6030041e840700d800060083c2e2959b018020f04039844700083c102760083d80080702580d35078204e13600a841e080702580c50008201c3d6
  | 6, 1, 15 => 0x111e00208138f580c010790c4ed56034e4020f0403980c01078201c9e64e818020f0403980c980409c7a13611018020f1a83980c450083c100e685018020f0b83980c0107b001c0366d018020f0411180c015083c1c0366d0181e080704d844060083c10ca6030041e172935580c01078204f386
  | 6, 2, 0 => 0x181e080704d40c011380c7ad560303c100e09ced80c01078201caf64701802980409d844060083d840360303e4c081384d8000600968101251f818020f0700d80c010785c660e6034e8020f1380d80c010785c1c526030041e082200d80c0f0403806136030050e0f0403980208138f412d56
  | 6, 2, 1 => 0x90818020f0700d80ca40083c1029632018020f0421180c014c0204e916030041e982609d800062e03c100e503004b40f040398c8060083c10216030041e08370398020f040382609611018020f0bc5184406008204e7a600018020f0411144408138f426096110181e431384d8c8060083ca4036
  | 6, 2, 2 => 0x55018020f0403980c50078201c13603005520f0403984401079304e09611018020f2b00d80c010783806136031a8020f0411180c0107b0010126031a81e080704d80001078380609511019040f13a05844061380c7a136030041e0e0900d844063f83c4e036031a8020f041a580c0107c5410126
  | 6, 2, 3 => 0x85018020f040a58020f270201c09611018020f2608588e060083c1042611018020f9580d80c450795c2e2760083c10170702580c01600201c3d6000180223040394444f078204e13611018020f1380d80c01078216e0e61f818020f0404988a900083c100e61101802871989d80c500083c10446
  | 6, 2, 4 => 0x30041e0e01aa180c459d03c2e276030041e4e0700d80c50078202e0e6030041e080904d800010782024095030050e980409d844060083d16276031a8022304039844061b0204e1361f8180208070f580c010785c1c036030041e0872b5588e060083c1c03603004b4082b88580c0f04038264b6
  | 6, 2, 5 => 0x85018020f041d9a78060083c100e611018020f420c180c01040387a13603004b4980409d800060083c1046500004100e1e825400060083c860e5030041e082603984490008bc1027600018020f0900d444060083c28276110180208900f580c01078201ca36030041e981509d80c5c0083c10126
  | 6, 2, 6 => 0x8f818020f0403980c0154a6010276110192e0f0b89d80c010782088856110e4020f2609d80c0f0415c4e1360303c10572904d80c01078202e1269e818020f040398000600838063d523818020f0404984406281385427611240020f1380d80c01078201c816110041e2a13825844920083c10276
  | 6, 2, 7 => 0x112740c0f0b89d80c0107820620e60083cae270182580c010405c1c3d60013c020f0403948e06008201c3d6110188a0f0b89d800060083c10555030041ec00411180c0f600201c136030041e0e2200d80ca1078201c13611018020f4d09d84406009304e3d65501802980409d80c0107838d2036
  | 6, 2, 8 => 0x180208090f54c8060083cae276030041e571080d88e0600820660e6228041e080702587e060083c10446030041e081480d87e06078201c1362381802981380d844060083c113e603114022f040398440600a804e0a600a609c081382580ca40083c100e611018020813a7d844060785c4e9e6
  | 6, 2, 9 => 0x303c107e0704d80c010782088136112400208138f58000107820880951101802a50409d8000f04038260950303c100e0904da7e060083c100e6030041e08072e18a04f0083c100e603114020f0700d844060083c6ad86030b4020f040a5800060083c1029503005304e1380d80c0107820540e6
  | 6, 2, 10 => 0x3140020f040a584406078204e13611115200f0b89d84406008a84e3d6110045e081382580c015003c100e600018020f2200d40006078380613503005760f0403980c010795c2e52603004100e1ea45800063503c10695030041e081880d80c6a0083c102961f8181e080b8398025a078201c096
  | 6, 2, 11 => 0x23818020f0411180c0f0405c1c13600018020f3703948e06078201c13603114020f0404984406008bc4e03611018020f2947180c01078201d27600018020f041d940c01078201c4a632018020f4200d80c0f240201c13600018020f040c540c012d03c1c036111409c0813825800060083c10675
  | 6, 2, 12 => 0x30041e080b91184406281384e036
  | 7, 0, 0 => 0x880c010788406c22030041e085b89dc4445480041e0813b8880c010789c07417112a80c01078204ee22031401e081384dc440600aa41e0813b818a001078204e0e77a0880c010782042e2203004b40f04039de822030041e2701b80280060083c10276110041f060409c12e22030041e081084dc0022030041e0822319044060083c4e037
  | 7, 0, 1 => 0x110fc0c010409c7ae0011018020f83149844060083c2e2701b8888e060083c4e037003680c01078201cc220303c10270992dc00060083c10278d3088020f270204e097110188a0107821c6e0011018020f044759e822030041e086c38880c0107c1810217a10880c010789c06e0011018020f4200d844060083e0c2701b888020f0405c4e097
  | 7, 0, 2 => 0x880c010785ca4c2203005920f1380dc44060083c9c2701b8880c01a183c10277114280c0107820bce22031401e080b89dc00060083c100e01b00044060083c1103600018020f4c02024c2203005e40f0409dc000600a6010271eb0880cd40083c105e711018020f0405c42e2223818020f04085c4406078204ed309b801fa060083c10276
  | 7, 0, 3 => 0x18020f0415c52cf4110180208138f5e14060083c105713b88a8a060083c1027700018020f0415cbcc0011018020f044a9844066303c102709b8880c010409c7a137000880208138f412c0011018020f2189d80000030041e08072819a80107820ae27711018020f041304ee22030041e0813d11c00060083e4c0813b0880c01078204ee57
  | 7, 0, 4 => 0x30041ec00409c1ce06720041e082b89dc0c450083d300813bd084406008204e3d78f8880c01078204ee2203004b4980409dc440600c1810271ebc3844060083c10277110181e081384e1ae0011018020f0444988ee7030041e0813b8000c6a0083c100e6114f40c01078204ee00110180227018f5844060083c102740b8880c0f0409c42137
  | 7, 0, 5 => 0x6d0880c0107820bce22228041e0813825c443f0303c102709b8880c45008bc102771f818020f0409c1ce220335002d90409dc0022030041e089730880c0f0415c4e137110194801078204ee220351c020f0409dd98220083c102704bb6844060083c114671101802080b89c7ae22238180208138f5c7e060083c10276ab8000c500083c100e6
  | 7, 0, 6 => 0xa40880c01078204ee0011018020f04395844060083c10275c3888a04f0083c10277110188a010789c06e22030041e082f00dc44060083c102a13b818020f0409c26d5703004b40f4c0204ee000083c102704b55800060083c100e69b33044060083c4e037000880c011b0204ec222381802081989dc000607a60102709b0880c500083c11127
  | 7, 0, 7 => 0x7a0880c0f0409c26e00030058c0f04039844066a0041e4c13b8887e06078202e2777a018020f0409c1ce22009681e0813825c0022030041e0881300044060083c105e600018020f04085aac060083c10270704dc0022078204e1304b000020f0409c1c09600018020f1380daac2203350020f0409ddb4060083c105713b8880cd40083c10527
  | 7, 0, 8 => 0x114280c01078201ce00030041e082b89d800060083c10572930880c0f240204e13711018025a0789c06e220303e0c081384dc0c0107c181027073818020f0405c4ed5700018020f0403842c47030041e0813b55c440600a801e0813b80044060789c0613600018020f1383806c220300410271ea45c0022030041e0814b018020f0415c4e037
  | 7, 0, 9 => 0x18020f0415c1cc22032281e081384dc4406618041e0813b8880c01078204f49700018020f600201cc220303c10171384dc000600a841e0807301802f207a60102771111c0c0f0409c26e22030041e570b89dc4406280041e082f3818020f0405c4e0e711018020f4c09c06e47030041e0813839c44060083c102793bd084406078204e137
  | 7, 0, 10 => 0x180208138387ac2203208020f0409ddb422030041e0813bb6844060083c1052711019a401078204ee22030041e08139b5c0064030041e0813b0000c010409c7ad5600018020f0409c24c06280041e082b89dc0022030041e086130880c45008204e3d7000fc0c01078201cc00034e8020f0409d8440607938102709b9900c01078204e037
  | 7, 0, 11 => 0x11018020f0403806e2203140024e0409dc440600968103313b8880c0f0409c26b27000000c010783806a22030041e2701829c44060083c4e5e01b8880c0f043804e137003d00c01078201cc2203004b408138f5c44060083c102701b8000c01078201c13600000020f0403812a001101810271e84d800060083c100e09337444060083c10277
  | 7, 0, 12 => 0x110188a0f0409c26e22033d4020f0409dc0c450083c1027073800440600b1810216000880c01078201cc00030041e088435584406350041e0813b8000c01078202e0e61111c0c010790c4ee0023818020f0403980c450083c10276ab8880c010789c06817000880c01079304ec22030041e0813bb1c0142030041e08073089d406078204e137
  | 7, 0, 13 => 0x110041e08138f412f0011018020f1380dc7e060083c105713b889a801078204e097000181e081383826c22030041e081392ddf822030041e0813b818025a078204ed57000000c010782024a22031a8020f04039e14060083d300813b80044060083c10cd6000181e081384daac2203350020f0434dc4406280041e0813b8000c0107938100e6
  | 7, 0, 14 => 0x30041e082b89c26e22030041f0604179c000107820ae2704b08a14060083c4e03700018020f0403888c220083c103313825c44066a0041e0810b80044060083c5427611018020f1380c7ae00030041e08071a59e822030041e082f388a08060083c10277110188a0f0405c4ee22031681e081384dc44060083c105e91b8000006008201c3d5
  | 7, 0, 15 => 0x11018020f600204ee22030041e270700dc0006228041e080730880c012d03c111d7000180298270204ec2203140020f1509dc44060083c10271db8000c0107820ae21611018020f042104ee2203114020f0b89dc00060083cae2701b0880c011a03c102770011c0c014c0204ec22030041e331380dc44060083c4e5201b8880c015003c4e037
  | 7, 1, 0 => 0x114280c010409c7ae220083c102701825c44068f0041e0813b8000c01078204f01611018020f0409e38e0000018020f04111400000303c100e09a8880c0f0409cbc13700018020f4c0204ec0011018020f043f9844d41c8041e0813b8880c018c03c10277030041e082b85c4ee060083d30081380dc8e060083c105713b8880c013a03c10277
  | 7, 1, 1 => 0x11018020f240204ee2294818020f0409dc0022030041e2701b0880c010409c7b2771111c0c01270204ee06280041e980409dc000600820ae271eb0880c01078204e137000880c50270204ec0011018022f0409da4422030041e0813b88a42060083c102776d0880c010782042e2203208020f1380dc0006009681e08073000440600822043d6
  | 7, 1, 2 => 0x110181e08138f426e06228041e082b89dc44067a8041e0810b8880c010782086277003780c01078201cc2203140020f1380dc440600a281e0813b8880c0107c18100e700018020f04179aad00110181e081384dc44060083c101713b80044060096866276000880c0107821b0c0011019a80f0434d844500083c102704bbd044060083c100e7
  | 7, 1, 3 => 0x880c450785c4ec060083c10276ab2dc4406078204e0e09b8880c01078204e91703004b40f0415c4ee22030041e0813cc5c000607820ae2709b0004406008204e3d6114280c010782228e220303c10331384dc448e030041e0813b8000c01078201c2961101802081380c7ae0003004b4980409d8450a0303c102709b8000c01078201c5e6
  | 7, 1, 4 => 0x4280c01078201cc220303c10270184dc440600a1c1e0813b8000c01078201c3d611018020f0409d3ce000083d3008138258449d030041e0813b8880c450083c10277114280c010785c4ee0000018020f040a540100030041e080730880c970083c1027711018a0010409c7ae3f030041e980409dc44ea030041e0813b8880c0107cd010277
  | 7, 1, 5 => 0x22030041e270184dc00220083c4e0304b08a42060083c4e03711018025a078204ee220083c102709825c00220303c102709b0000c0107820660e600018020f4c02042c22030041e0813abdc443f030041e2701b8880c010785c66277
  | 8, 0, 0 => 0x880c01078201cc0011018020f0409d844060083c102701bb6844060083c1027711018020f0409c1ce00030041e082b89d844060083c103313b8880c01078204e527114280c01078204ee0011018020f04179844060083c10271eb8880cd40083c10277800880c01078204ee2278018020f0409dc0000030041e080728880c01078204e5e7
  | 8, 0, 1 => 0x11018025a078204ee00110181e081384d84406228041e0813b8004406008204e3d611018020f270204ee22030041e080b89dc4447030041e0813b80044060083c4e03611018020f0409c26e00110041e0813825800060083d300813b0887e060083c1027711018020f0409c42e22030058c0f0409dc44060083c102769b8880c500083c10277
  | 9, 0, 0 => 0x44060083c10276
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 49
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
  | 0, 0 => 0x320000000003fc0003fe000fffffffffffc0305a000040001e03001e0ffc0003fe000fffe97fffefc037dac007c3
  | 0, 1 => 0xc4e1e8e661c0cb65e800040001f6b001f0ffcfa5ffffbf00c1680001000000000000000ffff007fffff87f3ff87c
  | 0, 2 => 0xffe094ffe0f003fffc01fff32c779001f0ffffffffffff0001680001000305a00004000000000000313820399830
  | 0, 3 => 0xcd2084ffe0f0ef05f06604c32df7b000707ff8253ff83c32d81200000000000000000c4ffebe67fcffc0003fe000
  | 0, 4 => 0x32d97ad559a80305a000040ff0000ff8000cb65e800040c4e1e8e661c3fffffc0004000c168c44180cb7dec007c3
  | 0, 5 => 0xc4e1e8e661c0cb7dec00040fffffffffffffc000000000c4e1e8000103ff87f3ff87c32c178000103ff87f3ff870
  | 0, 6 => 0xcd3e87fffeff1387a399870ffe1fcffe1f3ff87f3ff87cc4e1e8e661c3ff87f3ff87c32df7b001f0c00600800602
  | 0, 7 => 0xfffe97fffefccb7dec000403b1e17199e3ccb05e000040001e03001e0f348213ff83cff0000ff80000305a000040
  | 0, 8 => 0xffe1e8ffe1c0cb65e84464affffffffffff349a17fffbfffe1e8ffe1c0cb05a000040c4e1e8ffe1f0037daf117e3
  | 0, 9 => 0xff0000ff80031382039983032c178000103ff87f3ff87c00016800010000180400783cde1ecffe1f3ff87f3ff87c
  | 0, 10 => 0xffe1fc0001000305a31106032d97a000103fc8213ff83cffe1fcffe1f0cb05e355068001e17001e3ffffffffffff
  | 0, 11 => 0xffff007fff349a14aa995cd2080ffe0c3fffffffffffff3e97fffeffff87f3ff87cffe1fcffe1f3fc0003fe000
  | 0, 12 => 0x3bdf7f199f3c0305a000040001e03001e0ffffffc007c3001e03001e0cc805a00004032df7b001f0fff87f3ff87c
  | 0, 13 => 0x32d97a00190bff87f3ff87c00000000000310000398000320000d50003fffffffffff32d812000003ff87f3ff87c
  | 0, 14 => 0xffe1fcffe1f0cb05e0000403b1e17199e3fff87f3ff87ccd2685ffe6f7349a17fffbf32d97a000103fc0003fe000
  | 0, 15 => 0xfffe97fffefccb65e800040000168000103349a17ff83cffe1fcffe1f0ec785c6678f00c168000103fc0053fe00c
  | 1, 0 => 0xffe094ffe0f310820399830cd2084ffe0f0cb7def557eb00ffff007ffffffa5ffffbf001e03001e0cef7dfc667cf
  | 1, 1 => 0xff3e973bbe7fff87f3ff87cfff896ffe0f3ff87f3ff87cffe1fcffe1f31387a39987032df7b001f0cef65f86604c
  | 1, 2 => 0xfffffffffffccb05e000040c4e1e8e661c0cb65e80004032d97a000103fc0003ff83c3b1e17199e3ffc0003fe000
  | 1, 3 => 0x3b1e17199e3c00000000000fffffffffffc00780c00783fff9feffe1f3ff87f3ff87c32c1680001031387a000040
  | 1, 4 => 0xff2094ffe0f3ff87f3ff87cc4e1e8e661c3fffffffffff0000000000000365a800040f6f9fae661c313ffaf99ff3
  | 1, 5 => 0x1f6b001f0ffc0003fe000fffe97000000cb1de7551e9ffe1f8ffe1c3ff8203ff830ffe080ffe0c000600800000
  | 1, 6 => 0xffe094ffe0f3fc0003fe00000d96a00190800780c00783001e03001e0c0005a00004000ffff007ffccb7dfc007cf
  | 1, 7 => 0x1e03001e0ccb65e800040ffe1fcffe1f31387a399870fff9feffe1f3349a17fffbf00c168c4418000785c0078f
  | 1, 8 => 0x32d97affffffdbe7ebdde7acd2685fffefffc05a000040ffffffffffff34fa1caaf97000000d558abffe7fbff87c
  | 1, 9 => 0x32c168d54183ff87f3ff87ccd2685000003ffffff99870000000ffe0f0ef05f37706cfffe97000003fffffffffff
  | 1, 10 => 0xffffff2aa150cb65ebffe7e000000fffefffffffffffff32d812d558abfffffffffff32c178d541a0cb7dff557ef
  | 1, 11 => 0xff3e973bbe7fff65ebfe040fffffffff9fbfffa5fff83cc4e1e8000103ffffffff87cc4e1e8e661c0cb65eb5566a
  | 1, 12 => 0xffe1e8000103ffe7fbffe7ecd20842aa053fffffffffff32d97ad559a8000003fffbfffd97a000100cb65eb5566a
  | 1, 13 => 0xffffff000103fffffc001c1001e03001e0c00780c00783cd20842aa053fc05a3fe040ffffff199f3fdbe7e800040
  | 1, 14 => 0xc42080222043ff87f3ff87cfffffffffffffffffffffffffffff000103ff87f3ff87c001e03fffeffff65ebff66a
  | 1, 15 => 0xcd26852aa654cb05a355060ffffff2aa757ffffffff87c3bdf7fdddfbccb65e80004000ffff007ffc00780c00783
  | 2, 0 => 0x32c178ffe1f3ffe7fbffe7e32c178d541a3ff8253ff83c00c168c44180ef7dff777ef3b1e17fffeffffffff5566a
  | 2, 1 => 0xc4ffeb001f0ffffffc00040000168000100cb7def557ebffe1fc000103ff87f3ff87cffffff000100cb65ebfffff
  | 2, 2 => 0x3b0014ffe0f3fffffc667cfffe1fcffe1f0cb05e35506832d97ad559a8cb65eb5566affe1fcffe1f000000000000
  | 2, 3 => 0xffffffffe1f3fffffffffff32c178d541a00018040018100d96ac4598800000399830ffe1fc2aa153ff8253ff83c
  | 2, 4 => 0x3b0014198033ffe7f800040fffffffffffffffffc00642cd26852aa657fffffffffffff1e03ff9e0cef65fb7766e
  | 2, 5 => 0xcde1eceee1d0cb65eb54040ffffff001f0fffffffff87032df7bd55faccb65eb11060ffffffffffffffffffff87c
  | 2, 6 => 0xfff9feffe1f3ffe7ebff870c4e1e8000103ffe25bffe3e000000ffe0f3fffffc00040000168000103349a14aa814
  | 2, 7 => 0xfff9feffe1f3349a14aa995ffe1e8ffe1c3fffffffffff000168000103fffffc00040fffffffffffc000003ff830
  | 2, 8 => 0xffffffffe1f0cb65eb55068fff9fafff9e800000000000fff9fefff9fbfffffffe040001e03000003ff87f000040
  | 2, 9 => 0xfffefffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa9500f81403fe5403fe500f8ff20f87e0383ac8381a80587e23787e0ffffc83fff80f8fe00f87e03e3fc8fe1f83
  | 0, 1 => 0xe4ebe0e66bc2cb64ea000005f7fdc7ffff07c537c7e57fe0eb20e06a0101a88181a80006aff006bfe9e07721e07c
  | 0, 2 => 0xa0800080000001ab7001afceaa719f87e0e9e077e1e07f0701ff0781fe832482000000700df0781ff8fa87f87a8f
  | 0, 3 => 0x4d04c47f95f28e04720600cfaff3ba8260682008e00003b5d8c58781fd61f881e1f80bc95c39e15cffe548ffe503
  | 0, 4 => 0xb2d93ad559aa8b24ea00000fa9500f81403cbeceb81a80e0eb20e06a03fffffe00000a0c920c44983ebfcebe1f80
  | 0, 5 => 0xe4ebc0e66bc3ebfcee00000faff18f87e03fe5403e0500e4ebe0e06a0292070218070a281188000029e07721e070
  | 0, 6 => 0x5d7ee77fffff93af8381a80a781dc80000393af8399af0a481c08601c29e07721e07ffaff3bf87e0c41608941602
  | 0, 7 => 0xffff00fffe03ebfcea000001b141f19943e8b24e20000018140318140d148b119fafcfa9500fd140282040200000
  | 0, 8 => 0xffffe0ffffc2cb64ea4440affffdcfffff1349b15fffffa781c08781c2cb648200000e4ebe0e7ebf3e3fc8ff1fe3
  | 0, 9 => 0xfc9500fe140383a80381a80a2813a8000028a0462140680701dc0781f1209805e1f83e5ebe4e7ebf29e07fe1e07f
  | 0, 10 => 0xa781dc80000383ac8391ae0b2d918800003fe5713fe57ca481c08000028a046214068587e3f787e3ff3ff83f9ff0
  | 0, 11 => 0x6ae0006bc1349b14aa9954d26c07fffc3e3fc83e1f805f36df7fffff9faff39fafca08100800003fe5403e0500
  | 0, 12 => 0xbbdd3f99943e832483012005b7e3f79fe3fffffffe1f83587e22787e0aca44ea00000b2fb3b806a0e9e04621e000
  | 0, 13 => 0xb2d93ad0580a8a04620000003001f01803ff25403f8500fa9500fd1403ebfcebe1f80b0d80080000282040210060
  | 0, 14 => 0xa681d88601c2ca4462000001a141a1814039faf739fafc4d26c52fa7f5349b11ffffcb2d93ac04803fe5403fe57f
  | 0, 15 => 0xf8fe20f87e02df67fe1e07f02013a000001349b141e07ca781dc8601c06c50706650ca7c9ff8781fffe5473fe50c
  | 1, 0 => 0xe0ea00e06a01108b0199af00500c40781f3ebfceff5feb006aff006a03e3f88fe1f83587e00787e02eb74ea60500
  | 1, 1 => 0x1f14df1b947ffffff3ffffcb0d8008000029e07761e07fa781c08781c39fafff9faffbadd3b98140ecf64fa0600c
  | 1, 2 => 0xfcffc0fe7fc282040200000e5ebe5e7ebfecb64ee00003b0d920800003fe5403fe57c181400181403fe5403fe500
  | 1, 3 => 0x1b141f18140000008c00003ffffdcfffff161f88dfffffb2d93a8000029e077214068a2810080000393af8200000
  | 1, 4 => 0x700dc0781f29e07721e000e4ebe3e66bcfebfc63f5fe80500c50781fec3648a00000f6fbfae66bc3f3ff8ff9ff3
  | 1, 5 => 0x5f7fff7ffffffe547ffe50ff8fe008781ffaa9c66b49e9a781d88781c3fffc03fff80f8fe00f87e0041608800000
  | 1, 6 => 0xa78100878003fe5717fe57fb0d922d0580961f889e1f80587e20787e0010078018070006a3a006a02cb64fe0000f
  | 1, 7 => 0x5d7ee77ffffecf64fe0600fa781df8781ff93af839fafff7fbfee7ebf1309b01f9ff0e0eb20e46b8000007c0000f
  | 1, 8 => 0xb2d93afd7fabdbefebddefa482600787e03fe57fe00000fffffefffff975fb9debf970000005559aadf67fa1e07c
  | 1, 9 => 0xa281008501829e04621e0684d26c5000003ffffff99af00000000781f28e04721606cf8fe00800003fffcebfffea
  | 1, 10 => 0xffffff828052cb64eb5f67e0000007fffffebfcebf5feab0d800d05803fbffebfdffaa28118800002cb64ff5566f
  | 1, 11 => 0x5f36df3bb67fff74ebfe500ffffffd7d9fbe3f80200000a481c0800003fffffe1e07ce0eb20e46b82cb64eb41600
  | 1, 12 => 0xffffe0800002df67735f67c0500c4028053ffff73e1f80b2d918d559a0000001ffffcffdd3a800002df67ff5f67f
  | 1, 13 => 0xffffffe06a03fffffea0981587e23787e0001a88c01a834d04c42a8453fe57fffe57fffffff99943fdbefea00000
  | 1, 14 => 0x4422c02222429a07621c078f8ff20fc7f83ffffffe1f80fcffe08000039faff21e07c587e237fffffff74ebff76a
  | 1, 15 => 0x4d26c5282602cb648355660ffffffaaa657fffffffe57cbadd3add5daadf67fe00000006a3a006ba975fb9debf97
  | 2, 0 => 0xa281188781f2df67fb5f67ea2813a8501abfe5403fe500a08100840182ef74ff7776f1b141f7fffffffffff5566a
  | 2, 1 => 0xfcffe3f87e0ffffffe1e07f0701ff000002eb74ef7576ba481c0800003fe5773fe57cffffff828056cb64ebfffff
  | 2, 2 => 0x3001c0781f3fffffe60500a7c9fc8781f2ca446354468b2d93bd559aec3648351660a7c9fcc7c9f01403140a015
  | 2, 3 => 0xffffff800003fffff3ffffca2c938c549a1209804a0981b0d922d4598800000199af0a781dc828053e25003e0500
  | 2, 4 => 0x3001c018032df67fa00000fffffefffff3ffffff41602482600282603fffffff5feaffff23fffe0ecf64fb5766e
  | 2, 5 => 0xe5ebe4e6ebd2cb64eb54400ffffff806a0fffffffffff0faff3afd7faacb64eb11260ffffe0ffffc3ffffff9fafc
  | 2, 6 => 0xb7d9dc8781f3ffffebffff0e7ebff800002c360034160000000067ebf3fffffe0600f0000ff0001fd349b140a014
  | 2, 7 => 0xffddfeff95f1309b00a8990ff95c0ff95c3fffcebfff8002013a0501abffff7200000fefffafe7fc0000001ffff0
  | 2, 8 => 0xffffdc8781f2cb64ea14068fffffaffffe80000001e07ff7fbfef7fbfbfffffffe500587e23000003fe577200000
  | 2, 9 => 0x787e03fffffffff80
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 330 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 330 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 330 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 330 then wireAt i else 0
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
  | 4 => 5
  | 5 => 300
  | 6 => 782
  | 7 => 313
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf7194acfeca89e41e02b5522b5eaa96034e5bf28
  | 5, 0 => 0x3d4d9ed93d2d370d3cb3aca13c393e713a3a3a1439e35f853983c77d38f1e74638e0e9353756c3303715394a352b95fa3522e5523404e17933ea5cd833756260321055d630fba9752fda10572f5f03a32f2dfb092efb1fb92e1869592d5b4b442c8faa142c887dd42ab505622a020df229f59b3b23d1f20a228a161921486e6120b44547200470c62001d4171fc2fb0c1f9cc4081ee19fdb1c96e1f51b91f4bf1a534976195aa82715fca8f314e73b7714d852011362b64e13485d5e1315cf0a1238c495121740db120867ee11ec48e311dfaf2111bdc83e104cbf480ef54d0a0dbf7c9d0bef7c2a0aa14f2909971614039bca18038c8291001c36e9000840e5
  | 5, 1 => 0x651e4c2c63af693f628a1530623db843619f946d619e4b3e619c897f6186a0a0617d5d43617923c060fe170c60afd4fe609a3322601be4dc5fb77cc25e8f6fe35e44a68d5dcf567e5ce053755c731ccb5aa4f4ad599f97d158208ee7581dd4ac5798851956b6cfef55cb05fd555ce2415543547f54c91dca535e6de3529a49c05137b077505525eb5041e3aa4f9f289a4f68a80b4edb41c34c1eac9e4ad96f5c4a52a44d48f91b6a47f9b3494791e9c9474729b6470c92994680b28f45b1e98e4547d8a144c1ef2d43fbe615437ec28a4326ed514305ad0f428e114f4243ca92420106f5410e747740d84d213f8487d53e9a55503e4c5ebd3da9a7603d7df303
  | 5, 2 => 0x9e69be609c6115869bcfd7df9980d03f98f235c098b4c66d97c9cc6c971120e696de0e8396a40f49944e463693dccbac9397eeef935177b6924681388f8b01c78f49f5da8d3544ff8c845f688ab150da89f85b86898bd7b189601961874a89c3867687d786091c358593279184fd814c84cf62b983de8882827c76d37c66f4f17c3c8f7f7c05c1ff7bf8d003797dd03b7960763c789df03877bd2ed9779536e27699b4007526b5c17477b67d74414dea7361b86d7333efc471239b3e7119309470baad6f706bda1370327cbe701dfcef6e8e34576de806ff6d97f6016cdd87766b9e87626b22dae66ad6ea1769d01ecc68b4e5df680ccfb76802d89766007135
  | 5, 3 => 0xd5c34bfdd4d3ae6ad477b93fd46bd541d36ae5e7d2d613c7d06315c2d0566d82d01d14e8cfb24f3dcf8aca63cd890c1dcd344d06ccd5536fcc8962a0cc6b0174cc488314cc30d876cba84ee2cb8df6ffcb00060cca895618c534d589c530d125c4cc0a77c38c6165c32b9c49c2cac6bdc2b08f95c2624d87c24cababc2455589c169f54bc04fd6e6bffc1dc9bdac1440bb1d987cbaf993d7b9acea9ab86e9d06b7a82f9eb716a7a9b2605d9cb07aec62afd5615faf8705a8af277bbbaeb79d4dac97c9ceac1daaa8aa3d03a1a9fc12e7a9b50cf2a9afef7aa9446252a934e2c6a84918d4a8316e36a76d0905a6d9448ea5a28772a4d3032da4bd065ca07c837f
  | 5, 4 => 0xffabb6a0fe3d5acdfdc3d0d3fdb5a600faf21169fac0a442fa5e4cf2f9b9d8f7f83c9a75f76172e1f6f251a9f575ed4ff52d50f1f273cf5bf2361b9ff1880569f0e7d137f09b9ec4f06a1677f0631c72ef9deccfee92e34fee88c058ee17d69bed841224ecd13c51ea21ab24ea1633b8e93e44a6e8b4360de6d21c30e6aff9d5e5aaee15e470f1f5e03c5f9fde20c26bdd872869dc71fc17db9b2650db1611e9daaeda4ada9da0cbd88289b0d725a5a0
  | 6, 0 => 0xa762c270a5a9dcf0a5a0d1c0a1eb3810a0ee3b509edd5850996049b099008e7097f4255096402b70962d24b094a188808eb11d1088b9c370846175407fe25ca075016a5071607210700674a06e534f106c7045f06c0c02a06a5dad806a21a96063e36ac05eb793805e3ec26057e0c0f0573298d056e33160567fa51053948a70524aa2c04e58fe204678a0c0439f235042aaac003ce392c03825530033240080328288202dacc380270f2500254cb96023e5948022ed1c202269b1a02187aa101ba37ed0184b62a01766d8101763e66015ff58b013b890c011ce9dd00ea61a600dc8ce400cc52f700a68c7e004776160045c76200339b290010041b000f0637
  | 6, 1 => 0x163ccd4b1621068e14fb3d0b14f3b30a14c279f4149fed2a14887efa1488428c146dd67813ffb8f81397c883135be6a3135afce01305faff12e6d71512d55598122c61ce11e343ee11c724e311c71d001156c0a81141785711154bd0110c8de810fafe6d10f5bbce10d99cc310d6ef0210affa5f107ac064106ec1c2104494741042be7e0ff03ee00fb57c4d0faf27d10f3c20c30f39231c0f1d523a0f1175970eec6ba10ed48efb0ecde01c0eccb7400eb86ff00eaf4cf20d7b2e1b0d7a66490d5e473e0d58cc930d3c50b30ce919930ca4f57c0c9e03cb0c908a7a0c5be1980c12d1f90bcabaa70b78a65e0b591b5f0ae7ecdc0ae213d90a9cf5a10a8238c0
  | 6, 2 => 0x2a19f8d629a559d6297d69db29767d2f29676491295e8b8628f42f5327bf8f0327a5aebe264570c024a13bdf246225e623cf7d4423c6143323a8da9423a42b1a231e979d218bc2082109b4d620e529ec20b7498620a8311d2075f5e620056ed91fe279271fbbaa661eef54901e7df9bb1df565bf1d9c07c31d774fe61d659c921ce12bac1cdca4e31cb701811cb196b41c97840d1bcba7ce1bbefd001bbe39af1b983d231b7721b91b55cc281b30be7f1ae554351acafc521ac8e9581a9d40321a6665531a5349761a044d3519371cc718a6696f18966b9f185e1bcc17d388ff17d0e5d91783d36c176408fa170d28fa1703f31a16f7742416f3a00b1658ec56
  | 6, 3 => 0x3938dd6739374a3b3926cb08384d1489382c37823803efc037ff233837ee6b1137e92e0f373201ad369fe816369e3d36369642fd369255f03666b6bc3660917335389f9734d6594234c43a9434bd92e334a173d83461b8743459aef9343ddce7340feda734061f0633f5c3e633df37bd33c91f5733c5ae833376f899336432ef33639ec4333c76583320574d3311b82332c46d1631ebeea031cf1e5b31cc070f31be316231747fcf3110e8fa2f0763eb2ea6c05d2e86c2702e7596672e59775c2e3e0f752d7eac952cfd4cb22c5b3a6b2bf0eb492bde99f52bcc7b472baf016a2b6cc0692ad82ba32abf02a32aa184d62a7a47272a410c032a1defe52a1cd322
  | 6, 4 => 0x47b8148647692441472aca8547224d9e46de68bf463f0093463d3ed4463a036a462755f545c2dbcc45aeb71445701e2244fa104944e7475044e317154487dde14479c384446a564443df8d0243b89a5d43a5743a43a1de0c435fa7a9433fa33f4309704442f847c542c2d7b441dec60e4197cdb1417ac83140bc65a3408a0596404e605b3fb84f2e3faec9b63fa021c53f768bf93f11611b3ea34f7a3e51fe3b3da2639c3da13db43cfdab6b3cc603293cc117773cb573c23cb3b2033c9dc9243c9954b73c904c443c81aa193c73d4ee3c3ea6853c1d2ff03c153f903c0af4733bf920853bb15ba63b76f0d13b40fb743acea5463aa042af3a3b06ec395f96ae
  | 6, 5 => 0x559b095255813fdc557b785e557784d6550c8f6854ed7b6554e640dd54d7e45d54d33213549f33f1545b7659541ccb8353c7b1e253c061ca5391b86c538a35da53759961530cf5c451a7fdc351a48242518ce16f5189a4bf50fcb6f250d917e6507c18da4fea43f24f7dc01d4f5ba9734f23ef074ee555754ed591294ea78cac4e70d4214e4076434e0a8b0f4d81b21c4d578b594d0678c84cf4df914ccd374d4cc65f984c708b194c3ac3c24bfbcd8a4bd80f244bd5d5044b8302974b49a5424b0cf1054afcadc34ae1d1054a95a8aa4a357f084a13926749ee7a49499b524549385186492e3a0048fcf02a48ef7a5e482f8177481af5714804f7a547fed666
  | 6, 6 => 0x65533e696539ae4664ef0a7e64b60e4e6415575463b6134d632c349262f341f562ef45bf62eb84f2628562b1626bd2a862612459625da83862072f1c61c65e3561b265a161a260766175c9e860fe170c60a67754605ce1796014a9d0600a5eb35ff88ac55ff2ebbb5fe464df5fcd1efb5f71edf25f3c4a0f5ef5b1065e34319f5dd275755d0a04985d03b9ec5cf3f3cf5cf2b5ff5c6a8f0c5b2ea5385a9806025a978b145a6eaaf15a36069e5a2cc3f459825a92595b1efa58fae3a658dbfe4c58bcfd2358a1731d58a0de185884b1ee585b32aa583acd13580f57e757ec45ed57b75b7e57ad98555765222c5745e0fb571cea835700cb785659909c5627b54e
  | 6, 7 => 0x7acc2fde7a707c197976ef1678f874f278cb3acd78b9448078792eb577c1392977a831ff774dca7d76f366ff758c4baf7574ca91755c77a175346f6c74febb1274975b2e744fee3074391d8f736c3eab7319db9a71e7969571c71b6c71a0c8457161a05a71576297714ddd1f7125b82a70eb6c8b6ff442ca6ff14a9a6f7cb01d6f623df76ed98b226e6a04f06e0c94896dd851da6cf1b3e06ce00edd6c55d0e46c195fe56b18346f6af1e3d06ae3ca936addd2ff6acefa126aca05646abafcb96a4ef8b06a206cae69d4239069904ec9687f3dd76817d4746811ca1f67a3272d67a1484c6792916b6718656866c7c69766860ec16602341965e88aa565e6150e
  | 6, 8 => 0x939ae55b9347c939930359e792b0d0e591bbb2239180cfe5909c14bf90113c018f40cfbb8f3f4ae28f16b5ae8ec5c3078ea9a3fc8e75ebe48e61df1d8e4e66158e26e5f78d91d5968d7f28bd8d480cce8d1e15d58ce6acb38c4512118c0dbe5a8beab0788bd74e7f8ba4dddf8b34a47b8b216dfb8b1eb2938a3c9d7c89d9e07c89c23b9989a3748f88463f99880cdd5b8802b73986eeafff86100eca8574f08d846fbb3c84689b4d844d3132842503468341e6cc8327622b82cc693282cc14a78268127e820143b2817bc21f817986fa8103242c80c29efb7f9deae07e6b005c7d9e80da7d3586167d05f6f57bebb02d7bc583277b519ae07ae507237ad07852
  | 6, 9 => 0xab669d79ab380702aa4ba25eaa18421ea9bb98f1a85bc329a84c9b72a83fa41ea7f1791ca75144eaa60a17e5a605c289a5d0888ea406231da32156bba2783237a26ede2ca200d8e4a11dae43a0789e8ba074b5ca9ffc394e9faba7f29eeb47399e9ffbbc9e81f3a89e6fe6599e2c6ea59d47d3639cc4bb989cb6d7f69c887de89c2645f49c029e899b9ffdd59b910e739b6f35b89b5bb1f19b3c76da9a6cc5759a3c860299fd434d99c7175d99b6e7dd995be1e198f5ebb8988d0e0397f411f197ac05c297aa93c096c86ce496261ff69604d80e95d013a095cbfc5595bdb7e295a2a3619578270c94fac47c94ec7b709476e59f945f6d9c945422cc9404276e
  | 6, 10 => 0xca2c216cc9c83792c8bad58ec885430ac867804dc84322b2c76439aec741b6cac6fa342cc6ddd2e0c6d23c35c6967c2ac5f33635c5368275c413963ac3df8c7fc2d474bfc1a477a7c17b45e8c0dbe775c0a8d512c060a091bff74d00bfaca009bf3e5620bf076360bebd2cbbbe3bf042bdf4a2d4bd575833bd1c3e45bcbdc5fcbc2c342bbb3f33fabb0d12b6ba5fe039b9695cedb79f1767b7963a21b6aa2a20b607c8a3b4b36bb3b3458a1bb2c52d47b2a90e3cb2a00218b2295fe2b0dc99c0b0b62913b0414e66b03b1c5faff6cbf3afecda51afdb404cafd73875afa33976af5aa227aef48215aea7581aae9a2948add5ff5ead81abe0ac639fc9ab94a992
  | 6, 11 => 0xf56026ddf4b5d270f4841852f11b75a3f090317fefb5c3ddee37cb69edcb4794edc036e3eda930eaecd3e684ec7b5624eb9e1ad9eb8c5905eb34bbdae9df6462e9c4540fe98ce19ce95479fde63bc2fbe4a27628e447e160e3e26edde32a83aae319d0ffe1f80253e1e260f1e17474c8e06cb7c8dff6eeb4de57fce0de556156de3480bcdd8b140bdbf814f5db9306feda45b2f1da18d75eda0e9f20d9f16186d9004306d8f1ceb3d77e6381d6d6d0f4d454066cd444d8bdd43a869fd41bf198d30055a8d2b88bf0d26c6fc3d20974cbd1667aa4d084ae12cfd29977cf1fae03ce822926cdd62532cd54eb62cd4260bbcb50af2acaa7af24ca6a4fc7ca46ea08
  | 6, 12 => 0xffa4fc52fe679caefdf4a2a0fdd3d837fb674afbf997bd61f8f64f3bf831f3fef7d1c85ff7b6ec83f6e7a296f6b7f630f694e84ef5b2a9a3
  | 7, 0 => 0x1b6588df1a93f4c61a28899f19e4b47719b15e681983ef5b196926bf19570811194d07b4193ae90618b98c20186b8f5c17c5189417c2485d17a485a0178866951780280516ed244d169ead13169ad4dc169873f5167ebc1d16629d12161ad83315303b88147be17a147387c8141a2b17140ddc3213ec0a3313cb5eb4131d3b5412895f39122bc8a911f546a611c9fc590edcd7070db3a33c0d31a8270c11c00d0bacb27f0b8bbf6b0b5d6d290b0770120a5133e10a4a180909c8d28f09ab8b680820a78307852a5a06d33f7405a02dba0544cdf603490f6b0346c6ec02fbbdeb02f5fddb02ded44202cb099502c7e1c602b51b8801dd076b0122554d007bfa2a
  | 7, 1 => 0x46bd38664691d9b845d1eda14541e8484514c0b444efaef6448b5842417604ab40fd5c8940bc65a3409f8ab43f1911403ef2c9303d7b1e3a3d084ce73c5cd0913bbd9fd83b9517d9391c69b53849566835958136358f846f35895b04358261573578c84e335a9b0e31b30d7c313507a630b17a1b3092a0e2307681d72ff00c9c2fd3ed912ee5f83b2db401b12dadaeb82cbbaac62ad82ba32aa950482955dcb1292e66d928f2496d280c0815261b7d8625029ba3242a74e0240e55d523bebf21237a559e2358f6eb2315feea22f2b39022e094e22232fccd212e1271200848ee1eb9c8591dbf2e791c91f0b51c7f660e1c75d1aa1bd38e271b9b06e31b92f38f
  | 7, 2 => 0x6cb455396bee9c076afb3f0269d3200c69904ec96941528868f8c50e6874221a67e36ec2679b211f6724e6de664a2e4d6640f86d655e0be164f10900644d15206438425e6430b85d63ff7f476285b169618d5a7e6013f4555fecffb25eec2d245e4e7aea5cf741575a910ab55a24f22f59bf3e13595bb8d458871ddb563d6c9d560409b255fdc57d55a9608454bb116253e4bf6552e2f8d752bef5e2526f455b52652dd55264f30150c1bb7d509cfade5062e4424f85907a4f2308104f1c75a54e793bc74e31041e4e26b9014c6505a34c1021324b8b4c2a4b0d465449c137dd48be36e947c09368479da6ee479295b9477294e6475675db470ecdb246f3f1d6
  | 7, 3 => 0xa7de7870a6ea9da8a5312b42a5157678a42a80b8a4234630a3dc3944a304b735a039bc459f1f0e929de491ff9c31e4e49c26fc249c0a3ca09b2c66e99b0132a198fd6fd798a6ec6896f519d994ffe11f94dbd1b49437159c941af69191ffdd07911bcb6190dec3a28ff96af68f8b65ae8f6f46a38b3625d88a713de38863d05b8726336285db428985a3bc0f859d96c684689b4d84135e958302b3d682e694cb824ebd7682017269812fe8bb8128f3f380cb9207804dee4d7dd7bdf57dc3c7c37c3a520579fc07f6794886ac78cc00fd78ba6f2e77d5519e75a3370774febb1273ba132f739f2b3972c1bc4471cfbe3471cce639714ddd1f6e84119e6e160c56
  | 7, 4 => 0xff33d146ff18459ffd1304b1fba0a51cfaa3a2ccf9554771f542c7dcf05ab396ed6973f8ec23b66cec01c0ebebf3dd49eace13c6eaac3b0be9a9cac8e8f3ed30e7311744e50d18f3e1edd638e1d16d94de7c5035ddb2f137dccedae9dc851221dc5b1b28db4ac3addb27b5cbda5e734ed916e5cfd7dfee19cedaf033cc39a4bbc867804dc741b6cac68acfd0c41fa15ac09467eac08ae272c088584ac02871debead66f1bd15572db8e919f6b8db3bf4b19e29acb03b1c5fb0049811afe37ca7afd73875af99e6ccaf0a244ead7136f2aba7945faa6baa8baa6b1466aa18421ea837e8f9
  | 8, 0 => 0xf95547718ff96af61957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x508100000100408000a1a2404000009010200000280810010504080800001002040040080202002120810100000400408000000000400000101020000001081000c9400808008a1004058435500302001aa8010100016400808008a080404004000a202000a880101000c540080b106aa0060400434102026c9288018100100018808004a200404004000e20200108801010000000000c00000000020000000000
  | 1 => 0x1a220400255002020028868901000854008080062200404003210020200290689010005540080800080a04040000006102001a8801010010030080800a012040400500502020000007081001000088080080a00404000400a20200000090810001424080800001082040004006202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x10062001c01001800051020c0000000002001001042001
  | 5, 1 => 0x8030b00108008100a0420c0001002182001000049142082
  | 5, 2 => 0xc008008d30000004004000000004014200c2c1040047182
  | 5, 3 => 0x400420c100100010008200410200208004200000e044002
  | 5, 4 => 0x14508308100200a08004200004101038104004f082086040
  | 5, 5 => 0x608104004508b04204504004208104000100004c001001
  | 5, 6 => 0x10020013c00020052c1006051042040002082384042040
  | 5, 7 => 0x41000040001000141002081000303482040000000080082
  | 5, 8 => 0x8104108004004000210004104b040001041000480001301
  | 5, 9 => 0x382102082002
  | 6, 0 => 0x4100108200100100000104e004041001000040001001080
  | 6, 1 => 0x800975800810810840950400410400140420810004c0080
  | 6, 2 => 0x800416c02da001041040000002055656041045600181041
  | 6, 3 => 0x4618c301541002041040701001040001001040002000000
  | 6, 4 => 0x410410410425820017e104001601604206001f78101d041
  | 6, 5 => 0x14100000115f082056000001381501042001041001000041
  | 6, 6 => 0x4000c08c019001581056000000080041880095580042001
  | 6, 7 => 0x50101608100004e084066956000923082081081001081001
  | 6, 8 => 0x282c00000530410009c1001040041041582082082016527
  | 6, 9 => 0x58104108100204100104200005504105e3410415928c1581
  | 6, 10 => 0x80a4100100004100104104004104008106704009655b041
  | 6, 11 => 0x8e04204458102a38111c059042041080002781001080042
  | 6, 12 => 0x40081080041ac1081041002006001041002094001041041
  | 6, 13 => 0x5ac0410000420819c1001081016856040000001040041042
  | 6, 14 => 0x8108159c501041041000016081055041001001080001041
  | 6, 15 => 0x42001b812c100004005405604100150154106d582581000
  | 6, 16 => 0x4000170004209508155500004104100132c041040000001
  | 6, 17 => 0x70114005f00103009b08608104000002c0410000ac04bbc1
  | 6, 18 => 0xa36d629f0560800010000410412c23840002c104f081096
  | 6, 19 => 0x300056001001042080067042140041840040001016041580
  | 6, 20 => 0x10150405960410400010210005710165420800000670c1
  | 6, 21 => 0x4284059601600854059600104209c08004104604000170b
  | 6, 22 => 0x413007030000010010400161420563c204058e044000000
  | 6, 23 => 0x4503405604004105cb01000cc0072000042540056581002
  | 6, 24 => 0xeb04081041180000000
  | 7, 0 => 0x1b0004200108007504005504155504104005401508105c
  | 7, 1 => 0x200000005505e05504055e5400400557950a3541001655
  | 7, 2 => 0x9f081055061001001055081015041500514095067056040
  | 7, 3 => 0x40002080041056081555001055002701040555000541042
  | 7, 4 => 0x150407017010009c00410400010560010028c2041000b00
  | 7, 5 => 0x4108154005504104102c040b157c20420015404d5055541
  | 7, 6 => 0x675555400417c201f0558d509500101c0560950410166c0
  | 7, 7 => 0xb155009d556701b0808c00634c0541081055542540002040
  | 7, 8 => 0x400416df716580795541541541000542055000080041580
  | 7, 9 => 0x1554155f5400550415555550419c0055b00000
  | 8, 0 => 0x15555555
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 3 => checkCutEntry dom_14 roots_14 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_352 : ∀ i, 352 ≤ i → i < 363 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 352 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 363 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160)))) (range_split (range_split (range_split z5_176 (range_split z5_192 z5_208)) (range_split z5_224 (range_split z5_240 z5_256))) (range_split (range_split z5_272 (range_split z5_288 z5_304)) (range_split z5_320 (range_split z5_336 z5_352)))))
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
private theorem z6_704 : ∀ i, 704 ≤ i → i < 706 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 704 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 706 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336))))) (range_split (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416))) (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512)))) (range_split (range_split (range_split z6_528 (range_split z6_544 z6_560)) (range_split z6_576 (range_split z6_592 z6_608))) (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split z6_672 (range_split z6_688 z6_704))))))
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
private theorem z7_336 : ∀ i, 336 ≤ i → i < 347 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 336 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 347 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 6 → Bool) : Bool := (12970138774741659903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [10, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_126338__k10_aux

theorem PEqualNP.Outside.V_meta_126338__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12970138774741659903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12970138774741659903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126338__k10_aux.upper, PEqualNP.Outside.V_meta_126338__k10_aux.lower⟩
