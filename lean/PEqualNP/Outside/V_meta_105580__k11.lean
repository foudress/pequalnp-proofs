import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105580__k11_aux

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

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xfcccf000fcccf000c0000000c0000000fcccf000fcccf000c0000000c0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffffcccc0000aaaa000000000000ffffffffcccc0000aaaa000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffaa000000aaaa000000000000ffffffffaa000000aaaa000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfeccf000feccf000c0000000c0000000feccf000feccf000c0000000c0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffeecc0000aaaa000000000000ffffffffeecc0000aaaa000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffa00f000aaaa000000000000fffffffffa00f000aaaa000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffcccf000c0000000c0000000fffffffffcccf000c0000000c0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffeccf000eaaa0000c0000000fffffffffeccf000eaaa0000c0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_94
def pairsG : List (Nat × Nat) := [(12, 76), (14, 30), (14, 78), (18, 82), (22, 30), (22, 86), (26, 30), (26, 90), (28, 30), (28, 92), (66, 82), (68, 76), (70, 78), (70, 86), (72, 76), (74, 78), (74, 90), (80, 82), (84, 86), (84, 92), (88, 90), (88, 92)]
def r1sG : List Nat := [12, 14, 14, 18, 22, 22, 26, 26, 28, 28, 66, 68, 70, 70, 72, 74, 74, 80, 84, 84, 88, 88]
def r2sG : List Nat := [76, 30, 78, 82, 30, 86, 30, 90, 30, 92, 82, 76, 78, 86, 76, 78, 90, 82, 86, 92, 90, 92]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [77026314572364, 81424428192332]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb6b7ed0d
  | 4, 0 => 0x124b216
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x15401540000000001540154028282828000000002828282855550000000000005555000088888888000000008888888940014000000000014001400222200000000000022220000555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | 5, 0, 0 => 0x4d585
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31c3c730ecdfe03f806d3f8003070003e3ffc00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39dbd7b3eddff27fa5ed7fa8db575c97ebffead
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_94 goal_94 := by
    have h0 : isConstB dom_94 goal_94 = false := by decide +kernel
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

end S_94

theorem low_94 : Lower dom_94 roots_94 goal_94 6 := S_94.noCircuit

namespace S_115
def pairsG : List (Nat × Nat) := [(17, 49), (18, 82), (19, 51), (19, 83), (32, 96), (33, 49), (33, 97), (34, 98), (35, 51), (35, 99), (48, 49), (48, 112), (50, 51), (50, 114), (64, 96), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (80, 82), (80, 112), (81, 83), (81, 113)]
def r1sG : List Nat := [17, 18, 19, 19, 32, 33, 33, 34, 35, 35, 48, 48, 50, 50, 64, 65, 66, 66, 67, 67, 80, 80, 81, 81]
def r2sG : List Nat := [49, 82, 51, 83, 96, 49, 97, 98, 51, 99, 49, 112, 51, 114, 96, 97, 82, 98, 83, 99, 82, 112, 83, 113]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [73817927070048, 38565640822833, 73749473878098]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000f00000000f0000000f0000000f0000000f0000c000c000c000c000c000c000c000ca000a000a000a000a000a000a000af000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0f03c0f0f338ecc836dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaafff5f53d2f5f338ecc976dffeada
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_115 goal_115 := by
    have h0 : isConstB dom_115 goal_115 = false := by decide +kernel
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

end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 6 := S_115.noCircuit

namespace S_121
def pairsG : List (Nat × Nat) := [(17, 49), (25, 57), (25, 89), (32, 96), (33, 49), (33, 97), (40, 104), (41, 57), (41, 105), (48, 49), (48, 112), (56, 57), (56, 120), (64, 96), (65, 97), (72, 104), (73, 89), (73, 105), (80, 112), (81, 89), (81, 113), (88, 89), (88, 120)]
def r1sG : List Nat := [17, 25, 25, 32, 33, 33, 40, 41, 41, 48, 48, 56, 56, 64, 65, 72, 73, 73, 80, 81, 81, 88, 88]
def r2sG : List Nat := [49, 57, 89, 96, 49, 97, 104, 57, 105, 49, 112, 57, 120, 96, 97, 104, 89, 105, 112, 89, 113, 89, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [80440867762528, 45188581515313]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xafe63e82
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c00000c0c00000c0c0002020202020202020202020202020202c0c0c0c000000000c0c0c0c000000030003000300030003000300030003008080000080800000808000008080003030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3aa05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0f039b41b7003ff18e6718c0003ffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8f4bbb4bb7adfff7ae6719c854bfff56c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_121 goal_121 := by
    have h0 : isConstB dom_121 goal_121 = false := by decide +kernel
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

end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 6 := S_121.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (18, 82), (19, 83), (22, 30), (22, 86), (23, 31), (23, 87), (25, 89), (26, 30), (26, 90), (27, 31), (27, 91), (28, 30), (28, 92), (29, 31), (29, 93), (66, 82), (67, 83), (68, 76), (69, 77), (70, 78), (70, 86), (71, 79), (71, 87), (72, 76), (73, 77), (73, 89), (74, 78), (74, 90), (75, 79), (75, 91), (80, 82), (81, 83), (81, 89), (84, 86), (84, 92), (85, 87), (85, 93), (88, 89), (88, 90), (88, 92)]
def r1sG : List Nat := [12, 13, 14, 14, 15, 15, 18, 19, 22, 22, 23, 23, 25, 26, 26, 27, 27, 28, 28, 29, 29, 66, 67, 68, 69, 70, 70, 71, 71, 72, 73, 73, 74, 74, 75, 75, 80, 81, 81, 84, 84, 85, 85, 88, 88, 88]
def r2sG : List Nat := [76, 77, 30, 78, 31, 79, 82, 83, 30, 86, 31, 87, 89, 30, 90, 31, 91, 30, 92, 31, 93, 82, 83, 76, 77, 78, 86, 79, 87, 76, 77, 89, 78, 90, 79, 91, 82, 83, 89, 86, 92, 87, 93, 89, 90, 92]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [93557761133650, 29752502144030, 77026331415372, 31986052910110, 82528255417932, 32003283110942, 93574840341081, 78164363463762, 78130137944652, 25354388524062, 82588183186521]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 2
  | 5 => 31
  | 6 => 89
  | 7 => 27
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcb2cbe8306077438
  | 5, 0 => 0xd76cb2b6cd8f9b9bc75766dcb1cfcef2b138065ca44cbd019fb8d71c81e1bf1181655f8a7666d842730699016f2b0dfe6699959f64820f1b5b6e23ff4cbe37a748f0479341f5707b40d4f7d432d7e8f62944938028026a9e2745c7402006a62d1d7e6fcd1acd402419b01b540f6a36610b9be1e808d46a4300093f5c
  | 6, 0 => 0x8a0241dd89ad683a86bd7a1183d52acc83ab73198170ec5e7ee1579a79a354f27922cf38755dd770729eb32e718b0f346f4ac0156a4804f9683e37c868086ff963542d8d5b1680ff5a30d1f057d946be506ae5bf5048fb6e50338ef64e5a15a9498363d2480c041b44274e6f42d5407041e9521b3ff00e5c3d43f7053a19465236a9239e353c27643504bc323178bb00314287673113e9d42e5a38222c88a3222b4d0e41293f3a082894ea322620a486241be5fc23ed28fb232e4dfb2045feb6201bf7a01dd6fe441d317e92196cd320155f13ad127f44eb1081a2b41052719a092fefa8085fb2a0075e5aa806dfb0e004cb9eab031c9339017914a90007b398
  | 6, 1 => 0xf3a76d4adfc134badb39348ad7d7d0ead5ee6c4fd4d159abca612a65c75766dcc1099fbcbf2626acbb610bd8baaba8f4b9bf8a75b9a2527cb5bdb607b09173a9abe5e80ea7c2754fa6646c86a21a204d9ba8686c9b7b146c98a705a397ed192a8c241648
  | 7, 0 => 0xf0660ed2e63e0d27dc0183aad6cbe2acd309f04ab94a8c5298d50eed981c673a937eb9948d056f3f83d52acc7fb0708f755dd77064d78d5f635a9ce359870de039b48ded37a98d65305b944b2e5a38222c88a322263adc022045feb61a9ed4b00ab1a88408bdcc8708374284
  | 8, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfe00fe0000000000fe00fe00f0f0f0f000000000f0f0f0f0cccc000000000000cccc0000aa00000000000000aa000000f000f00000000000f000f000eecc000000000000eecc0000cccccccc00000000ccccccccffffffff0000000000000000
  | 0, 1 => 0xff00ff0000000000ff00ffeeee000000000000eeee0000fa00fa0000000000fa00fa000f0f0f0f000000000f0f0f0fff00ff0000000000ff00ff00aaaa000000000000aaaa00003333ffff000000003333ffffffff000000000000ffff0000
  | 0, 2 => 0xfa00fa0000000000f000f0000000000000000000ffffffffaaa0aaa000000000aaa0aaa0cccccccc00000000cc00cc00aaaaaaaa00000000aaaaaaaaff00ff000000000000000000aa00aa0000000000aa00aa00333333330000000033333333
  | 0, 3 => 0xff00000000000000ff000000faf0faf000000000faf0faf0ff00ff0000000000cc00cc00cccccccc0000000000000000cc00cc0000000000cc00cc00ffccffcc00000000000000001111ffff000000001111ffffffff000000000000ff000000
  | 0, 4 => 0xfafafafa00000000aaaaaaaaffffff000000000000000000ff00f00000000000ff00f000fa00f00000000000fa00f000aaaaa0a000000000aaaaa0a0fefefefe0000000000000000ee00ee0000000000ee00ee00eecceecc00000000eecceecc
  | 0, 5 => 0xffffffff00000000ff00ff00fafaaaaa00000000fafaaaaacccc888800000000cccc8888eeeeeeee0000000000000000050505050000000005050505eeeeeeee00000000eeeeeeee0000ffff000000000000fffffafafafa00000000fafafafa
  | 0, 6 => 0x550055000000000055005500f0fff0ff00000000f0fff0ff555555550000000055555555333300000000000033330000aaaaaaaa0000000000000000ffff000000000000f0f00000faaafaaa00000000faaafaaaf0f0f0f000000000c0c0c0c0
  | 0, 7 => 0xffccffcc00000000ffccffcceeeeaaaa00000000eeeeaaaa222222220000000022222222f0f0f0f000000000f000f000fffff0f000000000fffff0f0f0f0000000000000f0f00000ffffffff00000000f0f0f0f0f0f0f0f00000000000000000
  | 0, 8 => 0xc0c0c0c000000000c0c0c0c0aaaaaaaa00000000ffffffffccccc0c000000000ccccc0c0ff00ff0000000000f000f000ffffff0000000000ffffff00fefefefe00000000fefefefefafafafa00000000f0f0f0f0aaffaaff00000000aaffaaff
  | 0, 9 => 0xffffaaaa00000000ffffaaaa555555550000000000000000eaeaeaea00000000eaeaeaeaf0f0f0f000000000f0f00000fff0fff000000000fff0fff0f0f0f00000000000f0f0f000fffff0f00000000000000000fcfcfcfc00000000fcfcfcfc
  | 0, 10 => 0xffffffff00000000aaaaaaaaffffcccc00000000ffffccccffffffff00000000ffff0000ffffffff00000000cccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x614200406080804
  | 5, 0, 0 => 0x1018d9334a2c30132014c06024c92880c5c0805160c28a00a585860a294403025402880c509925100c89000a2c30e0a014305143c02881a182805163808c00a2068118014586142402880e180805
  | 5, 0, 1 => 0x7c30126994403024cd2881a1808054a1829300a21206020145860a8c028816180a25100d08100a20181080144034004029f061498052c2068602a20f030201430e023c02880c7499c5
  | 6, 0, 0 => 0x20581604c030010bc3012649801610180931ec0040b5c180806002c32a1c040300161808a52018008161969300c0040b0c0402c6002c30526a40300102c3015601800b0ca80a900c0040b50188006002018126009300102c3014e018008161889000c005980c049806
  | 6, 0, 1 => 0x205a80c1403002c20583024d80086c0498f00c0040602d4780600205860a440300102c31368018008161829300c0040b0ca80806002058620019b00107c1812601800816a008c00c0058602145006002c332024c0300102d88602018008160488c00c0040b024c6006
  | 6, 0, 2 => 0x2058642040300102c30500cd8008163430100c0040b0c80080600205867c140300102c3107a018006024c7a900c0040b78049806002058302d40300102cf060201800816180934cc0040b2640600600ec5ba024c03002c2058602d5800816e409370c0040b0c05b806
  | 6, 0, 3 => 0x205860a280300101a20126018016102c30122c00b0816180936010cf86024c0300002c30514014008161950500c0040b8418080600205c10c04030010180931e018008161498c00c20303024c01270020301803c030010fc1812601800b06049a900c004250c049806
  | 6, 0, 4 => 0x2d40602a40300102e501260180081619a9000c00586024548060020093183c0300102c31312018016102c30166c0040b0c049c9600205c88e4c03002c20586264180080c0478066c0040b6c0498060118b0816180b00102c345260180080c4c80f00c00b0816a03016
  | 6, 0, 5 => 0x23081618080600205830a4c0300102c30101398008161a68100c0040b0c06000600205cc024c0300112c18126018000103430100a0040d0c049806
  | 7, 0, 0 => 0xa220586024c038010180931e01840b901809300e20586a0049807102c33a024c03bb102c3012601c008161808a00c20586031c980700205860a4c0300102c32a0201840b0ca809300e0040b024c60069e20586024c0388167c3012601c008161808066c20586024c7807
  | 7, 0, 1 => 0x43102c3012601c40b0c0498024e0040b0c049806102c3012600e38816180852601cb08161809300e20586034c9807002058602d40352102c3012601c40b0c0498c00e00b0816180936
  | 8, 0, 0 => 0x40b0c049806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f007fc0fc7801f9e0f3f00000007bf00000001990000000007800fc0000019ffc0003c7987bff3fffffe00000
  | 0, 1 => 0x1fc07f803f006600019ffc00033007e40ff87fe061f0c0e03f807fc0fc66000199c80fffffff840ffff0001fffc0
  | 0, 2 => 0x33007800fc000001fffff1833646670c800f1e61e03c19b3656672cb80fe00000000033006640cbff0e19e1003
  | 0, 3 => 0xe000007fc00078cdf9f9f3fe03f800780f000f1e600000003c000780f380ffe600000e67fff9800ffff0001ff000
  | 0, 4 => 0x1fb37f6672cbfffe0000000e000007fc0fc000001f903f1980646672c87efdfe00000003f0067c0f800fde79fffe
  | 0, 5 => 0xffffffffc0fc7ecd95f9fb200306107bfc066fdf600000e04c8081810066fdf79fffe003fff8000fc7ecdfdf9fbf
  | 0, 6 => 0xe00c801980347f01ffe0fffe64c9a998d37ff0001e100019b365000003ff0001e0f0019b3657e72fc7801f800f3c
  | 0, 7 => 0xe03ff9fffffc66cd959fff21983046040087801f9e003fffc07e7ffffc780001e0f00fffffff83cfc7801f800000
  | 0, 8 => 0x78003cf066cd95fffff00007807bff380fe01e003fffff807ffffc7efdfffffff1fb37f783cfc7fcdff99ff2
  | 0, 9 => 0xfff3657fffcb99326a0000019b37d667ef87801f9e0f00fe3ffe7ffcfc780001e0f3fffc07e00000078f1fffefff
  | 0, 10 => 0xffffffe672cbfff1e7ffffcffffffffff03fffffe1effc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf53fae7fd4fe7857f9eaf3f4ae851afbf50c48801994109415ae7a94fdefa947bffd44afc79afbff3ffffff55aeb
  | 0, 1 => 0xac051802b01efa947bffd4b537ae7ed4fd87a806150c0f53fae7fd4fce6890599c90b517ae5040afffa947fffd4
  | 0, 2 => 0xb537ae7ed4fc000000aa5143933646670c92bf1e6beffc39b3656672cbd4feb95502b3133246650cad40e1941003
  | 0, 3 => 0xf52a007fd452fcdff9fbf3ff53fae7fd4fd2bf1e614ae8403c282f94f3ffffff55aeb8415ae1000afffa947fffd4
  | 0, 4 => 0xbfb7ff767aefffffff55aebf53fae7fd4fed4deb9fb53f39b3656672cbffffff55aeb713f2c6fd4f9effdf7bfffe
  | 0, 5 => 0xfffffffffffefecdd5fbfb64af871afbfd1effdf715aea404800810101effdf7bfffe0015ae0000aefedffdfbfbf
  | 0, 6 => 0xc40c8a1984367b57ffeafffc64c9a998d36d408014100039b36544628bffa947fffd4bdb7ef7ef6fe7857f9eaf3f
  | 0, 7 => 0xfffffffffffdefedd7bfff631030440400a7857f9eaf3ffffffffffffe780141eaf14fffffffffffe7857f940a2b
  | 0, 8 => 0xa14782abcf0e6cd95bbdb64afc79afbff3d4feb9ff53ffffffffffffffffffffffffbfb7ff7efefcefcdd799ef2
  | 0, 9 => 0xfffb75ffffdb19326a442493bb77d6efefa7857f9eaf3fff3ffe7ffcfe7857f9eaf3fffffffd56baf7bf7fffefff
  | 0, 10 => 0xfffffff77beffff9e7ffffcfffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 84 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 84 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 84 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 84 then wireAt i else 0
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
  | 5 => 5
  | 6 => 19
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdf7dad388170ec5e72161df318ce7d4509435a3f
  | 6, 0 => 0xfbb499c7eab5c8bbdc0183aa9e86f757981c673a901bf6447b23253e73da725162d7ce065fd5ebf55a855e08525fead3482f42f83ebae16537a98d652db9b9b413f27ec20974d91a08bdcc87
  | 7, 0 => 0x91cea01a681b1772315bc64502700567
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x84100c0100841008410084100
  | 6, 0 => 0xc0100000000000000000000000000000000000000000000000000000000000000
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 31 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 31 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 89 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 89 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 27 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 27 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 9 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 9 := S_95.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(17, 49), (18, 82), (19, 51), (19, 83), (25, 57), (25, 89), (26, 90), (27, 59), (27, 91), (32, 96), (33, 49), (33, 97), (34, 98), (35, 51), (35, 99), (40, 104), (41, 57), (41, 105), (42, 106), (43, 59), (43, 107), (48, 49), (48, 112), (50, 51), (50, 114), (56, 57), (56, 120), (58, 59), (58, 122), (64, 96), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (80, 82), (80, 112), (81, 83), (81, 89), (81, 113), (88, 89), (88, 90), (88, 120)]
def r1sG : List Nat := [17, 18, 19, 19, 25, 25, 26, 27, 27, 32, 33, 33, 34, 35, 35, 40, 41, 41, 42, 43, 43, 48, 48, 50, 50, 56, 56, 58, 58, 64, 65, 66, 66, 67, 67, 72, 73, 73, 74, 74, 75, 75, 80, 80, 81, 81, 81, 88, 88, 88]
def r2sG : List Nat := [49, 82, 51, 83, 57, 89, 90, 59, 91, 96, 49, 97, 98, 51, 99, 104, 57, 105, 106, 59, 107, 49, 112, 51, 114, 57, 120, 59, 122, 96, 97, 82, 98, 83, 99, 104, 89, 105, 90, 106, 91, 107, 82, 112, 83, 89, 113, 89, 90, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [82648514048352, 63889120780337, 96873965826393, 89246389133361, 80440898835040, 73818061748576, 82580060856402]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa3d899df
  | 6, 0 => 0xe8ecd955d717d1f4cd1a0691b25c85777dacd9be569c0c2d5213c5d1
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0ff0f0f0f0f000f000f0f0f0f0f000f00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a000a000a0a0a0a0a000a00f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0000000000000000f0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0fa0a00000a0a00000a0a00000a0a00005050505050505050505050505050505f000f000f000f000f000f000f000f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0xd438506c4382564825b064382a06438290638257066432506
  | 7, 0, 0 => 0x4382506
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff800007ff83f81ffffff01ccd9006db6f400001ffffe00ff0007f8007fc03c7999c71ce00cc0006db6c3ffffe0000000
  | 0, 1 => 0xf1e7fffff3800001fffffff00fff807ff8007000000001bde3326ff92490b83f81e1f81f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d54a000005abebfd7ffffff53ccd92aedb6f64aad7ffffe95ff54a7fa497fd17c7999c71ce38cd12aedb6d7fffff556db6a
  | 0, 1 => 0xd7fbfffffff7c00000aa9249500ab5805b6800f1120aa925bdc3326d512490ba3f81e1f81f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x92d30b51
  | 6, 0 => 0xc71ce7d4a8c1c4c761bdb26360d528e8599af9dd4f0f0f5c41e4e9c03ec86bce20203355
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x80100
  | 6, 0 => 0x100001000010000100000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030303030303030303030303030, 72, 76)] (by decide +kernel) (by decide +kernel) low_121

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55555555000000005555555500000000, 64, 96)] (by decide +kernel) (by decide +kernel) low_94

namespace S_127
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (17, 49), (18, 82), (19, 51), (19, 83), (21, 53), (22, 30), (22, 86), (23, 31), (23, 55), (23, 87), (25, 57), (25, 89), (26, 30), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 92), (29, 31), (29, 61), (29, 93), (32, 96), (33, 49), (33, 97), (34, 98), (35, 51), (35, 99), (36, 100), (37, 53), (37, 101), (38, 102), (39, 55), (39, 103), (40, 104), (41, 57), (41, 105), (42, 106), (43, 59), (43, 107), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 49), (48, 112), (50, 51), (50, 114), (52, 53), (52, 116), (54, 55), (54, 62), (54, 118), (56, 57), (56, 120), (58, 59), (58, 62), (58, 122), (60, 61), (60, 62), (60, 124), (64, 96), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (68, 76), (68, 100), (69, 77), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 76), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 82), (80, 112), (81, 83), (81, 89), (81, 113), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (88, 89), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 13, 14, 14, 15, 15, 17, 18, 19, 19, 21, 22, 22, 23, 23, 23, 25, 25, 26, 26, 27, 27, 27, 28, 28, 29, 29, 29, 32, 33, 33, 34, 35, 35, 36, 37, 37, 38, 39, 39, 40, 41, 41, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 48, 50, 50, 52, 52, 54, 54, 54, 56, 56, 58, 58, 58, 60, 60, 60, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 80, 80, 81, 81, 81, 84, 84, 84, 85, 85, 85, 88, 88, 88, 88]
def r2sG : List Nat := [76, 77, 30, 78, 31, 79, 49, 82, 51, 83, 53, 30, 86, 31, 55, 87, 57, 89, 30, 90, 31, 59, 91, 30, 92, 31, 61, 93, 96, 49, 97, 98, 51, 99, 100, 53, 101, 102, 55, 103, 104, 57, 105, 106, 59, 107, 108, 61, 109, 62, 110, 63, 111, 49, 112, 51, 114, 53, 116, 55, 62, 118, 57, 120, 59, 62, 122, 61, 62, 124, 96, 97, 82, 98, 83, 99, 76, 100, 77, 101, 78, 86, 102, 79, 87, 103, 76, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107, 82, 112, 83, 89, 113, 86, 92, 116, 87, 93, 117, 89, 90, 92, 120]
def mpG : Nat := 0xffffffffffffffffffffffffffff
def pool6G : List Nat := [78233220559200, 59473894404145, 93557761133650, 29889941097502, 78268096995405, 31986052910110, 80440831989344, 29889941168433, 49603774927409, 82665690518092, 93574840341081, 73817994442080, 93627188666417, 82648545709152, 93691898847281, 77198533943378, 92617066099552, 81613360149856, 47396160955441, 93583430275660, 77163770368844]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 60
  | 7 => 529
  | 8 => 462
  | 9 => 39
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xff57df3bfed3f6a6f6dc4931f5d78a13f29c8539f08e08f9ede4d075ec2d096de87d227be704dad0cdc0b020c995695ec4500553c001035db96108cfb3cfce44b1c02771b1a7c703a858544ba7f8547ea6af55eba296240f9e731fde9e6bacfe9a4de64990ee38c18b72df2389134ef088412aec820cdccf789afcba76db589372d70444727b8fd26da3e08968e3c37e64642ada5898ba93531e286451d9a7c14d21f2fd4ad4c2d24776b153473343903db8981a3c140ca7396569a03768ac973701c37135a915c73377c0b931b11639316da87630d6b87e2c2dda752a170c89130cf0cc06c5cab803eb20ac03aa6b8f
  | 7, 0 => 0x2037593c1f53c7001f384a711ee4a5a61e4bb9171d1043301caf01861c5b2ca51baa94c31b591b101a35a33b1935201218f7261517f3691517942e8116e688bb165ad6cc15c96317158ea45c14f126251455064214351d6613cca60e13c0d078122b43041217d218119117b40f0a59680ece68190eaf14a30e6fa2b50e150fb00d903e330ca660d80c451f2e0c3bfefa0b4e86960a9c659f0a52c2c80a35e04f0a0e188609d4292b08ff05a508b20ca80891d3ec0800c97f07f001d107dca6b80702ce9706e6a5af0679547205b0d54a05382aab0392df6f037b8987037143a70356ee20034829b801ed0a5801c1d4af01b41d4201adefc000eb1ce200c27d4b
  | 7, 1 => 0x3f0028873ed3e4373e5784fc3e43a00d3d306db33cabcc2d3c6e50853b8dcaae3af7f12a39900e233833d25938095fd83734ec3335fff72035d2ac5934fde58b34b1ebf2348bc674347febe23416267d3315346132bdc416327d376f3254bfcc31bf4deb30ea050630c187482fa77c282f9746aa2f3605002f2ce4cc2e1788322df7d7e62cf1b2a32c4f33532c46766c2b895bc02b6264c42abb391d2aacedf72a23f4e02942d9d1293a71f928fb3b442899f5ac2891e9e22875e74f2738bc49268b5817267a268c2647d3f2251f172e24fb646024b2ba81249ed59224940333244f18fe23f78d4323daaaca23ba3a992277646121fd9975216f511920a79912
  | 7, 2 => 0x5ea905645e6eae5b5e0501665cc5affb5c6f7e7f5bf685265bc1c96e5b5bdba75ae63bb05a5679105a25d2055795859a577cac46571c0e9657105f8757070c4f567f2d785660e576564b795255a24069556ef3b354c5c3a15482070e5462dc1653da855c533f520a5205269551a930b2517d032a514ae5234dcfdff64d9dd3c94d9b1f0e4d5727714cbfb1264cafc42b4c37c6724ba1a81c4b6418664b4903c74a80849f4a77870c4a07da004991c11b493c112548eba98648e36a4a48d1af47484b38dc4784e905472c79c2472ba342470492d146ec3db944c5664a44b8bfaf446036eb43161321425cbab840f0e39e409b4a5c4080d4373fec9e6d3f29a900
  | 7, 3 => 0x7f9565377e1cc0b37d6c15fc7d475ee27d2b15527c049b887bce67de7b4e07a07acfa6757a665f6379f31e1879cd94e0795538f8785591a877cd98d3776d562d775bb9297747599876f2570576497d3375a999bc751052f07347d38f72962d19722e46e571f1dd7f713c407e70ec57cc70abd6ca708c04e0706e7105705a60a2703d20ac7001187e6fccf5116e93a4626e6c0d696c1d2efc6b12ba756af397156ac05b686a5d6d8d6a1c891469e6285469d17f0b6963b28868f996fa68c73c9868afb55267be211367690736675cdf6967429e446606f8f36577486764e7d4c56308b0bc620cbce16200f11861c4648d610723526038e4185f8fb3395f02e425
  | 7, 4 => 0x9e0b91d79dede79d9d8adec59d56dcac9d1992669cc42ee09cc06a8a9c5450049b7673659b53d81d9a53094c9a4de6499a383f6a99eba472999572f6993a630598d1428797b68f5e979656a296ec295d961a9478957576769334d6a1926ace639113a2ba9033c7bb8ff1716e8fdbb7558f4736618f212ce38f0e14ce8ed7b53c8eb24bdd8e765a8e8e0bc07a8da15e9c8d44168d8d32f1478cafb00e8c5688328c54985a8c0fcc978ac96ee18a4cadd08a1f818a89517772893ffff38822531b880cee8687ef607b875cc5a7872c744a8676cf718550838c84bc4dc284b54a5f84219e8283c1538f8327345183134f6282649a2081e2ca168159c9f07fabc36e
  | 7, 5 => 0xb87582eab7f16464b6a0808bb678c9cab63d3effb5f12616b5a174f8b57b861fb56e394bb55bb435b4dc7c21b3dd09e5b3269d65b2df2d80b2050e1db17be717b0b93c27b091e1dab03607c1afa095e0af95b2a8af7d8e39af5c0aa0af476e04ae1cc239adc0bf04ace75973ac9d4b7eac5197deac124d99abb50135aae116caaacc2962aa1d5a1ca9c19100a92d13a9a8b2df49a8aa1022a830697da7158c16a6a46309a6572f44a5f962d5a5d35ca7a5b70c88a5a8c2cda4e76e44a4d3afe8a4cde5cda45b35b2a378b4b9a2d4b0bba2d128c4a2afe7d0a2754b28a243637da1d567b1a1d49452a1af4b509f73db939f059b0d9ef5815a9e5a14da9e176ecb
  | 7, 6 => 0xdbbbd8b2da4d867dda208f12d9ec8cf9d90c5cb6d8b84927d7b888aed79fc674d74fbb92d7244ef1d71006a7d6aa6eaed682427ad654ba97d63ff00fd4c61c2dd39c51fed275bea4d202a09cd1bba3cbd1b12bfdd0f9b3c2d0cd38b1cf007eb0cefcf6b9ce638dd7cdd1fc9cccf20270cc9c318dcb5a5184cb214f4fca4f05fac945605bc9234adcc91b24fdc8ec387fc8c44279c8a27a5ec89102e4c813aa97c77d6521c6e41e55c6b2796bc67ed741c58af705c56630fac47b72c3c45af3f8c3e25d53c2c02331c0f75b16c0b3ed53c07bc497c057779fc047c27ebfee87bcbf4c849dbf2e94b3bcdc24c8bace1b3bba8f6dd0ba286b0cb94cd0e8b89a4bd5
  | 7, 7 => 0xf86e9ce7f868353ef860be5ef84907b6f7aedcd5f6be1b59f47bcb1df3a93316f2f19ae5f22a66b7f0af8180efeb3a30ef7bc3b0ee4b3756eda63b9ded853575ed828e9eed7f06a7ed4a3ecaed22a832ec1a55b1ec0c0acfebcdba36eb936030ea86bbdde9a35f3de87d227be7c77049e776c717e76e486de761dcf6e744fa7de6c04563e65905a8e5d3c32de500e72fe44dda14e411e8c5e3e840e8e3bb37c8e353a926e329c42fe29b2344e2690cf4e2646d41e2443485e243d4c0e1843e2ce13de105e0f8803fe0e9f8b1e0877466e01c9ac7defaa3cade1a2c0ddde397fcddd6be4adda7b50cdd749ccbdd455094dd1950dedd0b76a4dc420a23dbef145f
  | 7, 8 => 0xffcfb59fff8ace07ff873e38ff3887e2ff0e5f39fde618fefd9c6aa0fd8d0b63fd3d5f87fc6db308fc5b0708fc29c4fafb9fd784fb763187fb0291e7f96a46d3f8b10098
  | 8, 0 => 0x21b1134020d53b2f20d44a15209f67771f7a0c981f598dcd1d6cc1251cf51ab41cca14431c4f9d401bfa5e071b7a5e6c1b5611741afe2ed51a8a871e1a64ce4919cec221191da05118d249fc188644d0182316f1164f3e2815c9f8f413b9b29913a6229013741cbf13172ba712d340b4127e084312034bf411aa665d1134d98b10cf47f70fc3b1df0f0eb80d0dcb36fc0dc84fe20d3268a60c773f860c61d3620c5d09e50c3965cf0b907baf0a944c7d0a7c280e0a7b81a90a6e173a0a39349c0959750708f35af2085d45d507c4f17b078c2302074f5184072f7f9a069910f8068a02260674480d030b9f2e02c61e3b021425eb01dbcf0800ddf2a300cfb35b
  | 8, 1 => 0x426ce24241bedf3841579f7d404bf199403c12c63f565a033f4c73e93ed3e4373eb9d19d3ea9d6383e8e344a3e70b6583e050c1e3c9cdd8f3c5a87423bef7fd43b860e3b3b772aa23ac240543ab903833918c5e238b598033878e26b379bce513758d8c13740a3f83665029135a915c7351f28e735099d5034fd8f943415ef49340a2dc333fa8a6f3380ffa7326090e2321af59831f62cad31e4c1ee31a90883316461b02e8161812e4d59812dc2dfc42d9c2f0a2d8fa4172d85324f2d5db3a82c07c3d52b7606152b61d0852adb030f2a4383fa299e18fb28e43b1e28d33cda27b71d74277001772629e4ba258b089325050bbd23d66c0123d4433c224ab559
  | 8, 2 => 0x65386bc563edca6b632cf89862fdb3836256236e623d59bb61c4ca0961aab76f611f4c955fe8db155f8fb3395ed814615e9179445e76f40d5e6fdd7c5e46c38d5e10b92b5d2be6265d2251fb5cf92bd15c09abb45bc117205a85d80d5a718fc25a659f515a3189ca598a10785843cc145759a0dd555817c955229a35551bf51d54e7127f547a381d53af9a6d53a138d5536d36bc5287781551e8ca485146eedb4fb656414f3dc68f4f23b3f54f18fda44ee79c974ea4dd984c197ce34beff0934b8bd0864a80849f4982a83a48812873485d335648262bfc47aa86504729fcca467d24f3465f8381460f732745f2116544cc331244a1f9124464ac9d429c681a
  | 8, 3 => 0x81825f1680f8674380bf2f298065600a8059a2527f3218677eb1fcf27e439ce07e29b6107e1a41d17dbe67387cd1c3137cc8d37b7c64df8a7c5139427be224367be06ce07ba151157b71e4607b6994847b4f81ea7b34b1e67b0410d47a915ed17a72d5957a5260d57a4a86af79eed83c790c87ae789c2ad6781bbe887656ba3b75ae762f75a33844756a51b37546e97a744b2fc67433b9e773d6544572f0848b716e180b70c409cc709007b36fefbffa6efb5b9c6db8b9526db13d6a6ccba2d86c3fb0cc6c2af9786bc50eb06ba28d866aad1ab56a08f33d69a020e968cac95767c38335670c27f966a83bea66a00faf6684927765ac0cb865a3f96a658d4dec
  | 8, 4 => 0xa8249728a7d6ccb2a69ea38aa5979a20a3bc95ada2dc573ea2856c09a1227608a0cdf1f59fb759849e937c8b9e3da5289d99e6009d5b548d9d4346a79cc887c49c702a6a9c5450049bdba5659b2729919a64342499f3538199eba47299d191d89980045f9856c76d976cea5a96bfd52d969dce769535e3b29510fdda9430861d93ef512a936e5d7d92e0a5cc92b76c1d9258643392271bc392251e76913ca0a890bdf7528f7e85b78f0439188d6196138cf9d90f8cf5db518bf9ac1f8b44b64e8abc432d8a4cadd08a31c075891d8b7389162207887fc317873abcfc869920c3863e8dca8533b15684a4eb0984833e2e8379858d82fcaaae82bdd06b82912c53
  | 8, 5 => 0xcd94c6eecd75390ecd2c68a3cca371dacba16045cb078035cacc134fcaada87dcaa8a944ca6f605dca247a61c749d4ecc6ff1725c5abd254c520b378c4fea445c401c7bcc35c2706c31a71ffc267a10bc25b793ec2054b3fc1c961a3c1a17268c0b1d38bc05ae385c01f313fbe91cc00be3cff8dbdadf2e6bd0b56b6bceb6dddbc61b383bc1bf5eebbe65413bb377dedbad4500eba9b07fdba7e2584ba5dd02cb9c254c7b9a9397fb8a6039ab7f3667ab74b13ccb6e81122b6d8d75bb54ee1f2b5416367b2eae545b2716118b1b9b89cafe6373aafb0ccd5ad3efc7bac857047ac0707d9ac040c56ac03c689aba938e9ab623f55aaf8f363a87d0737a854886d
  | 8, 6 => 0xf5d284e5f54c801ef50052a3f4a87c20f2d2750bf284aa95f2721ab8f1551f9cf0fa02bdf0ca0198f0c94cbff09436ceef602a22ef463ff4ee43f5cfed4cb68ced046030eb9a0147eb6e52dfeb693e5beada512ae9b0e5b2e955a311e8a34a82e7ee5fdde7a23e5ee7484ecae548998ee43e99c8e42de242e3db6be9e2699555e2079320e11b01c6dffc3c88dff6d8e6dfdf8bdfdfdbee33df995cf2df7e4a35df752a01de2863bfdd2676c2db22e5a3db1f1e4fd980a4dad909a4cbd8bf007fd76b586dd7244ef1d6901927d56a2110d513ef94d4faffb6d4e71ac7d4289873d4029aa7d3261dd9d303e22ad2ef6187d2e7ae7fcfe18f39cdd866edcdaa8891
  | 8, 7 => 0xffdd1f43ff59cf87fe02d276fde618fefdae81a5fd22c8dffbb7c077fb443382fa0434e2f889789af886cad6f7cd2e3af6b1a46cf65271f2
  | 9, 0 => 0xf4ea3e47ebbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1be137c31b777c4cfb398956eb2f317faaa179779a31aba40a11191f490a7af9c904481bd8e70a8f485e9baae6aa615615c4f4d0e586cdc5d4d8b8bdc4328eb013f2081f13d421e44343d60ba31caa44b2efa42272a92cbe415d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaa0000aaaa0000aaaa0000aaaa00003333ffff3333ffff3333ffff3333ffff
  | 0, 1 => 0xff00ff00ff00ff000000000000000000cccc8888cccc8888cccc8888cccc8888f000f000f000f000f000f000f000f0005555ffff5555ffff5555ffff5555ffffff00ff00ff00ff00f000f000f000f000cccc0000cccc0000cccc0000cccc0000ffff0000ffff0000ffff0000ffff0000cc33cc33cc33cc33cc33cc33cc33cc33
  | 0, 2 => 0xffcc0000ffcc0000ffcc0000ffcc00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0feeee0000eeee0000eeee0000eeee00008888888888888888888888888888888800ff00ff00ff00ff00ff00ff00ff00ffccccccccccccccccccccccccccccccccaa55aa55aa55aa55aa55aa55aa55aa55ffffffffffffffffff00ff00ff00ff00
  | 0, 3 => 0xf000f000f000f000f000f000f000f00aa00aa00aa00aa00aaaaaaaaaaaaaaaafa00f000fa00f000fa00f000fa00f000f0fff0fff0fff0fff0fff0fff0fff0ff33337777333377773333777733337777f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffff00000000ffff0000ffff
  | 0, 4 => 0x55557777555577775555777755557777aaaaaaaaaaaaaaaa5555555555555555ff000000ff000000ff000000ff000000ff00ff00ff00ff00cc000000cc000000cccc3333cccc3333cccc3333cccc3333f0f0f000f0f0f000f0f0f000f0f0f000cccc0000cccc0000cc000000cc000000aaaa8888aaaa8888aaaa8888aaaa8888
  | 0, 5 => 0xff0000ffff0000ffff0000ffff0000fff0a0f000f0a0f000f0a0f000f0a0f00099999999999999999999999999999999ff00ff00ff00ff0000ff00ff00ff00ffcccccccccccccccc3333333333333333ff00ff00ff00ff00cc00cc00cc00cc00ff00f000ff00f000ff00f000ff00f0001111ffff1111ffff1111ffff1111ffff
  | 0, 6 => 0x33330000333300003333000033330000ffffffffffffffffccccccccccccccccff00ff00ff00ff00ff000000ff000000aaaa5555aaaa5555aaaa5555aaaa5555cccccccccccccccc88888888888888880000ffff0000ffffffff0000ffff0000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0fa00fa00fa00fa00fa00fa00fa00fa00
  | 0, 7 => 0xccccffccccccffccccccffccccccffcc33333333333333333333333333333333ffffffff00000000ffffffff0000fffff0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0aaaaffffaaaaffffaaaaffffaaaafffff0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa0000ffff0000ffff0000ffff0000ffff
  | 0, 8 => 0xffaaffaaffaaffaaffaaffaaffaaffaacccccc00cccccc00cccccc00cccccc00ccccccccccccccccc0c0c0c0c0c0c0c0aa00aa00aa00aa00aa00aa00aa00aa0055555555555555555555555555555555ffffffffffffffffffff0000ffff0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffff0000ffff00000000000000000000
  | 0, 9 => 0xff00ff0fff00ff0fff00ff0fff00ff0fffffffffffffffffaaaaaaaaaaaaaaaa0000cccc0000cccc0000cccc0000ccccaaaaffaaaaaaffaaaaaaffaaaaaaffaaffccffccffccffccffccffccffccffccccccffffccccffffccccffffccccffff0033003300330033003300330033003300ff000000ff000000ff000000ff0000
  | 0, 10 => 0x55554444555544445555444455554444cc00cc00cc00cc00cc00cc00cc00cc00ff00ffffff00ffffff00ffffff00fffffffff0f0fffff0f0fffff0f0fffff0f0cccccccccccccccccc00cc00cc00cc00aaffaaffaaffaaffaaaaaaaaaaaaaaaaffffffff00000000ffffffff55555555ffffaaaaffffaaaaffffaaaaffffaaaa
  | 0, 11 => 0xf0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaa33333030333330303333303033333030aa88aa88aa88aa88aa88aa88aa88aa88ccccc0c0ccccc0c0ccccc0c0ccccc0c055550000555500005555000055550000aaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 0, 12 => 0x5555000055550000555500005555aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaaaaaaaaaaaaa0000000000000000000000000000000000ff00ff00ff00ff33333333333333333030303030303030fafafafafafafafafafafafafafafafa11111111111111111111111111111111f0fff0fff0fff0fff0f0f0f0f0f0f0f0
  | 0, 13 => 0xffffffffffffffffcccc0000cccc0000cccceeeecccceeeecccceeeecccceeeeeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa00ff00f000ff00f000ff00f000ff00f0ccccccccccccccccccccffffccccfffff0faf0faf0faf0faf0faf0faf0faf0faffccffccffccffcccccccccccccccccceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 0, 14 => 0xcccccccccccccccccccc0000cccc000000003333000033330000333300003333ccccffffccccffffccccccccccccccccffff1111ffff1111ffff1111ffff1111f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f300000000000000005555555555555555cccccfcfcccccfcfcccccfcfcccccfcfffccffccffccffcc0000000000000000
  | 0, 15 => 0xeeeecccceeeecccceeeecccceeeeccccff00ff00ff00ff00fffffffffffffffffafaf0f0fafaf0f0fafaf0f0fafaf0f0eeee0000eeee0000aaaa0000aaaa0000aaaaafafaaaaafafaaaaafafaaaaafaf33333300333333003333330033333300ffee0000ffee0000ffee0000ffee0000eeeecccceeeeccccaaaa0000aaaa0000
  | 1, 0 => 0xccccccccccccccccccffccffccffccff0000ff000000ff000000ff000000ff00ffffff00ffffff00ffffff00ffffff000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0affffccccffffccccffffccccffffcccceeeeeeeeeeeeeeee000000000000000000000000000000003333333333333333cccccccccccccccc0000000000000000
  | 1, 1 => 0xffccff00ffccff00ffccff00ffccff00aaaaaaffaaaaaaffaaaaaaffaaaaaaff111111111111111155555555555555550f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f0000fa00fa00fa00fa00fa00fa00fa00faaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff
  | 1, 2 => 0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ff00ff00ff00ff00ff33ff33ff33ff33ffaa0000ffaa0000ffaa0000ffaa0000333333333333333333003300330033003333222233332222333322223333222233333333333333333333000033330000
  | 1, 3 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0caaaaffffaaaaffffaaaaaaaaaaaaaaaaffff0000ffff0000eeee0000eeee0000ffff0000ffff0000ffaa0000ffaa0000f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffafafafafafafafa0000000000000000
  | 1, 4 => 0xccccddddccccddddccccddddccccddddffaaff00ffaaff00ffaaff00ffaaff00000000ff000000ff000000ff000000ffeecceecceecceecceecceecceecceecc0000aaaa0000aaaa0000aaaa0000aaaa00aa00aa00aa00aa00aa00aa00aa00aa0000eeee0000eeee0000eeee0000eeee0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c
  | 1, 5 => 0xffffffffffffffffaaaa0000aaaa0000fafa0000fafa0000fafa0000fafa0000fefe0000fefe0000fefe0000fefe00000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccccfcfcfcfcfcfcfcfaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeffff0000ffff0000cccc0000cccc0000
  | 1, 6 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffff00ff00ff00ff00ff00cc00cc00cc00cccccc0000cccc0000ccccccccccccccccf000f0f0f000f0f0f000f0f0f000f0f00000ffff0000ffffffffffffffffffff00ff00ff00ff00ff00ff000000ff0000ffccccccffccccccffccccccffccccccff00ff00ff00ff00ff0fff0fff0fff0f
  | 1, 7 => 0xffff0000fffffff0fff0fff0fff0fff0fff0fff0fff000ff00ff00ff00ff0000000000000000f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcfffffffffffffffff0f0f0f0f0f0f0f0ccccccccccccccccffffffffffffffff0000000000000000cccccccccccccccc55555050555550505555505055555050
  | 1, 8 => 0x55555555555555555555000055550000f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f555555500555555005555550055555500aaaa0000aaaa0000aaaaaaaaaaaaaaaa00550055005500550055005500550055ffff0000ffff0000fafa0000fafa0000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000
  | 1, 9 => 0xffffaa00ffffaa00ffffaa00ffffaa00ff05ff05ff05ff05ff05ff05ff05ff05ffff0000ffff0000aaaa0000aaaa000000ff00ff00ff00ff00f000f000f000f0ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000f000f000f000f000f0f0f0f0f0f0f0f0aaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 1, 10 => 0xf0f0f0f0f0f0f0f0ffffffffffffffff55555555555555550000000000000000ffaaffaaffaaffaa0000000000000000f0f0fffff0f0fffff0f0fffff0f0ffffffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffcfffcfffcfffcfffcfffcfffcfffcffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 1, 11 => 0xffffccccffffcccc000000000000000000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0f44444444444444444444444444444444ffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccffffcccccccccccccccccccc
  | 1, 12 => 0xffffff00ffffff00ff00ff00ff00ff00ffffffffffffffffff000000ff00000005050505050505050505050505050505fefefefefefefefefefefefefefefefeffffccccffffccccffff0000ffff0000fffffffffffffffffafafafafafafafaffffaaaaffffaaaa0000000000000000ffeeffeeffeeffeeffeeffeeffeeffee
  | 1, 13 => 0xffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00fffffffffffffffffcfcfcfcfcfcfcfcffffff00ffffff000000000000000000ffffffffffffffffffaaffaaffaaffaa33333333333333330000000000000000fffffcfcfffffcfcfffffcfcfffffcfcff88ff88ff88ff88ff88ff88ff88ff88
  | 1, 14 => 0xfffffff0fffffff0fffffff0fffffff0ffaaffaaffaaffaaff00ff00ff00ff00ffffaaaaffffaaaaffff0000ffff0000ffffffffffffffffffccffccffccffccffffff00ffffff00ffff0000ffff000022222222222222222222222222222222eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffafafffffafafffffafafffffafa
  | 1, 15 => 0xffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafaf0f0f0f0f0f0f0f0ffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f0ffffffffffffffffaa00aa00aa00aa00ffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffffffffffffffffcc00cc00cc00cc00
  | 2, 0 => 0xeeeeeeeeeeeeeeeeccccccccccccccccfffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0000000000000000000cc00cc00cc00cc00cc00cc00cc00ccffaaffaaffaaffaaaaaaaaaaaaaaaaaa55005500550055005500550055005500fffffffffffffffffff0fff0fff0fff0
  | 2, 1 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffff00ffffff0033003300330033003300330033003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x200c04010d8198080205030260660200c340a00819808030c828020660200c0412038618080301028020660205c1a12008198080a0085826066020082a140981980809010482206602040040a0083d8080306838020660200c1a0a060198080205828020660202404080381980a040180802006
  | 6, 0, 1 => 0x28100602050818080205090020660200c0423038198080311028020660200c0421008198080205080260660200c14010f81980a04018081c016020241a120f0198081d0102802066020081c010981980a0401808140c60200c040c00019808030e0280206602810060a0085980a04018082a146
  | 6, 0, 2 => 0x200c5c0a0081980809018085a066020240412038b18080d0500426066020240602038ad80802050a8020660203414010303d80803070042c066020a4040a008198080301050500660200c040a138198081c05004260660200c04010001980803050302c06602024060209099808250682802066
  | 6, 0, 3 => 0x20d4040a008198080301048680660200c04151981980832018082407602810040a0084d808031882802066020080200098198083001028020660200c040a060198082f010480e06602810120d0907980a040183414016
  | 7, 0, 0 => 0x20244a0d038f80ce3d0480c041203819c0a040480c781203b814080901808243b70281012030901c3ee040180814010303dc0a040480c243a03b81006021c82802067020241a0a038181ee050200c0412008e1c080301048140c0338101203010284006702024060d038dc0ce04048a4040a03819c080901870240103381006021b02802067
  | 7, 0, 1 => 0x20241a12039200ce0404808142a03819c0842018081407203810124701028880670200c0446038e00ce040480c044500819c08090681c883e03381006071f0587006702108060d0901c80e0404870244309819c084201808244120381006020701c70067020400412038e01ee040185424070b019c0a040480c041206381006021f81c70067
  | 7, 0, 2 => 0x200c044a039340ce040186824071c019c080301048983803381096030102802067020240602218dc0ce04018082a0a00819c08030c8480e38033810120d0910c0c0f7020240602250040ce04048a4041221819c0809068480e4903381006020500426067020241a0a0384c0ce0404874041200819c0a040480c441203b81024070b04c70067
  | 7, 0, 3 => 0x2024aa0d0901c0ce042a00c040a00819c0809068488613033800080301028400660202406022990c0ce0404808242a21819c0842018082443203810121c038f8260670202404122904c0ce040480c1a431f019ca209018082407033810a003090042c0670200c0412070040ce040493c041203819c0803068280e0103381006020a8489c067
  | 7, 0, 4 => 0x202406122c0580ce040480c04122b819c08090681c7c0607b810124b068488606702024063c090040ce040480c04201f019c0809148080e3e033814080901834140770200c0412038a00ce05020241a1203911c0a04018480e161c38101203090043e0670212c0456038e00ce040480c243a00819c080901028861303381408091283424077
  | 7, 0, 5 => 0x202406020a1840ce040480c441200819c0809300480e13033810060209160700670202406120397c0ce5e02024060209175c08090101c6e13033810120301028b2067020240602039700ce040483424072d819c08090114c0e0607b814080901808241e70202406022d10c0ce0404808242009819c0809018342459033810061c0901c70067
  | 7, 0, 6 => 0x202404530384c0ce040480c040a27195c0803010480267033810120301028cc0670210804120384c80e040480c94070b019c08090180886000338101203068489c657020241a071f04c0ce04018088a071c019c0809010480e6407b81012030101cc606702024042a038f80ce042100c04071f101c080923808883e03381006620102802067
  | 7, 0, 7 => 0x2024045a0384c0ce040180814071c019c0a040480c0412103814080914808240770200c0412368e00ce0404808240736019c0847018081401033810060209104700670202406023581c0ce04049a8240709819c0809069a42407033810060234054280670281012030102886e050202438120384dc080901848821603381408090183424437
  | 7, 0, 8 => 0x200c243a038e00ce0502024060d038f9c080901808e2070338101230010280e067020240612060580ce0404808ac07031c1c0809018487616033810060237828020670202404431f04c0ce040480c1a0a00819c0803090042c3803381006023701c700670200814070084c0ce05020240602038ddc0a0404834240707b81012250684802067
  | 7, 0, 9 => 0x281012020501c26e040480c047720819c080301048183803381006020501cec0670200c0475038e00ce043a00c041203819c0a0404834240709b810063c0901c700670200c04121d8e00ce050202406022981dc08030901c3e380338101203398480e067028101202090a80ee040480c041239195c08090101c001303381408092380824447
  | 7, 0, 10 => 0x3f0140809068480ee050200c040a03805c08033e8081401033810120301048f8067020240602091ec0ce050202406022d01dc08090e048021303381012030101cf406702024040b2281c0ce040188824071c019c0879018082407033810060203804000670202404122c84c0ce0502024960d0901dc08090180824780338101203011647c067
  | 7, 0, 11 => 0x281012030101c00e040483424010303dc0a0404808244309b810122901048020670202452022d01c0ce040480c621221819c0809018080e81403810120209138266570202404123304c0ce04048d4040a03819c0a040480c04431f381012300104886067020240602270f8cae0401808fe0a03819c08091a80824410338101203011987c067
  | 7, 0, 12 => 0x2024061203a100ce0404808242a00819c0850018081c010338108403010480240702810120301048b2e040480c1a011f019c0825068480e38033811060301028860670200c1a4a038e00ce050200c040a00819c080901808244e4138101202058280e0670202406023b90c0ce000200c1a0a00819808030105424070338101203010046e067
  | 7, 0, 13 => 0x2024061203a2c0ce0404808240745019c0809258342401033810120301049120670202406024401c0ce0404808140109819c0809018090e070338101203010d886807020246a020910c0ce042a808240743019c0809180080e3e033810120d0900426067022144a022301c0ce040183414071c019c080901808a6010338101a120391070067
  | 7, 0, 14 => 0x20240602231600ce0401808143b1c019c0809018080e9003381012030510c2c0670200c044a218e00ce0401834243b1c019c080901808b4010338111e03010280206702024040b0910c0ce0404834244e22019c080901808248e0338100602250ec7006702810120301048cce050202404071f04dc080901808248d03381012030901d18067
  | 7, 0, 15 => 0x202406071b8580ce0404a50041203819c080901848401603381012350101c7c067020240602008000ce040180814431c019c089301808140703381106020501c26067020702407098e00ce040480c5c1200819c0809018080e92033810060d0910c7006702024060203a440ce04048a4041233019c080301048024d03381012023b81c26067
  | 7, 1, 0 => 0x2024069a0901c0ce042100c24070b101c080901a6424070338101210010280e0f70202406020913930e04018080e371c019c080d0901c700607b81012020581c7c0670202406970901c0ce050202460020901dc080301048403803381052020901c700674b0112a03010480ee0502024060205005c0809010d80e1340381408090183424017
  | 7, 1, 1 => 0x205c0602090040ce040485c1a1203819c0802090a80e380338108e0209110700670227006020901c0ce050202406023b81dc08090501c2c1303381006020a8280e0670200c1a071f0e00ce04011280e131c019c08851280824580338101203011280e0670200c1a150901c0ce040480d361203819c00040102802130330140809018c424077
  | 7, 1, 2 => 0x220c0602050800ce040480c040e21819c080908008244307b81408091a808240770212c1a12038e00ce04018280e010b019c0803012742407033810040a0384c70067028110603010280ee04068480e131c019c0809011a02813033810060234028020670200c0453038e00ce040480c321220819c0809010047c13033810120301168cc067
  | 7, 1, 3 => 0x202406023a81c0ce0404808ac0724819c08500180814010338110a25010280e0670202424430b04c0ce040480c24074f819c0803010542443033810120301048760670200c04124f0e00ce042800c1a1200819c0809018088c43033800080301004000660200c043b1f0e00ce040180824011c019c0803011680e380338101203218f82c067
  | 7, 1, 4 => 0x2024061a0910c0ce0401808144e00819c08030101c003803381004122184c700670202406190910c0ce0401048140109819c0a040480c14070b3810123001048020670281006022501c70e040480c240750019c0809010a80e064038108403011dc0e4070001408030102802c0401808863e1c019c0a0404808161203b81004121d84c70067
  | 7, 1, 5 => 0x200c040a03a8c0ce040484004071f03dc0809010d854074038108435010480e4070281012020900426e040480c1a122c019c0a040180814071c381020030102802067020240631090040ce040480c24590b019c0a040183424071c381012030e0280e067028101203011a028e0404834240751019c0803010480ea1033814080901808023e7
  | 7, 1, 6 => 0x202404460384c0ce0401808140103101c0809018489c1632b81012071f058260670220c0602050040ce040180824a800819c0809018094e0703381006020a81c7c06702024040e0384c0ce0442894041221819c08a60180814010338104a020901d4a067020241aa40901c0ce040180824591c019c080901808ee01033810120301028b0067
  | 7, 1, 7 => 0x281006020902802e040480c1a1220819c08090180954070338100602090ed4606702024061c0910c0ce0401808244e1c195c0809018086c0140381006020919870067020246a02090040ce040101c7c131c019c080901834940703381408030104876387020082a120384c0ce0502024061221859c0803010495238033810124b0115886067
  | 7, 1, 8 => 0x28101203010380ee040480c044a1d819c080901828021603381012030105428067021400602008f80ce040180894011c019c0885128080e3e03381012030111486067020240622091600ce0401ab4041203819c08090102c24010339f808095600824077020241a1203818e0e040480c040a20819c080955808240703381408030104886387
  | 7, 1, 9 => 0x281012120385826e040480c1a1206019c080901808143b0338140803010542407702024061c038f80ce040480c14070f819c0830010480e38033810120301048a40670202406022510c0ce040480c1a121d819c08030102802380338140809018088c0770200d5c020501c0ce050202406071f059c0803068480238033810a0020900426067
  | 7, 1, 10 => 0x598108403010480ee0404808240759019c0803011dc0e380338101230010489c0670202404122c04c0ce0502024061a0901dc080958834240703381408020901c263870281012030c8480ee042a83424071c019c080901808b03e03381006310901c700670202560020901c0ce040480c040a06019c0a04018080e3e1c38100602052bc02067
  | 7, 1, 11 => 0x20d40412038e00ce040480c781221819c0a042800c041200b814088512808240770202406122187c0ce040480cc01203819c08094b8480e1303381012100114c0e0f70202406121d10c0ce040480c04071b819c0809010480eb603381006021c84802067028101203012d40ee04048088a0709819c0803010280e2003381006b40901c70067
  | 7, 1, 12 => 0x210806190901c80e0404808244109819c08032501c2c3803381006bb01028020675d0101203012e40ee0401808fe0a00819c000401828021603301012022501c260670001006020a8500cc050202496022b01dc08090180824b803381012035b8480e067020240602208f80ce0404808142403819c084201808140103381006021b01c70807
  | 7, 1, 13 => 0x200c04c1090040ce0401b00041200819c0803010480ebf203810120301118020670200c4a02050040ce04048941a0a03819c0809018047c160338117c030102802067020241a12038197ae040102c24071c019c080901048da1303381408090187024077020240602070040ce040484004120083dc080901888244303381012bc0901c26067
  | 7, 1, 14 => 0x20082401098e00ce040480c321200819c080901808249e0339f80809068480e067028101203011140ee040480c043b1f019c08036100824070338101203038f83e0670200c04680a0e00ce0401808023e1c019c000401808140c0330101212008582606702810120301048b0e04018082a1200819c0809068280e44033810060a0385870067
  | 7, 1, 15 => 0x22144a02090040ce040480c1a0a21819c0a040480c041236b81408090180824c470200c24430b0e00ce0502024060209105c0809128342443033814080901808940770200c243b0b0e00ce0404808240c09819c08090104888c30338101202090ec2606702024061a090040ce040480c040c1f019c08030112814070338101235011dc0e067
  | 7, 2, 0 => 0x2024060d090800ce000200c040e0081980803010280ecd03381012020901d98067020240602091640ce0401808240765b29c0a040480c24010b3814080901b2424077020240602093200ce044280c040a00819c080925808ac010338101203010498e0670202406c60901c0ce040480c041262819c08090e0280e130338100602090ec02067
  | 7, 2, 1 => 0x1012ce010480e067
  | 8, 0, 0 => 0x2024060d0901c0c40802140120301048860680220c1203068480e068000101203010489c657020240602520480e06800010120301048cc067000101202038f8260670200c04120390c7006802024041203850260680200c04120501c0206802025a003010480e0680202406020901cec068020242003010280e0680200c04121d81c700680202406120390c2c0680233c1203010480e068
  | 8, 0, 1 => 0x202406020901d7e06802024060209138860680200c0412038e1460680202406023401c7c0680202406d201048020680202406023f8480e068028101203010480e01802024067d010480206802025a203010480e0680210812030c8480e0680202406020501c0c4080220c1203010280e068020240602092a00e0680200cc4020901c7006800014080901808244370202406020910c7c068
  | 8, 0, 2 => 0x200da8020901c700680202406020901d960680211c06020901c700680001012030102802067028101203010480206800010120306848020670202406020901c0c7080202406020901ce4068020240662010489c0680281012030104814078020248e030901c2c06802024c430010480e06802024200301048860680234c1203010480e0680202404680901c260685d0101203010480e068
  | 8, 0, 3 => 0x202406020501c700686b8101203010480e068000140809010480e137020240412038f82606802024060d0901c700680214012020901c260680202420020901c0c0f8000140809018080e3e70202406020910c0cd68028101203010480e1480202406020910c0c4080214012030101c7c0680202406022501c700680220c120301048860680202406020901c0cd58000101230010480e067
  | 8, 0, 4 => 0x20256203010480e0680236c1203010480e0684b01408090180824078023681203010480e0680202406026c8480e0680215406020901c700680202420020901c260680202406026c0480e068000110603010280e067028101203011a0240780202404122701c26068020248e03188480e0680202420030101c7c068000101203011dc0e067022141203011180e0680202406022701c7c068
  | 8, 0, 5 => 0x2f01408090180824078021081203010488206802810129501808240780202404120384c0c4080202406020910c700680202406020902802068020252603010480e0680202406021c8480e0680220c12020901c26068020240602038f80c4080202406020910db8068000101203010d80e8070202406bb011140e068000101235010480e0670220c12030101c7c068020240602090ec70068
  | 8, 0, 6 => 0x202406bb010280e068000101203010047c06702025c003010480e0680202406020901c0cdf80001012030501c2c0670281012030901c2c0680001006022501c700670202406020901dbc0680202406020901dba068021081203010280e068028101203010480e3e8000000803010280206602810a0090180824078021081203068480e068000101202058480e0670200da4020901c70068
  | 8, 0, 7 => 0x202406020a8480e068020240602608480e0680202406c0010480e068020240602038f86e0680202406020501c0c6580001012020900426067020240625010280e0680001006020501c70067020257c03010280e06802810121001808240780202406020901c0cbd80281006020901c7006802024060d0901c0c65800010060d0901c70067000101203011a028067028101203010489c078
  | 8, 0, 8 => 0x20240612038042c068000100602090ec700670001012030910c2c0670202404120384c700683f0101203010480e068028101203010480e408021081203010488606802811060901808240780238c1203010480e068020240602091b40e0680202406e2010480e068020240602340480206802214120301048b0068020240602038f8700680202406020901c0ce180202406020501c88068
  | 8, 0, 9 => 0x20240602090047c0680202404120384d44068020240602090ec0e0680214012030104802068022141225010480e0680202420030114c0e0680200c044a0901c700680200c0412038047006802024062501048860680001006020910c70067020257c03010488606800010060209028020670220c120301048400680202406020901dca0680202406e4010480e0680202406bb0104886068
  | 8, 0, 10 => 0x210812020901c260680202420030104802068000101203011180e0670202406020901d02068000101203038f82c0670202406021b0280e068000101203010380e0670202406020913802068000101210010480e0f70210812030101c7c06802024060d1b0480e0680200c04120501c70068022141203010280e0680202406e6010480e068022141203068480e0680001408090180824017
  | 8, 0, 11 => 0x20240636090e80e06802025d003010480e068020240602038f80c658020254c0301048020680202576020901c260680202406250101c7c068000100602038f870067020257c030101c7c0680200c0412038507006800010121203858260670001006020a8480e06702025ce03010480e0680202406020501c0c0f80202406bb0101c7c0680202406021c8280e068028101203010480e388
  | 8, 0, 12 => 0x200c04680901c700680202406021b04886068022141203110480e0680202406d4010480e068023a41203010480e0680202406020501c260680200c0412038e10c0680202406020901c9006802214120301048860680202404120384c0c658020240602090040c4080202406020901d4a0680202406680901c2c0680220c120301048020680001004120384c70067020240602039107c068
  | 8, 0, 13 => 0x140809018480e16702025d603010480e068020240602340489c0680202406020901c0cea800010124b011580e0670214012030901c2c0680281084090180824078020240602091bc0e068020240602091588606800010a0030104802067000110a25010480e067020249603010280e0680202406020910c0c0f8020249603068480e0680202406020901c0c8280202406020901c92068
  | 8, 0, 14 => 0x202406020901d860680202406ae010480e06802024aa03010480e068000140803010480e3870281012be01808240780200c0412038f8700680202406122701c2c0685d014080901808240780202406020910c26068021501203010280e0680221412030101c7c0680214006020901c700680001012030e0480e06702810120301049720780281012035d808240780202406020901c0cec8
  | 8, 0, 15 => 0x20240602038f80c0f80200c0412038e09a0680200c04122701c70068020240602092bc020680202496030104886068028101203010480e4480202406021b01c7c0680202406ed010480e0680221412020901c2606800010120301048b00670202420030901c2c068028101203010480e65802024060209004700680202496031e0480e0680202406020910c0c8080281012031280824078
  | 8, 1, 0 => 0x215012030104886068000101203011280e0676b81408090180824078023c01203010480e068020240662010280e0680281012035600824078020240612038580c408023bc1203010480e0680220c12030901c2c0680202406020501c8606802025dc03010480e06802024067d010480e0680204006020901c7006802024060d0901c86068000101203011140e0670202404360901c26068
  | 8, 1, 1 => 0x28110a090180824078020240602348480e0680202496030101c7c0680202404120384c0c80802108120301048020680202406020901c0c9880202404120384c0cbd8023cc1203010480e068020240602038f9e40680202406020901cce06800010120301048da0670001012030104882067020240602038f8260680200c0412038e00c4080220c06020901c70068020240602788480e068
  | 8, 1, 2 => 0x200c0412038e00cca800010120301048760670001012030901c3e067028101203010480e0f8020240625010480206802025e803010480e0680001006020900470067020257c0301048020680202406620104886068028101203010d824078020248e03010280e0680202496020901c260680202406bb0104802068020248e03068480e0680202406023f84802068000101203090042c067
  | 8, 1, 3 => 0x202406020390c7c068020248e030104886068028101203010480e138020240602093e00e068020240602250480e068023dc1203010480e0680210806020901c0c4080215012020901c26068020251e03010480e068020240602378280e068000101203010481806702025ec03010480e06802810120301048ac07802024061203858700680215012030101c7c068023d41203010480e068
  | 8, 1, 4 => 0x202406020901cb20680210812030901c2c06802214120301048020683f0140809018082407802024c4020901c260680202406020901cc20680202406020901df606802810124b01808240780202406620101c7c068023e81203010480e0680202404120390c260680202406020901cc80680202406020901df2068020240436090a80e068028101203010480e808028101203010480e5d8
  | 8, 1, 5 => 0x202404120384c900680202406020915802068020240612038580c658000101203068280e067028101203068480e06800010120d0901c880670001006120385870067020248e030101c7c0680200c04680a8480e068020240602090040c0f80210806020901c70068023f01203010480e068000101225068480e06702810a80901808240780202406021b048020680202406020901d9a068
  | 8, 1, 6 => 0x200c04120391070068023fc1203010480e0680202406d20104886068021401203010380e068021081203010480e4084b0101203010480e068028101203010480e4380200c0412038e00c6580200c4a020901c700680202406fe010480e068022f806020901c70068021501229010480e068020248e020901c26068023f41203010480e068028101203010280e0680200d76020901c70068
  | 8, 1, 7 => 0x20251e03010280e0680281012030104886068020240602091388806800010121c0901c2606700010120306848860670202496030104802068020240602091380c6582f0101203010480e068020260003010480e068021081203011dc0e068020252a03010480e0680200c041203b2c70068020240602090040c80802810120331008240780202406020900426068020240602038f80cea8
  | 8, 1, 8 => 0x202406360901c2c0680001012030101c6e06700010120d0901c0c0f70215012030104802068021501203011680e0680001012030104840067000101229010480e067021081235010480e0680281012470180824078020240602094080e0680221412030901c2c0680202406020910e02068598101203010480e0680202406020501c02068000101203010288606702024060d0901c02068
  | 8, 1, 9 => 0x10120d0901c260670001012030114c0e0670281012030101c7c0680200c0412038e00c0f8000101202090a80e067020257602058480e0680202406020901c0cd68000108403010480e40700010124701048880670001012030681c7c0670200c04360901c700680202404120384e06068020254c03010480e06802025a4020901c260680202420030d0480e0680221406020901c70068
  | 8, 1, 10 => 0x1006020501c020670202496030901c2c0680200c04120384c70068000101203011680e067020240602340280e068020242e03010480e068020260c03010480e06802024060d340480e06800010124b068480e067020240705010480e06802024060209028860680202406020901c0d0480001012020501c2606702024066201048020680281012020901c260680200c04122b01c70068
  | 8, 1, 11 => 0x24241203010480e0680001012030101c00067020240602038fa100680001012020910c26067020240602038047c068020248e0301048020680202406020910cb20680212c06020901c7006802150120301048cc0680202406021b01c0c8080001012030110c7c0670202406020901c6e068020240602838480e06802810120369008240780202406020901c0cca80200c0412038e00c808
  | 8, 1, 12 => 0x20242003068480e068020240602051380e068020240602094280e06800010120301048b20670202404120501c2606802024060d091380e0680215006020901c7006802024060234048860680001408090180814077021401203010280e0680202406020901d5e06800014080901834240770202404120380426068021401203068480e068
  | 9, 0, 0 => 0x21501203010480e068020249603010480e0680202406020901c0c8080202406020901c26068020240602091580e0680202406020901c0c0f80202406021b0480e068022141203010480e0680202406020901c880680202406020901c0c658020240625010480e0680001006020901c70067020257c03010480e0680202406bb010480e0680001012030901c2c067021081203010480e068
  | 9, 0, 1 => 0x202406020901c7c068021401203010480e068020240602340480e0680001012020901c260670001012030101c7c0670202406020901c28068020240602090280e0680202406020901c020680001012030104886067000101203010280e067028101203010480e068000101203068480e0670202406d2010480e068020248e03010480e068020240662010480e0680202406020901c86068
  | 9, 0, 2 => 0x202406020901c7006800010120301048020670202406020901c0c4080220c1203010480e068020242003010480e068020240602091380e0680001408090180824077
  | 10, 0, 0 => 0x101203010480e067
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xe39c738cc800019b6db6e73e772ffffffffffc0000000000000000000000000003fffffffffffffffff00000000003ffffffffff0000000f001ffc0003fc01fff000fff003f0fc0003ff0383e1fc0fc0f80fc3f0e3800000000000000000e73e740fffffffffff8c67fffffff83047f
  | 0, 1 => 0xf001ffc0000000000000000000000001c0380c07399830c3007cfbb0000000000038001fc0000f80003ff1c7fffffffffffffffff18c18bff001ffc00038001fc0000f80003f00000000000739800000007cfb80fffe0000003fffe000000fffffc00ffff800f0c7067e381c707c047c
  | 0, 2 => 0xf0000000003ff98000000ffffb80f03fffc00fc7c1e03f03f07f03c00e3800000007398000000e7fffc00001c0380c00001830c30070e3300ffe003fffc03fe000fff000ffc00001f83f0f07399e38e3807cfbbc01c7c70733403ff9b6249e7318b2ffffffffffffc01fff000fff003f
  | 0, 3 => 0xf001ffc00007c0003f00007f00000001c70000000019b6db6e73e772000000000038001fc0000ff3003f0ffe003ffff83fffc0ffff80fffffffe3fc7f3f8c667cf3cff83044f0fc0003ff038001fc0000f80003f0fc0003ff0383e0000000f80fc00fffe00000000001ffffff000003f
  | 0, 4 => 0xf1c63fc7f3ffffe7cf3cf18c188f0e39c738ccbfffe64924918c188df0000000003fc00000000fff0000f001ffc0000700000000007c0000000007c0f0c73981c71c707cfb830fc0000000383e1fc0000f80fc3f00000000000700000000007c00000e39c0380c00001830c30e73e770
  | 0, 5 => 0xf000003fffffc00000ffffff00000e0000000038001fc0000f80e43ff1c7c0f83c78c67871c711f0e331f001ffc000003fe000fff000ffc00001f83f0f38c661c71c7f830443f001ffc00007001e3800007c003cf0000000003fc01fc0000fff003ff1c7fffffff8c67ffffff180003f
  | 0, 6 => 0xfffe00000038c66000000f830440ffffffffffc7399e38e3807cfbbcf001ffc0003fc00000000fff00000e3838c73340000649249e73e74d0001f83f0f00001830c30070e3300001ffffffffffe000000fffffc00e000038c038001fc0d80f80e43f0001c7000038001ff6000ff3003f
  | 0, 7 => 0x1ffff0f07399fffe3807cfbbffffe07c0f0f8c661c71c7f83044300000000003ffffffffff000003f0000003f0038381fc0e00f80f83f0e39ffffffc0001ffffffe73e77f0fc0003ff000381e00e00000f83c0e39c738cc873999b6db6e7ffff20001ffffffc0001ffffff000003f
  | 0, 8 => 0xfe39fff8ccbfc01fffdb6fffe77f0001f8000007399e3800007cfbbc0001f83f0f00381e00e00000f83c0001c70000000019b6000e730032f1c638c7337fffe64924918c188dffffffffffffffe000000fffffc00e39c738cc80000000000e73e740fffe000000000000000000000000
  | 0, 9 => 0xf001ffc00fffc01fff03ffff003fffffffffffc00019b6db6e73e7720001f83f0f00001e38e38000003c0e39fff8cc80001fffdb6e73e77ff001ffff0f3ff99fffe38ffffbbf0001ffffffc7399ffffff07cfbbf0ffe0000f0c00660001c700004400ffe000000003fe000000000ffc0
  | 0, 10 => 0xf1c63807033fffe60820818c188c0001f8000007001e3800007c003cf001ffffffffc01fffffffff003ffffe003ff03fffffc0fc0fffffff0001f83f0f07001e3800007c003c0fffc73fffc00019b6db6e73e77200000000003ffffffffff18c188dffffc738ccbffff9b6db6ffffff2
  | 0, 11 => 0xf03fffc00fc7c1e00000007f03c00e39c738ccbfffffffffffffffff0000000000000019b6db6e73e772fffe0000f038c661c01c0f8304430001c7380c000019b6c30e73e3320000003f0007399e00e0007cfbbcf1c60000003fffe00000018c18800e39c70000000019b6000e73e772
  | 0, 12 => 0x38c73340000649249000000d0e380038c000001980d80e73e7720e39c738cc8000000000000000000000000000003fe000fff000ffc0fffe07c0f0f80601c01c0f8004030ff9c73ffcb83e1ff6ff6ff3ff7ff1c600c03078c6604104118000010ffe003ffff83e1fc0fc0f80fc3f
  | 0, 13 => 0xffffffffffc739800000007cfb800001ff3fcf87399fbefbe07cfbbe0e39ff3fcf800019b6db6e73e7720ffe003ff0003fe000fc0000ffc00001f83f0f07399ffffff07cfbbf0ff8003ffcb83e1fc0ff6f80ff7ff001ffff0f07399e38e3807cfbbc0e39ff3fcf87399fbefbee7ffffe
  | 0, 14 => 0x1f83f0f0739800000007cfb80000007c0f0c00001c71c700000030001ffffffc7399e38e3807cfbbcfffe00c0307fffe041041fffffc10ffe003ff0f83e7fc0fc7f80fc7f00000000003fffe64924918c188d0001ffff0fc7399e3fe3f07cfbbcf001ffff0f000000000000000000
  | 0, 15 => 0xe39f83f0f07399e38e38e7ffffcf001ffc0003fffffffffffffffff0ff8003ff0383e1fc0fc0ff3ff7f0e3800000000000000000e73e7400e39fff8cfc00019bfdbfe73e772fffe07c00038c661c7000f830443fe380000003ff98000000fffffc00e39f83f0f00000000000e73e740
  | 1, 0 => 0x1f83f0f073ffe38fff07cfffc0001ffc00000001fff000000003fffffffc0003fffffff000ffffffff039ffc00c87c0003f03607f0340fffff83f0f3ffffe38e38ffffffc0e39ff3fcf800000000000000000000000000038c661c71c7f8304430001f83f0f000000000000000000
  | 1, 1 => 0xf001ffc0003ff99fff000ffffbbf0e39c73fffc00019b6fffe73e772f1c600c0307fffe64924918c188df03fffc00007c1e03f00007f03c0f03fffc00fc7c0003f00007f00000ff8003ffc803e0000ff6000ff400e39c738cc80001ffffffe73e77f0001f83fffc7399e38fff07cfbbc
  | 1, 2 => 0xffe003ff0383fffc0fc0f80fffffffe0000003fffffffffffffffff00000000003fffe000000fffffc0f001ffc0003fc67fff1c7fff047ffe380000003fc00000000fffe740fffe07c0f0f8c001c7000f830003fffe0700c0b8c66186186f830442fffe07c0f0f8c66000000f830440
  | 1, 3 => 0xf001ffc00f07c1803f03807f03800e39ffffffc00019b6db6e73e772fffe00000007398000000e7fffc0fffe0000003fc00000000fffe7400fc0003ff038fe7fc7fc7f83fc7f0fc0003ff0383fffc0ffff80ffff0fc0003ffff83e1fc0ffff80fc3f0ff9c73ffc800000000000000000
  | 1, 4 => 0x1f8ff3f47399e79e7907cfbbdfe39ffc0003fc01fff000fffe77f0000003fffc0000000fff00000000001ff3f0f07399fbee38e7ffbbe0001c738cc800019b6db600000320e380038cc80000000db6000e7400001ff3fcf80001fbefbe000003ef03fffc00fc701803803807c0380
  | 1, 5 => 0xffffffffffc0000000000e73e7400ff8000000383e0000000ff3ff400ff80000003f3f8000000fffffc000000000003fc01fff000fff003ff001ffc0003fc01fffffffff003f0001f83f0f07f9fe3fe3f07ffbfc0e39ff3fcf80001fbefbee73e77efffe0000000739800000007cfb80
  | 1, 6 => 0xfc0003ff0383e1fffffff80fc3f0ffe003fffc0398000e38000fb80000000000007399e38e3807cfbbc0000003ff038001fc0fc0f80003f0001ffffffffffffffffffffffff0ffe003fffc03fe000000000ffc0f001f83f0f3ff99e38e38ffffbbcf001ffc0003fc1ffff03ffff03ff
  | 1, 7 => 0x1ffffff000003fffc1fffff03ffe1ffffc0ffffc3f0ffe003fffc000000000000000000fc0003fff383f9fc0ff8f80ffbffffffffffff83e1fc0fc0f80fc3f0001f83f0f3fffffffffffffffff000000000007399e38e3807cfbbcf1c60007303fffe64024018c188d
  | 1, 8 => 0xf1c638c7337fffe00000018c18800fc6003ff3783fffc0fc9f80fcbff1c638c0003fffe64900018c188d0e38000000000019b6db6e73e77201c6000733403fe0002490001880fffe000000383e0000000ff3ff40fffe000000383e0000000f80fc00fffe0000003fc00000000fff0000
  | 1, 9 => 0xffffc700003ffff9b6000ffffff2f007ffc0037fc1ffff009fff00bffffe00000000000000000e73e7400ffe003fffc03e0000fc0000fc00ffffffffffc0001ffffff000003f0001ffffffc000000000000000000000000000383e1fc0fc0f80fc3f0e39c7f8fcc00019f7df7e73e773
  | 1, 10 => 0xfc0003ff03ffffffffffffffffff1c638c733400000000000000000fe39fff8cc8000000000000000000fc1fffffff83e1fffffff80fc3fffffffff0f3fffffffe38fffffff0fc1f83fff3f3f9ff8ff8ffcffbfffc1ffffff3fff9fffff8fffffbffe39c738ccbfc019b6db6fffe772
  | 1, 11 => 0xfffff83f0f0000000000000000000001ffc00fc000003f03f0000000000000000007c1e03f03f07f03c000003807030739860820800c188cfffffff8ccbfffffffdb6ffffffffffffffffffffff9b6db6ffffff2ffffffffffc7399fbefbee7ffffefffff83f0f07399e38e3807cfbbc
  | 1, 12 => 0xffffffc0003fc01fff000fff003fffffffffffffc00000000fff0000f00638c00347c1e00900900c00800ff9ff3fffbf3f9ffeffeffffffffffff83f0f3fffe000000fffffc0fffffffffff83e1ff6ff6ff3ff7fffffc738cc800000000000000000fe39ffffcfbff99ffffbefffffff
  | 1, 13 => 0xfffffffffffffffe38e38ffffffcf001ffff0f3fc01fff000fff003fffffffffffff3f9ff8ff8ffcffbfffffffc000000000000000000000ffffffffffffc01fffdb6fffe77ffffe07c0f0c00000000000000000fffff83fff3ffffff8ff8ffffffff001fff80c3fc01fffc30fffe33f
  | 1, 14 => 0xfffffffff03ffffffffc0ffffffffe39fff8ccbfc01fff000fff003fffffc738ccbfffe000000fffffc0fffffffffffff99fffe38ffffbbfffffffc0003fffe000000fffffc00e380700c080000186186e0304420e39ff38cc87001fbedb6e7fe77effffc73ffcbffffff6ff6fffffff
  | 1, 15 => 0xffffff3fcfbfffffbefbeffffffe0ff9c73ffcb83e1fc0fc0f80fc3ffffff800003ffffe38000ffffffcffffffffffffffffc0fc0fffffffffffffffffc00019b6000e730032ffffc0380c3ffff830c30ffffff0ffffffffffc0001830c30070e330ffffffffffc7001e3800007c003c
  | 2, 0 => 0xe39ff3fcf87399e38e3807cfbbcfff9fffffcbffe1fffff6fffff7ffffe003ff0383e1fc0fc0f80fc3ffffe003ff00000000000000000000000003f0f00398000e38000fb80fe39fff8cc800019b6db6e73e772f00038c0003fc0064900018c000dfffffffffffffe1ffffc0ffffc3f
  | 2, 1 => 0xffffc738cc800019b6db6e73e772ffffffffffffffffff000ffffffff00007c00038c001c7000f830003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1e39c738cc894ab9b6db6e73e772ffffffffffe4a5556db6d94a92ab00000000001b5aaa924926b56d54892524a4aafffffffffff4214540f491ffc9503fd01fff000fff283f4fc0497ff03a3e1fc0fc0f94fc3f1e38821004094aa892492e73e750ddb56fedfae8c675efbefd03046b
  | 0, 1 => 0xf491ffc9502480156d00094a002b224bd03a0d17399a30c302fcfbb444804949503a101fc0000f94283fe1c77deffbf6b5576db6d18c18aff491ffc9503e901fed000fde283f224a90120517398a104102fcfb94fffe9212053fffea92492fffffd42925f809a0d7167e381c72fc2c7c
  | 0, 2 => 0xf6da9212053ff98a92410ffffb94b03fb6800fc5c1e03f03f06b03c03e7a9212051f7baa92492effffd40209c0380c01089830c30270e3300b6e0036afc02fe000fff000d7c0224bf83f0f17399e38e382fcfbbc1557c70e63496559b6249e7330b2fffffffffffff55fffb6dfffbabf
  | 0, 3 => 0xb011b6800005c0003f00006b00001411c70840094ab9b6492e7365725490cb49503b501fd2000ff7283f4fee497ffffa3fffc0ffff94ffffddb42fc5f2e8c665cf3cfd03044b4fc0497ff03a341fc0b40f94b83f4fc0497ff03a3e1fc0fc0f94fc3ffffe92120524a5400000094a9280
  | 0, 4 => 0xe1c63dc7f3f6b5474d34d18c188f1e39c738cc921013249248c68a26f4909200003fd00a92000fff2814f491ffc95037901f7d000bfe283f224a95d2f5d7398b555552fcfb974fc0495b503a3e1fc0480f94fc3f224a90120517310a100002fcba941e39c2380c094ab8b2cb2e73e770
  | 0, 5 => 0xf4909224aaffd00a92b6dfff28144e804959503a1a1fc0480f94ec3fc38dc0f83c618cd871c71370e331f491ffc950248ab56d49294a456b224bf83f0f0c6334aaaaa44996e8f491ffc95037901f7d000bfe283ff490db49503fd01fd2000fff283fc1856dedfae084556db6d100002b
  | 0, 6 => 0xddb402000028c66082082d030440fffffffffff7bddf7df7dbfefbbff491ffc9503fd01fff000fff283f1e38aad536494aacdb6dbe73e759224bf83f0f05299c38e38278f3b800016dedfadb5abffffff6b56d7f4e804979d03a1a1fc0d80f94ec3f5491cf49503b501ff6000ff7283f
  | 0, 7 => 0x224bfdff5f17399f7de382fcfbbfddb407c0f0e8c661c71c7d030443892524a4aafffffffffff421454046c0497f503a381fc0e00f94f83f1e39effdfec94abdfffffe73e77b4fc0497ff0323c1f40f40b94f83f3e7bd73acd9f7bbbb6db6efffff600016dedfac000156db6d000002b
  | 0, 8 => 0xfeb9fff9dcbfdabfffdb6fffef7f224bf81b0517399e384102fcfbbc224bf83f0f16391e28e282dcfabc1411c70840094019b6000e732032e1c638c73376b5464924918c188dffffffffffffffffffffffffffff1e39c738cc894ab9b6db6e73e772fffe92120524a5400000094a9280
  | 0, 9 => 0xf491ffc95affd01fff02dfff283fffffffffffedeffdffffff7bf7fb0001682d0a00001428a2800000281e39eff9dc894abdffdb6e73e77bf6dbffff5f3ff99fffe38ffffbbf224bfdffffd7399f7df7d2fcfbbf09240000a0c00660001c700004400b6e001205002fe000492000d7c0
  | 0, 10 => 0xe1c638070336b5460820818c188c2001f8090017101e380002fc283cf491ffedfaffd01fffb6dfff283ffffedb7ff53fffffd2fd2fffffff224bf83f0f17311e38a282fcbabc1f7fc73eefc96ff9b6fffe73f7f2892524a4aafffffffffff4a54d44ffffd73acdbffffbb6db6ffffff6
  | 0, 11 => 0xb03fb6800fc5c1e03f03f06b03c01e39c738cc9b5abbb6db6ef7ef760000000000094aa8924926316550ddb40340f028c661c21c2d0304431619c7384c094899b6c30e73e332224ad83f0517399e10e102fcfbbce1c610020136b5420000018c18841e39c71844094ab9b6492e73e772
  | 0, 12 => 0x28c5324000044924900000091e38c338c4094ab992d92e73e7721e39c738cc8000112492484282220000000000000aa0004920004540ddb407c0f0e88641c51c5d0204035ff9cf7ffcbb7ebff6ff6ff7ff7fc18400c0306084404104110000014fee497ffffa3f5fc0fedf94febf
  | 0, 13 => 0xfffffffffff7bddf7df7dbfefbbf224bfd3fcf97399f3cf3c2fcfbbe3e7bff3fcf8d6bbdbefbee7bf7fa0b6e0036a5002fe000fd2000d7c0224bf83f0f17399e38e382fcfbbc4fe8497ffcba3ebfc0ff6f94ff7ff6dbffff5f37b99f7de38bfefbbf3e7bff3fcf9f7bbfbefbeefffffe
  | 0, 14 => 0x224bf83f0f17399e38e382fcfbbc000005c0f0c00001451450000003224bfdffffd7399f7df7d2fcfbbffffe92d2357fffead34d3fffffd54fe4497ff0fa3e7fc0fc7f94fc7f0000000000121002000000840804224bfcbf0fd7399e3de3d2fcfbbcf6dbffff5f24a1156da2894a92ab
  | 0, 15 => 0x3e7bfa3f0f1f7bbebaebaefffffcf491ffc9503fdabfff492fff6d7f5ff8cb7ff43b7ebfd2fd2ff7ff7f3e7a9212050d6ba892492e7bf7d01e39e7b8cec94ab9bfdbfe73e772ddb407c05028c661c7082d030443fefa9212053ffbaa92492fffffd43e7bfa3f0f0d6bbcbaebae7bf7f8
  | 1, 0 => 0x224bf83f0f173bbe38eba2fcfffc00016dc9500000156d000000002bffffffdb553fffffff492fffffffb039b6800c85c0a03f03606b0340fffffa3f0f3ffffebaebaffffffc3e7bff3fcf8421152cb2c84a92aa0000000000084220820824010440224bf83f0f04211428a2804892a8
  | 1, 1 => 0xf6dbffdb553ff99fff410ffffbbf1e39c73ceec94ab9b6fffe73e772c18400c030729442410411840805b03fb6800505c1e03f01206b03c0b03fb6800fc5c1403f02d06b02800b680036ac802ea000ff6000d7401e39c738cc894ab9b6db6e73e772224bf83fafd7399e38f7d2fcfbbc
  | 1, 2 => 0x4fee497ff53a3fffc0fd2f94fffffffe9212053fffea92492fffffd400000000001b5aaa924926b56d54f491ffc9503fd23fff082fff2c7ffeb89210043fdaaa92492fffef54ddb407c0f0e8c441c7145d030003ddb40700c0a8c66186186d030442ddb407c0f0e8c661c71c7d030443
  | 1, 3 => 0xb01bb6800f05c1803f03806b03801e39effdfec94abdfffffe73e77bfffe9212053fffea92492fffffd4fffe9212053fffea92492fffffd44fc0497ff03a7e3fc2fc2f95fc7f4fc0497ff03a3ebfc0fd2f94fd7f4fc0497ffafa3e1fc0fedf94fc3f5ff9cf7ffca0241564b64942922b
  | 1, 4 => 0x224bf8ff3f57399e79e792fcfbbdfeb9ffd9543fdabfff492fffef7f00000024aac0000000b6d0000000365bff3f4f1f799fbee38efffbbe00014528c88000112492400000220a2800308c800aa000db6000c74000016d2dca8000152cb2c000002ab03fb6800fc581c03d03d06a0380
  | 1, 5 => 0xffffffffffedeffdffffff7bf7fb5ff88212043b7eaa92492ff7ff547ffa9212053f7faa92492fffffd400000000001b500a920006b52814f491ffc9503fd01fff000fff283f224bf83f0f1779be3ae3a2fdfbfc1e39ef3dce894abdbefbee73e77afffe92120537bdca10410bfefb94
  | 1, 6 => 0x4fc0497ff03a3e1fc0fc0f94fc3f0b6e0036afc02dc000f7d000d380224a90120517398a104102fcfb944480496df03a101fc0b40f94283f00016dedfadb5abffffff6b56d7f0b6e0036afc02fe000fff000d7c0f6dbfa3f0f3ff99ebae38ffffbbcf491ffc9503fd0bfff012fff297f
  | 1, 7 => 0xffd1fffff03ffe1ffffc0ffffc3f0b6e0036afc0254000b6d00092804fca497fff3a3f9fc0ff8f94ffbffffffffffffebf5fedfedfdefebf224bf83f0f1f7bbebaeba6fdfffc000000000013188a104102b46914e1c618473136b5464024018c188d
  | 1, 8 => 0xe1c638c73376b5464924918c188d4fc6497ff37a3f5fc0fc9f94fcbfe1c638c31136b5464900018c188d1e38821004094aa892492e73e7500146000623402540002490001080fffe9212053fffea92492fffffd4fffe9212053ebf4a80480fdefe94fffe9212053ff54a92000fffba94
  | 1, 9 => 0xffffd71a453ffffbb6492ffffff6f497ffc9537fd15fff009fff28bffffe9212052defe892492f7bf7d00b6e0036afc02f4000fed000d680ffffffffffe4a5556db6d94a92ab00016dedfac000156db6d000002b44804949503a1a1fc0480f946c3f1e39c7f8fcc94ab9f7df7e73e773
  | 1, 10 => 0x4fc0497ff03b7ebfd2fd2fb5fd7fe1c638c73364a544492491081089feb9fff9dca480156d92494a822b4fc16dfffafa3e1fedfedf94fc3fffffffff5f3fffffffebafffffff6fcbf97fff3f3f9ff8ff8ffcffbfffdbffffff3fff9fffff8fffffbffeb9d738ccbfdabbb6db6fffef76
  | 1, 11 => 0xfffffa3f0f24a55428a2894a92a8000124800ac000002d02d000000000000000000140a012012021014020423807031631060820808c188cfffffffbddbfffffffdb6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa3f0f37bdde38e38bfefbbc
  | 1, 12 => 0xffffffdb553ff55fff000fffbabffffffffffffff55fffb6dfffbabfa0063080034481400900900800807ffbff7fffbf7fbffeffeffffffffffffa3f0f3ffffebaebaffffffcffffffffffffffffffffffffffffffffd73acda4a5512492494a92a2fefbffffdfbffbbffffbefffffff
  | 1, 13 => 0xfffffffffffffffffffffffffffff6dbffff5f3ff11fffa28fffbabfffffffffffffbfdffdffdffeffbfffffffdb5524a5556d00094a92abffffffffffffffffffffffffffffddb407c0f0e08441451459020003fffffb7fff3ffffffaffaffffffff699fff95c3fd89fffc30fffeb3f
  | 1, 14 => 0xfffffffff53ffffffffd2ffffffffeb9fff9dcbfd01fff924fffaa3fffffd73acdbffffbb6db6ffffff6fffffffffffffddffff7dffffbbfffffffdb553fffffff492fffffff1c300700c088422186186c0304423e39ff39cc9f5abfbedb6effef7effffdf7ffdbffffff6ff6fffffff
  | 1, 15 => 0xffffff3fcfbfffffbefbeffffffe5ff9cf7ffcba3e1fe4fe4fd6fe3ffffffa1b053ffffeba492ffffffcffffffffffffffffffffffffffffffffffffffede55dffb6df7bb2bbffffd23a0d3ffffab2cb2ffffff4ffffffffffe5addd7df7db7af3bbfffffffffff7b55f7db6dbfebabf
  | 2, 0 => 0x3e7bff3fcf97399f3cf3cafefbbefff9fffffcbffebfffff6fffff7ffffedb7ff53ebf5fc0fc0fdefebffffedb7ff524a55540b4094a92ab024a00360f00298000e38000d380feb9fff9dcadcabdffdb6f7be77be08038c1103690064900018c080dffffffffffffff5ffffedffffebf
  | 2, 1 => 0xffffd73acdadeff9b6db6f7bf7f2ffffffffffffffffffffffffffffd49007c05028c001c7000d030003
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 112 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 112 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 267 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 267 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 267 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 267 then wireAt i else 0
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
  | 6 => 50
  | 7 => 518
  | 8 => 555
  | 9 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xff873e38ebc22e38e8c2a832ddd6be4ad6e8eeb3cc64c6cac755bbecc4ddb49ac11ed75abc230078b9b69b01b6594fffb55aab0db25b4aecad4fce23aaf7b49faab446dc9f8be6599efb77f597b985e69275498f8c634321890e09fe8880aca48647d4908389762882f3c59a7a42825a77f062b36ffc36976ee50a506be73f656be3239f6b5677d2672b6edb5ca3be805b4dfb3b561d88854f2f28c2497473f742befc8f3dfb43f23dde24392d166caa1ee9cfb81ee4a5a6175ba1f51623164b08668c9b07022931
  | 7, 0 => 0x18b84a50175e0d3117219a4d16e0cb6b16d9da46166030cc161db57d15f90cac15e7beba14ea93a514c0460a14b534d613db80c413a9910b12ba189012a4adf712373fbc12244500120d0f3e1193db2310e8bd1510e7060f1090d4930f9e0ce50f3385cf0d16d6460c51f0e90c33e2950bb16cc90baad0170ac65b250a6f5a300a04f852097a66210956815309380fd408b33f47088a59470854b334084e67f807f95389079ebdd6079798d6074f518406702c4b0625404d060a6a3f06059bde05f64e740593684105566afd054582d20508f76c04c274a204bc783902f6ee5302d6b59702c36ffb02869e590285c8da01db182601c0a2e700e3454100774d64
  | 7, 1 => 0x390a1faa3878e26b38548d8337a61aa837754f5e36e9b4de36c64811335a973e328181fc31e7888831df1fd530166e862f4f3ae72ea2529b2e31ebd12e06bcc32db8c1c32d8fa4172d3c4e342cc663a72c76e7bc2c6d3bcb2c5edd722bb7946e2ba14e5f2b3f4dca2b2ee6b12aafe87f2a52b6292a35178129ffda8d296a5fe528e7344627fd4f1127b70218278b7ca52763609f274327e32699e792266ee026265d7657259602d1254d36b0241b425323d66c0123981680231151c2229214d421f97daf2086e9f02014f6c6200418631fdc4e6f1d9eec041cbc460c1c9b82401c1b4f211bf686361af3f4e61ae869901a48c75219f698881925f70c19011df9
  | 7, 2 => 0x5fbe7b1f5f8d5de55f57bf115e21f32a5e1458e55d2251fb5ca815a85beec3b25be1c1aa5b2b97465aa9b1995a85d80d5a42c9925a3f1ea558e63e395852ae15581f7268580d951057b1f5d2572a3662556012295511d205548979ee542b245f53b74a9a5246ebc551f0fd5b51057281508cb8124fee32ef4f9b58fd4f794c924e663a524dcababa4daf51624d5d4d194b8ca2ce4af7ca6348471d1645ea1040459366d144f49c9a44e41845449cab7f43c3903843c14207428bfec142799d31421dfd1942158be141c9edef418a3b5f4128b8583e9706b43e06d4c33df1af803da1925e3d6d90453d46296d3bdd40a63b5af21b3abb8bde3a7ddcbe3a12801f
  | 7, 3 => 0x83b6b3ff83b5fb2483b3d10982af60f182483f67808e49ac8056f2547e5895597e1a41d17d96e0037d6d98b07d66ed9e7d595e407d58310d7c4bf31e7b3c6fc47b35cfc17abdbb3279a8cbf579a807f8790c87ae78819ebb75d6697375d65ac475b65fd37332ee94731dec597318b350726aa55e725cb801725a3bca72395a8871b92228719899b9705255ab6e7d88a06d25bd346cf2dada6c15e9156b71051d6b181bb96a91573a6931d89668b92df7685f1858679e922066ea559366c92d0466b227d965f834e664e4a61b64b2fce3647e4f746401096263eb229463e67dd563e0daa36366283362feb19d62ccf2c46200c30661644d16610e0eaf60b1a4a1
  | 7, 4 => 0x9ec525f09eb04ee49e9673539e937c8b9e5494c79e2165459df5cf459dbd96649c542b6c9bdba5659b1fd6049ab5ef7f9a8f70539a71029c9a5a1d3399c5c77f9980fa6c98dcbe0e98b731ef9886f9ef987ee8d797acbdb19736c0d696c92414953208b394c06ab99464037593e0da4193da54a192cbdb9a9267466c90a7af9c9066cae38f9cdb348f0439188eec82708eb7a4f68eac1c1c8e70a8f48e112fb38deb1aab8d6196138d2b7cd68c5bedf68b7973b789b3c79a89a81592898c180c88d0d8398850a2258815067f87e6404787b2204c8778908f875bae1686d07f6f8698f625868e905285f34bf98515a65e84f56da284f1a8d884bb531e84289c5e
  | 7, 5 => 0xbc150371bbcb0e11bbc864ccbb3418a8bade83e6b9e1e8c2b9d1c433b9940769b9375b9fb846c6edb7a1f54db78e6097b777c4cfb754e947b6e288a1b5cf45d4b5c72fceb5a4d64fb5582c3eb4cbe86fb4098ec8b3bdce26b398956eb2ab3aa7b2754e97b1c24a7fb1227ec1b11c225ab044a1abaff01394afc067caafbc9eafaee51bb2adf88a58ad87244fad4d9ebcacd84cc7acbd1471ac5bd2c7ac52b293ab965530ab05ec51aa69b3e6aa5056b2a890d603a86871caa7ad766ba5d11986a46037bda4086663a401d783a36da1b9a2f4d02da1d88848a1c4a359a1bba7cca13bc272a11191f4a0d8e4b19fd86ce49f22ad409edafe179ed902429ed0b86f
  | 7, 6 => 0xdc9f5b07da706628d9c529f5d8c02ba6d7eff94dd74b9fccd739dc77d70b250fd633f60ad600ba5dd5411c2fd53a5323d4faffb6d4a27a0dd42cda16d40d082cd3fe8630d1f036bad1d9f268d1172375d0344fcdd02833bad008803ecf1008b0ce7fff8fce5dcd96cded8847cdd59e19cdcaa175cd78b763cd679067cd3d5fe9cd333cd1cca371dacc478247cb505e02cac3a190c9e3a425c9af3318c8395986c6e5d93ac6e1bd74c65511a7c639282cc5e44d54c526a1a9c4aab6ccc490a242c37c0453c2d5e48fc22a08b0c18604b2c16ce0f6c11c134cc0ad0e6bbfe8a022bf9f4a40bf9eb5febf96f89dbf6b8354be792b0cbe1065d6bda6d551bd188341
  | 7, 7 => 0xfa6d2ca9fa0eb0fff9d7a988f8aa079bf7cbbf4ef78a13eaf746a627f72cb833f6819ca5f5edb246f55246cef54c801ef4cad83af494a606f441931bf4119e02f3e928d1f3709640f3412ecff287ca2ff264f621f0b3f493f0b3b958ef728f91eee682d4ee5c41c7edb5ee6dedb1d2a7ed73e364ecd489f7ec1a5c24ebe9a055ebbf6fd7eba172a9eb3430dde9d6bf0ce9d2a346e97b99cce8d49d57e8314373e7ee5fdde79dce45e772088ce74256dbe6d61eabe5cf861ae563cd62e53d78f1e53031e4e4d7559fe4cb9d88e37f4679e36622a8e32cc6bae123dac1e11b01c6e084a31fdfdf8bdfdf5e8ecfdebbf3e3debad3e1de1e15cfddf25f6fdd6ea5da
  | 7, 8 => 0xff76e918feff169ffc86c718fbb3eaeffba9e25dfaa06856
  | 8, 0 => 0x2406283b23c8f7f12337f35b22a83ace2276c64522643afd211ed87820e76f151f233dd11ec5cdd51e7a9e281e6c691a1dedaf2f1d29cf891c429a3b1aea0a4d1a69146e1a017ca4194af0fa19056fde17beeb9216fa6d0e168f19c115ecdf7b1526407d13e03d4012afea6011f56dd811a74fbc11337061100673930fd78a7a0f3fa5900ebc67fb0dd52f760bfe0a830b0609310a1fa6d609d68ccf09b19a3509362f25090539cd0833f08108132e7707db97c807d6e69c074f616d06313f6305dedabf053879fc04d9263804c063540449746d03c5ab720373a72902aad2c5029f3d0302364b0c011ae94c00e490f200e34df10028e6e600274461000825aa
  | 8, 1 => 0x41063c8740fbaa5140c7e70740bb737440656172404f1c0b3fa2db913ef803273d5b38783d4653de3d421e443d156d413cecc7523c82caf53b833cf43ad1ad2e3a5d6d8d3958a0f3394f079338e13390378e462f37839df3375cae6736b8da2f36a4a3bc36749073360b263135d682b235758c3a353ad8eb3539ee0d3517af45346eef69346df12232f7a62632624d2e3209bee430ef0df92fd2b83c2efd20052ee480802ecb0af82e5ad0f42de250752dbc729b2c54b4db2c15bd4a2b745f432b6edaf12a23fcd82a134ad929c14690298a64c92946da27292cd5a028c93b4a28775138281f5435264ef7d72603f20d254a64ef24adcced24582c842417f12f
  | 8, 2 => 0x5d220a4f5cd9d4965ccd19515c5a729c5b75e7395b642e405b4e31865b104e755ad971495abc8ed05ab1743c5aa50f2358d9d41758afec95586cdc5d57897d185709eed657071c3856f6dacc55eec6f455ca6f1f54faa4b653064a7252f4ce4052d9dbb352c743405288adbf526dcb4f5169f3c250cbe84550a5f51e4fd860234f47666b4f402cf04ef8d9b44d654bd94d4d1ae64d1f0d0a4c976bcf4b7de2204b68370a4ad6c4c949e3d24e4999d4f8493fdda9479eb2bf4745eed14732c7a14719203d46a00c7e46710d20466ebc01462e36a1455186bb454ab35b4518904744fac76444bce07c446905d643007ac44273a13c4210a9cf416b83fa41270551
  | 8, 3 => 0x71df654071246430709f29e06ffb47d66ffad12e6ff842d26fe72bac6ecbe70b6e9f6f316def1a866ddf9bf86ddf391b6d9049156d7021b16ce1db266be756ea6be59fe46bdfc9916b6945db6a9ca6ba6a865dcd6a43e06669b050426990f250698745fb696c7d4d6905f1de687be4eb686b79bd6865a01267fd978d67d1ec95679d2e7c661c891c65a9e55465a071736589e6d0657e3cb1653f8376650d018564fe0ced64551b28640b0b2163e0daa36388f31c62e4a824629d57ab61ea5a3f61acaf40619d587e615fcb716151ec7461437d3a610435b360e2837260de9ed760800df65faa0f485f9c88fb5ecd2f0b5ec4e5225dfdfb1f5df314645d85382e
  | 8, 4 => 0x8af104c38a80765f8a59084f890870db8836d176882cc92987d44ae6878f7c00878bfb7786df1b5f86ca8c498679d8ee85ac8cf985618e778552cf1785096e75848e7339847d64f5847427a684554d6183f51b85838f11738335bccb8245fc6c81a96b4a8166b81281544ac580761e00805cdfa17fd0a08c7fc58d287f07cb617e66cd0b7df89e587d7af2fe7c5cd0ed7c5b23ec7bf5a68f7b560a617b0689127a73dcc579eac4a479925e6378bbf1df781b5a2d775fe21d771805597703944876f5200b76ce8273769239d8762e800a761042237583527675799391748f851c7432ac4a742490e173f5bfea73f2d57473ce2ab673c806ee739aba4d723112c2
  | 8, 5 => 0xad2b887fac905a35aba72f48aaab0016aa8f5ebaaa57ed2ba9dcb0daa9167427a8adeb37a85be6eea7b45779a787170ba7325707a6c36e48a676e48fa624e046a6132c8fa54897d8a5131d6fa503ab16a390573ea22ad984a1f93924a1b7ccb9a0580e3aa02f27bea01ea3699fdffdca9f7083209e7fde839e6b37349db428559d88b8ae9d1ccf2c9c2db8489b53d3019af4a6149a1f04419a1ae87b99e605dd99a889eb98a02c33980b9786973ed5bb971b78fa971576b396d0746a96598bf095f6170295cf9faa95beaa369575775e92e93b1e916cbbed90f3b9b0904481bd8ed83cbc8dbb17a38d8d8c8c8d7050208d217f1f8ca08ee28c564a1f8bd5dd3d
  | 8, 6 => 0xcf7e006acf539ec1cf3c511ccf2bfc21cd087d4bccf7257bccaea0ebcbf8a2e1cb9ed109cb4cccc0cad798a1c8056c20c78ef939c74fc98cc6961c3bc5b466f5c4c3a943c3c94e1ec2838668c24a4dcbc23db30dc1c7c6d9bf932072bf203be4bf043721bee9bc69beaa9bedbea0b357be46a967bd803bb0bd29a123bca839f7bca76cc7bbec2fc5bb73ec4ebb4b2d4bbaf6b536bac7e909ba6412eab94a71c2b917cd8fb91526ddb8d96746b8c5c946b89cf869b87c35b6b7bcff6cb7304f88b6c6f64cb6b87180b68da774b5f3d32ab36f1e86b359fd8cb2b08fa7b1c03c6db1835a13b12b8a76b0ba412eb07988ffaec60e88ae13f666adeac070adb40031
  | 8, 7 => 0xecdca221ec02065ceb937f53ea6b2033ea5ac554ea52f08fe9c11186e98d012ee90c618ae7b46f4be7919837e646e807e5b9d19ce5b3348ae5439b84e4f1973be4ee52bee48b24f7e39c45fae3693597e2b31bb3e1daa23be052c65fe04b7191e02ff8c6dfdc66f4dfb9ecf3df632782df333469def13f23deea97d0ded08536de2301cdddcd5c28dd82e64bdd4e61d9dcdb46dbdcae7700db9cc1d4db8792ffdb1011a3da3e4308da3bba91d9ce1a0cd9572f2ed92f797bd8a178c2d8a058a1d85ec19bd7575791d74a8cf3d744e4e4d6d9413cd5a17579d513864bd4a765cad4950c5cd3803890d3360f72d2ef3c3dd2cc32a8d12c9509d0cad57cd0a58c92
  | 8, 8 => 0xff4ee851ff42f187fea82cddfe1aa226fdf36a02fdcbb131fcfd74c7fc959272fc53be82fc481500fbd7cab9fb7f6cb6faea3f8cfad91c3efa8ae9a3fa3b72c5fa15893bf9cf5244f9305a69f7984b9cf7705476f65a6128f60d202bf5fca222f589f083f52ca743f4ea3e47f4062968f3f7ad9df3b5d1abf3481209f2d80fa1f2355aabf1714c2bf1585dc2f11ca230f0cb414af08bbb4af023cf4beffe5403efbf048eed87fde6ed407379
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fc56e85b2c2f82f95ac905a35aa83b7fa9222e7707be7163e7b9511f56992b6f763e0daa3475dbbe83dd5d1c136c21e2330be63352eaf1240227957f719d937850542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xeaa008218200000300404000010020400210c0200e622a8a182000c430080c000010020400000c0101001806210180000300404006218040600000c01000000040081000002004082c802086080000080102800348218200000300402382082a6090003904304001086010000000200408000010020400000c01000000040081400c8410c10000018020000000c0100000004008137081054c10000010020400300c4203
  | 6, 1 => 0x180201c0415043040aa0082182000003004000000180203844010130400000400810000020040b908aa2860900455043040000040081054c8300c12080d20060800000c010080190821824000a410c12382088060800000c0101
  | 7, 0 => 0x28001232081000001802020010440204000000000100100410810008000c4080032104204001b04090200000200408000000000200000c0103000000308180000000014000000000000000c0101000148210200000000008002c824408000008410000000000008000002840c0000000000000000000200000000028000000001400802084080000000001001b04a90200000000014000000c20600300c4203
  | 7, 1 => 0x1900110200019048810008aa0840800000c010000000000008000a008810000000000a00000c41030000000002800c845481000001082000000000002003008a90200000000004000000000000350c820400000070818000000000c000900c408003001520400000600808000030040c00001882060040104204000280a902000000000000005004408000390020400024821020000000000800000000020000000005
  | 7, 2 => 0x1403102000d8154810000018020000454022040030880902000d435481000000000060000000005000000b0818000000000800000042060000000005000000000080000000000000001c2060036095204002000b10200000000014000002c2060000000004000000000100000000000000000000400000000010002401102001004108100064180408000000000500000420800000000001400802084080000000005
  | 7, 3 => 0x600818005904881000001802020000000002000000000100000000000006018840600000000030001c09102000000000040000180206000000000100000000028001201881000c21aa40800000c01030000000000000000000140000000002000380a204000006008180118104810000000000a00000000000000000000800c80188100000288206000000000500000000000000030040000c221a4080000000002
  | 7, 4 => 0x10000000000000802084080040104204000000000100180434810000902c408002640e20400000000010000020040c006402c4080000000000000000000280104054810000502c4080000084100000000000000000000004000000000000320152040018a621020000030040c0000000002000391520400200809020010c434810000000000a00000000050018062101800c803881000000000020045406204
  | 7, 5 => 0x620818000025040c000001c2060000000005000006408180000000004000000000a0000000002000322a1020000030040c000000000200000000010000000000001804548100000000002000000000200000000028008105481000001002040016412204000000000080195400810000000000000008152040002c8a902000000000080000108200000000000000000000008000000000000c212a4080000000001
  | 7, 6 => 0x8000000000c00c212a40800000000020000000000800000000140000000006000690020400000000018000e054810000c824408003600a20400000000028000000000c000000000400049002040000c0a90200115450810000001c2060000000000000000000180000000008006018840600000000010000000002000c84008100000000002000000000000000620818000020040c00052004080000000005
  | 7, 7 => 0x4208000000000004000000000a0000006103000004a08180100410810000b02a40800300c420300000000000000000001400000000000000000005000004a0818000032040c008020840800000000000000000001800d820481000001002040000000005001320710200000300404000000000600000000050000000002000c53108100000000006000000e10300000010818000000001400000000040040115204
  | 7, 8 => 0x8000000000400000000020000000000000004288180000000000000000000600000000050000000001800000000000000128206000000000100000000000001232081000000000000000000002000000508180000000014006420840800000000050000000001000c83008100009014408000000000500000000028000002840c0000000002000000000200000000028000001840c000018020000430c8204
  | 7, 9 => 0xc000002c2060000000000000000000100000000000000000000a0000000002000000b0818000000000c000000000a004100220400000000000000025040c000000000a000000000200132071020000000000800000000020004915204001900110200000000000008020840800000c81030000060080001004108100000000004000000000300000620818000a45481000000000040000000001
  | 7, 10 => 0x1900710200184354810000000000400001441030020082102000d8154810008aa2840800304c02040000060080000c80188100000180200006111520400000000000000020040c008c0824080000000000000000000080000000014008c00c40800350c820400180621018018041481000c6212408000000000400000010818000a008810000000000200000c0100000000000080000000008008002a40800000c0101
  | 7, 11 => 0x400818000000000400000000080000000005000280a90200100410810002082a4080000000002000000000280184424810000001420600000000050001c0910200000000008000018020000000c4103000000000080000000014000000000400314c8204003188a90200000300404000900c4080000000001000000000200000000014000010a206000390420400000000028000000000400001802060000000005
  | 7, 12 => 0x20009903881000000000040040104204002300110200000000008008020840800000c010100000000010010405881000000000020000002103002186410200012054810006402c408000000000500200821020000020040c000d2084080003802204000000000180000000004000000000600460412040000000002000000000000000000008000281520400000600800000002840c000300440800000c0103
  | 7, 13 => 0x508180000000014000002c2060000006103000000000080016008810000000000a00401042040000000001000000000140000000002000000000100000000000001405481000c02124080003806204002008210200000000004000000000400000c010100000000028000000000800002882060000000003000000000000100410810000000000a00000000010000040081000c031080c000002c2060002816204
  | 7, 14 => 0x2000310200100410810006418040800000000020000c0b1020000020040c00000000060000144103000004288180000300400000000000200360812040018a641020000000000c008020840800000c0100000000000280000000008000000000400000c41030000007081800c8400810000001c20600000000010000060080800000000140000000002000000000100000000000000000001400001882060000094103
  | 7, 15 => 0x3188a9020000032040c0000000006000000000500000420800000020040800001802020000000001000000000180000000004000000000a00000000010000000001001054108100060188406000000000000000010818000000000c00001902060000000003000000b08180184454810000000000a000000000500000000018000000840c000000000a000381620400000000010000000000800c422a40800000c0103
  | 7, 16 => 0x190206000000000500000000018000000000c00001802000015454204
  | 8, 0 => 0x800000000040000000000000005410400000090820000003841000000000060000000004000000000200000000010000000000200000000030000000001800004104100000000002000004110400000000018000000000000000000020000000003000000000180000400410000020020800000000010000001082000000000100000188208000000000300000000000000000841000000142060000000003
  | 8, 1 => 0x508200000000014000000000200000000030000064082000003544100000218208000000000400000000028000000000c000020820800000411040000005082000000000140000000004000000000400000848820000030040c000000000a000000e104000000708180000000010000001c2080000016103000000308200000058410000000c2080000000001000000000100000000010000018a2080000041104
  | 8, 2 => 0x600818000000000c000000000600001001040000082082000001504100000190208000010410400000010820000005841000000000060000016104000000000000000058410000000000200000000030000000002800004504100000024208000001210400000000000000000000c0000102208000000000200000620818000000000000002082080000016104000000108200000410410000001420800000c8104
  | 8, 3 => 0xc000000000000000c910400000000028000003840c000022a2080000000000000000000180000000004000001c208000000000500000000008000000000c00000000020000000000000000000180000000014000000000600000021030000000000800003044100000000000000000210400000800820000000000c000002c206000000000200000000000000000000000000000060000002104
  | 8, 4 => 0x50818000031040c00001aa2080000000004000008008200000038410000001c206000000e1040000003081800004004100000102208000000000000000030820000001841000000000060000000001000000000180000410410000000000200000c010400000000028000000000c000001c208000000000000000000018000000000000001902080000000003000000108200000314410000000c2080000000001
  | 8, 5 => 0xb08200000000010000001c20800000000050000062081800000000080000190208000001610400000400818000003840c000000000a0000000005000000708200000048410000000420800000c8103000000108200000000004000000000600000000000000000000800000184100000000000000000a1040000000002800002144100000000004000000000500000000018000000000c00000000000000095104
  | 8, 6 => 0x180000000014000000000a0000000003000000000280000000014000000000a00000161030000000001800000000040000000006000000000400000820820000005841000000000040000000001000000000000000000010000000000a00000c8104000000b082000000000040000000000000010510400000000000000000840c0000218208000000000200000808820000000001400000000040000104104
  | 8, 7 => 0x80000048410000000c208000000000400000000000000040041000000282080000000004000000b08200000008410000001420800000d4104000000000180000038410000000000a000000000100000000018000000840c00000142080000104104000006408200000000004000000000400000061040000000001800000000140000000008000000000400000000018000032041000000000060000000005
  | 8, 8 => 0x30818000000000000000000060000000005000006208200000000010000000000400000021040000000001800003044100000200208000000000400000000018000000001400000aa208000008110400000820820000025040c000000000200000c01040000005081800000000000000000004000000000000000000018000041041000000000020000002104000000a0820000000000c00000242080000006103
  | 8, 9 => 0x2088200000000014000001c208000000000300000620820000021440c000000000a000001510400000000008000000000c00000000000000006104000000a88200000000014000000420800000000030000001082000000000000000200208000000e10400000000008000030040c000002c208000000a1030000000002800004004100000188208000000610400000000020000010041000002002080000040104
  | 8, 10 => 0x30820000000000c0000000002000000000000000070820000000000c000002c2080000006104000000000180000404410000002c2060000016104000008688200000018410000000000000000c4103000000708200000000010000000000a0000000005000000000180000038410000022a2080000016104000000000080000000004000000c208000000000400000800820000000001000000000000000016103
  | 8, 11 => 0x284100000228208000010510400000000020000030040c000001c206000001210400000820820000041041000000242080000000003000000b0820000000840c000019020800000c81040000009082000000000140000000006000000000300000000008000035441000000142080000100104000000508200000000014000002c2080000012104000000a8820000000001400000000060000000000
  | 8, 12 => 0x200000000014000000000a00000c810400000000028000000001400000000060000006103000000108200000000014000000000600000021040000080082000000000040000182208000000000300000000020000000000c000018020600000000030000009082000000000140000000004000000000000000000020000000000c000002c208000000000300000000020000000000c000000000a000000a104
  | 8, 13 => 0x70820000000840c0000200208000000e104000000308200000000000000000000600000000010000003082000000184100000000000000001210400000050820000000001000000000000000100104000008a8820000000000c0000004208000000a1040000000000800000484100000000002000000000000000000018000031040c0000000000000010010400000000028000015040c00000142060000081104
  | 8, 14 => 0x20000000000000000000040000000004000000708180000000008000012a20800000c810400000820820000000000c000000000a00000000000000062081800000284100000000000000000a10300000000018000045441000002082080000085104000000108180000000008000019020800000000020000000001000000000040000000006000001610300000000008000000000c000000000a000000e103
  | 8, 15 => 0x60081800000484100000000002000000000000000000020000000000c0000004206000000e1040000000002800000084100000000004000000a104000000508180000000014000002c208000001610400000090820000000000c0000000004000000000300000600820000001840c000002820800000000000000000002800000000100000000002000010c104000000508200000000000000002420800000c9104
  | 8, 16 => 0xb081800000484100000000002000000000100000030820000000001400000000020000000005000000000100000434410000000000a0000000001000000000180000048410000002a2080000012104000000000000000008410000000000000000000010000084882000004104100000180206000000000400000000008000000000c0000000000000000000000000640820000041041000001902080000006104
  | 8, 17 => 0x4000000000a00000d410400000070820000031040c000000c2060000055104000008008200000254410000000c2060000055104
  | 9, 0 => 0x30000000002000000000100000000008000000000400000000020000000000c00000000080000000003000000000200000000010000000000600000000040000000002000000000100000000008000000000400000000018000000000c00000000080000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 2 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 3 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 4 => checkCutEntry dom_95 roots_95 9 s ws hint
  | 5 => checkCutEntry dom_115 roots_115 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 60 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 60 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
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
private theorem z7_528 : ∀ i, 528 ≤ i → i < 529 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 528 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 529 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))))))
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
private theorem z8_448 : ∀ i, 448 ≤ i → i < 462 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 448 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 462 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)) (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 39 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 39 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920567247695798518114947170304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105580__k11_aux

theorem PEqualNP.Outside.V_meta_105580__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920567247695798518114947170304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920567247695798518114947170304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105580__k11_aux.upper, PEqualNP.Outside.V_meta_105580__k11_aux.lower⟩
