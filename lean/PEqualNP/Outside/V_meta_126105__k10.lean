import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126105__k10_aux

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

def dom_24 : Nat := 0x1010101
def goal_24 : Nat := 0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff0000
def roots_24 : List Nat := [xs256.getD 3 0, xs256.getD 4 0]

def dom_34 : Nat := 0x500000005
def goal_34 : Nat := 0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc
def roots_34 : List Nat := [xs256.getD 1 0, xs256.getD 5 0]

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0xee44ee44ee44ee44ee44ee44ee44ee44ee44ee44ee44ee44ee44ee44ee44ee44
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0xffff4444ffff4444ffff4444ffff4444ffff4444ffff4444ffff4444ffff4444
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0x44444444000000004444444400000000444444440000000044444444
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0xaaffaa00aaffaa00aaffaa00aaffaa00aaffaa00aaffaa00aaffaa00aaffaa00
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0xc0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0xff00ff00ccccccccff00ff00ccccccccff00ff00ccccccccff00ff00cccccccc
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0xffff0000ffffccccffff0000ffffccccffff0000ffffccccffff0000ffffcccc
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffffff0000ff0000ffffff0000ff0000ffffff0000ff0000ffffff0000ff0000
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xeec4eec4eec4eec4eec4eec4eec4eec4eec4eec4eec4eec4eec4eec4eec4eec4
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xffffc4c4ffffc4c4ffffc4c4ffffc4c4ffffc4c4ffffc4c4ffffc4c4ffffc4c4
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xaaffee44aaffee44aaffee44aaffee44aaffee44aaffee44aaffee44aaffee44
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xc0c0c0c0c4c4c4c4c0c0c0c0c4c4c4c4c0c0c0c0c4c4c4c4c0c0c0c0c4c4c4c4
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xff00ff00ee44ee44ff00ff00ee44ee44ff00ff00ee44ee44ff00ff00ee44ee44
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xffff0000ffff4444ffff0000ffff4444ffff0000ffff4444ffff0000ffff4444
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xffffff00aaffaa00ffffff00aaffaa00ffffff00aaffaa00ffffff00aaffaa00
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xffc0ffc0ccccccccffc0ffc0ccccccccffc0ffc0ccccccccffc0ffc0cccccccc
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xffffc0c0ffffccccffffc0c0ffffccccffffc0c0ffffccccffffc0c0ffffcccc
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffffff0000ffccccffffff0000ffccccffffff0000ffccccffffff0000ffcccc
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xaaffeec4aaffeec4aaffeec4aaffeec4aaffeec4aaffeec4aaffeec4aaffeec4
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xffc0ffc0eec4eec4ffc0ffc0eec4eec4ffc0ffc0eec4eec4ffc0ffc0eec4eec4
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xffffc0c0ffffc4c4ffffc0c0ffffc4c4ffffc0c0ffffc4c4ffffc0c0ffffc4c4
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffffff00aaffee44ffffff00aaffee44ffffff00aaffee44ffffff00aaffee44
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffffffc000ffccccffffffc000ffccccffffffc000ffccccffffffc000ffcccc
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffffffc0aaffeec4ffffffc0aaffeec4ffffffc0aaffeec4ffffffc0aaffeec4
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_24 : Lower dom_24 roots_24 goal_24 1 := lower_base (by decide +kernel)

theorem low_34 : Lower dom_34 roots_34 goal_34 1 := lower_base (by decide +kernel)

namespace S_7
def pairsG : List (Nat × Nat) := [(0, 2), (3, 7), (4, 6), (5, 7)]
def r1sG : List Nat := [0, 3, 4, 5]
def r2sG : List Nat := [2, 7, 6, 7]
def mpG : Nat := 0xf
def pool6G : List Nat := [3311470248450]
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
def pairsG : List (Nat × Nat) := [(0, 2), (1, 9), (3, 11), (8, 9), (8, 10)]
def r1sG : List Nat := [0, 1, 3, 8, 8]
def r2sG : List Nat := [2, 9, 11, 9, 10]
def mpG : Nat := 0x1f
def pool6G : List Nat := [3311470248450]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 2 => 2
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc29166d0a2749009
  | 3, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0af00e0ec0ca00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x68882
  | 3, 0, 0 => 0xcc3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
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
  | 0, 0 => 0x6c1880
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xef7eae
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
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

namespace S_19
def pairsG : List (Nat × Nat) := [(0, 2), (0, 16), (1, 17), (3, 19)]
def r1sG : List Nat := [0, 0, 1, 3]
def r2sG : List Nat := [2, 16, 17, 19]
def mpG : Nat := 0xf
def pool6G : List Nat := [3311470248450]
def xsM : List Nat := roots_19.map (· &&& dom_19)
def goalM : Nat := goal_19 &&& dom_19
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_19 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_19 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_19 goalM u ys) : RunD dom_19 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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

namespace S_26
def pairsG : List (Nat × Nat) := [(0, 2), (0, 16), (8, 10)]
def r1sG : List Nat := [0, 0, 8]
def r2sG : List Nat := [2, 16, 10]
def mpG : Nat := 0x7
def pool6G : List Nat := [8830588030978]
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 1 => 9
  | 2 => 9
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xf25801aac696238f976b28546ebc5cb863a82ecf4dfbca2f4b9241132179cac50f8b5999
  | 2, 0 => 0xdb5482f2ac2987b778668e326c9f4fa563a82ecf62ba299236382a282d410952022a28e7
  | 3, 0 => 0x78668e32
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0940014028000005000400a0a0a0141410128280005040404
  | 0, 1 => 0x80808080140000028002d040504
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0xba2292282722262252242322102
  | 2, 0, 0 => 0x1b9318b316b303b2026215b331b3216326b3
  | 3, 0, 0 => 0x16b3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 12
  | 2 => 16
  | 3 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 27 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x900800
  | 0, 1 => 0x1c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf04dd5
  | 0, 1 => 0xa9d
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
  | 1, 0 => 0xdd5bb544
  | 2, 0 => 0xf21a14a7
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
  | 0 => checkCutEntry dom_24 roots_24 1 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_24 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_35
def pairsG : List (Nat × Nat) := [(0, 2)]
def r1sG : List Nat := [0]
def r2sG : List Nat := [2]
def mpG : Nat := 0x1
def pool6G : List Nat := []
def xsM : List Nat := roots_35.map (· &&& dom_35)
def goalM : Nat := goal_35 &&& dom_35
def NN : Nat → Nat
  | 1 => 2
  | 2 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0x60fc7154259f8fe3
  | 2, 0 => 0xa0489875
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00000000f0000000ac0000000cf0000000ca0000000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x68882
  | 2, 0, 0 => 0x1103
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 10
  | 2 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 36 (i % 8)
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
  | 1, 0 => 0x6cb49b57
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_35 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_34 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_35 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_35 == dom_35) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_35 goalM u ys) : RunD dom_35 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_35 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_35 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 2) (h : RunD dom_35 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_35 roots_35 goal_35 3 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_35 goal_35 := by
    have h0 : isConstB dom_35 goal_35 = false := by decide +kernel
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

end S_35

theorem low_35 : Lower dom_35 roots_35 goal_35 3 := S_35.noCircuit

def isoMv_25 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_25 : Lower dom_25 roots_25 goal_25 4 :=
  lower_iso isoMv_25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def isoMv_38 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_38 : Lower dom_38 roots_38 goal_38 3 :=
  lower_iso isoMv_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_42 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_42 : Lower dom_42 roots_42 goal_42 4 :=
  lower_iso isoMv_42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def isoMv_50 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_50 : Lower dom_50 roots_50 goal_50 3 :=
  lower_iso isoMv_50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19

def isoMv_56 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_56 : Lower dom_56 roots_56 goal_56 4 :=
  lower_iso isoMv_56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0, 3, 7)] (by decide +kernel) (by decide +kernel) low_11

theorem low_23 : Lower dom_23 roots_23 goal_23 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f0, 3, 7)] (by decide +kernel) (by decide +kernel) low_19

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 2), (0, 16), (1, 9), (1, 17), (3, 11), (3, 19), (8, 9), (8, 10), (24, 25), (26, 27)]
def r1sG : List Nat := [0, 0, 1, 1, 3, 3, 8, 8, 24, 26]
def r2sG : List Nat := [2, 16, 9, 17, 11, 19, 9, 10, 25, 27]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [3311856650754, 28699408732162]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 2 => 1
  | 3 => 30
  | 4 => 57
  | 5 => 19
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5aec34e
  | 3, 0 => 0xf978aec8eb35106ce7728f6ce6fa57a1d2a98cdccf239f06bce7807eb72d7098b61f5c2dac965f87a5b6a2e9a0120a6f991a3262922799f2910261e677671dd876eee60d713f38bd6a17a96b699f71a05cd1434d53d789df4b81ff404b09c7752cf2f2121c752de81bdb58be19b282bb0bc1021108e624f1
  | 4, 0 => 0xfdbe061bfc98ce0ff3a1326ff27bfa63f220b078ef76d664eb75b2d2ea7cb964ea507ac6e3275e73d8b08dced5ae1594d535ddc9cce38afdcb9141e8cb190a1dc365c24bc2ed8a80c2e1d636c1bc9e2abc56bd3aaf46c7d2af0748cdad588f11ac32789da5d4f6f49dc132669ad1e5af9196d6ae90719ea28b17366c86753f20865c5c3686410af285fd0755747c911a6a5fbd6e6986e62766e2a6e9628f0e1a62343dd15dad2e564b64db0d41b4d0d72c622ece287deca724171a102265cf4c21ed97811b2e783a1a2aed311635995e101d7c030fa544380a16dee608e624f106d8a0f2
  | 5, 0 => 0xfe59022bfde0ca60e0c836d4c60a764cc1344ad2aeebf7899d824dfa9d277db17ca810b7747c911a6a5fbd6e62343dd1551e2d1139a061352668f2b2256ff9442543baa61a9db4f6085561ad
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0cf0f0c0cf000f00c0c0c0ca0a0a0a000000fa0a0a000000303
  | 0, 1 => 0xa0a0a0fa0a0a083030303f0f0f005050505f0f0e00f0f0000a000a00
  | 0, 2 => 0xf0c0f0c00f000f5050500a080a08f0f0e0e0000f0fe0e0e0e1010101
  | 0, 3 => 0xf0000f0a0f0af000a00f0f0f0af0f0a0af0f000fe000e00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x202
  | 3, 0, 0 => 0x22c46c0b4d8609b07031b4466188c8f11b08e362da6c32cc8811a88334a0067204cc50990623
  | 3, 0, 1 => 0x60930953621a6c320d84a1b060320446c98cd8479a1b235446690b4cc409c4623
  | 4, 0, 0 => 0x2911240111236107646248846148144e08344950d4324a8429062465c8340308130250d301928349460401062320ed24
  | 4, 0, 1 => 0x668834ca483428db246262346248b46448344956d4610624030883324ab46148344907646246d44dc884618834030833
  | 4, 0, 2 => 0x3b08344f08346146d4618a34db083448db643247640306d3030c332c47242917246248143248844906244c7034494704
  | 4, 0, 3 => 0x6162346148b44c47644917649a4a3420ede40322336748340308b3
  | 5, 0, 0 => 0x496241a8125221000491066494835024a41a24a41d940c2906804907640018419a6e520d40520e4804962344f4a41a812522d1892906a0624834
  | 5, 0, 1 => 0x1251b500649469a494835
  | 6, 0, 0 => 0x494834
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 14
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc330f02300f03f000cf
  | 0, 1 => 0xfc3073fc0f0f00c0000
  | 0, 2 => 0xfc03ff0030cf0ff8f1c3
  | 0, 3 => 0xff300ff33ccfe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffbbf52b1df001df044
  | 0, 1 => 0xdf77c53bfe20ffecab54
  | 0, 2 => 0xfd42b20b74ffcd5ff402
  | 0, 3 => 0x2aff354ffb7ecafd4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 31 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 31 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 31 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 31 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 2 => 3
  | 3 => 47
  | 4 => 73
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xedb894e0c4242dc09af78c03
  | 3, 0 => 0xf33c3c46ed766063eb75b2d2ea507ac6e930f144e69fbcd8e0e11856dcc7b284dc601b3cd4a6500ed04cba59cf9eb9d4c821faf6c365c24bbdf6f275bc1f2451b1b470b8b1242173aeebf789ac1e27bcaa639f809f770e5f9d232f2c937437ba86410af28615e30e80e2eaea7391efc762343dd161ab17585bafb685589807d54606bb053e9531ba382d6c8a36f2c253367a8a882d6374761d50a8cb1d0474111cd871001cc0216b1635995e0f827ff30f01e0e803e52a50036eaf45
  | 4, 0 => 0xd5c13dd9d5474334ce67779acb5d8de4cadceed9c1344ad2c10922eebdda3ffcbcd56fbcbc1f2451bbd62acaafbeff9daeebf789ae852fa7a98dd781a4ce4531a42aa177a313bcf59d277db19c9e57389a59ade4989f25a898895e3b96a2f66590815dff8e6c8a8f8a4d7071899afaa083fd08e77d49ef7c7be261b56e6b6996690eae5c6856b45663db3622630745e55fb0c1385b521c505539fef554c1c72a53f91fdd5128d93e4a75bfd349f520c8492f5b1b41f0f0ff3ee085f539a06135382d6c8a377c59b23734731c340535532f6cfdb82668f2b2254874642543baa624243124223e96a721b3afde12f907800d9cccbc0b3ffa390afba793085561ad
  | 4, 1 => 0xfe59022bfde0ca60f4087a7bf28cb0acf185fee9efcb76aded491bb3e8099122d7cef024
  | 5, 0 => 0xf4087a7bdfc18511de06fcd59dfa85c57ce430df6a603d985ca6efbe4dec47600650cdc405d02eb9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8000000300214408000a1000000000000000010000840000401020020040c0081100002144021481200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 2, 0 => 0x0
  | 3, 0 => 0x7727341811111a968807526542311121
  | 3, 1 => 0x191112157893795
  | 4, 0 => 0xa6694152b777717a727717777aa97baa
  | 4, 1 => 0x7771177a7774777a797bab6686797773
  | 4, 2 => 0xba7734a77
  | 5, 0 => 0x7abb77ab77
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 1 => checkCutEntry dom_19 roots_19 3 s ws hint
  | 2 => checkCutEntry dom_25 roots_25 4 s ws hint
  | 3 => checkCutEntry dom_11 roots_11 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 30 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 14 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 30 → Z 3 i = true := (range_split z3_0 z3_16)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 57 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 57 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 7 := by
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

theorem low_27 : Lower dom_27 roots_27 goal_27 7 := S_27.noCircuit

theorem low_39 : Lower dom_39 roots_39 goal_39 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa, 2, 3)] (by decide +kernel) (by decide +kernel) low_38

theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a, 2, 3)] (by decide +kernel) (by decide +kernel) low_42

theorem low_51 : Lower dom_51 roots_51 goal_51 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a, 2, 3)] (by decide +kernel) (by decide +kernel) low_50

theorem low_57 : Lower dom_57 roots_57 goal_57 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202020202020202, 8, 9)] (by decide +kernel) (by decide +kernel) low_56

def isoMv_46 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_46 : Lower dom_46 roots_46 goal_46 5 :=
  lower_iso isoMv_46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_54 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_54 : Lower dom_54 roots_54 goal_54 4 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

def isoMv_58 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_58 : Lower dom_58 roots_58 goal_58 7 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

theorem low_31 : Lower dom_31 roots_31 goal_31 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0, 3, 7)] (by decide +kernel) (by decide +kernel) low_27

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_46

theorem low_55 : Lower dom_55 roots_55 goal_55 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 2, 3)] (by decide +kernel) (by decide +kernel) low_54

theorem low_59 : Lower dom_59 roots_59 goal_59 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 2, 3)] (by decide +kernel) (by decide +kernel) low_58

def isoMv_62 : List (Nat × Nat) := [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]
theorem low_62 : Lower dom_62 roots_62 goal_62 8 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (0, 16), (1, 9), (1, 17), (3, 7), (3, 11), (3, 19), (4, 6), (4, 20), (5, 7), (5, 13), (5, 21), (8, 9), (8, 10), (8, 40), (12, 13), (12, 14), (12, 44), (24, 25), (24, 56), (26, 27), (26, 58), (28, 29), (28, 60), (30, 31), (30, 62), (32, 40), (32, 48), (33, 41), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (36, 38), (36, 44), (36, 52), (37, 39), (37, 45), (37, 53)]
def r1sG : List Nat := [0, 0, 1, 1, 3, 3, 3, 4, 4, 5, 5, 5, 8, 8, 8, 12, 12, 12, 24, 24, 26, 26, 28, 28, 30, 30, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37]
def r2sG : List Nat := [2, 16, 9, 17, 7, 11, 19, 6, 20, 7, 13, 21, 9, 10, 40, 13, 14, 44, 25, 56, 27, 58, 29, 60, 31, 62, 40, 48, 41, 49, 38, 42, 50, 39, 43, 51, 38, 44, 52, 39, 45, 53]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [38633734801922, 33114702221314, 37529928601602, 13323576869392, 4415730354690, 28699475183106, 30907055476738]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 2
  | 3 => 93
  | 4 => 667
  | 5 => 1091
  | 6 => 696
  | 7 => 190
  | 8 => 19
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdebcaf6747fe0171
  | 3, 0 => 0xbdb5f276bb72c364b8f4c02fb7794a51b5aba04da9f77a50a6cff1faa5a1a637a4a8eec7a0d9c305a0728f3a9f10ae9d986c3f58976fe7439507a0298ca22d9889f58cfc849031117c3321617ba078a978f86e9a7686e9f1731d74f66e26e3f36d7249196b404fd768a0d9ac639c841462ccbdf25add3b6758efb09456f57b2a53dffb1552d96a99519da50e47edfba53f0477483d8798f338abda71328c9a9b3057594f2f1a40ee2ee7575d2c539aba2a5d10c928b1176e249a4f342365ff692041c9981f33ef061e2389cc1dc14f60177423c816bd2dea16b13fb413dddeca12fd2a6c12f8bf9111545ffb10970870103de3dc0e59c11e09ee13fe099f1004
  | 3, 1 => 0xfe0840a9fc103089f832f355f5d9334ff4fe9a6aed57cde2ecc26b81ec33dd4ce9e2bc93e7fdc327e63937ade5551b1ee2f628abe2ed184de217b177dda9f754dcf4d34ad954233bd756b5bcd4c5c5f0d2c32ba1d079344ccd2d70b5cc1ebc5ccb77a8d4c95f3b0dc28609f4bdf00055bdcfd834
  | 4, 0 => 0x1794761c16d32b931663f9ce162dde0315f19f9a1588589c15672f2214f0f20014cf2ee114ca60f714aca84a146849a8146573081378d46c132c02d012b445be125be0cb111c532610fc07fb103de3dc0f8605de0f6563cf0efd58950ee15b190e8fcde30e668e780e50bf3b0def94fa0d694c4e0cb62f920cb4ddcc0c7707fe0c0fb4640b8d5ab90b11a38909ee522309e961fe09c7257809142daf08bd85fb0878d3310732e2c9071121fd070a6c9806d5e73006aa86a105b20e1c05960a8f057315fa055ed2e90514969504d628740485d0720370d1d10238cf9e02253977016a79dd01684df40112f60e010df29b00dd53cd00cb2b3f00819e0300463f96
  | 4, 1 => 0x3793240e3705326d36b3b35d35ea635b338e9bac334413d5333c368a32ad4c7c325c7b6b303678c92fe465522df5ace82dc84b2b2d1179782bb714d82b062cfb2a854d7d29bd6de42971a8ff2966ea692914a9b028b4c8fa287f293526834123267cb051262d07b325ce855725c69f8e25993dd124cfede6247aa4782423d51b240d5f2c2388077e2377d07c2290244c22237cd721ebc211206b9e491f9ee5f61efffc1e1eea80ff1e5eb9301cf390461c7f1d5f1c444a7a1c0412c31ba7e1c61b8387ab1afddf8b1ac2eacc1a6116f21a3451d01a2a7d6419c7f0081983522819318052191bab1f18fd7d2b18e029d418b8edd9189b90f4185f51a2183c94e0
  | 4, 2 => 0x4cc5ce5b4c92a6d84c85ba274c6886684c4e0df84bf330144b6460fe4b0feb524ae75bd84ad0db434abf487c4a9b29564a9949794a6faaee4a62491a49721892496df79e493ad5a04910038d48e3482848dba003488ff5014881abe5486268aa4801a19946de7fd4461d39c845d0814a45c386c945c142af44ae258243f0ebc5435bd5a34338730843057cf042ef0f6042e3d94e425dafd542424ae7420bd8f741e8781a419e485d4177d350414cfbf240c32793405e5906402cb77a402b501b3fe2013b3fb9e98a3f98b4643e5dcb263dbea4693d8864503d085d603ceba2fd3c489bb83b54b9c83b4a4ce33a5d03a539b96ac0390ecc4d3856a74937f34474
  | 4, 3 => 0x5f33b6315ea761df5e4d8d725e32c6725d6a3b575d2eff1d5d2701535cc4a3145c7f22da5c599c575c4260c35c31a6395c31a5c55bc5a1dc5b577f815afef2db5aa36c405a90f4685a25b6e55978f38259371c235931d4f5590e112958e680db58cda95757fc27265782bf695751b3ff572cf9c156ad5f97566dcbc0562a388c561e330056180ffe55b60dac55b5ea69556e163b556227e7555bcb4f553652e454f7f3f954f1e5fc54a0f08354878ed453a3a62e5322124752fd1e2e51c14195519470b6517747e55173cc64516f67135149e62850be69954ff9983e4fbe07834f6b0a094f38afd54ed745eb4eb5fd0e4ea7207e4e57b9bb4d66fd844cce2823
  | 4, 4 => 0x7925543c78ec6ea1787d1cab7879174a7826d9a577f7fe13775aabf276eb2c5676a18c64769656527681839a75c095d275420842742f5c277375c80c7364668e734b3168733e851a72855b5f723c37ea71ff38b171dd5b5c71d1d6f470eeb733704bc9d26fc0a0a16ebd82de6e7a64136e4af5146e435e146e24873b6dff38cb6d771ffd6d3cc6076d0ec5876b7ee4926b3c1a596a3655006a20331a6878448367f06785673ff823671b71ac66a4e6276699b0156690d3d6658807c36497eac5646f43026460b31f64427c7a640df24663f35dca63e7644463d808aa63aefd98636be13d62b0704b61e08b2861158e3560d90d0d5fbba1875fb16d8f5f7b638a
  | 4, 5 => 0x95e6fd5795a9654f951f78fe9476b51d941cf25a93e79ac7938a078b935c8e96934fa54992e6b244925eab1d911ca05f91155be490ea85d5908266b9901feb598f3c23358e826d048c7a9eb78c06c3cb8bcb95608ba63e4c8b60be128b49c25f8b497b8f8a701f9f8a580a368987fe8088539e378833c36388258c8e881689e687a9602a8721b804869620e486557e8686074cc2858b0ead83b15a248378f65582643db881eb0d7381cedb57818fcff3815ab6898157505980f87c1d806c9aa580638a478049506680119b807fe77c8c7fbda6557f5f4add7f16de027f1053b97eef6f257e71c5807d8825fe7c2b87547bfaabae7b89870279fd47b87951e4c0
  | 4, 6 => 0xaaa63dcdaa680aafa95af57fa94660c5a8f408f0a8c617d0a8a2699ea78460cca6f0a264a6efc364a6e83a3ea6d60a65a6cf0934a66e2a83a5662100a542b5eca51f19fea4c2be4da467ec89a419610ea3f49769a36630f4a1d960f7a1cdcd71a18e7551a1117068a0ef430ba031ab4b9fee1f989fdce21f9f899a1d9f5475cc9f346b869eb7b0629e8988089e8778fd9d799e6b9d4e86589cf687019c8193449c18e3d19b7eb2a39b09db849ada9f229a57632b9a4c2d199a34a0329a17846699605400995f67f799102d7498bed15d986bcb34985261af983736789816606697d812f9972a45d097026f6996f45be196c989ce96a091919668d519963b3226
  | 4, 7 => 0xc1721067c0d02155c09eab4bc09a4f3ec02c7ab3c017e0cebf5fc38bbf0d36edbebd81bdbeaf9d8ebe4de645be331d54bdb5b900bd162ac7bd02328dbb9caec9bb97fbe4bb86d311bb5c39efbab7ef9bb9c2d948b95f3c16b8e328dcb84390ddb7b76c22b6fa6ab6b6ed48a1b6a8d232b69c890bb67dad29b5b74b90b5792df2b4fddfd6b4ca37ebb47a40b9b476d8f0b45dab85b3c41884b39dc849b378c11db36b97acb32bee72b311c7e1b2c6da35b2662e03b259644bb2574db1b228c943b09650ecb0916cb1b014e3b0b00b99b8afdf7ae3afd6ffd7af84298bae1a8e16ae127cf8ae0d7a6aadcd256bad7527c8ac92d7b7ac80939eac54f127aaec71ed
  | 4, 8 => 0xdad7f36cdacd715eda3383f0d995eca2d987d905d922eaccd8e1528bd8af3192d831bea0d81e3d90d81a2b68d7404519d6edb5a4d66a3019d6102edcd60baaa8d57acc7bd4f0bb64d46826f9d443e878d3afd787d38065c5d365ccc2d34e58aad34b416ad32d13b4d32c1615d2c98e44d2884357d24c6af6d24ae1a7d1f0b5edd0ac3530d048e913d0434930d0030c95cf9dc5ffcf241af4ced88caace8d1c26cd2311e5cc73af5ccc5a8ed4cb80470acb632e7cca5daecbc92f9631c919a552c9076f9ac8f0e94fc8428a99c828df96c7d365fbc78c6d00c6e304c1c6b310c1c5f8425ac49d02d9c47a760cc4583d70c2d5610fc2b689cbc1e8e268c1ae851c
  | 4, 9 => 0xf4bed1e4f499ebcdf46bed24f43bd3a1f33345abf2e3f721f2006349f1e61241f14ea202f0298623ef67aa8cef406d05ef32aac1eea89211ed600670ed013621ec2350aceb9e05faeb2bc755eaa54fe8ea893b9fe8e38696e7c64f5de7039d67e67ee1b7e6255175e6157304e5a05e43e5990c8ce598011ae56baacfe4de33a0e4c89183e48907f4e429ec58e41e67b2e41b4d04e3f54550e35a747ce3201069e28e7509e2863ca2e1c4f9fce164f0dae15ebfcee15c78d0e1581221e0d6f39ce0b80954e0b5cca4df86e62cdf25fedadeed34f0deaea89bde3becfaddd9719addac893fdd47172edcf4d34adc91caeddc3d1982dbf1a5efdbe40795db19d512
  | 4, 10 => 0xff4e6c45ff11852bff0d7979feda4d85fe7b7947fe60b056fe51a310fd3dafccfc8f7644fc6ae0fbfb9b8929fb40e7edfb1f7000fadbd2acfaacb37ff9f81e5bf98bd7bef98a612cf9674a0ef93db97ff91f458ff7cdb0e4f7122218f6ab402bf5ff9a5df52bc3f4f4cad0d1
  | 5, 0 => 0xd213aee0cfd9f000ced4dff0cd9c7180c8022850bfd24040bf31c6d0b9dd7a20b006ab10aab4b9e0aa97dcb0a5528f909f587ca09f40b4809ebedb109b7cafe09ac527309832fd1096cfa530955f72408b39fa00840f88308038a9007f4d8f907e0401807d50a0607bb672107619faf0712f088066b3bf306680d0a063fadc405cf97bb0551c4b505475fde04b5510004a4623604801864047d38ce0464bbc9043ddaa803e69bcb03c40f13039ac52003140edc02fb6d2402e9d27b02b88b2c029aed4b027477260236afbf022ab21b01c4fdee01b7217b01a54c0b01a16c3d01684df4013decf90112ce1100cce12800c4fd2500b5076f008fccd700629fc4
  | 5, 1 => 0x2096ba6920237853202215df2013caec1ffda3bd1fcef60f1f95f1241eea80ff1ee64ff91ecbcda31ec62ce61ea9fc551e114d461ddf63f11d9eb0121cdc64d81c86b3e91c6d7afb1c65e11f1c3c30871c3317251ba29d861aee98df1abebe421a371f5a1a07b84218eb5fe618e029d418c560e318bb3c31187a4f971874d5ee182714ba181a484e1802dd0e17f0e79c17ce034817cdb8bd1794761c177d031117456d5c170d61a216eaf433168c7b5a15f9131815c7c94915a8e2411566b1d713f7f59412aa205d11a23dfb1185047e1150c8b41124e5c7110ff0b810b0796910a49cd2100e0a750f6d03f80f607e7b0f0b1cd30e8a70700e4caf850de600f4
  | 5, 2 => 0x325f22c4323ebf22322df64b320420143202f6d731d8b980310e1b3330f82a5430abdd68309f13b0305e3dfc30030f122fd2b58c2fc312922f8779612f55742f2f23e7652f06270f2ed49f842ec189c32e8d94962df7e6d02ddd84f92dd18b592d3cde302ce482cf2caf5e462c935ab02b8428c12ae884392ad090a22ac399bd2a9f07b42a5dbd2f2a4ee12829e21ae5298d0a1e2968def82878d440285042c82823be0927f665d027b633182790ea3e273d1f2126f0f9e326e8190326a59d23269c06bf268bbfe925d3091f25ca103125943e02247f5df3242565f823deae822328a2c2229c18b621f5213f21a15e4a21845527216d4be120c6eda820c1adde
  | 5, 3 => 0x3e78bfe23e2533e73deeb3de3decb80b3ddabeea3dcc261d3dac3b403daa6a213d59517d3d1d44113d0b1b833ca4c1d93ca348133c7944a23c2b50353c226d7a3bbc7f1e3b8e5c893b83da0f3b7a9a593b4a4ce33b2fccbc3b1a3dc93b0bb3a03aa6d8233a86820d3a6c064d3a5d03a53a27c80d3a04cb8439f22ac8398f55cb396831c3394e9771394c773938b1f938389123bf38658623385ec25e3821ce3237adcc5b377c4b0136eca3c336bc4fa036b6830d36380e9f35f7637b35f6cbe735ca517035ada872357da9c3355924e835069f7b34c5c77f346027bb3452345e343913d6340da128339a196832eb306f32c469f432c4022f328cca89326c7b40
  | 5, 4 => 0x4c06198f4b93702a4b88eef24b317eb94aa67ebc49a37efe493ad5a049337b9548dde9af48adabcf4881abe5484fa4a8482bfc5548226bfb480899ba47c8567f47bc60dd479cd76946beec38468d2d9d46893901466e6f0f462d5df54626c1b6461a71fc45e7601745aaf80645a326de459bc295458b0e4144fcde2c44f760e444d1f53844a9b94b43d3addc43c28c9743b0244c438cb83a4351124142e7104a42b310a2429decd5424a8b0641f1fe60419ec32d41953ab84180b28b417471a441506c1e4118c26a40eea3ad40e6bf264034e702402b501b402a27a84024e07a401043a23ffdee5e3ffcc2923fc231683f9b02bc3eef32ab3eea51dd3eadc9d3
  | 5, 5 => 0x5b11caad5a3e3ced59dee84b59cada8b596b57ab591320c3590ce7e958d066e158c0500558793355585fca7b5844030758080b255800291d57d02cc95773005e56b27c1756744214566bf3e3565fdacd5642a15055b08e63558e9047556e163b545d4a86542fd18c541e1b4d53af309b53806a3b5373213b530a4c5752c6a65a5267c0a15194080f5150d7855129608550921a5b508679205077bbe05073c9eb505179554ff1735b4feb34b84fbe07834fa4d45f4f7b4e514f4499a44ee3730a4eb80aea4e7567d04e5d66b94e40e6414e1c26054e1393f64dfd97114d97f1ac4d76861c4d601bb34d0102924cbd34d34c9ddcea4c92a6d84c885a1a4c7b19f1
  | 5, 6 => 0x6b8a91266b5d3a126b24518e6ad8ba926ac68cb96a6900116a1754a069e334bc69c6d6d56948fedf68f6b90468e302ca68de18f868a9b04168a6141e683032a967abedb26704a70566c0ed0966b0b1da661e7db2656e01fe6536895264a47a74647b3183644965fd63b15a34635ade78631e92d962b5a8b2628b388162871c886263a09a625db3fb61e632fd61cd074461c8e00b61c0693861731a08616a5cc06145cf106117dc8d60e1ecf05fb7c0c05fac35e65fa20db85f83f86b5f7255e55ecf21705e27d0a75de9d8715dde37db5db263105da930ca5d9497e95d452c925d1e083d5cc3047b5cb3a1575cae846e5ca955d35c7870cf5c1a58a35b7b5e14
  | 5, 7 => 0x7c9c70d47c0ea3c77b835f317b5486ff7a6b45447a504ee67a3bb6057a3a65cd79e1388e79734cfa78f34a0078da8cfd786975297808676977d7ae83775390767743e8d176d139e676bfe01b76965652764802917645137a75ce19fc75ad47f67579864d751bdace74effb0c74e423ec74e154917494b49474558d0074489e037429a0b273d31452734b316872f0288b729d7382729949d17253c99771ccd725702bc1a66fed5c4f6f5ca4866f2d1b026f0c7dfa6f067bb26eefa6ff6eeed5fd6eb4b80d6e9c6baf6e97b8a16e54d70d6e45d8ff6e40b18a6e0b41e16d90931e6d1ae8076d01a07e6cc0edb26c8dd6786c32e2be6bcad3876bae96b56ba5b5d5
  | 5, 8 => 0x89ad0c7a89809056893d7a86893a553f890c649888dc2e8e88c539e1888180d6884cf2e3881f02e188047bed8804582e87e9f3df87e24e9086f3033a86af9b32863d3e32863c84068627770b85aee7fb852e20bd848bb1c98488f755845da2618431e8f483e297c583e07a6b83bf95d783a2cb068379347a83620cad8314a34c82cb7fd78289c2ef8203770d817dff20815f079181538b4f814a6eb0809772db809073f3804b1e36803dd6a48038372b80319b0d7fb1dce27f89b94c7f2effa47f23c9927ec268567eb1b0957e6950f37e0a140b7df57aee7de57da97dd815da7dd0249c7dbc95537d939d167d6d5da87d6113987d55bf4a7d45b4247d430985
  | 5, 9 => 0x98a6c657989b681b98719609985244a6984fd5b197ec86279704c3ef969d869d967b79899646905695e6fd5795e58296958ef51a95207815950d999b945b051e944dade3942124b793faae9293dcc39d935cccbb92fe83139263879c925b0e53915b163491502e019145f6ec913f4f33910a8e5b90a15ced904e0104902f0e3e901f065d901901398fb923558f268b7d8f1310d98eb112b48ea24af18e995bf88e73b9e48de3ade98dc915ea8d23c4e98d1a6e888d13eb1d8cfdeb0f8ce999278cb6b9408c8acc028c79fdaf8c6466838c3e67808c2c908a8bcc8f858bada7558b5af80e8b43b0a68b2f8cfc8afa8d318a7c6d338a60a5278a0201d989c2c1b8
  | 5, 10 => 0xa83ece1ca83cde08a7c0863da7bed4d6a7986e8ca75dab83a746b8ffa72bc1cca66eefd9a660235ea6570d76a6418e1ca63d08cca605d126a57d26b1a5728d5ba52628d9a51fa4d7a51451e3a4c8f088a494a607a43057c9a3deed36a3ba4fbfa3ab9981a378a973a26fffe2a24f4574a23b88a7a1c7f807a197efc2a18deca1a1568b96a1301571a0e90a83a0d5d3b1a0a0a363a052479ba0352c4b9fd634619fd1c9769fabd1819fa6802f9f71a9109eb7750e9e0eb63a9de054269d7f1ec29d7953d99d70b8ae9d1b544c9cf0977d9c6c39779c0bd0f79bdb60659ba4fd799b67b0b49b2298d79b09673d9aa72aec9a7f33f69a4c2d19994970e899438ef0
  | 5, 11 => 0xb4a72689b4a4535db48cd6e5b45733b4b437ee57b3fd9b3ab3c41884b3abe20bb39a9c36b366bae1b2e17ca8b2d64696b2c5e0dab2c06a9cb2563a01b24e2ff0b1bf3d50b165bea8b150ba50b1294db9b0ee888fb0cb1241b0c1cd2ab0ab829bb06030e7b040edacb040a2c9b03d3989b022a1b6afa456d2af84298baf7e755eaf35961eaec54ba3ae7c282eae6e448cae6c0f9eadb455d6adaf064cada61c46ada20bcbad487b09ad42c677ad2ea777acfeec8dacf02c06acc718e1ac7f661eac604171ac54877eac4ef8e0ac0dfa90ab4b48f5ab32d3f0ab0d28f6aaba5457aa754006aa3c34d7aa3647b2a9ef9beda9c86c94a9c6fd1ca8dbf7f4a894f614
  | 5, 12 => 0xc2acef42c25b034dc1e73a8fc1cafef1c1976aecc1445313c1268f75c11059f7c0c505ddc0ac2e59c07ae48ac0344edfc016e387bf61446bbf24ca25bf10a976befad30ebe9e631abe4c50c2bdfcb802bdf69500bceff78abceabf82bcc6043bbcac8ae9bcaab122bca37a8bbc86410ebc6ebba5bc6613d6bc58b0a4bc54a6a0bc1319a0bc081b6dbad6f2c6baba9ab6ba877242ba61bb0bba58d847ba3e4cefba17d6cab9f84d56b9525166b94dec15b948abafb944cbe1b93d8bb1b8e3c172b8a5fa6bb89c5aeab8054185b7d81d40b79be8fbb75b1054b73bf498b73654b5b7277463b7268c15b6c90a41b59e0ea1b4f962c2b4bd0cefb4b9078eb4aaf921
  | 5, 13 => 0xd2d6d94ad29beaf7d286b2bcd269f212d25a44abd1e95593d17c4724d0a90405d0278b0bd00dd8fdcfbb6760cf8f958dcf4d3c6fcf3ee57bcf3a0a05cf26a288cf1e7d25cf0418facecd2da8ceaefabcce9e9b61ce6f58d8cdca016acdb69843cd185cfacd087e89cca790b1cc766fc7cc5253e6cc3f3821cc21017ccbf4186ecbbf1ac1cbb68daccb7c1379cb2dc0fccb117337cb0c792aca4d8001ca494becca38df79c9ccd39ec9bba7edc9a0daf5c9286422c90fef1dc8f41337c82b0c20c786b07dc77d0353c733dfdec71c61f1c6d5a466c6112821c5e65f27c5e04075c50d841fc49f94c4c4242bd0c4102ac7c3a426dec31337c9c2f34109c2dd77dd
  | 5, 14 => 0xe0579c4ce030c504e0263a8de024926ce0155cc0dffacf8ddf1ebc72dee486bedec9b158de8e58abde74db54de22cd1cde0dbdb5de0652a0de014ab4ddeb9576dd0f265edd0d7283dcd9f610dca383f5dc7dd52cdc579f80dc4a883adc3fe7f9dbbddc56dbb1dd69db5b236fdb42eb90db29b66adb196569daa31f68da881028da63e061da2ce42dda265130d9c9ef0cd98ed126d8cd3c35d89ba91dd84523a4d81e7f5cd81a698dd71c91a8d6a0700ed6831598d658e915d6297a16d625b646d6012170d5ddbdcdd5bc881cd5a04444d555a4ffd4df2480d4d69e0bd45311f5d42dc314d4228d02d407c411d3f441a6d3e4284fd3bf108bd35d6994d3165c31
  | 5, 15 => 0xedca0943ed705979ed468342ece7d662ec16f01bebcc5abaeb8a1b08eb5cb94beb4e65ffeb32da1aeb20fc55eae9b6a5ea4d6aaeea42c2baea302a2de9ce4f93e9ad6059e99c35eee93e797fe92930a0e91fe827e9149a4ee894e16be8773177e8474d3de827d568e7c6018ee7b7f74be79c2b57e77df622e7566354e6f3a704e6de6b76e6c74709e6c43805e6a917d0e60490b0e5cd590ae5a0205de59d1156e592a9abe566ab00e544ae95e51e51f7e506a1a7e5060814e4df5f7ae47fa9d9e3ca860de3c45110e3651479e338772fe28e94aee1dbccbae1c4f9fce1bccd43e1b52030e1a61144e161f19fe158f784e13069c2e0e61ca8e0aee502e05ba1ad
  | 5, 16 => 0xff832c71ff2fa065ff24be15ff167519fee641effee0f46bfea80ed0fe19b728fd56031efcd7e320fc6da18cfc48dc37fc0cc80ffb9fb3cffb6db349fb688c8dfb40518cfb1cd270fb049496faa868d0faa6ddaffaa48e9cfa465819fa1f0e55f981142cf9725ee3f94eec50f94222d1f92f1b39f8af602df860ebbbf7b41dd3f78996aaf76db363f7541f17f713d6d3f68cb011f602c98cf5e499faf59f66d3f4e2a07ff4aa94f1f41093b7f3e548cdf3af5856f3a7e951f32d38e5f2bd9d6df24ea4a1f23b6ef3f2006349f1bc895ff16577fef1322fb4f0ba30fdf08ee039f0178659f008e5c7f0082aadeff50ee8ef6bdeb6ee06655dee042d82edcf2db7
  | 5, 17 => 0xfff3044cffabf95eff8e9c79
  | 6, 0 => 0x164cc98e15c7ab091527000b15214b79150d2c7914d0907e14aa1a59148513e8143ec67314330c8013d70f7012ebadf81298d95912773446121d82f411b8cfa410a9370110737b16103052300f9d59d80f8ba6510f5bb64a0f16c98e0f0a46ce0e3592780e1b8dce0de456280d5babb30d51125d0cfe29d90cf2d6e50c732b090bc0a6370b8a1e830b572e750a4e84e408c78f850892442a08891b0f087f286507d50a0607b9f92d07b4b9630706d67105ed3b3c05dd8c8405bed928059d07da0557d8db04cf1c7f04b855d003bcf39703b9e5670379bf6e0373d02202511865022ab21b02264f6b020481420079ed1d005a0db500501b0b002e5ab30004d0ea
  | 6, 1 => 0x26847d8126701a7125183f6c24dfc39024ce7c8c24cdca6f24873d812464c610243735a623baa7b123965398231e5bba22b577c822af8aa322991fb822725c462265f7442240400d21e010a121d6d25821ba7ac7212730b1212350e3211c10b31ff9cb641fa504bd1f14d9b71f05f9651dfcbd871df510741dc97fb61dbf11c41da98e921d98e7c81d7c93a31c9b91f11c978c901c897e231c35b8b61c29ae7b1bb8d3041ba29d861b8a670d1b453fe31ab4cb981a7908f319b7757919b70db4197fd60e194f16a21907d2bb18f72b9918e7f34a18a99743188a079d181f27cb181bbe8b180126b81782dbd4177d0311177894f216eaf43316a3d0a5169a5efc
  | 6, 2 => 0x43611f164281a46a4268016d4204d63241a8740e4174e88b416d562841598a98407a2e1f3ffff36e3ffd045e3ff8ee8f3f6c3eda3f56a8bf3f52d6003efb16aa3e7ef5103de53c4f3d9b0d1e3d35acd53cbda9823c4bfbb63bc2ad513b2632333aa23c203a77a0333a38c9ad39aa4f6c395acc2638ad91d0388789073843e30a37ec5dff374484da372bc17136e47ee036d22b883626f42a35a8866c35951d4533f40e1733a581503390e86f31ab58a0319a2cef3106e9242fa0b7542f65357f2f5b88552e8fe2ee2defad232dc4e4292d20697a2d1a14192c7e19c62af1bccb2aa32fd12a8b74442a0f1dfb2990f85a2922d815284377a327034f2726e5528f
  | 6, 3 => 0x58a5d16358729392586d653b572512db56db1fc65664d86755e4ea5f55e2b28455e1e18255adb2b9554ede7b5547e2925536d22b5533bd0f5525084454c65b64540df38c53d466605380e1fd53115f1c52ff81575298c15a520eaf2f51acd495517abaf0515c0b965107b5a250d640414f967c4d4f233e2e4ed22c064ebcf0784ea2bd074e0116c54d7ea55f4d4fe0fc4ce48d164c92a6d84c5e2edb4b43997b4a9b29564a4de9fd4a04ca2649c7879649a37efe499b5245494076a149377c8648c012c947d9548f46c30bc04695193d4665616a4601521e45ec42b745ca1a7844ebf78544c26dbc44b87b124436248244290d3c43a18ff3439c6158438c70ab
  | 6, 4 => 0x70a017ff709224a2702d60c4701f7d856fd35dfb6fb38f086f3ffe686eccbacd6e4e952c6e4dda126e18a9c46dae1cbd6d3049b76d0114756c93d6026c5e9d666ba294156b7ebd4e6b794a226af293de6a6c3fff6983d7586983d10d697ff13f697cce7468784483686e51d9684124c6678a7e606703431766c4c6f1669dad73664870a865c61a1865b573db64276139639a3f4662e3199862871c88628562b16283139e62479284615f992e6150e3e5612d715260d444136061db4a5f4c38655f36a5c55e9b013d5de14e8e5dc4456b5d7debd55cc125815ca0537b5c0ee6535bef18b95b0bbde75a8547db5a3e3ced5a19f3f559dee84b5910b4b658bbb707
  | 6, 5 => 0x87259e3f86c4d4fb86998bb48688815785efd2488531d6418501c1bf846c5f5e8415584784119c2782fedc7c82ef8ec482ce6bea82cd1de1829d4344826d4e398215a45c81e63d448099c133800599bc7fac884a7f23f25e7ec979357e6b005c7e0594807d4536d97d399bdb7d2e93f17c82009f7c13839a7c0221ac7b6edde17aedba177a1aaf2e798600f179638980792f4db678cf57d478325ab877fc6f62773f037d76f50f927668f57275cf460f75c485f6758c677d73f0f69473dca4ac73d1a16f737dd787737c5ca4736d0934734d7fc072bf9b0a7297ab387289d0a0728802cd726046d77233adfb71ed98b671d7b0eb71d40ccc7196500071347c26
  | 6, 6 => 0xa403031ea3625f11a361c72aa3591f5ba24f5f86a24ea46ca23b88a7a2064d0fa1e35086a0907e3aa06fa8c1a03d4760a037d7669f758a069ecb28c59e4353229e19979a9dd550e99d7953d99d3030649ce5247d9c3eacbd9bec262a9be2afad9ab724099aa287319a6b4f8b9a3da7c69a0c7b4d99e2a51699b73e8297e1941497b13a8e979e8e209733f9319733ae4e966c199896161d9e95d66bd2951b63329471dfb293e3378b93ba2466937271a393420465923c42319024f5a38fa2b5188f1ba4238ee9fdb48e8422258e50b7088dac55408d5fdf288ce411b68cd47ee08a7a9db88a64f91b89fe476f89d3a64189630b6787f24fee87c8df368750160d
  | 6, 7 => 0xb83b7459b82ffe57b7cff85db755480ab7231ea6b6ab3588b653ecd2b62d158ab5faab07b5f218f8b53ea0b5b49bb9d5b4712bdab3fd9b3ab371f52cb33c3650b30b76e4b2d64696b28503beb15ceed8b13c5771b1120097b08c30d1b06030e7b00a8157b002faa2b000f0fdafe71ebcaf7b5c6baf1e17a5ae700ed8ae41742aae26eb63adc5e519ad897d08ad81abe0acd96aacabb232deab639bd7ab2f9743ab173755ab060d7aaaf7ac9caac5954caa83b6eaaa4b3225a9d08362a92ef120a8d329d0a8cd28afa8c54428a88a7671a803657ca7a0b66aa65744e4a63d7091a603b4fba5d82961a5b943eca5aaab1fa58ac042a588ef23a4e9a085a409d537
  | 6, 8 => 0xce7101a7ccfb32d2cc82ff76cc59b685cc144e6acbf9ad2ccb72b55ecace097fca942db4ca65a18aca3c38fdc98088c8c9519f0ac8f6618fc8d2f519c8cabc46c8c071f2c7ad2b96c78092bac7179df1c6ada672c5c85d73c5bcbcddc590e812c587b5ccc57a4583c4f95e25c4dea0fbc4a1897dc40231e3c4007e08c3cb7e3dc332f37ec21cc1efc1f929e9c1962aedc17b1badc0eb6cebc02c7ab3c0228809bf518560bf382f29bf33c7bebf0d7512be4a78e5be439dc3be212652bd937b93bd76211dbd6d1549bceff78abc3bcf88bbfca04fbbc9a990bb9c70e3baa52b5cba4a044fb98ef67cb96164ffb95cfd97b94d5030b92f5c87b864fe22b8524eed
  | 6, 9 => 0xea6847f1e9ee78a9e9e1fc0fe95c8422e93d8c93e9321051e89477c2e85b5979e816bc2de7b808aae74d193ae70c413ee6a0ed58e67637f6e647d5f5e617c99ae5d3fff0e59b1a55e550b788e38b32c7e3330c01e22ed3e8e1b27d9fe18546c9e0a94fffe006dd15dfabe95bde74db54dd580b4fdcce800edcc2a8eedc0825b4dbf14b20dbdf4d45dbb19954db29b66ad81b50a9d7cbe151d76c11a9d70ba004d6e500b4d6cd5affd6763da3d61f368cd4f96d09d4e29275d49f72b4d46c5b7ad3a95889d2bf663fd2afac62d269f212d2441d7cd22d5761d1dcc22ad130fabed12335b2d08f4173cf6a3cfccf19729ecebbe441ceab02d0ce9f720bce8f36dc
  | 6, 10 => 0xffde6b6bffb86c68ffa69572fee348f1fe4c934efe3878e1fdc40798fd7f86dffd6d7a1cfcec1e9dfc9bedc6fc59bd5cfc398a20fb3b51bdf91dd435f87fe1eff802fc3df7fd8b5ff797a857f705107ff68f97b6f6523ee6f5f9f443f5889bf3f57d7bf5f50249ebf4f8f38af4dc7011f4d90c79f4c81e29f4695104f40b158cf3dbb477f32235a8f2e48835f244681df2148eb6f18b917cf0eae99af0e716cdf06005d8f02138a9eee7e47eee8e2034ee05fc0dedca53ceed90c6a2ed693dfded32b949eced51e2ebbeff6deb9e1ad9eb976dbbeb57b97ceaf3284eeaabffe2
  | 7, 0 => 0x5d6720f55d5c00f75cb7917b58cabc705883ea5057ffbdab56c6698055a8d8d05547c2ff5072fcc44f6b50084f2b9e3c4df64e9c4d2f3c8a499102a1497a280d485c975d47e562174629b14a43cfd0223ff9d5ab3cc117773c44c12e3a0bdc633901bab4386dc67536f7f7a0369a6943368987d233513a60315f0dca30b17a1b30a941482f8bb0982cbd25fd2bdf030a2bb579412baa033f2974afef280affb526ebfa142572009524ce7c8c237af5e5213fea01212bd5322019f95b1f33cd0c1dc5370d1b1abb521abebe421ab4cb98164e93da14b7efae134220d912e4927c12623bec0db6ae6308165c6807540f080557d8db03c134af031cba000295a90b
  | 7, 1 => 0xb8240643b4712bdaafc6009eaea0371bae739e3faca0f2beaa46866fa9536d8da7de7870a71f8638a5c3c151a51431d7a42a80b8a304b735a022680c9f2309dc9ec303e29e05792c9b84065299fe8269977f3c56966e67f095347faf94f8991b91eda2fd9176c26f9021fca58e4e9f738e37c4df8cac4f718b992cb38afce0bc89be95a3878389bf85db428985a804b8859d96c685776cca84233be982d5bb32819592b6815e5b1081025e0080d5b09b7ec979357bb5947279fc07f6780ed732773a3b4c739f2b397067a0116fb38f086ee55b736d7b8cdc6c96dad26b9b78996a2f9d676a04d46d683892b767e355ec67851a746616fde3655e0be16438425e
  | 7, 2 => 0xff7d1322ff123350fdf4a2a0fce1a315faca1af5f8abdb29f8037aa5f2437e1df1dccc71f1419069ef7c2694ef2e9b0fef042341ece046c1ec4ae460ebf3dd49eace13c6eaacf0ece50d18f3e46085a1e3e0a6aee34d62e3e1f93430e010dfbadbcf7b96dbbb29aedb5c5c89db2c04c2da76303ada3ecbd9d9b635edd87e9d01d714442ed6ab3fcfd6012170d5f72ec6d4df9977d24ac501d15b5376d056c985ce7c3275ce26f5aacdff4cc3cda49f1acd93f8ddcbfdef38cb78c448ca65a18aca261786c8e0d8bbc840604cc679863fc21cc1efc09a3c09bf0397ddbeb9a4c8be435d69bdc06684bd15572dbd124211bbec788ebb5f66ff
  | 8, 0 => 0xf9554771f61649e1eab44034e8e0e302c0a94172b749d50ab158ad0fb03b1c5fa42346309393fe43829d434462a89ff7575aab963ef2c9303ddfa67217a485a0167ebc1d0efe0b3a01b1c9c7
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333333333333000000ff000000fffffff3f3aaaaa2a2ff00ff00ff00ff00ffccffc0aa88aa800000333300003333ffffc0c0ffffc4c4ff00ff00aa00aa00
  | 0, 1 => 0x55555555fcfcf0f0fcfcf0f0ffffff00aaaaaa00f0f0f0f0f0f0f0f0ffffccc0ffffccc0ffccffccffccffccffccffccaa88aa88fffffff0aaaaaaa0
  | 0, 2 => 0xf5555555ff0f0f3f3f0f0f3f3ffffffffaaaaaaaaffffffc0ffffeec0ffccffcceecceeccfffffff0fffffff0ffffccccffffccccffc0ffc0ffc4ffc4
  | 0, 3 => 0x55005500ffff3333ffff3333fff0fff0aaa0aaa0ffffffccffffffccccccccc0ccccccc0ffffffffeeeeeeeeffccffc0ffccffc0ffffff00ffffff00
  | 0, 4 => 0xffccff00aa88aa00ffffff00aaaaaa5500003f3f00003b3bfffffff0fafafaf0cccccccccccccccc00000000555555003f3f3f3f3b3b3b3bc0c0c0c0c4c4c4c4
  | 0, 5 => 0xffffff00aaffaa0000000f0f00000f0ff3f3f3f3f3f3f3f30000333f0000333ffffff3f3fffff3f3ffffffc0ffffffc40000003300000033000f000f555f555f
  | 0, 6 => 0xffffffccaaaaaa88ffccffc0eecceac0ffffffc0ffffffc0fcfcfcf0fcfcf8f0ffffffccffffeecc0000000f0000050fffffff00ffffaa00ff00ff33aa00bb33
  | 0, 7 => 0xf0f0c0c0f5f5c4c400ff00ff00ff00ffffff0000ffff0000c0c0c0c0c0c0c4c43333330033333300cccc3333cccc33330033003f0033003fcccccccc99999999
  | 0, 8 => 0xccccccc0ccccc8c0fffff0f0fffff0f0000000ff555555fffffffff0fffffef0ffff3300ffff33000000003300001133fffffff0fffffaf0fff0fff0fff0fff0
  | 0, 9 => 0xfffcfff0fffcfff00033003300330033fffffff0eeeeeee0cccccc33cccccc33ffffff33aaaabb33ccccc0c0ccccc0c000ff00ff55ff55ff0000003f0000003f
  | 0, 10 => 0x55555544fff0f0f0fff0f0f00000ffff0000ffff00ff00f000ff00f0ffffffffaaaaeeeeffccff00ffccff00fff0fff0faf0faf0fffffff0ffaaffa0
  | 0, 11 => 0x33ff000033ffffccccccffccccccfffffff0ffffaaa0ffffffffaaaaaaeefcf0fcf0fcf0fcf0000f000f000a000affffffffffffaaaa0000cccc0000cccc
  | 0, 12 => 0xfffcfffcfffcfffcccc0ccc0ccc0ccc0ffffff33ffffbb33ffffff00ffffff44003300ff003300ff000000ff000055fffff0ccc0fff0ccc0ffffff00ffffee00
  | 0, 13 => 0xffffff33bbbbbb3300003333111133330000000f0000000fff33ff33bb33bb33ffffffffffffffaafffffff0fffafff0cccccccc88888888f0f0f0f0f5f0f5f0
  | 0, 14 => 0xf0fff0f0f0fff0f0ccffccccccffccccff33ff00aa22aa00cccccc00cccccc00000c000c000c000cfcfcfcf0fcfcfcf0ffffff00eeeeee00f0f0f0f0f4f4f4f4
  | 0, 15 => 0xffff3333bbbb3333ff00ffffaa00ffffffffffffffaaffaaffffffff00000000aaaaaaaaaaaaaaaaffffffcceeeeeeccf3f3f3f3f2f2f2f2ffffff00ffaaff00
  | 1, 0 => 0xf0f3f0f3f1f3f1f3ffffffffaabbaabbffffffffffffeeee00000000111111110000fff00000fff0fffff0f0aaaaa0a0ff333333ff333333ccccccffccccccff
  | 1, 1 => 0xf3f0f3f0f3f0f3f0ffffffffaaeeaaeeff00ffffff00fffff3f3f3f0f3f3f3f000000f0f00000a0af0f0f0f0f5f5f5f5ff33ff00ff33ff00f0f0f0f0f0f0f5f5
  | 1, 2 => 0xffffffffaaaaaabbcccccc00cccc8800fffff0f0fafaf0f0fffffffcfffffffcffffffffaaaaaafff0f0f0f0f5f5f5f0ffffcccceeeecccc00ff00ff00aa00aa
  | 1, 3 => 0xfff0fff0fff0aaa00000000f0000000affccffccffcceeccffffffffaaffaafffffcfffcaaa8aaa8fffffcf0fffffcf0ccccccccddddcccc000000cc000000cc
  | 1, 4 => 0xffccff00eeccaa00ffffcc00ffffcc00ffffffccffffff880000000c0000000cff00ff00ee00ee00f0f0f0f0f1f1f1f1000000ff000011ffffff0000aaaa5555
  | 1, 5 => 0x33333300333333000000ff000000aafffffffffffafffa000000cc000044cc000f000f000f000fffff00ffffff00fffff0fff0fff0faf0f0f0f0f3f0f0f0f3
  | 1, 6 => 0xfffcccccfffcccccf3f3f3f3a2a2a2a2ffc0ffc0eec0eec000330033113311330033003355775577f0f3f0f3f0f3f0f3cccc0000cccc0000ffffccccaaaa8888
  | 1, 7 => 0xff00ff00aa55aa550000003311111133fffffff0fefefef000000c0c00000c0c0000003355555577ff00ffffaa00aaaa0000000000005555ff00ff00ff00ee00
  | 1, 8 => 0x55445544fff0fff0eee0eee03333000033330000ffffffffffffffeeffff0033ffff1133ffff000fffff000fff0000ffff0000fffff0fff0fef0fef0
  | 1, 9 => 0xfffffffcaaaaaaa83300330033003300cc33cc33cc33cc33f0f0f0f0f0f5f0f5cc00cccccc00ccccfff0fcf0fff0fcf0ff00ff00ff00aa00fffffffffffffffa
  | 1, 10 => 0x55fffffffffffffafaff00cc00ff00cc00ffff3333aaaa2222f0f0f0f0f0f0f0f5f3f3f0f0f3f3f0f000ff000000ff0000000000ff005500ff
  | 1, 11 => 0xccffccffccffccff00cc00cc00cc00ccffff0000aaaa000000ff00ff00ff00aaff00ff00ff00fa00f0f0f0f0f5f5f0f0cc00cc00cc00cc00f0f0fff0f0f0fff0
  | 1, 12 => 0xffffffffeeeeaaaa0000ff000000ff003333333322222222cccccccccc88cc88ff000000ff000000ffffffff000000ffffffffff0000cccc0000000044444444
  | 1, 13 => 0xffffccccffff8888ffffffffffaaaaaa00ff00ff00ff55ffaaaaeeeeaaaaeeee0000ffff0000aaaaaaaaaaeeaaaaaaeeffffffff00ff00ffaaeeaaeeaaeeaaee
  | 1, 14 => 0xff00ff00ff11ff11aabbaabbaabbaabb0000ff000000aa00ccff0000ccff0000cccccccccccc8888ffff00ffaaff00ff00000000555500000000000000550055
  | 1, 15 => 0xffffffffeeaaeeaaffccffccff88ff88cccccccccccccc88ff00ff00ff44ff44fffffcfcfffffcfcffffffffaaffaaaaff00ff00ee00aa00ffff0000ffff4444
  | 2, 0 => 0xff00ff00ee00ee00ff00ff11ff11ffffff0000ffff5500ffffffffffeeffeeff00ff00ff55ff00fff00000fff00000ffffffff00000033ffffffffeeeeeeaa
  | 2, 1 => 0xffffffff00ff0000ffffffff00cc00ccaaffaaffaaffaaffffff0000aaff0000ccff00ffccff00ffff00ff00ff00ff55
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1808802002
  | 3, 0, 0 => 0x40700e61d03818c34080e1870360f30d02c006110c83cc30070b98342c0230a8502661208824c02100798001c023068300460b05024c100703181408023
  | 3, 0, 1 => 0x68445a615050b0c56000118a8400f30408c52618038a0c301e0e989c1802313030466041283cc480d011854282330c080446150c084c30200f9820301e3
  | 3, 0, 2 => 0xa848666121b844c2a11019854542030a86404615088d8c54010798d4460f30a8cc68615198c8c6230061820080230a8104a62f0601cc5423079800042e3
  | 3, 0, 3 => 0x218740e61520908c820001182c140f306900046181f83cc2a2a0098047c0f31e80078608038ecc000c1d18800c0f30c0041e615088e4c300c1c185454233
  | 3, 0, 4 => 0x40600464624808c2a181f9918000230a8047c61511920c240001185440063008103e6151991cc2a1800991860003060088a6150c0f0c2a1b14985488333
  | 3, 0, 5 => 0x348c0230a82c266180e808c240d011860420f30a82c9c6150e02cc2a4d0e1854184c3258341861c1b86cc1a110b180094023
  | 4, 0, 0 => 0xc030465740a8c48c1140a904620740a8c4ac2340906000074000b40e5540a8447c54429860182340a8449e5240a860260c40a820220440a944460640a940220440a8449e0441e8002c2340d054301b4
  | 4, 0, 1 => 0x230447c0f41e810401f40a828185f40a978180641e944000240a974302342e03046064068300e3b40c038460f40a8607a2040a860225b40a860465a42c834180742308c0c0f40a844320440a8c418584
  | 4, 0, 2 => 0xa860ce664068f4800740a8707a61400034180230a994620c40a8f4c20a40a8c41c2340a96c4606432030460f40a844186340a900466240a860c22340a8ccc00c40a870081b40c118000740a8b40e064
  | 4, 0, 3 => 0xa8c4220c40a8480e3b40a8c446474188005a2340a870466d430030460f40a8101c0240a860d80c409070460f435834802340a9a8302340a8f4403e4208f4000740d048306940c1a0460f40a8487a134
  | 4, 0, 4 => 0xa8600e6d40e8100e5540c1c8460f4090600e0f40a9c4220c429860185840a860e02340a904662340a9002655400004080f3378601a0c40608c0c0f40a860800240c08c400f40a848305840a860186e4
  | 4, 0, 5 => 0xc0300e49409060122340a9e0224040c1180e0f40a9dcec3e41e9d4180740e030e80f40f0f43a0440a980140c40c000180740a8602c2340a860a20740a860467340d054160440a844800640d0608c694
  | 4, 0, 6 => 0x88f4001640c000180240a849002340a904660440a8c48c0740a860fe0c40c010400f409020300743f000180743e834220c43e06cf62940a848f4184090601a0741e8300e4541e8100e2840a860f2234
  | 4, 0, 7 => 0xa848223e40a9808c234200000e5540aa08080240f000180240a860468340a84c180640a904466240d20822044090f4000740a980260c40a9e8304640c0348c0740a8cc186240c118122341ea04000c4
  | 4, 0, 8 => 0xa8d4162340a9000e0640c030040f4040607a0743600018554230f40e49418878000c40c030d28440d0f4004a40f0f4800040a8c4180740a918460640a84838744088f4800940a810462c40a86022614
  | 4, 0, 9 => 0xc0005a234230f4000240a844088b40c045140f4088300c0f40a919120740a9901823435820302340a8708c7441e801102340a9bc300c41e84c0087443060182340a88c9406442918220040a9e8300c4
  | 4, 0, 10 => 0xa918229040a980182340a8611e2340a861020c4470601823446800180740a848382340a860221641b918220440a860d02340a8c4180240a861182340a844943e4288000e554378347a0c41e8c0000c4
  | 4, 0, 11 => 0xaa50301b40a830460641e828cc0f41e840400f40a8604620449860180740c248460f40c08ccc0f40a8d4322340c034180244508c0c0f41e800180740aa441806400054221930f0f4a20044283418234
  | 4, 0, 12 => 0xa8c4466640a848f43d400054381b30a82c7a0a4090347a074000300e0640a860162341e8300e4940a93430234090f4122340c08c5c0f40a8cc189641e874464e40aa54080240a8cc8c0440005402043
  | 4, 0, 13 => 0xa870306640a8609e2341e84c002d420024465541e800180244b860182340a8c4462e43e02cf64e4358481a2341b860802343e070167b40a860146640c0f43a0740a834224041e864460f43e030987b4
  | 4, 0, 14 => 0x1e8010e2341e830920240d054304a4069187a0740c0b4460f40a8603c4041e8002c0240a848300240aa68220440c031320f40a83100984358603a2340a8cc624040a918466240a8ac080240a94030234
  | 4, 0, 15 => 0xa8613e234120601a0740a860469e40a8c53a0c41e840460f40a82c463e4358348c2341e900120740a8f4809d40d180186944e060180740a860082040a848220640a810042e40c26c802340a86032234
  | 4, 1, 0 => 0xc0345a2340a918220640a82cce0441e801442340a83046a14188005a0740a9584606450010182340a890301140a910c02341e958000740a8608c0241e8740e3e40a8c45a2340d030d20640a86110234
  | 4, 1, 1 => 0xa8615023400060400f3000300e6240a844805240a890460640c078000c40a8454e0c40a860180740c044120c40aa694c0a40a8494a2340c2280e0f40601c0c0f40a86046a440a91822a340a830b0064
  | 4, 1, 2 => 0xa860180240a980220c40a848381140a848220040a9e8180640a860f2074068300e0640a848220a40a8c418ac404830460640c08d560f40a91822aa40a9187c0240a8f5529d400054823330a83846064
  | 4, 1, 3 => 0x1e80018af41e8011e0740a844086d40a860227244983046ae40a9a8f011409044080f40a8602c0240a860228a40a84418064068f418024568603a2340a8c446ab41e8b44649442834220c40a8441c3e4
  | 4, 1, 4 => 0xa820301140a9c8460640c078180f40a8480e0640a860ac074008f4080f40a86124234230000e55400031620240aa28460640a860805e442861600c41e810183840a904663140a860220b40aa98800a4
  | 4, 1, 5 => 0xd061042340a890300740a8c43c0c40c03046b340d0701a0c408810940f4230787a00404060460740a8f4cc4e40a861442340a8707a6640a890382340d020302341e801642340c08c360f40a844004a4
  | 4, 1, 6 => 0xa904220440aa08460640a8f480b440a870301b42c820302340c024180740a8613a0c40c0343c0c4230f400b440a860141b4120347a0740d060120c423000460240a820460640e034180740a9180e064
  | 4, 1, 7 => 0xf0f4000c40a860221d4090dc302340a8f426b540d054241c40aa08223e40a8611807404060080740a8481a1140a8441862408948180f40a8f4266640c0005a0741e8107e0f40a90c80234068f45a234
  | 4, 1, 8 => 0x35834220c40a848301e4088f4002d40c074460740a8616c2340a860468b423010000240d0f43a0a40a82c0023418900000740a86018af40a980180740a8611e0740d0603a2340601c925540a84838074
  | 4, 1, 9 => 0xa861642342c8481a2340a8496e0440a820382340a874460641b8608c23405810460f41e900d800400030aa0240a8348c1140f0f41849402080aa0f40a861140740a8300e0641e874140740c08cda0f4
  | 4, 1, 10 => 0xa830040640a8c5522340c178180f40a820300745d030460641e82812664000546a2330a844ee3e40a8608c1e42c8603a234000543020353028180f40683046b940a848381b40a8cc624640a91822b84
  | 4, 1, 11 => 0x1b8447a4040a861040740c16c460f40a86046bc40a918000240a860226640c0740807423044000740c0b40e0f40aa544606406830462940a860801340c03046bb40a82c140440d118220040a810183a4
  | 4, 1, 12 => 0xa88ccc0640aaf4302340a8d4802340a8cc7a4040a8c4b62342c918220041b860182340a8613423423010040f40a844000e40a8f56a2340a8c45a0740a9e0180240d0f4006640aa54223e40a8c4bc0c4
  | 4, 1, 13 => 0xa848462940a8f426ab40a974220440a8c4463240a88c5c0640a8603c0c41eafc1823400810400f40a86018be4088101c0f40a8047a0440a8f46c2341e8000e2e4068300e55423044000240c0345a074
  | 4, 1, 14 => 0x618f4000c4208c4000740a86018b443e028f62c40a8447c2e40a8603a0740a861842340ab04182340a8707a1b4068787a0c40a860222d40a8c4682340a8300e6240c044800f4000b4465540a86180234
  | 4, 1, 15 => 0x6203418234090dc7a2341e9b018b440a830e82940a860802340a918ec3e40a9a822044040f4080740a8b4460640a84418ae42008c0c0f40a861224040a848305e435834180740a8c4224040683046024
  | 4, 2, 0 => 0xa91822c9464020302340c03046c740a8f58c0a40a8f5801340a870e20c40a828cc5540a8618c234328c4000c40a8f4083f400810460f40c100000740a8612a074230000ec541e8b40e4940a9194c0a4
  | 4, 2, 1 => 0x1e8740ece40c228461f40a8600e2e40a8444e0c40a8f418cd41e801982343e820302340a8104055442a08220440a86022ab40a8319606406810180240c1b0000c40d054306640a861942340a848463b4
  | 4, 2, 2 => 0xa8714c0c43d0dc300c40a904663d40a88d560640a8f4463940c0f4400f40c14400074000300ed140d060806940a84418d040a84862234678483023400020382331e8000eab40d0547a1940a86152234
  | 4, 2, 3 => 0xc08c940f406844180740c1000e0f40a848080241b860220c40a8bc182340a861a62340d034220c40a860805840a8613411400020300732e060182341e801a407423044120440aa98184e40c22846224
  | 4, 2, 4 => 0xa8c4800741e8807c0f418918000741e874080240a8cc300c40a860221b40a90c80074068f45a0740a8616e404090706e23400118000230f000185540a834180241e810420f40a8708cd546a01018024
  | 4, 2, 5 => 0xaa98260c40a9043023400031685543e8603a2340a890220440a981802340c100122342c834220c40683046d746b118220040a918080240d061600c40a904621140a8c4464a41b830460643e064f6024
  | 4, 2, 6 => 0xc0300e1f40a830c4ac400054160a342919600440a861b02340e0dc187440a810940240a848301340a88c360640a8616c0740c1c0460f406844180240a9e8304040a878180640c03480074230f4d8004
  | 4, 2, 7 => 0xc368460f40a948180240a844002e40a84838d940a86022ca43e918220040a900460640c0300e2241e82446ab40a8600eab40a8f4265b421800180740a8608c1340a98080234000603a0730a86198234
  | 4, 2, 8 => 0x1e8010eb440d0dc300c41e900000240a844160440a91822db40a87080744088105c0f40a82c800a40a860225140c0300e4540a860226d453028120c409060220f4068300ec541e9000e4940a861a4074
  | 4, 2, 9 => 0x3e044f63940c030b00f40a8c4184240c118220f40908c0c0f40a848309140c158460f41b8601807418800180240a8708cd940c1003a074
  | 5, 0, 0 => 0xd1187a0434a91808232a83d47a000601d9ca7c061ec0e0652c854241811a8547aa30601d42a122304408a150c118460750005430130621f024180f1ed42a0c118195ca3d00030460250a860180707a8547a0c11b7142a3d0601c0ca151e8b4463e5
  | 5, 0, 1 => 0xa90008552c28547a040b08d42a461eb2446a152308c7cd153e854304011a8547a0c6fb7942a600203046a15230f4000753585418230328547a510201d42a120e01046a1555030465550a84830230da854300c11ae547a000608d08a596eb2418235
  | 5, 0, 2 => 0x3e044ee7b1f29187a040383d4f81823078f6a1509060080750a8607a2355a854082d0395542a781e8300ea150c100463e50a860088a11a854080c118194f8120e06cf6a000aa08220443e06164233da854380d0608d4f8125b810f6a180608c1ee05
  | 5, 0, 3 => 0x3e010183a3da9f0187b010195c40c3d81c0cae10c030f65850d045ba04062854300d0601d42a1c2301046a150608c0c9851e810180724a854085b1195542aaa1e8300ea152304408d950a860182314a9642a182308d42a180483046a150c010e4235
  | 5, 0, 4 => 0xa834223d0629187a090208d42a080c01046a150c118080750a848223d0229f030233daf140018088301e83d02000180253e06022663da855ba040600942a3d0608da0a150e01018745000f4800911a0002a18119290f80b05010f6a000a86080074
  | 5, 0, 5 => 0xa811b0232aa8f4000c11b9142a33188f418a150c208082350a84480042aa854223d5c0314001518844188151eb24182350a86080236ca8347a0c1181d42a0c118f9a2a150c38c180753e06134233da8dc303d0608d4fa180003046a150c0300e555
  | 5, 0, 6 => 0xa860180772a85424186e88d42a110003162a7c119ec5c0650a848302336a9f0301e061ed42a181e88c36a000a860182340a8f4082341a854301e1e831400184508c1e8000608c0c0f40005430910620547a400536542a3d0e82846a7c11998f6065
  | 5, 0, 7 => 0xa830469068a9ac2a180601d4f8c10608cf6a150c0300ece5088f4000c03a8002a95088110f81c1e86cf6a000c000180740a8447a610229f03011169ed5ac461e80046a150c030460250a86018231da868223d0003142a41188f446a7c0908cf6295
  | 5, 0, 8 => 0x3e0b4467b0328f4080c0103d5ce3d0003046a1523044002353e048305e3dab102a180608d42a040608cc4a3d02030d28450608caae607a85418071f15542a110608c0ca7c089ec7c2e50881018b107a8547a000600942a180608d08a7c0c308467b5
  | 5, 0, 9 => 0x35834080c11a8002a120c04507a04000b446a111e811140f53e1194c0a3da854f0110608d4f80c3a1ec52a59088f4000c50a860620c11a9f08c763d8f950c3d0203046a1500030aa5850a8787a0c1f28347a040601d42a180e81046a156c08caae65
  | 5, 0, 10 => 0x3e9187a0011a8542604061554300c118f81ea7c05198f65550a860080c0128542404119554001a0c030d28151e810d02350005422041720547a00119994080c2a9601ea150c100460653e860182307a91822041183d4223d0003004a150c1c418235
  | 5, 0, 11 => 0xa86018236f28706e180608d400150908c0c8000a860ac2341e810466607a8542204060194f8186508cf6a7c0908cf63b50a8f400231728541a0c1195542a184a81046a151e8111e2350a900082368a94c080c1195547a130003168a15088f408165
  | 5, 0, 12 => 0x1e810462e07a8548c110200142a181e94446a1518830463e50a8487a0403a800300c0383d02a460882808a7c0c044f6ab53e031967b032854303d119b54f8180608dd4a120c0f4460f574860187b03a8002a1806161000150c1182287c0c03046e85
  | 5, 0, 13 => 0x54481811a0f4800a1183d42a780881018a150c298182350a8f418761f28008c3d0001d02a1e0203004a7c0c1ec0e2e50a8347a0c03a9f07a0c669ed42a0b1e81046a7d0c034182350c030460f0fa8548c3d6d88d42a180608dc8a150e11822045
  | 5, 0, 14 => 0xd05430110629f07a233d8e542a400201caaa151e8280866500054620c03a0f4000c03b15430461e88c1ea151e8005a2352cb74080c03a868000c119554001c06830468000a918460640aa987a0a06285430041199942a180608dc0a150880018555
  | 5, 0, 15 => 0xa8f4463e2a286018236c83d4f8a6061ec9ca000c024182340a860220c03a8543004118b942a3d2037c46a151e93ca42353e0714c0c3da854a03d0208d42a3d2781046a000608c0e5556b054304611a860182307889400150c0384687c119ed56065
  | 5, 1, 0 => 0xa860800a11a8682a3d0212942a11060f9a2a150c0f45a0750d054c00c11a8002a7a0c03107a041688c1ea150f0f4800453e060807b2c2800300d0601d0f8184d044f6a000a918223e41e82818d907a8f4080c4c83d590150906046a1102030aa0f5
  | 5, 1, 1 => 0x3e854241811a854620c11b6542a940906046a7c0e119aa7b573854300c11a8682a0c1181942a181e96c46a150e060802350a8f4a2231f285430400008d47a9b2001046a151e864082350a8c48c3d11a8687a000601d42a111eb2418a7c09010f6025
  | 5, 1, 2 => 0xc100082307a854300a0636542a4608810d2a7c0c044367b502228465507a8547a044408d4b2150c04418a151ea7c082353e10c807b03a8554c0c118f942a0c1181c0ca155503046d150a86018236ba9f030b7201ed50a152304408a590003046555
  | 5, 1, 3 => 0x2c8f4000c03a8547a5e060f942a46088101ea150c03046eb50a8f4182331a9f08c043d8094001530030468150e06018d951e80018235a28543011060094001509070468461e88c7c0f50a860082d11a8542418118f942a461e81004a5302030aa585
  | 5, 1, 4 => 0xa8f580a311a8002a183908d0f8230d9ec0ca1518900082350a8f45a071f28002a120c01d0b2150608c0ca3d022280e0f53e078187b0328551a040601d4fa150c11846a154d2980823500054308a11a0002a0c11819008000601caaa001e87414234
  | 5, 1, 5 => 0x3e061b0233da854000c11b4542a186a83046a1e1e810000c50a8f4002355a8547a5b118f95dc3d0003046a150c0447a4050a8608c231f2854304011ac542a3d0608ddaa001e8300e4943e010947b0129f0300c11bb142a3d0508d56a111e824080c5
  | 5, 1, 6 => 0x203046d107a854e23d0608d42a120881046a000a8203023400054304603a0f408235583d42a040601c0ca001e800180240a8707ad50628007a041003d000150e030e88150c100466950a919de0411a86018230303d4007c05828f68151e829aa0c5
  | 5, 1, 7 => 0x3e06022ca3da8547a04060094f840119ec0ca0023044002340a8f480a311a8541a110608d42a180601d8aa151e810f20750abc87a0c11a85430401183d4300c1183de2a151e900460653e060f60755a8c47a000601d47a000608de0a150906046d95
  | 5, 1, 8 => 0xaa98800411a855920c1195542a3d0601dcca151e8102c0250a860082355a854223d200f942a111e81114a15000300e5550a8cc620c11a8543040119d155a3d0e81046a000a861042343e061a47b03a9f0a40c3d8094f8120e364f6a1a02030d2555
  | 5, 1, 9 => 0x20300e5507a855543d2008d42a1e1e80018a1a0c374182350a861600c11a85418232abd542a0c7a08c7ca7c0e100e87b53e02c800a3da8548c3d0536542a041195506a153c0f4802353e060227b36a854304611b6547a000608de6a1a0a86018075
  | 5, 1, 10 => 0xa8607a130628787a040603d42a77118f9a2a151e958080750a8f5ee0c11a9f018237501942a3d648300ea150601c7cd150a8f4805e0229f038466c9ed42a180690046a7c0c03046f6542ac07a040628543011530314f81105810f6a150c030463e5
  | 5, 1, 11 => 0x481018232aa9f4223d0003142a3d7c83046af802030460f51b860080c11a854300c1187d4f8113d8f8a8a590a860180750e060182307a9f0224f291ed42a0d0881018a000a830466240a8f408a211a9f0224f021ed42add0608c0ca1805030460f5
  | 5, 1, 12 => 0xa8c4140c11a869043d0208d42a1c1e90046aee0a860182357d030463e68a85430407188d42a116e8307ca7c08864087b50a86080232aa85466310203142a120c08c0ca150c031be2350a8601823482854300c038ed4000d1e8300e8000a8603a234
  | 5, 1, 13 => 0xa8607a4003a854243d118f9400150c0300487c05030f65f50a904620411a8f412040601d42a3d4e81018a7c2f030f60650a860182311285430041186d4006b06830468151e900464e5000f4002d11a054301e020314f8180896cf6a150c3ec8c235
  | 5, 1, 14 => 0x3e0f4c20a3da86018235883d4f85b119ec0ca000a844180640a8c418233129f0220c3d98d4f8183088cf6a150c03046f050a8f418d92728002a184a88d02a182308c0ca150e0f418d950a8f4260c1f29f038040d9ed4f82d3d81c0ca3d7e030460f5
  | 5, 1, 15 => 0xa8447a1d0228547a510508d42a370c03046a150c045aa0c5000548c1100205480231f15542a044508caaa7c0c19ccc7b50a860801d11a965ba0c118f942a180608dfaa7c0e0f4c27b5568f4800011a8f408001681d4d6150c10046a18088f4180f5
  | 5, 2, 0 => 0x1e830460607a8002a18119990f8123d81c76a150c0310023500054f0110620547a04062bd42a3d2004c46a15188447a0c53e070467b36a8547a044781d4343d0e81046a151e901fc2350a860182379a854620c11ac54f804071ec04a856e81018235
  | 5, 2, 1 => 0xa848300011a8002a18118b902a3d119287ca1509060142350a8f480071f285422520203142a3d022280ea7c0c100f60250aa98000c11a8f5460c1183d4f8120c1ecb0a000a8f4146641e80018232728f43a041181d40046088101e8181ea28460f5
  | 5, 2, 2 => 0x3e0602c233da8547a5e0003142a3d022c846aa602030460f50c0f4000c03a85430dd0601d4223d060f81ea7c0c08cf67350a8f4260c6ca9f022403d81942a460201caaa1502031620250c030467407a854305e0608d4f8183d81cdaa150907030235
  | 5, 2, 3 => 0xa8608c0a11abfc7a000608d5543d0608c1ea7d0a860220c50a860082336a9ac30000608d42a3d000b40ea15230787a0450a861460c11a8547a9d648314b23d0e81046a7d000304655509060082307a8002a3d0208102a116e90008a000a8f432234
  | 5, 2, 4 => 0x80054300c11a8543011060f9400182008c1e83d4508c7c0f50aa447a0c1f28551a0c118f942a1808ac018a9c1e830469051e978080c07a85438182308d42a3d0016c46a150c118002350a860a20411a80000080c08ccf8773b1ec7ca151e829460c5
  | 5, 2, 5 => 0xa848302358a8608c041183d42a111e810cca1553028080c53e8f4000c03a8543818061d150a3d0003046a150c1e0182350a8f4800a3328f4082d0383d42a3d2004c08a1523010460250a860140c3a28001a110608d02a182008ccca000a8605a234
  | 5, 2, 6 => 0x8086018233da868303d061a54300c119541ea1509060466950a860bc040628002a312008d07a000601c7ca596e900082350aa087a0403a9f02480119ed400000601caa8150c2a8182353e85418230328542418088f547a042d88c1ea3d2002812235
  | 5, 2, 7 => 0xa848302307a85438111e90142a121e88c0ca15088f4800050a860085b11a854620c11a5942a111e90014a1518918082351e828120c6caab42a182008d4001e1e800188150c0105a0750a860224011a861c60c1183d42a9a1e81046a150608c7c065
  | 5, 2, 8 => 0xa870300c11a8447a400203d462000608c0ea1509060467450a8f5800411a8543046119a542a1808831b2a1518b8c182351e900002303a9f030233da0d4303d0601c1ea151e84d460c50a8c418232aa8002a0c038190343d2000046a150e81046555
  | 5, 2, 9 => 0xd0f418691f2830463e2a83d42a040615404a150c118460f50a9187a230328547a1d0201d4f804119ec58a15610f4082353e06022613da85448181e88d400000c0744667c09044f63e535860182307a854300c1193942a111e8105aa001e80018b44
  | 5, 2, 10 => 0xaa447a400228543046119d142a404681046a1509020302350a8300e557328607a090608d42a120c03446a591e900002350a83046d90328547a4011b39400150c08d568151e81018b453e118467b0328548c3d5188d4f8120e1d0f6a15188f418075
  | 5, 2, 11 => 0x1e8300e3e07a9f0464a3d8194f8350588cf6a151e900a42353e100f607032bfc2a180608d50a116e81018a1523298082350a9e8303d0628547aa70608d42a430203046a18068f4180750a8f4183e2c28548c111e8f942a3d2b08c7ca150c04480045
  | 5, 2, 12 => 0xa81046662aa8548c110201d42a187f03046a150c0348c2351e900080003ac107a000608d400150904408815232a87a2351e944002303a9f08c893d81d434152304408a6b0c034182350aa547a0403a9f038463a1ed47b030608c1ea150940808235
  | 5, 2, 13 => 0x1e810182363a854241c1e88d42a121e80046a1509061c6235000008c110018002a0d088310f8184608cf6a151eb18082353e044947b1f285424181195542a400208c0ca15090f41423518810000c03a9f42a180601d42a180983046a850a86018235
  | 5, 2, 14 => 0x5466310620f4120c118f9434151e810cca150c044180653e0611e233da8551a0c118194f81840830f6a150c10046ab53e04838233da9f030110b1ed42a180601c7ca1506200460650a8f5940411a8547a0e118f9400370c03046815300f418235
  | 5, 2, 15 => 0x2c8548c110229f128180d9ed4d63d0003046a15090607a0750a9a8f03d11a8547aa30608d400150c078188152002846555090f4082307a854223d022ad42a181ea2846a151e830460653e0d432233da85504110208d47a6c0200018a003e044327b4
  | 5, 3, 0 => 0x428447a000628682a3d200294d6150906046a7c0c02c467b582810182307a8002a411888d07a044508c3ea151e8100e2e50a91822040128682a182008d42a605183046a151e90046e650a90000232aa8547a04119b542a181e9c846a000a860461b4
  | 5, 3, 1 => 0xaa94300c11a8547a400001d42a3d448300ea151e900140750a8105a232aa854383d061d147a51020000ea1a1e9000869520010465507a854140c6c9554007c0e06cf687c058f4147b50a848224002285430401181d4001508810948151eaa408235
  | 5, 3, 2 => 0xa8f4182383285462c90608d4f82b021ec04a7c0e060cc7b53e0609e233da855543d0608d42a3d2032446a001e8005a0740a8f4002325285430130203142a080c0f446a150c1187a0750c044182307a9f0300a331ed42a40118f9a2a8e1e830463e5
  | 5, 3, 3 => 0xa918463e2aa8547a0c11c1d42a111e83120a3d0208c940f52c854304011a85418761f34547a400201c1ea7c0c078807b53e048307b0129f13411021ed46e111e81018a6b0a8608c2350a8f514231f29f018803da6142a3d20010b0a180502418235
  | 5, 3, 4 => 0xa918080762a85438180883142a180880018a1a1ea8c186950aa34000c11a8002a112903102a180882818a15198f4080c53e02c467b1f28547ab72001142a184883046a7c09044f60653e010f602172855540c1181942a310883046a7c0c064467b5
  | 5, 3, 5 => 0x1e828000c03a9f0ac233d81942a411e81046a154a844082353e8f43a0411a8547b080608d47a400481046a18000304607549854300c11a85430041192942a461e81c7ca1a1e828000c50a860800403ac102a180608d4f818231ec04a1a0c00018235
  | 5, 3, 6 => 0x3e2694c0a3da854000c1181942a180608dcaa151eaa5922351e948182307a9f030233da91400150c08cda81505030460650a8f408b603a8f408701183d400120c08c1e87c061ecb00650c044080c07a9f08c113d8194f80b33810f6a8d02030460f5
  | 5, 3, 7 => 0xa8c4220406296430000608d400151e9002686b0a860182350a8601823672854303d0e88d42a3d0236046a000a82c082340aa087a231f28540823559555383d0601c7ca15090347a2350a8701823032854300c11ab9400150c144468151e83046625
  | 5, 3, 8 => 0xa860080c11a9f01c233d81942a120c04446a6b068f4182353e06150233da854300c03819400182308c1e8001e874080740c011142307a81018230303d42a184881018a151e81198235000554c0a062374080c11ae54f81120148f6a3d020300e1f5
  | 5, 3, 9 => 0x3e04838113da86008000601d42a111eb2808a150c030469850a8607a0c0129f02411051ed42a110208c5ca150c044186950a810180768a8002a182f03102a3d0201d56a150c148182354285430110629f08c11551ed4f8463d8f804a15230f426045
  | 5, 3, 10 => 0xa860220c07a8002a182d88d02a111e8300ca3d09800180751e83046e607a85418235881942a3d0642446a150c374802350a8f408d203a8f408da1183d40015189184687c08838f63e53e060187b012b88300c3d81d400150c0b40e89c0a86018235
  | 5, 3, 11 => 0x3e06022723da854223d2881142a3d2b00046a180608c0e0f50a83046690328547ad811b9942a3d0e88c7ca1505900082353e0602c7b0128541823481554f811061ec0ca150c030465850a8f4ee231f2868300c1183d42a111ea8c18a150c11822235
  | 5, 3, 12 => 0x1eb24182307a9187a001181d42a115301018a0c118f9a20f51e9003a0403a9f03011059ed40015230100481508831623e5000001a110618688c3d0008d42a1e02030aaa150c044187453e298800a3da8547a000616142a46088f400a7c08810f66d5
  | 5, 3, 13 => 0x5422040721f47a400008d42a3d060f804a1518830460751e810185807a918223d0203d42a120c04408a151e8300e9057d0f418231f29f030402f1ed47a560208c1ea3d0003046b950a861de0c11a854303d1199942a0c118181ea150c03046e65
  | 5, 3, 14 => 0x3e0707a663da854300a0601d434180683046a150608ce80650d060080c34a8682a1c0c03142a951e88c7ca590c030460f50a8601a110629f0e4233d8194f8123d81c0ca150c102042353e060ac7b03a8682a18050315ac152304408a1508aa87a0c5
  | 5, 3, 15 => 0xa8f5700c11a85424041181942a182b01046a15060f8aa5852c9187a0011a85430c90608d42a7a0c03046a1806830460750ac14080c11a85438180601d42a460888c7ca150c000180750a8f4000e11a9f07a663d939400150c044808152304408d55
  | 5, 4, 0 => 0x3e060141b3da8547a23330f9400152008c0c80018800180740ac2818231f28547a4003b3942a5d1e81046a1502030465f50a83418230328007a400001d030040601c1ea7c231ec0e0651e8101c2307a85430040616142a111e810b6a150c11822045
  | 5, 4, 1 => 0x1e80018072aa85430040708d434150906046a001e9b0000c40a8c4080c03a8547a231f0b942a1102031d6a1523010460650a8f4c20411a85448180208d42a43020300ea7c0e060367b52c8601a0c11a9187a040001d42a181e8b446a181e900460f5
  | 5, 4, 2 => 0xc034080c03a8f418230392542a46088107ca1551830465550ab8c18230328542240022c542a4608ac008a3d021a0460f50a830465503285424181181d42a3d33810cca15188f4802350c024080c11a8f400e30601d4f8432008cf6a7d0a91822045
  | 5, 4, 3 => 0xd054304611a8547a04061b942a183390046a001e944000740a844183e2aa9f0300c3dabd4f818479ec0ea7c09070f60750a91800232aa854a204119554d6150c04418a152008caae65498541823032854d43d0208d42a7a0c01018a7c0c230f6075
  | 5, 4, 4 => 0xf480231f03d42a3d2001004a3d0208c400f5
  | 6, 0, 0 => 0x3e070300c119ed8f8120c08ce87b60aaa87a0c118f982a1c0c0f4182363e060220c6c9ed82a3d020300ee560a8607a000608d800151e94818235001f0187b0381942a181e82818236000007a0c119250f81c088f4807b6000002a120c08d0f8121e88cf60663e060085b119ed800150c044080c5
  | 6, 0, 1 => 0xa81018232a9618f80c11b64f60663e0f480233db398007c0c08cf6ab53e010187b2a8098303d02030460f6000002a182308d0f8461e88cf606600054080c1181942a3d02030468463e3087a04119ed82a3d020300ece63e06018233d9398003d02000180753e0447a04169ed82a3d0203046026
  | 6, 0, 2 => 0xa8f4000c118f98f81281010467b6000547a0c11b994f83d20148467b600054000c1195542a3d05030463e60a8c47a040608d8f84653010467b63e10c080c119ed8f83d061ec7c5863e118223d3d8f98f83d2b08cf63e63e0602240021ed8f8182308ce87b63e1011a04119ed8f80c3d81caae66
  | 6, 0, 3 => 0x3e04830e3119ed87a040608c7c0f63e04830233d9558f8400208cf60663e0487a0a119ed8001a1e810186950001018232a83d42a181e830466963e01046663d9558f84608810f607600054300c1181d4007c09044087b53e119543d119ed8fa3d02030460f60a81018232ab998001a0a86018235
  | 6, 0, 4 => 0x548c111e81142a181e830460f63e060220c3d819800151e958082352c8547ac90608d8f88d0608cf60663e06080233daad8f818061ec0e3e63e03100233d8198f83d65010467b63e0f41c233d8f9800151eb2418235001f0300c11c2d400150608c7cd153e048383d119ed800151e80018075
  | 6, 0, 5 => 0x1e81018230787d82a181e830467463e0f480233db998f83d0208cf66d63e0607a72119ed8007c0c08c367b53e048303d3d81d800590a86018235000f4080c0383d4007c0c078187b53e10014233d9558f8111e810f6ab63e0f418233d8198fa150c01018236748f4080c3d81d800151e81018585
  | 6, 0, 6 => 0x3e0105a233d9558f81c1e830e87b60a848303d0208d8f80a06364f65560a8f41823348f98f81208900087b63e06080233d81d8007c08810947b50a8f4000c11b6582aa61e810182363e0f4087b038b98f84608810f60260a8f41823588f980000068f4182340a860080c118f982a110203046556
  | 6, 0, 7 => 0xa8f418231f03d800150c0f4802351e81018236c83d8003d04810182353e2a87a0c119ed82a111e810180760a8601a3d0608d8f818230f4f60763e100467b1f345800150c010180756b0548c3d0208d800151e8101c2353e0f5120c3d81d83415088f4080c63e0f4800a3d81d9c2040608cf6556
  | 6, 0, 8 => 0x3e0703011061ed82a3d0501018d96001f02252061ed4f81808828187b62c854223d0203182a180203046d963e0f56e40021ed8f8aa0608cf6066738547a040608d8f846119ec7c5560a8608c3d0208d82a3d20010002363e030ec7b1f34582a3d20028082363e0f480043d96180000088f4000c4
  | 6, 0, 9 => 0x3e010467b5595582a461e810463e63e07018233d81982a3d2001046b160005430dd0608d400152301046555001f030233d9b54f80a0608cf60663e8548c3d0208d800151e900463e5000547a044508d4f8180208c947b63e1187a7b038f98f81820010f60760a8447a04060098f846021ec0ec56
  | 6, 0, 10 => 0x3e060a40c119ed82a12230f4082363e0483011119ed80015230f4080753e060187b0381982a3d71830463e6001f14c0a061ed42a3d0608c7c5560a8f48004119a59c204061ecaa5863e06018233db39a183d0608cf63e63e0f408d8119ed8d6150c0f418236001f01604119ed42a3d0235418236
  | 6, 0, 11 => 0x868f418233d8f98007c0c0b4f60750a860080c118198f8111eb28087b63e06018233da6182a040608c0e5563e0607a0c3d8098007d1e800182353e04408233d8b982a3d020300ec563e010187b03b458007c0c178187b50a8f480041183d8341502030465561e810182307bc58f83d021ec0eab6
  | 6, 0, 12 => 0xd0f5ba040608d8f83d6c08cf6e663e02c8004119ed82a461e81046d960d0547a040601d8f8180608cf65863e0f4ee233d8f98f81823044467b6001f0305b119ed400000a860220c43e0447a0c3d8198f80c11ac4f60663e0f41909119ed80015410f4082353e0f408d23d81d800000003046554
  | 6, 0, 13 => 0x3e0f4187b1f009938151e830463e63e0483011021ed800181e830460f53e0607a23331ed800000a830460643e06018233db998f81153010187b6000007a000601d0f83d0203046f660a8f414000608d8b2150203046556001f08c043d8094f811062c4f63e63e078080c3d9558f81808830e87b6
  | 6, 0, 14 => 0xa8f480041195580015188f4182350a8f4080c6f88d8f81c0c030f60763e11822233d8f9800151e87408235001f03011201ed4f84608811aa7b63e060140c3d81d82a3d02030461f63e03046743d8198b2151e810180763e0608102119ed87a0a02030460f63e045543d061ed8007c088101c7b5
  | 6, 0, 15 => 0xa8f4000c11ac582a1802000182363e01018233d97d82a1805010182360005418232ab9942a18088f4182363e060080c3d9618f8111e810b67b60abec8c3d0208d8f81823044087b63e04808233d8199dc151e81018236000542204062c542a3d20011c62363e060ac04119ed8f80c3d8f8aa586
  | 6, 1, 0 => 0x1f42a180608d4001523044082353e0f4467b1f0b987a040608d620f63e11808233d8198f83d30810467b60a8f4080c11bc1800154a8f4082353e10c080c3d81d8f8181e8b4467b6000f418231f03d400151e810180253e0f446663d8f98007c2008cf60653e0f4807b03b3982a1c0c01018236
  | 6, 1, 1 => 0xa860223d0203182a180203046b16000547a04119994f840119ecaae660a8447a0c118f98f84608810f63e600054300c118f94f8e30608cf60663e0448004589ed82a111e811aa0c63e030467b2a8198f8120c08cf60763e0f4ce04331ed82a3d200740823600054080c2a9614f81802038467b6
  | 6, 1, 2 => 0x3e0483804119ed82a3d6e810180763e2a818233d9558f8120c08c367b60a8f4bc040608d82a1802030466963e0488c11021ed8f8182308cf6076000547a04118b9400000a860180743e0f4187b038198f83d1688cf63e63e0f480043d8098f81833900467b63e044187b1f15580015090607a235
  | 6, 1, 3 => 0xa9187a0a0208d8f8181e88cf6ab63e854223d020318f804169ec0e5563e06080233d8f98f8040608cf60660a8f408a30608d800150c1187a235000547a400008d42a1802030460f60a8f4080c118198f840021ecaa5863e0f40816119ed800151e900142353e118467b1f3458f83d0637cf6de6
  | 6, 1, 4 => 0x3e0708c04119ed82a111e810183e63e030467b032618003d20010460f5000547a0a0636542a11580f4080c60a860080c119d18f8042d88cf65563e2a87a0c3d81d8001508810185553e11822046c9ed82a461e8100023600054300c11b654f8180608cf62963e0600872119ed8f8120c010f6076
  | 6, 1, 5 => 0x1e81018232a83d82a181e830460760a8601a040608d8f81823010f60763e048223d021ed82a040608caaeb60aaa87a040608d834150c0f4182363e070080c3a1ed82a3d0038c18236001f03023251ed42a3d0003046556001f030403d81d42a781e810182360a8f4800411999800151e8105a235
  | 6, 1, 6 => 0x3e0f408233da0d8f8180f0f4187b63e0f4800a6c9ed8f8046c08cf65563e04480043d9558f8182008db27b63e030467b1f3458f81871830f6076000f414000608d4f818061ec0e556568547a400208d82a3d0608c7cd160a8447a400208d87a0471830460f6000548c3d118f9400150c10008235
  | 6, 1, 7 => 0x54300c118194f8111e984087b6000007a1d0208d0f8180608cf60263e06018233d8ed834151e830463e60a8f4080c1193982a1c1e810182360a86008e30608d8f8120c08cf66d60a9187a04119a582a1802030465560a8447a04063658f8181e88c367b6001f0300c119ed4b2150c0f418236
  | 6, 1, 8 => 0x3e0787a0c3d8f98003d09800182353e360467b2ab999fe151e810182363585430040608d800e20c030467b50a845ba040608d8fa1502030465563e030f6071f155800150203046d150a8607a040601d8f8110608cf6066000547a0411aad4f818061ec0ece60a9187a041183d82a3d0608c0e3e6
  | 6, 1, 9 => 0x3e10008233db4582a3d2001046ab63e0447a040b1ed82a3d020300e3e63e060080c3d80980015020300e5553e04808233d9558007c08810f62e53e06080233d8198fa151e810180760a8f426040608d90a151e810182360a8f5fc040608d8007c09060227b50a81018231f1558b2151e830463e6
  | 6, 1, 10 => 0xd0547a400208d8f81c23044087b60005438180608d400150c000182353e0487a043d81d8f84608828087b63e0607a233d9b5800150c02818235000543c3d020314007c0c030f6585001f03046089ed4f8180608cf6de6001f024233d8194007c0c158467b53e044080c3d8198f83d0223c467b6
  | 6, 1, 11 => 0x62000608d0f840021ec0e556088f4080c1183d8f83d05010cc7b6000007a400008d0001802030460f5001f08c233d8194f8a61e828187b63e0600823331ed8f81853030467b63e0f418763d8f98f81e02030f60260a8f480041181d82a040608db25563e02c7a04119ed82a111e80018236
  | 6, 1, 12 => 0x5462040608d4f811061ec7cd163e0607a2d3d81d8b2151e900082363e0787a40021ed8007c23044f63e53e0f4467b1f1519d23d061ec0e3e61e82812040608d82a3d0608c7cde63e060220c3d81d8f8180208cf62e63e0f480df119ed8f83d27948467b63e0f49e04119ed8007c0c038467b5
  | 6, 1, 13 => 0xa8447a04000318f8a60608cf63e63e030467b038198f8aa0608cf6d160a8447a0a020318f89409060467b60a86022040608d8f8181e96c467b60aa447a040608d800150c0447a0c50d0547aa30608d8f81c0c100467b600054300c11ac542a3d6e830463e63e0f43204119ed8f81820028467b6
  | 6, 1, 14 => 0x54300c1183d400151e830460653e0f418233d98d800001e944002341e810000c1181d8f81c0c031b27b63e060220c3d8098007c09070467b53e060082d119eda08151e810182363e04830233d8f98f8461e810f60263e060140c6c9ed8343d02000182360a870223d02031800150c03046695
  | 6, 1, 15 => 0x54223d060f94f8182308cf63e63e0608023589ed800150c030467453e0f414233daad80015230f400235001f03072119ed400151e944082353e0f45a7b038f98007c09060f60753e234080c3d81d8f89a53010467b6001f018233d819400151ea8c182353e0f4bc0c3d8f9800000a91822044
  | 6, 2, 0 => 0x42854223d020318f804061ec0e06600055543d0608d4f81c1eb54187b6001f0380c3a1ed400461e810460f50005424180208d4f83d05354187b600054f03d0608d4b23d0200018236000554c040608d4d6151e810182360a8f4080c11b398f8186a830467b63e0f4b6233d8f98f818088f4807b6
  | 6, 2, 1 => 0xa8f5ba400208d8f83d02030f60260a8f4000c1181d800151e8105a0754e0547a040608d8f818061ec0ec56000002a182008d0f83d2008cf60663e04830236c9ed82a111e810186960038818233d819400151e978080c53e0482204119ed800150c03418235001f030463d81d42a3d2901018236
  | 6, 2, 2 => 0x3e010467b2aa0d800150c030465553e0608c236c9ed87a040608c0e0f63e2988004119ed8f83d061ec0ee663e0f408163d8098f8180208cf6ab63e0447a403d8f98fa150c0f4182360d0f4080c1183d82a46088f4082363e06080233a1ed82a111e810180f6000547a042d88d400150c11808235
  | 6, 2, 3 => 0xd0547a0a02031834150c010182363e030f6071f3458f83d20178087b686830467b1f34582aef1e810182360a8f4080c11b9982a0400030465563e06022a6061ed8f8180608cf63e63e2a87a40119ed82a0a02030465563e031e8233d8f98f8461e829b27b60005430e30608d42a181e830463e6
  | 6, 2, 4 => 0x3e060187b038ed82a3d02324182363e8547a0c118f98006b0a86018235000447a000608d42a040608c7cd160a8f408000601d800000c0001823400054223d2001142a3d05010180762c8f4080c1183d82a18020304607600054303d0601d42a3d20408082363e1dc467b1f3458f83d2b010f6076
  | 6, 2, 5 => 0x547a0c038f942a040608cd25563e0487a233d8f98007c0c030f60250a8607a0c11b658f8180208c367b62c85430040608d8f83d2008cf64e63e0603c04061ed8f8187d918467b63e0707a40119ed8f8182038c467b63e06080233d955800150608c7c5553e04830233d8198f8180637c467b6
  | 6, 2, 6 => 0x3e0f4080c3dabd8f83d0223cf60760a8f418236c8f9800001e84c000c43e06022d5061ed8f840119ec7c5560a8607a400208d8001508b74080c50a81018232a83d82a3d0637c463e60a8f418231f2418007c08830f60653e0f418d93d9398f8182308cf60663e0707a0c6c9ed8f8181e900f6076
  | 6, 2, 7 => 0x1f030233d8b942a3d0203046b963e0f4464a3d8f98f8120c028467b63e0f4807b038f98f81129010187b60a9187a041181d800151e84c080c5001f07a0a331ed42a3d020300e0f600054243d0208d400000c030460f4001f03023331ed43415230f4082363e0601880119ed82a3d3390008236
  | 6, 2, 8 => 0x3e1183c3d021ed800150c044182350a8f48004118f98007c1e864467b53e0f408b2119ed800152001046555000002a310608d02a181e830460661e810182307b81800596e810182353e118087b039558f804062c4f60263e8547a400208d8f8182f030467b63e0483818119ed80000230f400234
  | 6, 2, 9 => 0x547a04119294f8460208cf60263e060140c3a1ed8f8182008ccc7b6000547a400201d4007c0c0b4467b53e060220c3d8f98f88d0608cf63e6000687a000608d4f81c0c118467b600054223d00031400000c034182340a861ba040608d8f81823028467b63e06008233d9b58b215230f408236
  | 6, 2, 10 => 0x3e0602240119ed8f89a1e810467b63e8f408000608d82a3d020300e5563e030467b1f0198f8182f010187b63e061540c119ed8f8120c0447a7b6000447a040603d4f8120c08d627b63e0447a04331ed8f8a605010187b63e070300c3a1ed8f83d20028cc7b6000f4000c1181d42a121e90008236
  | 6, 2, 11 => 0xf4088a1183d40015488f4080c5000551a040608d4f8111e900147b6001647a000608d42a3d2001046d963e060082d3d81d82a3d0238c18076
  | 7, 0, 0 => 0x547add0203046c00001f08c11021ed4000000054300c11a000f83d0608cf60663e070223d02030f6e7c088f41404061edcf8180881018233db800f818088f4187b6001f0300c11ac4f6c7c1e830467b1f379cf83d20010467b03b9f0080c11b64f6557001f038180608cf6c003e060140c119ed800590a8f4080c11b000f81e1e810187b6
  | 7, 0, 1 => 0x3e0607a0c119ec7ce003e06018233d9558f846088f408233db800f83d0216c467b6000002a111e81018a003e0608c04119ed8007c1e8105a7b03b000007c0c100467b5001f07a5e02030f6c7c1e948080c119edc007c550f418233db000f8120c010467b6001f14c040608cf6c7c1e81018233db39c007c088f4187b1f3000f8180608ce87b6
  | 7, 0, 2 => 0x2a040608caaa7c1e831be233d8f9c007d0a8f4080c11b000f83d061ec0e3e63e0607a0c11b64f6e003e030467b1f155800150c0f4080c11b1f0080c119ec7cd17001f0223d20010f6c7c1e828080c3d81dcf81802030467b03b800f8181e830f60763e0f481020208cf6e7c1e81018233db99cf80a02030467b2ab800f81871830467b6
  | 7, 0, 3 => 0x3e0487a400208cf6e003e0f40823251ed8007c1e900087b03b0002a3d0203046d96003a47a0c119ec7cc003e060220c119ed8f83d20010467b1f3800f8400208cf65563e0607a0c119ec0ce7c230f408233d81dc00000a8f4080c03a800f8121e810467b63e0f4ce400208cf6e7c1e83046d93d8f9cf8181e90008233db8002a3d02030463e6
  | 7, 0, 4 => 0x3e0f4140c119ec7ce7c02030467b2a961c00003e0608c233da800f8040608cf60663e0f4080c3d81d9ce7c1e81018233d809cf8aa1e830467b1f39f038181e830467b7001f07a520608cf6c7c0c0f4140c119edc00003e04830233da800f81808810187b6001f11a040608cf6c7c1e90008236c9edcf83d0238c187b03b9f07a04061ec0e557
  | 7, 0, 5 => 0x3e048303d0208cf6e7c530f4080c119edcf83d0608d627b1f39f030040608cf63e73e044080c119ecaae7c0c0f418233a1edc00151e810000c11b0002a3d0501018236001f07a04061ecb0c003e118223d021ed800000a8607a0c11a800f83d2b010467b6001f018233d8f9a2c003e06018233d81d8f8040608cf655733800f83d0608cf6e66
  | 7, 0, 6 => 0x3e0f4800411ac4f6e003e11808233d9558007c1e900467b1f30002a3d02030460f63e0447a04061ec04e7c1e828080c6c9edc00151e810182334b1f030040608db27b73e0608c3d0208cf6e000a8f4080c11ac58f83d2002808233db800f8181e900467b6000002a3d0608c7ca7c088f4080c3d81dc007c0c010187b03b000f83d02038467b6
  | 7, 0, 7 => 0x7a040003046a00001f018233d819400151e811c60c11b0002a3d02030465563e1187a0411b64f6e00001f03011061ed4f81802030467b0339f0080c119ec0e5573e0f4080c3d81d8ae00000547a400208d4f812230f408233db800f8461e810f60763e0f5c60c119ec7ce7c1e830467b1f155cf83d0235418233db9f08c3d0208cf63e7
  | 7, 0, 8 => 0x3e0447a0c119ec7ce003e06018233d8f98f8111e811aa0c3db80000151e80018235001f0080c3d954b0c003e1182204119ed8007c1e810187b0131f0381802030467b73e06014040608cf6e003e030467b2ab998f818088f418233db9f1f6461e810467b7001f02204062c4f6c7c1e90008e3119edcf83d20010467b2ab9f07a040637c467b7
  | 7, 0, 9 => 0x1f0300c11b64f6c7c230f41404119edc0015088f4080c11b000f818230f4467b6000002a180203046a7c1e81018233d819c007c1e90014233db1f07a5e02030467b7001f07a04119ec5cc00001f0300c3d81d4007c090607a233db1f030111e810187b7000007a040608c1ea7c0c0101823589edc007c1e81046663db001d23d02030467b6
  | 7, 0, 10 => 0x3e0707a040608cf6e7c0c011c60c119edcf81802030467b2ab9f0223d02031b27b73e0f418233d8f9a2e7c088f48004119edc007c230f4467b1f3000f81820010467b63e0607a0c119ec0ee7c550f4080c119edcf83d2001046663db800f83d020b4467b63e0447a04061ec7ce003e0f4140c6c9ed8f8180203046743db800f81102030f6556
  | 7, 0, 11 => 0xf83d20010467b55b9f07a04061ec0e3e7001f0080c3d81caac00000007a000608d000151e810182303b00034151e810182363e01018233d8f8aae003e01018233db458f8181e810187b03b800f83d0208cf6ab6000002a461e81046a7c1e830467b038f9c007c0c030467b0331f07a040608cf64e7
  | 8, 0, 0 => 0x1f0303d0608cf6c7c1e81018236c9edc007c1e810187b03b1f07a040608cf63e7001f0080c119ecaac7c0c0f4080c119edc007c088f4080c3db000007c0c030467b53e0f4080c119ec0ee003e1187a04119ed8f8111e81018233db800f81802030467b63e0f408e30608cf6e7c1e81018233d955c007c1e90008233db00000151e81018235
  | 8, 0, 1 => 0x7c1e8101823589edc007c1e830467b1f31f07a0a02030467b7
  | 9, 0, 0 => 0xf83d02030467b6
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
  | 0, 0 => 0xfc0f33ffe3ffffc000ffffc0f00038300003fff00000000000003f03c03ff8f0000ff000000000000000
  | 0, 1 => 0xfffc60ff003f38f8000000000003f003c38f800000ff000000fc3fff07003f000001c3f000000e00
  | 0, 2 => 0x3fffffc7fff03fc3ff8fffff00039f00003fc000003f0cc001c3f003ffff8003f0ff001c00003fff000
  | 0, 3 => 0xfffc003f03fffff8ffc0000038000fc3fff0700000cc00003ffff300e7c0000fffc0000003fff000
  | 0, 4 => 0x183ffff00ffffff003c38f8003f0cc001c00003fff000ffff33ffffc0003300000
  | 0, 5 => 0xffc00707ffc0ff3ffe3ffffc03fffffc0fffffe3c0003fff000fc0f0003e3c0ffffff1ff
  | 0, 6 => 0x3f000001c000033000000000fffc003f003f38f8003f0ff001c00ffc00707f0000ff00003f03c03ff8f
  | 0, 7 => 0xff00003fffc000fff0000ff000000003000000000033fc003f03f33ff8fffff0003ffc0fc0cff1f3
  | 0, 8 => 0xcc00003f003ff8f80ffffffffffff003ff8f800000fffc003f03c03ff8ffc00ffe3e03f003ffff80
  | 0, 9 => 0xfc00ffffe03f03c000f8ffc00cc03803f03f300f8ffc0f00ffe3c0003300000ffffffffffffffc000fff
  | 0, 10 => 0xfffc003f003ff8f80ffff00ffffff000000f80ffff00039f00003fff000fc00f0e3e03f003fffe00
  | 0, 11 => 0xffff00ffffc0fc3fc0070fc00ff03803fffc000e7cfc00fce3e000ffc00007cffffff039f00fc0000070
  | 0, 12 => 0xfff0fffffc00003300000fc0fffffe3c0003fff000ffff0003ffffffc03ffff0000ff000000003fc0000
  | 0, 13 => 0xfc0f33ffe3ff03ccfff8f03ff00001fff03ccfff8fffffffff9f3f003ffff8003f000001c3f003ffff80
  | 0, 14 => 0xfc00f0e3e000fc330007000000000000000330000003f000001c3f003f38f800000cc00003f003f38f80
  | 0, 15 => 0xfc0f33ffe3ffffc03ffffffffffff9f3fffc000000e38c00039f00fc3300070fc0ff0e3e300003fff000
  | 1, 0 => 0xfc0ff3ffe3ffffc000fffffffff039f00000cff183fc0000ffe03f000000e00fc0fffffe3fffff300fff
  | 1, 1 => 0xfc00f3ffe03fffc000e7cffffffffffff003cfff8003ff00001f3f003ffff830000fffc003f003c3ff83
  | 1, 2 => 0xffff0003ffc0003300000fc00f0e3e03ffc3fffff0ffff0003ffff003ffff8003f0cc001c3fffc000e7c
  | 1, 3 => 0xfc00ff038000ffc00007c03f0ff001c3fffc000ffffff000039c3f003ff8f8003f0ff001c00fc0000070
  | 1, 4 => 0xcc000000003fc000003f0fffc1c00fc00000700000cc00003f003cfff83ffff00ffffc000003f183
  | 1, 5 => 0xfc0f00ffe3ffffc000e7cffffffffff00fc000007003ff00001fffffffc0ffffc00ffe3e03f03fc38f8f
  | 1, 6 => 0x3f0ff001c3f03c000e0c0000cc00003f03ccfff8ffc0fffffe3ff03fc38f8f0000cc000000fc0000070
  | 1, 7 => 0x60ff03ccfff8ffc00fce3e000fc0000070fc0fffffe3ffffc000e7c000000fc60c0003fc0000
  | 1, 8 => 0xfffc003f003300e0000003300003fffffffe7cfc0fffffe3c0ffffc007fffffff03ffff003f38f80
  | 1, 9 => 0xfff000039c00000cff000fc0fcc03e3ff003c38f8303f0cc001c3f003ff8f800000ff00003fffffffffc
  | 1, 10 => 0x60fffffff8ffc0000ff00003f03c000e0cfc00f0e3e0ff003cf8f8000000000003fffc000fff
  | 1, 11 => 0xffffcc03ffc0fc000007000000000003fffc000e7c0000ffe0003f003ff8f800000cc00003f003c3ff80
  | 1, 12 => 0xffffcc039f0000003f000fc0f00038300fc33000700000ff00003fffc000fffffff00001c00003300000
  | 1, 13 => 0x3f0ff001c3fffffc0e7cffff00fffff8ff0000e7cffff00039f38ff0000e7cffff0003fff8ff0000e7c
  | 1, 14 => 0xfffc60ffe3c000fff00000000000000330000003f0cc001c3fffc000fff0000ff000000000000183
  | 1, 15 => 0xffffcc039f00fc3fff07003f0cc001c00003fff000fff0ffe3fc3fffc000e7c0000cc000000003fc0000
  | 2, 0 => 0xffff00039f3fffccfffff0000fffc003fffffffe7c0000fffc0000003fc0000ffff0003e3fffff300e7c
  | 2, 1 => 0xffff0000003fffc000070ffff0003ffc0000000000ffffcc03ffc0003fff183
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd80f33b74389240000291fedfffb79712497fff4246ff5ffb59d1201402d404b6daff4af6d2497fed424
  | 0, 1 => 0x4860ffb43f38fd0db6fffb71b3f243c38f90b7faff4afe9bfd7fff6f56ff5ffb59d3fffffede7c
  | 0, 2 => 0x4860ff257c3df94ffffffb79f3fffffffffe6ff5fffdbd7fffffffffeb7faff4afedb6d7fff6b5
  | 0, 3 => 0x48003693ffedd4efdb5ffb78d3ffffffffff27f0cc48bc3fffffffefd6ff5fffdbd36dbffffd6e
  | 0, 4 => 0x4b65ffb51936dbffedced492500b5093ffffffdffc27f0cc48bc40000012102db6f3fb75b89243012291
  | 0, 5 => 0xdb6fffb75b80494007025fc9ff3f7e79201402d405fedffff7f7bffffffffff0000000000009280121cb
  | 0, 6 => 0xffffffb79f1bfd7ffd6f4ffffffffffbffc3f38ff0ffffffffffc0000002001db6fffb75b92497fed424
  | 0, 7 => 0xb490f04ae4edb68000bdb924aff025289243012291d80f33b7439291732d444900a000242c9fc3300372
  | 0, 8 => 0x27f0cc40bc3fb6bff8fda24900048e4ffffffffffeda4fffb75380000000000fffffff7ffbf6d7ffffb4
  | 0, 9 => 0xfff5fffffd2402800090affffffffbf00d83312060db6fffb71b09b433102d0b6da004af6c0000000001
  | 0, 10 => 0x4860ff243ff8f906db500fdad6db68000bdaffffffffbf52d97fff464fdb5fff7ed3fffffffe7c
  | 0, 11 => 0x6c9500b5a549fc3fd22f1ffffffb7dfbfffffedefdfdb0fcebec00928000048ffffffb7df896c00122b1
  | 0, 12 => 0xfff5fffffd496c33122b0db6fffb75bb6dbffffdefb49a0002e6c9240012291b5b0ff4aec36dbffffd6e
  | 0, 13 => 0xdb6fffb75b9201402d5060000000000764bffedd2effffffffdfbfffffffffc27f0cc009c3f243c3af90
  | 0, 14 => 0xfedaf0e3f6adfeb312bfbd92fffb70b00d8331206002400000107ffc3f3aff0db6fffff1b3f243c3af91
  | 0, 15 => 0xda4fffb7539b6d7fff6b5ffffffff9f3fffeaa4000e38c55279f3fffffffefdfc9ff3f7e736dbffffc6c
  | 1, 0 => 0xfc9af0e3e6bfffffedf7effffffffffc00000001026db500fdad3fb6bfe8e58d80fffb74389fc33122f1
  | 1, 1 => 0xfc95f3f7e53fffffedefd6db5fffdad7f27fcfdf9e01250014093f243c3af93d92fffff4bbf243c3af91
  | 1, 2 => 0xffffffb79f00d83300060fedaffe3f63ffffffffffffffffb7bf7f243c3af92b7faff4abe6db68000a58
  | 1, 3 => 0xfdb5ffb7cd000000000006ff5fffdbd7fffffedffffff5ffb79d3ffebffaffa27f0cc48fcc9240000291
  | 1, 4 => 0x4b65ffb51924dabfd296affffffffdf800000000014925fffd093f243c38f9224900000a46492bfd28c9
  | 1, 5 => 0xd80f00b74389240000210ffffffffff09240012291024a000012edb6bfc0bdbfdb5fff7ed3f243c38f90
  | 1, 6 => 0xb7f0ff4afc7f27fcede1c6db5fffdad2402800090a900a004a62ff26bc38f9a0240cc00102dfebfc0a78
  | 1, 7 => 0x4925ffb569c0000000102ffffffffff004800020210000004860db6d7fed634000000482052497fff424
  | 1, 8 => 0x48207f6d7fffeb4900a330242bffffffffff924aff0252a492bfc094b2490ff00a47f6d7ffffb4
  | 1, 9 => 0xffffffb79f12014ced404912acc4a4abf243c38f9325b0cc48ac7f6c3ffafb04925ffb5093fffffffffe
  | 1, 10 => 0x207ffffffdffe0120ff48083693ffedc4cfc90f0e3e47f26bcf8f9a924a00025289240000393
  | 1, 11 => 0xb7facc4afec9b400002d1924aff02122db68000b5a4925fff5093f243c38f920120cc48083f6d7c3ffb4
  | 1, 12 => 0xffffffb79f1249403f424d80f33b70309fc33122700000ff00003fffeaa4291ffffaad8ac40000012081
  | 1, 13 => 0xb7faff02debfffffede7cb6da004af6f9ef155befd6db500b58d39e71549efdffffaa92f6f9f71549efd
  | 1, 14 => 0x4925fffd49bce39549f7e492500b5092492b30094a27f0cc009c2db6bfc0bdb000000004080000000183
  | 1, 15 => 0xffffffff9f1bfd7fff67427f0cc489c12497fff4a5fffaffebfeffffffedf7e4925ffb5092492bfd29cb
  | 2, 0 => 0xb6da0002b66db68000bdb924aff4a52bfffffffefd4925fffd49a4003fc0900ffffaa90003fffffffe7c
  | 2, 1 => 0xffffaa9252bfffeaa42d1f7de5527ffe492bfc094ab6dacc02f6d2497fff4a5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 270 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 270 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 270 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 270 then wireAt i else 0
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
  | 2 => 9
  | 3 => 230
  | 4 => 1213
  | 5 => 1997
  | 6 => 1285
  | 7 => 383
  | 8 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xee7b309adea54582b033ebbb7a9ca9c869116ed0614a60975dfc97404d20df9e13fc246e
  | 3, 0 => 0x4cce28234af8ea0e4a6faaee499e01cc498793094896d6d247fe017147bc5072473216b74694346845b8ca4445aa31163f5d28ab3f1e89393eae503d3e35563e3bf928563a720a37380f227437b4b34c36a6ff3d369ecc4035f633d53528b98c3513c068344b9c5433ba79dd33868097329c17c3322d5c88311a3ca92abb20de29e3799128f9763f27afcdd6277aa9852496c3b723a4e65c2314e16221612435214da3d51fcda5031ebe861e1d563cbb1c6a8a96191bab1f17f5d63416effa2c156bc9be13fd371713fc246e13943ed811b96a73111f57a3111a1bd510a4e78a07e608e00403d6ef0340649f02f1d5f802e9f28402dcc6eb00e1e76a005e93b1
  | 3, 1 => 0x9dad22d09cbadd309c7c38099ad6776199dc319a99b9615696306bf394c063589025f81f8fe5ed398f8ee92c8f859f348d8506a28a6bfc838a60a52789acf283886747c88835060b87365d018722dca186fda13386500fe1835c8db582cf7dc1821e52147e426b137bdfe7647ba15b0f7ae81bb27a3fc42c7874ece67758de7a768f7ceb763a3d127510f00473acf5f97278888f710a34d9708286016ffc6c356e24873b6d3cc6076bf4a4336b764ee969aa4431696661d06667009465559daf650dc73f6446c77f643544e2628021645f7255c85d32ad875d022b7a5941e69c58cbea3c57617f8753fd82a553203cc45173cc645136e4a0512da3534dd328cb
  | 3, 2 => 0xd81a2b68d690bacfd58d313dd4e5f6e8d2884357d17a68c5cf7f7cfdcf3e879cce22978dcdf7061dccf3f302cbdd1071c9bcf574c9aa2fa9c958086fc92e238dc8f7b973c5131208c506022dc3c00232c1ebd377c199bb80c0c333a8c0320ed0bfccdc27bf5aef5bbf2b6626be38bedbbd268ebbbc348dbdba8f9cd9b9e99cb3b8dcbc85b8cbf540b7abc41cb61be0a1b46454a1b38eedcbb3784071b200b838b13add69b0ab9ca5b033ebbbafcd3700afaa1a07ae6c0f9eae41a12fadef47c1ada30eccab7f69e2aaec33c8a9719360a7b0225da6b9d7eca425953da403d471a3d3d2d1a265e914a1d960f7a19e03d1a0ef430b9fa6802f9ebae6659eb4e1b0
  | 3, 3 => 0xff0a7887fc8bf2d1fc42cf5cfc0d2d1bfbfb048dfb7e183ffaf54ea5f8ab85cef5dc8ccdf310e574f122091eefce12b2ef92e738ef52220feef2e184eddcb9f9edcac4b7edae3b7cedabfaf0ed74a76ced600670ecec4ab2ec73dbffeb2bc755e6383d37e548fbc6e1b52030e041dc04dffb5a14df4b2652ded39350dd9f737adba30a38db8133aedb7ddf57d905dd3ad8e14f8ad884e9af
  | 4, 0 => 0xb3de3c30b0588140abf87320aad18640a9da3780a9057c90a49ac0a0a36f6610a36348c0a1274640a0d9a7b09b7e5f909b3a02609b2d5b80989c9ef08e6399e08891b0f08295698081d00b50811d83c080c533207e9aaf707aed05d0797cfdf078da9af076f47f40767b5fa07619faf0722f5bb06e1205d06cdd60306aabf5005ea1fed05e0f14f05db24ec05b5b4bf05ab234c05850247052ec9ca0505d80004f664ef04e7a44c049ea026043953460403d6ef03d790d1031019660304e35402cd6a5c02b0c2ee029178fd02647f620204814201e3670a01d374f001b95105019e509f015ac5290124f9c000ffaf4a00ff71090091352d005e93b1005a0db5
  | 4, 1 => 0x1a259dcf1a1629471967fc5b19485b9b18eb5fe618cb6e9b18c560e3187510b5185e8dac1847397317e2fa7c17b0f9f616ae1d491637471515cfdc0015a8e1dc1566f8a814e6e70214d1ca8c14960c7814931edc1444b2141404fb7b13b0fa101356ee081320c0ea131f86cc12fddc9612efacaf12cff6be11e2ad8011d7def0117d72291109dea410eddb9e10bec06b10b05c581095c58d108297a51059d2e91010b8a70fdb50770fa422f30f8ce88e0f4cbb080f0b1cd30eb159790e8a70700e88da820e0f59630de1f3180db4cc2d0d47ca170d1e741a0d1e28a80d1b3abe0cddc6fe0cd217490cb9dbf70c80a2020c78d3170c0d602c0bbf6d410b849692
  | 4, 2 => 0x2836631a2814118e28134fb927e5081427cbfbc9273eb2512724374326f72eef26e5528f2663d18325fb11ab25eef3692586d37224e5bb5224aaf130249647bd2493f68e2450d735242386c52336546b22ad5dc9229aea5c22782d7b226115c622583e762217f2512215c370213ab148211fba1320f3382920f1591220ca719a20c07f7b209fb1df2076b506205d22332045efbb203800ff200755c01f553f461f18d0e11f0e19fb1efbbaa71ed6e2511ec3ba561e6e505a1e628a461e18ac251df951391df510741de35b0f1dd7ef361dab211b1d2640bc1ccb4d021c91e3701c6975261bccd4571b5c03671b1d99a41afecf5d1abebe421aa7f45f1a2e6161
  | 4, 3 => 0x3482546e347c508734342e4933e39fea33dd32f133bb9573338c4da83329361732f4f9ee32d2325c32c4022f3281a78e3267ec37322df64b321c7d11320b898a318429e73126a53530bb5ff7300d92692fedcf672f9001092f808cce2f6b78d72f1c1f322e65a6302de584a82dbaebbd2d940f612d0892ce2c8af4e82c70748a2c6fa1412c0830bc2ba3c5282b91e75a2b8e174a2b6f5b0f2b5e74a32b514a6d2b45e6752b3989152b34fc002b32e8602b028eda2ac6f8c42a96f7242a5dbd2f2a36005d29ee2bc029ebeb3429e14e4e297d7e762931e32d2927c01e29233ae4290164a728ffd63c28fc076a28e63abc28bf41f9287dfbb7286cb77e283d594d
  | 4, 4 => 0x41569b0440cd021e40746a3d4068aca5405cc3184043c7333ffdee5e3f31c63c3e8e60253e77be353e66db843e5b56e23e548b0c3e4926ec3decb80b3dd4c7ea3da3710d3d2a39283d2336463d21d7ae3d0bb5fa3cd8d5d43ccd5a423c9e83f53c802df83c3d09f73b9c27fb3b7a86d83a8e8c2e3a86471f3a6c064d3a5cf0ba39f8e03e391bc3063919dc5a39119aeb38fbff6b38e55d2738ce12d938cbe315388e1fea388c89fc3882bfa03874dbfe384d1d5f383af4d13829f02537f338d137cf4c7737be0883374f127b37353ee937224a9236fd833a36e7427936d0a67436aa73a736633ff23617dfbb36005fed35cac7703534a4d2353085c63513c068
  | 4, 5 => 0x4e1393f64e11be1d4df95ab74de7bc784dbab7064d5a0c194ca184a94c9ddcea4c94ed834c7b19f14c5f58064c2b73ae4bb709f34ba93f6b4b2850674b23698d4b047c7e4aaf1ba84aac03724a5797074a3b2d7d499aab14499a4871497f2a734970bf8f4912652648af4ed84896d6d2481adb1e47f8bfee47ed0e2147df1d0a47d74be847b7787f4755bb7d473d44d34700561146d505e646b8c8404684a8994635424e460e153d45c2999245a3085544c26dbc44a07ecb4475d87d4449c1ca443049be43f536ff43f2597943eeafeb43d786dc438c70ab4361a24d434f4321432b5fb042c4a16342a9e6c342653fcf41eec58641dc096e41d7b97741695dca
  | 4, 6 => 0x5be522df5ae8e35d5aa663485a7f171e5a2fa8b75a2d49b95a2aea7d5a12a79f5a1141e35a0f6cca5a07de3c59fefabe59ca546259962cff59299c12591579ce5905cc1458f4aa5158e23c5e58c4713758c2a5d058382b35580caab157bc41105773e34e57716c3a56d7d77f56b9a3e8566b3229565fdacd5648123155d519e9558fbde654c2266654716e325446ba15542fd18c541e1b4d5400402f53f97c0653b404c25331e8bc530a4c5752f3a2a952c900465285b9e6525f6f9b51fa6a8551bfa1af51abba02519bcd31517c8594514261cb513ddf105129728a511d7c794fd42f1c4f144b6a4f115d844ef522da4ee96acc4ee6fcc24eb043894e1c002d
  | 4, 7 => 0x6b1d359d6ab2d0fe6a842cee6a3a799669ca5cbf69865a9869595c9e693eb1b8692c59f9692af97c6916ee3168d518bb689bb2c5688c36d5683c916e683179cc67a8adbc672de8a2672b91ed66d5ad0766ca56e866a6fd3766875ba1666d08b6663f348565a6883d64fdd762649fde0a646fb5c7644e2344644c47dc6426925263815728632c1bca6309c06b62d9119b62b3361d627c74276268d57461ecc48f61be0ea9617f657260165b205febbe6a5fd898265fcc2fec5fc31f8e5fab0ad15f5e14625f54d1a65f4c060f5eedb8b85ed48ea75e8a1d605e4be9ff5d5f83255d32ad875d1bc4255ce763245cae846e5c66c1355c43f6b15c2267ff5c11c63e
  | 4, 8 => 0x7c83649d7c7a47fe7bdfe7647bba288e7b9d18ef7ade47ea7ad946727ab87a0a7a8eb0077a7546827a01d8d279f5a9bd7965123178156d97780805aa77e837dd77d29c6377cc4a227776f0eb770ee071767ec96b7615466275e9c5de75ba52a475b2d486756b8f537537d6187508fa9674fd038a7434df9c73f9e7d973b2351672af3a90729f419372993b5b7278888f7168a9d07153b0ac7152a300708246cc6ffa6a216fafc82d6fa6b7cf6f86394a6f7c970d6f733cfa6f5ca4866f0c7dfa6f056cb16edc08076ed940546eaad1536dedbf606dcd4cd06d83a2e56d669c466d431b666cc417ef6cbb00886c77f08b6c4a1ada6c1285ca6bae96b56ba5b5d5
  | 4, 9 => 0x8a3c874c8a26a1088a26100189e4d67689c7db7389a49c698994b8d58944e72b88f8ef3888ac46a0882cb46787e24e9087d4c4db8738da528722dca1871b408186d526fc86bff48c86b233e886af9b3286998bb48626177985ac4681857c36d78568f61884ec92d784a02e55848e575f843c3de68419fe01840519de83a8935083a18a9d838a61aa837cd623836f98b98350eb57831227de82f2aeef82daf28f8292d2d1826ee970825631eb823eadf28222dc8881f9541b81f8ba8881b87e5780b40b4880a28e538042af82801b036c7f8e23717f6986f77f131ca87f04da937ec268567e4ba9f87e0cc04c7e0a140b7dffedde7dc718aa7d4448507d31ecd3
  | 4, 10 => 0x967d3e819581d6e09518141d94f6ef1994d98d7694c9365f94b680789473683e93976dd1937faeff934fad5f9325e78792fe831392c2f255929f623f92454088921a3f0191f6e8cd91f6da2491cd5feb917c1ae4916a3019907656889042e3ff903f87bb903d72e9902588178fff5ca28fe5ed398fcabd818f5ddb188f45c4fd8f3902808ee0ba2f8ece342b8ea32de28e8ca6098e0618078de11cd68dcaa6858dba5b408d99d5328d6d93978d5058278d1aa64e8d13eb1d8ce999278ce287de8cbccbf38c8aef828c3427388c30a2fc8bdbc6d28baf08e68babe37d8b71c3b98b5e84838b56fac88ae8fca38ac1e02b8ab7b0968a6bfc838a60a5278a5664cb
  | 4, 11 => 0xa5392198a5163e23a4f845e2a493621ea42c8c00a4220176a4199a40a403031ea3c4cf62a3aabd74a3a76644a3941994a2a1fcefa25b9b1aa24f5f86a1ebe757a1907994a186e6c4a0d29868a0c11c1da0a266a9a086b7c3a0560227a0442b319fdf27099fa6802f9f6fff559f1a31e69f0d133a9ed435b89e9ecfa19e9800859e69ca6b9e5435349e3536dc9e348bdd9e216ff29dba0fbf9d7f1ec29d6e3a059d50a7f29cf7835e9ca3ac449ca2ac749c64c4fe9c37efc09c2eee119bd2b6209b878d019b8220e99b5760269b060daf9ae350679ad677619a7d82379a0a32fe9989e8c4994f0d4098c2b12b9887bccf979c12c596c7c769969d0600968a9242
  | 4, 12 => 0xb200b838b1bf3d50b15ceed8b11d6519b0b34aacb09d3b2eb07e51f0b0714877affcc889afece63dafb0d857afa01368af9e8d11ae9ed36aae96942fadf043eaaddc77cfaddbe6c8adb455d6ad0e57e7acfda032acab4f58ac8d7269abbe3803abbd5e9eabb2ca8bab8f2296ab755247ab65bf4eab527b04ab0d28f6aad587f1aaa82634a98c2413a982d08da9791579a92af3dfa8d5f594a896efe1a8729fc5a846141ca80d309ba7e75ca0a7cfd4c8a7b63f2da7a8a66ba7901abfa781b796a7723db3a7576164a7092364a7065290a6e6bdbca6bfb3e0a674126da63d0244a639ae97a637d522a5f484b9a5b194fca5a65214a58a48dba5559c14a54fab45
  | 4, 13 => 0xbd14805dbcf45c71bcef923abcea2e67bcc6043bbc348dbdbbf4907abbcd4858bbcc6f85bbb9ed75bb6cd28fbb03ffbaba8457f5ba7d9e30ba683f59ba54a373ba197a3dba03a11bb9de499eb9525166b8f73a6ab893dd22b87311a5b8276b0eb7fe7e42b7fd37b1b7e14b53b7da8a70b7cd01a5b7c20eb7b7be0abab7afbfc1b75b1054b73cdeaeb70024a9b6306c45b620c7f6b6187370b5e5255cb5b2b860b52d1e4eb5065756b4aaf921b4931c5eb47b8874b47884fdb46d64ffb46454a1b4631abeb4139ac0b3f696f3b3e50d76b3bdb8a4b38eedcbb33c3650b301c824b2e0cd4ab2bf6e73b2bcea00b2914bb9b28f8843b2840af2b2807cf6b24e2ff0
  | 4, 14 => 0xcb543f25cb3db24bcb265321caffb945caeb7314ca7f7ce4ca1ca173c9c4f6e6c9af0553c9aa2fa9c9916071c9860d24c955b161c9347b03c8f7b973c8ebce36c8c07c81c86d79e5c862eb3bc8483648c844f3fcc7ffb020c7d1e296c7d1b6eec768b24ec7506fa3c731fcc7c6abecc7c65d9a4ac6112821c60dc4d3c5d80f09c5cf2b8bc516707dc4fcacecc4c97bccc497f5fec3764d45c373d8e5c362cce5c350f8d3c24fa168c1f157f3c1b5d408c161fe33c11019c3c03c3af1c0184e11bfe588bbbfcf6e12bfc6391cbf9c7df9bf8e43d6bf505c06bf463a1dbf2440bdbec85323beb816bcbe63d2f0be5e8c3abe5e4258be04461fbdd3dc2bbd4416fd
  | 4, 15 => 0xd7e5b262d71667a5d6f24d83d6c11e37d658ce8bd653d8ebd641328bd6007496d5f901b6d5e81741d5a4abacd5a0e948d57b4edad5562a7ed4692173d45311f5d3e4284fd3cb826bd3b29f50d3af22abd38fd38dd38d3aa0d331cc2cd2ccaeead2c72ccfd286b2bcd2705c37d229036dd1c419b4d19ad3d1d17a68c5d1558f94d130fabed11035e8d100539cd0a90405d061261fd03db301cf86dc93cf7f7cfdcf379d5fcf1690f0ce90aea3ce8f9b52ce303b7ace06b298cdda454ecdca016acdb5d0f0cda84825cda10a76cd8d7f34cd7be7cccd727cbccd5a68c8cd44594accac2072cca790b1cc7bee97cc5dc957cc5c946dcc58bf80cbd8dd53cb6b04ae
  | 4, 16 => 0xe5b183a4e5499d37e52935f4e512e3dfe4fe28e1e4e2c26ae4d5b0bae49f661ae3fbf36ae3e1f918e3d4f946e3af1aace38b32c7e312bab3e260ee4ae2238722e20e44c4e1ee3e6be1b52030e1b36f3be17997d0e173ffbfe15ae2e2e150f412e1408e28e1041f98e0cff9abe0728b55e043c4b5dfd9c2bedfb5eb7edecdfc9dde9ec391de94edc7de72041ade40309ade18c214ddf5693edda35449dd799926dd39a7e4dcfcdc43dcb639c4dc94fb33dc6c585edbc2e1b3db749cafdb73e181db609e52db5b236fdaa31f68da8ac8dfda1e9418da14600cda06dc5cd9b1a702d97169cfd8edf7cfd8e06f04d8d92fced8bc284dd855454bd832ecbdd81a698d
  | 4, 17 => 0xf2d3412bf2b4d65cf29d8cb1f26a93c0f2611c99f244681df1db87b7f1bc895ff144e157f1333e4ef1147348f0cf4021f0a444e5f09badf0f04b0abef04276b2f01279cdf0126b34f008e5c7efda6e3fefcede0fefce12b2ef34249eef1a1ff7eed6cd83ee0fc4fced90c6a2ed6d3d0fed667c5fecba400fec73dbffec1c790bec0406a0ebea0a4bebd5ba8bebbeb987eaabffe2ea2f3805e991f350e98de5d0e9363eabe93406d0e9315a52e92d516be927f037e9040530e8ff0705e8b44be1e8a032c7e8765c90e7f9bca0e7cfd130e7bf5a26e78c2080e76ede75e72b3e21e70c413ee6fe0503e6921613e67e3f4de6262e09e6101a4be5dccb4de5d02e7d
  | 4, 18 => 0xffe169fcffb04151ffad121cffa85b26ffa58502ff9dea00ff4b04c9ff167519fef3e861fe72d96dfe672003fe39a9d3fe02f3f1fdefb92afdd9abc4fdc88d76fd2087c9fce1a315fcdfa0cbfcd52559fcd29751fcc0de3ffc53374ffc36b500fbf02ec2fbef51c4fbb6ca3afae845b6fa946517fa5f79b3f99bcdf3f8e94a35f85a2be8f83541adf807bc6ef7be22f3f7b7c3b2f7887e0ef74808c4f713d6d3f6f5e18af6df678cf6cf8d1df6c78524f6bf72d8f69d8c97f69c0265f6346de4f6326078f5d467eaf5ce75dbf5b4ac85f5763167f55b2340f4f36e6cf4c60caff4a9431df47ec59ef42429f5f3f5a1bff38d5d7e
  | 5, 0 => 0x89fa11f089c84b1085406b4084dbec908238baf0812c59807da683a07bdac0b07bd7d1f0792bd6407816a810739162d071fb9c8071aeb4006f07f8506dca6d406bf6d2806a44bdb068ce783068977b70601258005ea1fed05d0c5d805b842a80574e5b305615bdf054cbf070542f1bf051c24f5050ece4b04ad6a2904a225d70411d2da040d731303d3bb1a03905fe703783d39037228e4036f717b033b231c033a7e13031fae840304e35402bfdfdc02bb1fac02b15c950274495c025118650244b2bc0217ff4d02048142017b97990178b65601686dc6015ac529011d88e900f4d1e500d444d200d02af800c05574005a0db50037c4a8002e3637001eb16f
  | 5, 1 => 0xec374730ead3af40e95906e0e88da820e7449920e6c3afc0e57d5630e450c070e35a6440e298e780e251ddb0ddb2ab30da3f30d0d755d6b0d718b450d50262c0d4d5c420d4938790d451ecf0d3421160d1b48980cf8dc420ce1feee0c8aaaa80c71e7200c71643c0c42fcd90c228b800bd8c6d70bc854d80bbf6d410ba90ea70ba33e170b9dfcb50b8953420b5361a80b26ab3b0b24baed0b091f8f0ad09ee70ab510730a94bc500a7ea4f40a7b6a810a7b49fe0a702bbe0a6a35de0a46a2dc0a0e56d909fef07c09f44ef409d5feb209ca6c5909bbd81009b9732d09b7e5f909b58d5409a433e8096efe96093c559a09320dc3090afdd608c2b40f08a7b783
  | 5, 2 => 0x156ff5351565ec3f1558b1b5152deec01529f99b150d3db914ef21d614e6e70214e03e5114ba9e0114afaf5c14ae847e14a4c0011489e804146bf76b142704e71425a2a613fec41613f9e2cf13f2c49c13daef3e13d70f7013914f8d139044b9137d61a61363800f131f86cc12ebadf81284f2df128122cf1238f1fa122b792512280785120c695812041dd511e2d10811ba0449118a02a9118855c510eddb9e10845cc3105d35bd10305230100aedbe0ff2e1c10fef12ef0fdfa4520fda4cb60fd946410fd5aec60fc1ca490fae59ca0fa7d47f0f9492110f6649540f4d662c0f3b34d60f2af2640f0e932d0f071d130f065b3e0f00799d0ee7a8660ee611d8
  | 5, 3 => 0x1d4512631d440fdc1d4062d41d1550cf1d0fe9ef1d01b5901ceef4591cd017dd1cbd28ae1c897e231c4817971c27b0571c13f2241c07d3411bc17cf41bbd3d291b98a0af1b6554bc1b64c3b51b1abb521b159ba21ad959ec1ad4de0b1a9af49e1a8361fc1a1c419c19c7d04e19b70db419aed45a19ada6f719a1f13e199dd9b61984f2f318f9590418eeeb1218ebac0018ccaa311891cfae183a6bda1832a5b4182d6ed917f368b217ed01fc17b0f9f617abd95f179da2b1177894f2174f3ad9174353dc174278b91739d5e617046ec916f1015c16decc4916d417c616beb8b516949d03165e845c163c7418161a8ed615e9067f15bafcd115b0455015742c29
  | 5, 4 => 0x24967c92246f4bbf241850b324152c8b240fc174240b9cd523dc49b723cbe1592398d469237e9fea237350f1233df54722e5ac2f228f3380228256ad226d925d21ff7fe0217952a4215b098521555866213b72dc211fba132111f14320f7801020d30e0f2054923f2028d69c2021e95c2021cde9200ce7df200aa4f62005f0101fef0af01fe241381fdbbcb31fa093b91f9c8fbc1f9a10791f812b6f1f7f95811f623dc81f6000ad1f55d1831f553f461f51b3ae1f24fdb51f1b63b01eedc60f1eebd0d81ee644561ed7ba451ea7d3101e8ef1d11e652e701e651b9a1e4e35081e1327741dff4cf81df510741dc7e88d1db5aeba1d97a75f1d807e6c1d564b77
  | 5, 5 => 0x2a9fdf0b2a4e7f692a36005d29e6e1ef29e3afd529ddff9429bfbc3c29b7ace829aa44ec298c9054296f9629292abc7a28edd59928d2835328c3847a288c4bbb286d9d6f285c694f285c0a1e285bc0212852319a2849ed6728159e11280affb528067b1d28031a4a27f2b51527f2070527ce1bfe27a9cf5c279a2f602798f33d276f9d90276cc8d8272865282702c5bf26e7bee326d05ea126bdff2b26a6d825269fcf3c2690938e268f351f2671f8b62670f67325fa898325d1e39425ce056c25c416f4259d10c92593ca832567e07b25513153253ef7492526f48925156479250827b124fc29e124f43c2524e5bb5224dfc39024c8b36924a67258249c8855
  | 5, 6 => 0x32cdb2d132cd9b9932c9f81632a1a1dc3280e043327a795332745e283257636c322f64bc322211c3321675123214582e3208ae2531e11a5d31c561a3319f0ef7316fe5733159c9d43156cd78313628a530fbd01930e0fbb130d537a8309f0183307235f8300d9269300570ab2fd862472fd653ad2f81916f2f4737502f3543d12ef8c3732eca576d2ec0c1bd2eb352f32eaa84042ea097bd2e43bca52df361962defad232dadb08d2d54638c2ce95cbd2ce59d952cdb9e342cba3f0d2caaba732c54c7df2c232cee2c0830bc2bf2fee42bb579412bb2f1112b97536d2b9702182b5a103b2b3bb1172b3549f92b2bcd3b2b2355432afd1af82acd0e3e2aca9261
  | 5, 7 => 0x3aa710473a9c18283a8b8c203a748f7c3a5a7b253a3ec57b3a3401aa3a24f4413a2355dc3a0cc6633a087dba39661c1739527b203915159d390661c138f3a25e38f13f2738edd1b93887890738783471386f91193852578d3807d04d36d22b8836c9ff7036a085cf367513b6366e2054364564a7360b5dbd35e82e5f35dc765135d404a735d2156e35a8866c359c3401357556f9356489c03538edca34e2a76b34d8ce2934c26c9b34be57fb34adc28b3473334c345a73993457ba25344a52563426652c3419361133ec45e433e1fe6b33a085ee3390e86f3387f90833832a2d337d2cef3373bc583369b18c335953f6334989b03341197d33235ab232de3e47
  | 5, 8 => 0x42fadb1342f8bfd542f6bc5142b50c3742a39cd64281a46a4245d66141fa5fda41c4f28b41b964e4416eba0e414feed1414d7e264145c844413b7c3d4121e78040fedafa40ef80a140d7359740b7b4d040ad7dd8407f16d34074a20a4043c7333ff8ee8f3fd547e33fa4fd9a3f9a59db3f8cca4b3f2f3e5a3f2d176c3f0d5aa03ed169413ec27cec3e5e094b3e23574e3dea030c3dc69c433da4fe423da464533d97dabb3d8084173d7f6e4a3d52e6523d5147863d397dc03d1429e83cee55523c9e83f53c47a6753c28498b3c26b39d3bf042a13bedbc903be263553bdb32943bd9e6773bc2ad513bb237873b648efe3b5bda2c3b5479043b222d903ad66356
  | 5, 9 => 0x49ccdf88499dec3e4970bf8f49676ba8495d5ac6495be0f9492f7914491f132a48fcbe6e48fbe5fb48dfd01448cb3b4048af4ed8485c975d48564e4b47fbb53b47f8bfee479a2cf347742c5a474a6e6e474578584733992346d375ab46c0d82846a727a8469b82f6468dc5c5467c68c5466339fe465264a845dc4d2445db38cb45d3ee4045c79a2c45af2fe645ab372b45a3085544fb8bf744db614544d5b76144aae34844a57c93448bba47447b3728445e2ca1444bf664444add60442e649a4428e9b74406c24543ebc4de43d7a4b043c294a343a18ff34370e5b0436549774361a24d4352668343449b6f4339532f4337023643356c48432110a143012ef8
  | 5, 10 => 0x536afc10531874625305914f52fdf07552f487bc5298c15a5283946d5254ec295241722a5239fc5a51f84eb551b6791451ad7ed651ab7c2751a5dc83518a2697517078525111bad05106753950b4329450aacdfe5079661d5066ab795063965d50567780500a9ea64fca9bb24fb51b894fac31be4f7f425a4f6b50084f68c7d84f3dccda4f2f9cf34eea9ecf4ed8eb464eb0bb4b4e82e5054e6259ec4e5ec2a34e55c7914e5573b74e356a9d4e2c38174dc89aa84dbd626d4dbb504f4daeb37f4dadf7d44d4e6ebc4d220b344cd9ace64c8be4e44c64a5394c52366b4c2f7e9f4b2aa4e44ade3bef4ac6f56d4a92c0444a8b47a94a8635684a1f274f49d6dfc7
  | 5, 11 => 0x5d0851e75cee9ff35cdcd1635c9f98195c041d615bfc061b5b91b4985b4f5faf5aecf35e5ae8e35d5ace29915acb707f5ac27a3c5ab69caa5aa5409b5a6909b45a164e8759d990da59d3214c59b701a459ac2d99599ddb2359924d18594f026a58d6ac0f58c54b0d589ca457587e4ee1583afe785820fbb458186cb757ed15db57ec5884579c7d985797d532579789b8573ebfa15716c2bd5708860357003bf756f230ca56db1fc656c0a3e856b55285565138c8561cccac55f9993c55f1373355d620c955b8b86955734f2f557154ca552f7cb554f824de54ebff6c54d6337e54522ee3544e7d0154227fd45416e0ae53eb905553d4666053b72374536ee531
  | 5, 12 => 0x64a1842f649fde0a649c569e649be3be647d499164310e116424f85863954f3c63475e036339555d6309927b62f751d862b2d28e62ad3413629856306272ea19626cf7f762585255624ee99c6208634b61c6c3b661ab858f617849f661506d276122554460f5f36660e54d2960d5db0260d582b660ce7d8e60c7cf3760a42c196061db4a60491421602aa3a46022f18e602260875fce2bcb5fbdf83d5fac2cee5fa1f92f5f9fddf15f7eebc75f6eef2e5f4bd53b5f45664c5f22e3715efb112f5ed1e6625ec5a7e85eab481a5e982eba5e90dd045e85ec4d5e4b5c2c5e385e695df9c2c45dcc95915dacfadd5da0eb735d9b48215d8ec00b5d776bd25d39a842
  | 5, 13 => 0x6b2363dc6b1f83166afe98a46ac1ba4f6aaf08c06aa089d06a9496226a76aeef6a6fd7b66a62a43e6a50cd486a43f6dc6a4304646a288b7169cdfe1469c9295069ae72cc697db360694883126924661668f6cb2468de344c68c5b98b688b8e286851d140683892b7683179cc68310def6824cf286800c1ab67e43b6167d3953567ad1e79679e64e767913ab1678ec653677c6f0267510294674f6ca66735bb0766ae969c66ac9318669dad73668b5bb06671d5f5666d4e5c66515e6f66471be2663574ea65bd6eba65b573db659c194d657748206576221a6522938564df7ce664d6020264ca84b164c6935264b3b0a664b11c5364af243264aca7c264ac44eb
  | 5, 14 => 0x730bbc1472fbc30572fb2e9b72966acf728b9d66727f41dc7257cfff724e9a4f724a064d7240503172382f57722a7b94720ead5f71eac3fe71d7b0eb71b815db719ddc6d716ff30e7153b0ac7119ac8d7104458370de2d3370d7e1fb70bc40cb7087c45a707b0a057067a011700238c46ffb85b76fd3a17b6fcc3dec6f20cfe26f1222a06eeabe756ee063b36eadb0d56e7bf5136e4e952c6e2983506def74586dcd4cd06dc832816dc784866dbf76516da53f6d6d9020256d488a0b6d0392aa6cfb503b6cd4e9f16cc417ef6caeb9186cae19986c9f52066c9932b16c6ee4b06c3de61b6c1d665b6c0f9dfd6bfe0f546bcff14d6ba6b0a56b5c0f766b2b89e9
  | 5, 15 => 0x7a3dbab97a35de277a2515c179cd2a3c79bba1e679657d85795bf72b794a94ad790d4a86786f2669782f55e877eb8a3477d8e31b77ccf89b77b1d9ed778f9c1d777b013c776b6d907769620d7764f4f47718939c76b3c73c76a9c40e76a3641e769eb72f7668f5727650e69d7638d08275fb122575edde65757fb18e7563559d753f2a8475264f197520accc750e031d74fefdb474e2b24a74d095b874ce102e74cc7a4074bc4c0074b5da3f74ad66c574a0654a74961b27748d3389745ec41d744363ac740f3cbb73ff312273dca4ac73d5936373b660457385506673717359736859887362340673502b6f734cd6df734c6b3c7328b597732732bd731096b8
  | 5, 16 => 0x81952c09814496d28126e09d8124793081137c8a81025e0080decf4080bac84480a9f39d8099eea28058d3ab80179c387fd8d03b7f9c38ac7f8f33657f7ac8547f6e7d6e7f65e4ad7f62634b7f5ed6b97f54522f7f456d347f4531957f42f33c7f0900a17ef729ab7ea530137e8147467e7b54b47e2f155b7e2eb5ca7e1f68127e15cc177e0594807dfe45387dfd8f577dbbc6da7d9b136a7d885bc17d8728667d7d75a47d5c247e7d2e49727cf0323d7ce603907cb45a817c7549e77c63077a7ba98bfd7b811b7c7b2a3bf57b1aea2b7b0a69167ada8a067ad0a7047a9b47267a8ef7267a8a79567a767aaf7a72ba847a70f88a7a66a3eb7a59a4ac7a42b8e4
  | 5, 17 => 0x8842d05c8813eb0487f6fa3787c60a7e8795722e876359d1873bb43e8732106387259e3f870c3bcd86d3e65186cdae1186bf693f86ad289f86998bb48697874b867cc0f08668a95586630ada864cd55c86410f48862ea064861295cd860e291c860d3d6b8601ea5585f9190f85dd7f4485c71e0585b1976485ade7e285ac46818594d269855cd5f085279762851b969584ad1b448492e4b58475f3648461458a844a69898412901783feeae883def6d183d9c01683d5014583ab595983840292832872ad82f8b88482c1ec1582a79fde829d4344828bb7558282a0af827a988682273ae7821d4036820960c581f007fe81e1eaed81d65bec81bc482681b9262e
  | 5, 18 => 0x90510f3890396c4a901dff648fc38d168faabfae8f89fb668f6d88f78f62028b8f003c208eff4e858ee9fdb48ee160b08edaf1e58ed0fb688ec50e288ebb48608e9f5fdf8e74c31b8e71ddb38e64df878e4a8fe28e4a6ce98e3ecd098e37c4df8dcd786b8dc0caa98dba5b408db3819a8d898aa18d5fdf288d5d6cbd8d4b0d7d8d0f4f698cc440548c727b908c6d77328c4475388c2c2d1d8c12477f8b54cef18b295b108b1f97858aac92d08a9120bf8a78a0248a64f91b8a5bf0718a4c5d898a0e9cf689ed805b89e20c4589d647f389aab0c6897c8e188979a7d089392aa3892bf8e188fe3f1588f8ef3888dbb3d188d5e85d88d1bd2b889f484a889cbc57
  | 5, 19 => 0x9907a1ed98e41d1798d06a479899e4f9985ec1ef984e13b79847bfd2981fd41198067e8a980230ee97f7834597e5d08297e38b1597b2248e979a6d3697715d75976e247c97293c2996efd40e96ee36ea96a25c61967735109672942a96513227964d651a964c419696442b3295be1cc695698c569553b33494cf8354948bf62b942e01ca940cdbe1940c1e1094031041939e5add93807dee932b837793221abe931c45b19313810292fe315d92ce676e92b1438892ab226d92a57dc692872098923d3663923c423191cfae2a91cd5feb91c979ea91a20412918f8a65912f4814912986699115a62390b9697190921f279086aa59907f2f989079a01b9075dc12
  | 5, 20 => 0xa1bceec3a1b41bffa17c635ea1543960a1334c6ba10bf4a7a0fa4808a0afa60ba06ca4eca0668296a0589ef4a025140a9fd3313e9f547bea9f42d9fe9f32d5719f1d44449f1901df9ecd95f59ebe70069e9499cf9e72957d9e69ca6b9e36bcf09de386939dc786069dbf55b69d7a74619d765dc79d54c53a9d416a0c9d3030649d2377ca9cf7835e9c0dbce79bfb0b769bf962db9bdaaa849bd4c6be9bd45f8f9bbbb7f39ba160fb9b9e04a69b5a90d19b5128189afd14809afbbc939ae9a2789ad1e65c9ab724099aa563549aa287319a9333279a7d82379a5139e49a4671399a1d81519a1bfb7b9a0c7b4d9a05e83e99cd57eb99a9b4289976ec749962aee9
  | 5, 21 => 0xa8d329d0a8bbc9f0a8b455bda88ff7b0a857003aa8565325a814611ca80943faa7aca686a795aa5da772f475a7723db3a75fd3f8a7369a2ba71f8638a70c866ea6ed7d60a6937525a66ce527a64710a3a643678ba60a4d03a6011753a5e0f2d4a5c4d040a5a80242a59e8737a5858c6aa581f60fa56df357a56c4a3da556de75a4f9167da4e956faa4cf1731a4c25fb6a4b75ad6a4a8f8dca43c904aa432336da42c8c00a403031ea3e89e00a3e29dbfa3dd39eca3da4faaa3c533c4a365c0c4a3596a41a32ac9eda2fadc93a2c053dda2b9b3e9a2acf8faa272a1c0a26eeff3a26d1130a25fde14a258e4f3a2530e91a235f80ba22e7217a20a8825a1fd970a
  | 5, 22 => 0xb1de7e99b177c65cb15ceed8b14f722db11082c5b0f0127bb0ba13cab09d3b2eb0846bf6b06240bfb04578f9b0279c0aafded9bbafb45f4daf8a686daf6ca592af62a06baf60856aaef2ee96aec4c273ae79a2deae36a881ae25084cadf3dd9aade202e8add2c9c5adba091cad929344ad59808fad3608c3ad06c7dbacfe248bacdc69b2acd7d1dfaccf1495accb1a8eacc737adacc23710aca0f2beac905aebac625cd8ac52ab23ac059099ac03c26eabefb871abe6a813abcd34edabbc8751ab8b0183ab65bf4eab2828aaab139ca9aac21294aaa32665aa83b6eaaa61b2c1aa4a925faa440458a9d01069a99fe826a98d27dfa963c56da94323c6a925e14b
  | 5, 23 => 0xb96164ffb9232093b91c60efb8edad2eb8cb16dfb8c354e1b8b1b30cb88ddf56b8240643b7fa18d2b7da8a70b7638ea2b75431a4b75407a1b7432e18b73cdeaeb71936b6b70330e5b6e15a3eb6cc4a31b6c7efceb6aa4b37b69d51e6b682d55fb67fcd05b679e818b6770d66b641c916b62aa8e4b61e0a90b618d1eeb6099c75b6002d03b5f218f8b582a6d7b5778863b56ba332b545612cb5194c66b51225a0b4ccef3bb4a8dc75b4916a32b4913e4db4808ab9b47d297eb4724e34b4712bdab46eb3c3b468a895b4658841b4236181b3eb247db396f22ab3726bc9b36efa1cb346a783b30b76e4b301ee8fb2c7df11b28a8874b25e1033b227731cb1f2c4ca
  | 5, 24 => 0xc1962aedc185579cc14c1529c12c831bc11019c3c108c4c0c0c4b72cc0b6530bc0ae9508c00e7a49bfe17ae1bfe10a01bfcc3b53bfbcc667bf91372cbf8e43d6bf60ffe4bf33c7bebf320b31bf305756bf2440bdbf106798bf0d7512bf0055b6befb578bbeea92f4bed8bde7bed2c315bec1ee9fbebefd7bbe9828eabe7e9e36be62ccccbe474682bddfb867bdbbbf05bda4b5a7bd46e470bd2cc33bbd1ff52bbcaaf4fbbc9d2857bbfca04fbbd80108bbce13b5bba9773bbb9c70e3bb44cad7bb0e836fbb05e18bbad227abbaa5aad5baa40db1ba95cea1ba8b9a3cba843f5cba82df12ba680877ba583328ba4a044fba3d4e60b9de499eb9bfba6fb97c0d01
  | 5, 25 => 0xcb15aabfcb1323f0cb0c1320cb0aa0cccae37dc8caa63326ca91bb1fc9e319a4c9e0dd9bc9dadc1ec9cb3db0c97238aac96cb9abc8f0b7d6c8f026cfc8e0d8bbc8acaeb5c89f2dc1c857fc5fc843ff97c7ebd3c1c7cb3580c7a6e284c79f1bcfc73c9964c729867ac716f49ac701d06fc6e77b5cc6b313a9c6abecc7c6a28eacc680edf5c67c7790c666de6fc666914cc6660045c5c10822c5bc663bc591cf16c572c58ac52f7fb1c516707dc4fa4927c4f87081c4e874c3c4b06216c46ca4abc453c4a2c4304ce4c4227bb3c406f214c400ed01c369c7ccc362cce5c3130c79c30fc4e3c2f2242cc2d31b0bc298a0d3c26ba16bc2627169c25d9c20c19a9d19
  | 5, 26 => 0xd594cb4ad591de37d57c7f60d5418dd2d518b66dd502a16fd4ed1ef0d4876664d45ff08cd3d3bfe3d39bf82bd37ffc27d329f37bd3227c59d31844c8d308ab99d307d5cbd307b7add2fbb8b8d2f3752fd2915600d24c0e7ed22f79a5d218fe98d1c83faad164df9ad1558f94d1197dbad0f1ccccd080f155d056c985d0294a30cff2128acf696815cf4fa396cf1f354cceecc825cea8dbeace7f2c05ce61e9face1db987ce06b298ce03b6e8cdff4cc3cdef3f8dcddf1a6ecda3c84acd984af9cd5d30afcd44594acd31545ecd16e1c0cccfd6d2cc8547a4cc530f00cc452162cc0bbc12cc07a386cc05ef64cc04d6b1cbf048ddcbb31284cb627d4dcb20c0fa
  | 5, 27 => 0xddcaaf49ddb27e5ddd9350c2dd915988dd8f0deadd66c4b0dd63e16fdd2d9494dd256bfddd0a7eaddced1144dce256eddcdd70e3dcb52017dc9db7a6dc84268ddc81e8c1dc621d41dc60bb2ddc3029a8dbd9294ddbb32118dbad70e0db9c4ea2db7fdc03db609e52db5f7a8cdb3a3ff2db0a5279db09de68dab7aeafda854429da7dc695da6021feda3af1f1da38ac26d9fa0003d9909836d96f9d6fd93c4fe6d93773a2d921e604d8eb9e9cd8c9bae2d8c32a10d882c602d877e004d87099e2d860cbced82649d3d7dfb790d7da4442d7bea2e7d78a7ac5d766fba9d764be4cd71667a5d70f2693d6c11e37d6b7c556d69b1318d69414e6d6895655d653d8eb
  | 5, 28 => 0xe90aabaae8fa2d1ce8eb3f9ce8cd62ade8afcc56e8ae10f4e8959fade87aeaa1e85b5979e8577f94e855563de8213484e7f2bacfe7e623abe74d193ae72f66e2e6a0ed58e6184830e590e297e57c36fce52cb558e51071d5e4f62300e4f1e0bce4ea958ce48ad804e4694ad0e44db3c9e44639ebe3f4fed2e3ec37a2e3d2ac50e3b02f9ce39e234fe38b32c7e34913a8e34642d4e3390b8ce2e7e1f8e296ff0ce27cf288e1d3dea3e1bfdde7e18546c9e147a2e8e146e2f9e0d76b00e0281e80e01856ebe00ec4eae00bea21dfe68aacdfd409d8dfc6bcdfdfb26f83df5ab3e1df098f85deb82306de6fb932de5b6972de1ddf3eddf7b796dde9a116ddd81b73
  | 5, 29 => 0xf3578adbf2d6a493f21b0c4ef205260af1cfd615f1c35b78f1b0db10f16d0e92f11507f0f108f6abf100b7f9f0f0328ef0d8d3e5f0b87541f0ad5543f0a5e13df0a444e5f0972e65f02c2801f01b7532efcede0fefb349ddef7c2694ef1f4f93eeff5eb7eefbb6dbeef698e7eedcb67ceec6df57eec06d3aee8e2034ee7a0cc9ee049c7bedfd781dedd42be2ed90c6a2ed82c935ed76467bed70f23fed4c7018ed477b1aed446804ed07e964ec9930a6ec874142ec3cb8cdec0ed284ebf88303eb9a49d9eb756626eb623cc5eb54f296eb4ff597eb2fe408eb0bf198eaf3f483eac0b06aeab97791ea17bdccea0324ebe9f4461ae9bb9284e9a3ce73e9970359
  | 5, 30 => 0xfdf5c44cfd2a529afcf69300fce1a315fc95057afc837eeafc2578fffc1578b6fbfafa6bfbe3fd85fbcc495bfbc57666fb862a61fb75f2d3fb34aa38faf80700faef8f04faef8dd2fae845b6fad66ec0fabff763fa5d50adfa213b3dfa13cc6ff9dcba9ff9d55f26f9b73824f994358af98a8c0df9721facf968522ff95470a1f8fe92a4f8e76170f8548efcf83d3d2bf8216901f815c753f810ffa9f807bc6ef8076662f7e2c9e8f7a367ddf6ce5bfcf6bc98f0f6948b5ff6882188f6353603f620a67bf5f9f443f5d4d65bf5b75f6ff5ae697bf598e042f57d7bf5f57be607f547c3f7f52edd29f50f30f1f50264e8f4d4fe9df4c81e29f3fdfafef3dbb477
  | 5, 31 => 0xffde6b6bffbe7a20ffb86c68ffb0f9d0ffa69572ff7ce63aff6347a7fea998bcfe7b8b02fe691744fe4c934efe39a9d3fdfaaefd
  | 6, 0 => 0x84863eb080bd7af07c6199407a80251074c645a07479dc40732792b0714d96e06fdf14106e40dd1069b9cd50648dd080644bf330618093a05e0d19405a60b080573298d0558f9630558271f0554085d05287e4904d4c2c804a8ba3f044d600a04336e5904085c5403ec41e903cc9f9e03b92f86037c89a8034befb9034a490e033915d3031d95300306092e02fadec602e36c2002dc902102da419502b4887902b06b5e02a697590295a90b0271b82902449a4d01b1c9c701af4197019e41c9018742f501766d81015a04cc012c883700e626ef00c95ec400c2a21900aeef4900a0b27c00959d180077fe78006bb2b1003d46f100380af6002c98b9002644d4
  | 6, 1 => 0x1121a8c81102067d10c756a8109fe0d0107a57a8106e7cb21034d827101bda2e101ba3370fbcb5210fb68fff0f7f57400f7412130f4ecba60f3cf8ec0f1c9d760f151f2d0efe0b3a0ee5c09a0ebca9d40ebc29580eb2060e0e8bfec20e8bebda0dc36a260dbf77d60d92dac10d8687440d7a24ca0d58c03e0cd79b7f0cd76efe0cabb50a0c901c4e0c10b86f0c02c8740bef35660bd8c6d70bbbbeee0bb8d4ac0ba8edfc0b9cd8ba0b8f93da0b5c18b50b49aa9c0b4445c60b1d25ce0b094eef0ad961950a839a020a4d74f50a46a2dc0a19799b0a09cd9409de4ef109cd4f23099b73c5097cc2da093f7a8d092a3de808c2985908c0de1308a2b30808732968
  | 6, 2 => 0x1a5cbd111a4840b91a3c95351a2ab5201a1666371a05f81e19d149cc19bd039b1998ad031992110c1987414b196d84d819522e49194a6ef1193c3ca2192df72f18f5105b18f30cd7189a086218917f941862f0f8184cd5591840c5c11811727618116aad1806210c17ff4bff17fa59e217d4073617b900e117968735174b2a94171430a516cb6dcc164e443916345c8615b689ae15a9322415a65e78152c4352151e874a15067c5814baeeb414b656e114ad999714a0bc121463030713ca6b0913a4cae313996299133ad6001306adac12d115f712a8bcce12623bec124037c31227f72311e9b2b71182c6e9116bace11151358c11418aee113e1cae112ce600
  | 6, 3 => 0x24976fd8246a372b23ed4dae23e5c1c523e3b26d23bbf78a237af5e5234abf4222e38eec22e34e2622d2b8ce22ce3e192287efb0227453a322579a83223be3372215391521bc274021a89f6c2199873d213fea012131d100210e1bf420e5364d20a99be12090380e2073bdba20407807202e595920067cd61fd996401fccb00b1f78fbd01f66c0511f4563121f328ca31f21b31a1f1b63b01efadbd21ebfdf401eac4aad1e7bd6e81dd547af1da6a73c1d612bd91d560d651cf1ff121cea6f001cc7102c1cbd28ae1c9210611c579cc51c472d971c09fc981bd4957b1bcbd9ae1b7c303d1b4d7f1e1b1edcef1b1970b11acdc3aa1a8361fc1a7787ae1a703874
  | 6, 4 => 0x2ef18e1f2e5afc922e4563712e45164e2e26a4a82df0cb542dcf50622da924992d5f5fca2d514a8c2d0aad232cd341f92cce44502cc6f9c52cc16d1d2cbcf46e2ca23b6b2c9e42b02c9944852bd9eceb2b9deecd2b7a1cfb2b449bf22b0b6d952b023b212b01c6282af9cdca2acab0352ab5a0282a6a88422a63f1352a40f66b2a21580529e9c7d629a817bc2996a85b298071452974afef2963dc9e290366fd28fa40fb28ac706928a33c2e286f4ff1285fec62282cea9e27e1101527c54e5327bf8f0327aac05527a9cf5c27827665276fbc2e276cc8d82702c5bf26eeec9a26ebfa1425f1deba25db59c22577677c2563ebaf250fdb9324fe7a2d24cbee14
  | 6, 5 => 0x3c3e758e3b7a7d2d3b7903ce3b7272a03b4c5dfc3b453a683b158b593b01015b3ae7309b3ad1fa313a4c974e39f0fbfa39b229c13947f7ae3945210838f3a25e38eb5a3a38a98499389e87ac3854a2db379dd98337749a7c36a8270e364564a735cbf6cb35ca7c5135636ed435556571350fd960350c69de34b7dd4434ae5bd4348d205f343da5513437c85d33cecddf338b1091333a7aef32fba27732f1a8f232ea9822323bf1ab32248a3e321db069320263a231f2484a31e830dd317940ed314b3ead3123694230d3a01930cf3cd830a0c23a309ebaa63090f7c3305f5800305bf7f8304dfaaf302284992fa9ba822f9cccf22f900e1f2f1694d72ef5799c
  | 6, 6 => 0x46e81487469f38734690e5f2464e471d463ee0c04617a19e4615eef64606a1d045d63c9845b6a07545294f8344e903af44aa015b4493f6f844753e7a44606dc34440a24344186210440eaeaa4392a39e438f6d07433c1b4c43339c304318c4f442ffe33042e8636a427ba4a8421976f341ff3de841ddae2341be7c0441b4d5f741a7bea74197cdb1417d64c241742e6241730c30415c15394127da6f41006b0640cc9c5f40ab594640aa0d294090e6a84013ab5e3fc2fda43fb856923f8e53523ef14cd93ee021603e8f891d3ddfa6723dd175d73db3af6d3d9e450c3d44444d3d3613b23cfa42293cf73b6f3ccba3f23ca5055e3c66d5b73c65eb663c46c9e6
  | 6, 7 => 0x521e956e52166f6150c083ea50abe7af5075290a5070bee5501adf824fd13fd14f2b9e3c4ef3cd304ee8180e4ec6a0ba4e739dc34e64a8444e440e194e42782b4df6cd324de7daba4dd6daec4d9f9e9d4d776f5b4d6f67994d6a3e764ceed96f4cd9480c4cd086a44cd065be4cc2d6d04cb93dc44c6a53a54c47cfd24c159f0a4bd39a4a4ba6bc2b4b62a98a4b4e83714b2798aa4afbfcc34aac2b404a2c60e249fc9e0049e3e35149b1cb3f49a5de13497a280d4977f7c3494b5dda492567fb48e7cacd48d20b6048bbeb9048a242564892bb554881c4db48627bc448183cf94806a38247f6dbed47e8feeb47c8e68747c18913479a2cf34790f4854715fd13
  | 6, 8 => 0x5ec1425d5ec004205e9b1df25e66a68a5e38ac715da6d2c15d9ccf935d95e4715d91c2b45d5c00f75d1909a35cee1daa5cedb5f35ce0e9ea5cb1b2645c9ba2565c79cab45c638ea35c61be2d5bdc80005ba9c33f5b2db6535b17aa895ae9335a5ab529955aa96bca5a5acd8959dc241c59ae5b17598f601259620ffb5941a5d459209fd958ddcf8358cb630e588807db5883ea50587e5b8b586d279657f9fa34575aab9657194a3056fdd49556981a1656860665560ed25e55ddc9fa5597e2a3556f0098554f77415508556654d9400954b11e8c547a5c1e53fa95be53dd92f553a1251d5379c62a5340c1c75330f1a05325ee4352fea8f952ea769a526bf41e
  | 6, 9 => 0x699aab63699aa1fb6997250c69904ec96927d3fd68f6e45468ac31b3689eda7668631d32683892b7681784b567f2e15567cfd967679cff22678f7ed2678bdaeb67851a74675b6b3c673b18d56723211967058d5d66383d1a662bd31065f27bf665ea353065d933ff659ea4406591b577657c219f657452cb656e6039655d956e6548f342651273976508d79c64d51802648e1eef647a33eb647004a3646203ec64541f1d644a03d063dc506a63d8d0996368556c635612ff62aae760623cc6c3622c5a99620df5b061ffc03f61afc2fd6195bd26618202ab61698634615554bd614fad33612d915d609b9c2a603da032601bc22d5ff44c555fae7b465f45664c
  | 6, 10 => 0x746583c17452eaad73b74bd9738699c57349f4207331e6aa732ce4cd7305530472cc328e7281f9da727d9fd87259ef837246683271bdbdbd71b483b471941256716baba97156e157712d462270863c85702c36287021eeaf700238c4700210b16ff14a9a6fcebf566fb186576f733cfa6f5fef836f4507cc6f35dbe16ef970426ee192206ec5b38a6eb916036e6b6c856e4243826dc6f1d66da780b96d96c7aa6d7618e96d5bb4da6d3fe0e16d21abe96d0134a16cf4f5da6ced534d6cec24946cea87706c9f52066c9eace76c9da1946c954aa56c8c6b616c370f2d6b50ade66b3d750e6b059b9c6acccb9b6a9e64de6a2f9d6769cd786569bc789769ac811e
  | 6, 11 => 0x81aaf7c4819592b68180764080f0633d80ab2f33807061808067892b802fa17b8018f0dc7f8a5e617f5722c87f411f3c7ef53c737eb4f7557dc78b817dad810f7da8f70c7d9567e67d8eca527d5c247e7d4471417d3736b77d0c73c27cc411c37cc0cbeb7cb55c377c8139d57be4edde7bb974407bb594727a97c51c7a762aec7a0f51367a068c877998894b794cc48d78a0286478907c5d78225399781c91ee780ed73277e972c077b93f4977b433c877731713770cbc9d7709776676f9d83176c5f4a176c496da76baeab0769dcb33767415707652ce947603a2dd75d46c3575ce4c8d75c62cee75c406ed75ae53e5751994ca74c083f074a68d1f747c9626
  | 6, 12 => 0x8d46657d8d12b1eb8cf422d88ce6acb38cc440548ca69bbd8c7f25e58c7501948c735dec8bf3b18d8bec22028bea21d78bdc627f8baa665b8b9c04618b253ef28b07e54c8ac93fc18ac4313189ede81889de04e289da4f5f89da051e89461a1689217d9c88fe3f1588f0764588d6051288affa48887ad221886f6ee38843ab33880052eb87e929f887a7d52e879bfc37875fb071873c1cfb87181f8f868530718647876f86104fc9858aeef68587a554857dba2b85762c618568f618855f036e855cd5f084f3d5d1849badb08475f364837b6dee8343d9be8300c86c82ee16fb82cdb60982c76b1482b67151828799ca82771924824d9c568201e11f81c4f1e1
  | 6, 13 => 0x9ca0f19d9c9cdcfd9c7347989c6a93e89c5eaeb79c58d6d99c55ff2b9c04ea2e9b5bb1f19a3c86029a39b3089a35e86e9a2c9d6a99fe826999f4fa149984eb94997d93f99914ada79911e12f985ec1ef97e38b1597b4d8af976709009760167197554c4496e4b270965fb117952e5bb794d50e6d94334ce193f9d36093d183e693cf753793c2201a9393fe43938366709375871a931a36199300942c92db9ffa92ab9340927e640d922d046b921b342f9216110d91c566f1919631ea9188c9ee9141a813913d9de4906458fd9056d0f2904b216c903a8f208fd08c078faed5758f8cf8c18f78b4628f6c35538f3de0b98ec643e58db068968d8680aa8d505827
  | 6, 14 => 0xab158738aaf5d9ecaadfb3faaad96015aa939139aa5c4112a9d8e4dca9d01069a9c62690a9791f8ea95eacf0a950f310a92c0328a8dd5ffca874ba1aa7fd6c69a76b7a2da76b4f4da6eef904a68442b1a63c8e4da603731da5ee6310a5c26085a5571864a536a948a4b6a5d8a49c6fdfa44038e8a41300b0a406ce8da3cec7a3a3b64390a3431400a2b76de5a21d4a7da21286aca1d72d82a1774ae1a16357d6a14b3eada144a119a118f062a0e4e6c3a04d46e1a035fb0ba01223469faaeeb09f9d31d69f37421c9f2eb7e69ef4ba729ece87bb9ecd95f59e9842999e48538f9e4713269dbafb539d9b6c559d905d6b9d7ab9039d37e38f9d15cb469cdef434
  | 6, 15 => 0xb8ec8788b8bb4b2fb8aa7becb857eb1fb7e923a8b7e4d851b78ab6c0b749d50ab6616a07b654182db60abd19b5e0a977b5c0392db59be76fb58c7cd6b5009036b4f77edab4b831e8b4a0e10cb430bb6db42b7a78b4245fe3b3785329b306cf33b2e35462b2714546b2062f75b1fdac51b1a9c166b160819db152e777b0db4370b0da6afdb0d62529b0d3e920b03b1c5fafe3c35bafda3a3daf923946af8bd443af8a686daf52b15caed65b13aed56482aeb1faadaea0371bae9f5d2aae7a07f8ae6c4ac7adf72673adb9bdcdada61f2ead86cb4bad73f97aac9502c6ac8d7639ac840195ac65d10fac5b415cabd8eaccabcda978abb629b2ab6e7098ab4f6ab2
  | 6, 16 => 0xc840604cc839ee7ec80928a6c8017690c7807e31c768c785c70b6270c7016873c6fef5a6c6d99631c6b06b64c6a57b08c65f88fcc616e36bc589060ac52d6e65c520b21fc515d8a1c4dcac9bc4bdbacec47e1d1bc3d07c68c3773212c374f446c36b9981c32e2226c2acae93c2a9f581c274dc59c1fce9edc1f4d389c1c74be6c1b1a64ec19586a6c181ae95c170d21ac02f5b6bc014f189bfdeaa21bfdaea1dbfcb9addbfcadd86bee1031abed0b5ccbeb9a4c8bdb4a5cbbd46e470bd1ebf84bcf1a4c5bce92dbfbcca846ebc30b3e5bc0bc1f2bb7a71e9bb788782bb52fc11baee3142badc7577ba62196fba1587deb9fbb71eb9c84c05b9846185b9232093
  | 6, 17 => 0xd9b635edd94e7810d93773a2d8f8318fd8b77032d8b666fdd8a3e695d8410342d8219005d7fa1a2dd7e86b7ad7cbdf6ad79a8115d71c5b74d6bee8b5d65d7195d645d882d6125b18d5e9a46cd5cedabdd5b9eadcd5a65f81d56d184ed4d9d53dd48c9e9ad4377389d3dc9456d30a0eebd28d8dc2d28d555ed26871abd25533f1d22f524ad1ac8316d1a7ae52d059a133d0305642d0111823cf86dc93cf6b73bbcf4861c2cf144009ce7c3275ce03b6e8cddf1a6ecd93f8ddcd011887cca51854cc7adba0cc6f4281cc037d5acbfdef38cbdda111cb5c5655cb158435caf39348ca915790ca76db32ca4bc8f4ca2828fbc9e6e84dc98a0a91c92ef229c9025f78
  | 6, 18 => 0xed5f3bfeec3fca8cebb38647ebac95d6eb95315ceb3245e6eaa07117ea12ba09e9f4461ae9ce8d00e97418c2e973b10be916609de902fe32e8e0e302e8bd5442e74d0270e72ad02de721783ee719f0f8e6d5aeade6a40555e676bd54e65fcc48e629eac6e59a4bdce4f44601e4cfe7f4e43ca429e38810ffe3768a6fe2ee05f0e2e8ee18e2b90f08e2af2c06e268fe58e24528ede227b5bde1abaf3ee0cfc624e07d9792e00ddaeadf6e211fdf3048b0df08d2d8de924c3ede8d2270de81e920ddfcdf07ddd99727dd8796e4dcc1374cdcaf1abadcac9530dcaa6af4dc8bebc7dc3acf7cdc21e8aedbbb29aedada4807da74efd1da5dc6deda16b459d9c9b018
  | 6, 19 => 0xfeced3d9fe42465efe2ac698fd24b5aefcae0856fc6a7b2dfc6a3d9dfc20fa45fb5f02f0fb0a0879fafacab3faf1cf9bfaca1af5fa1bbb65f8e1fcb5f870a429f82f943af817f14cf78944b0f6bfe5b2f6b4d5cef670ce34f6436489f61e1e6ff61649e1f5d91d5df59f4fabf598e042f592069cf57be607f5680fa3f5675517f46868f0f422fa3af40a355bf3970609f393f7e5f307e012f2b6fdaaf2466d2df2437e1df1cc055df1c09147f187c7d5f15b131af1582cd2f10cdf7ff0def936f0b46d5ff0a898d9f0251948f021555eef49f4e8ef41ded3ef042341eecd73bfeeac3313ee472e57ee36bc60ee2c21b2ee2584b0ee0d2566ede06f57ed7ff308
  | 6, 20 => 0xffec6489ffdeb785ffbfb5b6ffbb70a7ff2d775f
  | 7, 0 => 0x17c2485d17a40f2d175be9b216b4e015168319a4167ebc1d14c25be7147387c81444561113c64d7e13b478a213affff31387a9d512ccf87012a155e4123ac61411f546a611f4d1ad1157a4900ff672820ff3ab090fed4c800f88aeee0f52f7e70f49ff2f0eec34c30edbf9e70ecd7e060e62c7b30de1f81f0db3a33c0d359d660c56f7340bf185b20ae68dfb0ad6bdf209dedc1809d69a71088c92c2080127790766c93f0733838c072164de071fb9c806d33f7406cca1c50626d89106259828056ee26d0499b2c10451cc9a044918ea0346c6ec0306fda902f5fddb02c7e1c6026f3bc20253480f0211e87401c0cf2f00f26ece00851c91003d46f1002f4827
  | 7, 1 => 0x33ac49493357dd27333adb5732c6a5cf32761b3a3263fc8c3255b50f3150d6fa301ce776301873802fdad6522f474c872ee9e7722ec7b3942e84000a2d6782ad2cf45da32c9d909e2c1c5b082b5379482a82788c2a53615b29db6eef296eb02d290f7cbd28f2496d28a5bcb4289aca2c28707047281ae5f427f3768b273c1f8b26b6092924fd448624c4815c24915091241a19e723ea46f42373bfe12359e13c2358f6eb2331811322ccb64422805bc721f40ce021da3c2020bd10b420321bce1f47ae601dbf2e791c7f660e1c567a591c13f2241c1160c61c02f2561c02e4e51b30b0d61b28af1a1ae554351ac1d96419e4b477193f069f18daafeb181674c7
  | 7, 2 => 0x5975055f58871ddb5849ecdc57520b7f56154162560409b255fdc57d555e780a54b147db53a9d1955391b86c5390ad19538b1ad8537f76e65310cae851529dc450c1bb7d509f8ca34e9c78ea4e828a574e2e245a4cae6cf64c50a0f34c1b292b4b550f714acbdc1e48a30f484842b8b8470ecdb246e757da46cd9c50464f440645db64094541e848452bb7f64488eff643a4bde9438c549e436cd639435ab78b42919b2b41a8351a408d440640826b97400015073fd89f2f3f7906173df0e01a3dad5fbf3d99f5103d37695b3d01dde33bfb60eb3bcc4b8e3b6da8693a9cdd1a3998357137b083fa376a4f693749f8bd35db239334bd92e33471866a33e1e4f4
  | 7, 3 => 0x824ebd76824692148236aebc8130b34b8128f3f38077f7197dd7bdf57c3a52057a98c06579200ff078a5dbaa787e65d27858dcaa7834b398760e73cc744363ac73b74bd97385506670cd10a36f36b6b86f10fe2d6ef35e706e8f07bc6d6359866c8deaf36c5c019d6be6e15669a97cd669904ec9694eed63690b0d3968a7e3c668866d456874221a67e36ec2679e3ab8675a94b0673df8996722ad00670bfc61664a2e4d6608c41365a802da6448c29f63ff7f4763dabd5762a89ff7618ad0a160c081b7603fd0126013f4555f9333e95eac4ace5e4f53365dfca3715dece3b65db7a25f5d984cbd5d45da195c1986845c0ca04f5b727ce75a24f22f59bf3e13
  | 7, 4 => 0xb4e018a8b3f4240cb1846315b158ad0fb0714057aef48215adf473f8ad066350ab7128a0aa7ba693a99d0106a9065f71a8d53ae9a8985a29a889de48a888922ba6ea9da8a6bea662a5ef21d7a3dc3944a323bf6aa26b9307a1cf80fc9c26fc249c0fa8519bea8a5f9b0132a19ada277998b9baf8988b180e9845f2fc96f519d9967edfc895cf505695c8700794dbd1b494acc9529477c987938081be92a935379244de839242763791ffdd0791869cbe914f4c9790d8c5fd906c6bd98c48bc2d8b9a7c8c8b3625d88ac1d3288a361f8589105602874f37fd87052ecb868acfaf85b3ccb1849badb083e8819a83b31a7d83490ab082f7f5b3825791e2824f20f6
  | 7, 5 => 0xff33d146fe3e3619fbadfa39fba0a51cf9f9b931f9f4960ff71c65bbf52edd29f3caa704f39ec08ff303c3f4f1cc6d1af08e7f4aed6973f8ed477b1aeadf4d6eeaac3b0bea2c2158e9a376e3e71fa43ee1edd638df97c44bde7c5035ddb2f137dd1129f4dc851221dc5b1b28dafd40e0dab6ff36d9356659d7565552d71460e3d6a4388cd5549debd53a39dcd529c7e5d50030ebd4d37adcd175aa0ed10658ffcff609b7cdc8ba32cd819857cd7d2942cd52d7cdc98e47ffc58557c3c55b362bc4cca2acc440432fc2157f87c09467eabed6e330be769f18bc58e120bbfbc9c3bb7faa1fb9fd1a70b9ed7153b7f96484b679e818b60aa1c8b4ed1118
  | 8, 0 => 0xf92dd199dc21e8aed43a869fc68acfd0c02871de9437159c8ff96af68f8b65ae8302b3d677cbd1826e42438269904ec95d017f515a785beb4e31041e44efaef6448b58423e51fe3b3d084ce73ba45360358f846f242a74e0196926bf19570811
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xad8214c920500eba8418a60a0451594404c94020f18aa4202804c4365484050080000102051008000000000006ae30a64a028040631548405009a86a90a40a01d14c452101402000000000000385604d5421020000021060903b501221481403ea202629928055d31548405009bac00aa0920400000410c12090000000000008d53408121500c0000298809050000000081101e29b2a4202804c161514325020000018a409008000021481201000004090a402000000e204804000000c409008000000000000
  | 1 => 0x14202c9520c5405009b20a01442a01e50d121406403031b2a42028041a560c9405009a8408a240201b1594404c9402e2ab064a028041e3050831502000000000108080000414c1207629a04090a80701520c931500992c00aa09204354850400a403629b2a420280585304d54210232aca20264a0157584404c940264b0aa4202804d82141220500c246a10a40a01a718552101402689a842902806c9160164050083cc2a9080a015655832501402a429a62a02804000000021440400001824290480000214c1209
  | 2 => 0x2906498a60400524c9404c0a02a2a8864a0100012324c53080019280908604dd6214540500800a618a80981624c5404c9402cab10809088040062101324c0b12c42020720131188404c54028080c0b192805c840406039008006482c809810001600908308a401ca2a02805944040a039008b80b19280a01000000000000d6e80ca42028040032101324c081cc2a9080a0134081304854030f1b2a4202804c9615012110080c64a9080a016158840485402e2b28809928055c3240640500b0aac19280a01404c9520c5402
  | 3 => 0x132a22026058050545325023a88081c64a013548540484402001922a82461055404c9029008000000000006570c931501402003028a1926101d1600e32500aba0d19280a010014802901302000000018220e00560c9404c0800000006088480185450c9308ac99262a028040031548404c0b3862a0264a01620544040e4020002c8099260549068c9405008008099262181000000000000be299080992805853254c40500ab2a418880a013758021481408a4a90032028041a514c9405009b28082c64a010694831501402
  | 4 => 0x62a024a98880400214c9404c0800ca20264981000d9521013026490a0b2028059d311013250083c6498a80a01764c9511014020329264a0280400404c5324c08000728284184514c9531014020d19262a02804d920540215021baa418a80a0100084059013024ea806098a81000028c9404c0aba4219280a0100101514c9302a42b264a0280548038c540500800a419280981001593150130264a026a90a80416324c540500ba88080c64a01650c5404c9402000346aa10611d5404c902900a900700c80a0136501018c9402
  | 5 => 0x518a809928059562101325008008080c64981724c5404c94026ca90032028040062101214c0800429aa84184324d951101402c400c8081c8055d3154c405008000d18a8098132501514c84020022801192611845154943503a3262a8864a0703901018c9402a228a64a0280558324c5405009b0a401480a0100006404c5302c431a8099280416564c940500800c2a0262981375444150940ec2b108098a80400210c9314c090a6ca9080a013158953101402808a86481480400068c9404c09ba2c02c80a0140458058c9402
  | 6 => 0xaeb0864a0280400534c5404c0800c09aa84184000d95110130200202a418a604060394840500a022c01c64a01674065210140200192a42026040061548404c08008099242181000c9531013026c80ca4202804c54041632500b28c6a0264a0162006404c54020b03464a028059c058c940500a8aa400c80a0147584324c540e0000ca299260501068c902900b2ac420262a017210102806402000b00b2026049c058c9405008000000000004c0545058c9402a2b08a4a1a81cc56150132500b88ac99280a013254d05901402
  | 7 => 0x329064a028040021541420c2000c00aa091845701a325014020030a84192611cd6254c4050080042a0262981324c5059014020f1920b202804c9651012150080042192809810000000006104003288090a604c940454039009920320262a010000a311013020029062a0260406514c940500b9ac2a0264a013250102806402a42b2642028059465501325008006c90a809810000652101302000b201210611c84054532100a02c2992032010018535508308e4b1a8099280585514c94050080080992629813558840484402
  | 8 => 0x10aa2a026041e325444050082ca299280a0100101510c93020d00ca420280400028c5404c080007202421810014d521013020000060892412c90181640500ab20d19280a01314c95110140200034a0a106100052006404c0800c498a80981574c9315014020018a64a02604005200e404c080064a020318152548325014020330aa420280485068c940500800629aa84184464c91500e402ce99080992804850194840500992a428a80a0137499500c5408a410aa2a0280400154c9008c219262a0242a0137588404c5402
  | 9 => 0x808b20b192804c926544405009baa401c80a0161148535014020029a64a026040e3241640500ab20319280a01000000008510900192a0a1061148068c940500800649908098131416404c9402000348098a60559520c540500800c21928098173501058c9402a4ab064a028040030416314c200062290809815214d0190140200004a2a1061158514c940500b1062a0264a01255884040e402809920310a804c9534c54050099242a8a80a0153548039014020018a8099260406560c940500a920b19280a010000640485302
  | 10 => 0xe229264a0280548524c54050083ca299280a010000000049101809920b18a805012641632500ba880992052010001631501302aca9862a0280400404c9018c0b88c6a0264a010181a325014020030a841826100032455008c23a88099242a015601a325014026e82c80992805486154940500bb08081c64a0132548019014020018aa0a10611cd4040632500800609aa8418400101058c93020d02c64a028040062101038c08000d20264981705191500e402c2290a4a028054806945405008b0a401c80a017654532501402
  | 11 => 0x18a82a1261c00058c9404c08008aa0a649870014852501302000aa6490061000264c0304c2000a428a8098100000524c520200000002022140001901038c08000020264901001455250d30e2e03464a028040061508008c20006498880981001013240a302002b264a0260400404c5310c0800c2a1007184028d952101402eca022a01c804c961549405008006ca1001184028c9059014020000005102403893154c40500800a22026498100145404c9302000046aa10611c53241640500800caa02649810014952101302
  | 12 => 0x32a809086040046416324c20000001c809010000e5250130200034a299261000000d542082000809886298100000028c520200102a010a61000000c9210808000002c64901000153240a3020000c64a02604000014840480800c420242181001010180e302000004281c40400058c1314c200084a8a869870018532501302002026a90a60400000001244240064a8880981000d94500e30e000348680c61c00404c9214c08000728a809810015902901302003288081c6040030545324c2000809aa03181000c91500e302
  | 13 => 0xe0021416404c08000018a64901001593110130200282a299261000434c9314c3800a220a84987000065250130200034a4a1a61c00204d5200c2000001280710400145531013020028886a1261c0000006214808000502c8098100006434c930e0021a0b19261c00000163248200060a8264984000004340e20e001920a01c61000314c1324c2000c229286987000d9500853080002ca2992610001600e324c080064a8a641840010d4540630e00000a219240400324c1214c20000001480901000944040e302
  | 14 => 0x282a01926100000016404808000b18264984000004040e202002806498a61000068c1314c2000051826298400019058c93020021a8a98a61c0000014038820000c8a807181000164150930e00034609926100021416324c20000010864901000c9154c03080001ca42026040041549434c3800a082c6498400184324c530e00000808144040032406214c08006498a809810001a324c53080000062a024040000101210808006220264981000544040e30200192a0990610005110d324c38000d1924298400000008c9208
  | 15 => 0x34a42026040021501210c08006482c42984001940280e308002026a81460400038c5404c08000d21a8498700145510c930200300429026100031515310c380064a80429840018953101302000006480c4040060545324c20006aa02421810000e01901302001822a9806100051544404c0800ac18a80981001013500a30200290a6a0260400000c9320808000b18a649810014532501302003288698a61c0043454048c3800ca01407181001094150d30e001b28220a61c0062145404c08000b292869870010d5250c30e
  | 16 => 0x3482a1261c0001949434c38004c02c80981000c551501302003280702461c0036544424c3800a682c8098100095434c430e000320b21a61c0000055048820004aa1a03187000c9514c8302002020719260400604c9008c2000c299080981000c5008c93080021aa2a1861c0016416324c080001192429840010d510c930e00000000000140026540314c20000720a8498700000038c1208002020518a6040046416324c080080a8a6418100059500c930800232a219261c0000945324c20000b192629840010d2550430e
  | 17 => 0x1820b1926100002949404c08008a992051810000000812208002020500c6040032416314c08004c82c649810000a51501302000348699261c0031416324c08000001c091040000031101202000140320260400068c5324c0800c2a188698700000531012020000c0b192604000000001842c00c4a02649810010d414c930e002120321a61c000010131480800a418880981000c93540a3020028aa221a61c0041495410c3800808140718100185404c93020031a8099260400264c4314c080042a9080981000995110d30e
  | 18 => 0x2a8044100036416324c080062a0242981000164350930e002024a98860400001454208200062a8864987000c5059013020030aa62026040025501038c0800001088090100000324c4202000b00b192604000550d038c3800001928090100000310c9202003108098a60400000c9028808008282c86987001011500e302000006298840400520c8404c08000d20a8698700006515013020031aa2a02604003150d424c3800ac0148098100101038c530200000a2992404005354c404c080062a9880981000c55250d30e
  | 19 => 0x2020310a604003600a404c08000019262901001490590130200000a0a10410000000000003c000001407104001012140e302001326a0146040040455028c0800a282c809810000a404c9302000006a0144100021541324c2000649aa429810000e058c93020000c0b21a61c0001816404c0800649aa03181000c551101302000000b21041000214d5210c0800648aa0518100188535013020001c0b20260400624c1314c20008092807181000164150d30e0028a8699261c00564c8404c08000102c649840000040406202
  | 20 => 0x40040416314c080042a0264981000064350930e00288a2a1a61c00068c9028c0800a282c649810010d018c530e0029a0320260400324c5028c08000000c6490100000324122080018aa2992604000394d404c0800c028a6498400149304c53080020a0721261c0000016314808000720264981000000390820800000428244100040454028c08006a982429840000e018c93020022a648146100003944404c08000000c62901001894310d30e000348698a61c00150c9028c080082a1a62987000d90590d30e
  | 21 => 0x302441c000000000002000002928690700000514c920800000429924100000000000038000020a86907000002540e202000002a9004100000016304820000019262904000000000a102000008680c41c00068c9214c080000290629010000a53501302000000121041000001013108080062992429810000052501202000000118a41000524c5404c080000108629010000a511013020018a03192604000000a31080800c2a928098100000404852020000c6481460400614c9018c080080814429810001a51501302
  | 22 => 0x19220400000c9204820000028a86907000004350920e000006a90a41000000c920082000001920510400000504c9208000008698a41c000011502880800002888090100000304c9208000008a80c41c000001643483800001aa821070000051501202000002a02441c0000105424838000019064904000005250c20e000008699241c00000c1314820000001c64904000000190120200000071924040000114038838000020886907000000540e20e000006490a41000000c931483800002806290400000320c9202
  | 23 => 0x4a80c41c0000145320808000010240104000003040e20800000050044100000000038408000028a861070000002881208000000110a410000011503883800002886490700000214812080000064a1a41c0000115310838000001c62904000000280e202000008281c41c00000c502880800000a807101000005110d20e000004281c4100000016314820000012a82107000003140e202000000b10a410000000a2148200000192011040000030485208000002a014404000014021482000000000308100000300c9208
  | 24 => 0xa01924100000104414838000018a8490700000434c420e000004a98041000000950388200000014429010000053501202000006a804410000000e018838000018060904000003540a202000006490a404000000e048838000029a82907000005350920e000008299241c000000642483800001280710100000000c5102000006218a4040000149314820000000c86907000000490920e000000518a410000010c434838000010a42101000000490d20e000000719241c0000016324838000012a621070000032101202
  | 25 => 0x6290a404000009531080800000000708400000018c520e000006282441c0000000048420000001c869070000000084102000006a9084040000105314838000002a05101000000080e208000006a80c4040000006038808000001c8490700000314c420e000008282441c0000145324838000000062081000003500a202000008a81441000000164248380000288849070000002806202000000319241c000000e314808000000005084000003541220e000000b20a41c00000c904883800001a8091070000000085102
  | 26 => 0x19020400000003204200000000600840000000080108000000018a21c0000000310438000000007087000000010510e000000020821c0000000404408000000040884000000010c10e000000018a2100000000424438000000086887000000001210e000000019221c00000003244200000000608840000000085108000000000c21c000000000842000000aa0510100000028c9202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 2, 0 => 0x1400010030080200400
  | 3, 0 => 0x2000048110300802c1002c0f0380d0300002c0802004000000000a00009020080200700006
  | 3, 1 => 0x340007c1e0081d02000070080000b02c1b068190600804c0801c1700000020160540000c1400813
  | 3, 2 => 0xa02102c000602209c1801c260940002c0000024000230600006013060000602202c000842004411
  | 3, 3 => 0x88130bc0b02c1802c0002c28060070442e0002d088130200b0b02b0002a0440002c000a40808822
  | 3, 4 => 0x39000220e00b000180d400000370bc360200c09c0b0d40b0d01304c0b0cc000c8180c4180c022
  | 3, 5 => 0x108000200010400024080600c038400fc3e0f40200022040000f0000003b020080000b0603a02c00
  | 3, 6 => 0x490000008818080480000c11c00020461140004c1f0000802c180200b0fc0c02c4410c000603f
  | 3, 7 => 0x100802c00
  | 4, 0 => 0x1582102c221540b1500c14c0b02c3502c520880b00051020211400b02c4f02c4e1344c02c4b02c4a
  | 4, 1 => 0x811188610000b02c0c1800b02c5f02c5e02c5d1702516c0c08422088350880b1685902c5815c0c
  | 4, 2 => 0x1c4181c0131bc6e1b46c0946607c6b060131a8691a0671986514c0b1900014c2218c0b0880002400
  | 4, 3 => 0x1f47c1ec7a1e4131e00b02c771d8211d40b0600c1b80802c130880b02c221d00b1cc3502c72
  | 4, 4 => 0x2c86214132100c02c83088822040c04c801c41302c0b0880b11c1804c7f01c2002c7e02c2100017
  | 4, 5 => 0x2c2124c1f2480b2440002c9002c2123c8e23422230070888b0880b000002288905c8821c4e00018
  | 4, 6 => 0x2c0b02c9a02c09264091cc98130681a02025c962540004c0702c1302c111a09408822010220000b
  | 4, 7 => 0x29c0b08813080a602c22294a40840b28ca2060a12800b27c0b0000b04c0002c9e2749c02c0b1f89b
  | 4, 8 => 0x130ac2acaa0001802c001cc0b04c0004c0b1c42223c000000002ca902ca8060510100b02c180fc00
  | 4, 9 => 0x604102c0b02c0b2cc131f09c0300b04c18088b22386e000002c4b01cc7016400088af230ae02cad
  | 4, 10 => 0x2e022130091cc000200802cb7180721e4352d824060182c4b51a00b1dc00088b40880b0208406022
  | 4, 11 => 0x2f400000350601302c7b000ba1e07e0200c060bc02cbb19c0802cba02c202e42b02c0b1e00906008
  | 4, 12 => 0x2cc80d43831c210d41f1ccc6314c430c00308352100b02c0b02cc113c1104c5304cc02fcbe04c0b
  | 4, 13 => 0x2e88904c5d188d13407802c0033c680009d0440b088ce060080d4cd29ccc04ccb168ca02072000c9
  | 4, 14 => 0x4c2002c0b364780ac183600b35c1702c0c0006807c0c04c0b1cc1304cd604cd504cd434c213480b
  | 4, 15 => 0xe102c21010213800c1e0df3781104c801ccdd0246e02c04080dc01c0836cda1800902cd305c0b
  | 4, 16 => 0x2cec3ac9c000130e0713a800000e91cce8088e739813394d5060e41a022358e3388180242b0d4d7
  | 4, 17 => 0x2c3502c8602c0b27cf204c1301000000003c4f0080ef00047000ee308e81303f00c0002c220aced
  | 4, 18 => 0x3e0f7000663d8130609302c7804c9102c1300071270130841f0200804c113d40b02079358f43cc21
  | 4, 19 => 0x1cd014002102c0c3fc0b3f87c130fd0840002c182bcfc1cc1f060993ec113e80004c00000f906013
  | 4, 20 => 0x4100b08c711a02240c00288a4044fa0000b408b400035060003dcc9000f70d4660000b1a00b1c868
  | 4, 21 => 0x1e0000602202c2243d0e434684300004c0c0210b1cc0b429093fd0841cdb02c18061062e8134144c
  | 4, 22 => 0x1a00c0d4510611444cf202c0b0e018060780801808912000180840b030134440b000af1a11008071
  | 4, 23 => 0x474410d51c02c0c060680611b02c0b0d4181a11a288682751902d1802c0b45cd7458223a01300115
  | 4, 24 => 0x488ed0601f484183d80b02c220892004c13000201a1161c40b04c0b0880b000350ed1f0011e36400
  | 4, 25 => 0x358084ac091ccef3d92a4a40002c0b4a00c0000849c3b0200c105261cd2502c4c0d52402c6848c37
  | 4, 26 => 0x2704e2a02b07cd705d321e0224c40b4c00b000004bc681a05a0300b4b87502c710dd2d4892c02cc5
  | 4, 27 => 0xe03735d0d39c001b822168224e80b04d3946c0b0443504d3802cfc04c2100071001374d9354d133
  | 4, 28 => 0x840b00073060133a00b2091b4f40b090dd3586002c184f0002881802c4e174084ec18044c302078
  | 4, 29 => 0x50c0005c4c0840950811504001cc0b50022000224fc0b274350001b02d3e0840b060e402c7906086
  | 4, 30 => 0x1a0780001f5280b3e80b02c180207302d49001480894703066024261cd461a1450840424544060b4
  | 4, 31 => 0xb01c182146802c0b1cc7302c9f02c0b1c51207c00530081bc4702c221cc1302c00220210014b
  | 4, 32 => 0x600b080854e0935544c02c6b02c6e4700011d5454c135481300018091510840b5414f2714e53479
  | 4, 33 => 0x2c000942202c0c1d5591d40802c001a00b0dc0b02c2402d58001571a1562640b02c0002c0b00105
  | 4, 34 => 0x2c9c5800b0600c2651602c0b57c133495e02ca402c685740b02cf20601f570081b86802c0056d5a
  | 4, 35 => 0x4c95102c0811c0b031691e16859c0b2756602d650603b4480b060181040b5900758d6202d6104c08
  | 4, 36 => 0xd56f5b80c0616d0e16c088000d56b0d40b0001802cf802d6a02c7104c08080374891d0601802c0b
  | 4, 37 => 0x12a5cc6802c38288785c80b5c47302c5a03000025001a0f602c211e0180d4da2e97002d3f
  | 5, 0 => 0x2d385f40b5f01f04c0b5ec2202c713bd7a3bc791b8511a0d65e5782881f5dcd6409765d4221a174
  | 5, 1 => 0x63c9c6398d6318b2258a061585dd896207102d870240b619856100060d77609816000b5fc201a17e
  | 5, 2 => 0x6819f04c792719e060131a0685e59d6700b66d9a02d99358716600965d961e4136559464d9264590
  | 5, 3 => 0x6b89c5d468619ad02cba6b1a45ddab6a8516a49d02da869da6694511c5a468c6e04da26840b02c0b
  | 5, 4 => 0x1cdba6e4681c5b86dc0b6d9a26d58c6d0136cc7204c73225b207d231a1b16c0a202c712d5af31420
  | 5, 5 => 0x4dc7719c57100b04c0b145c302c3f7083f6fc680605e271c148dc06fc0b271be061bd6f00b1cdbb
  | 5, 6 => 0x74c6802d8964dbf7240b749d173c0b5dd7d1a170409d03bdcf5dc0b02dce27000735cc72dca725c8
  | 5, 7 => 0x300b64dc502c081a1dd771a302c186217e76c350d49e271da04dd91a1d875c13649d67557b71dd4
  | 5, 8 => 0xb315ea7a4891cc0b73c137a00b79de6795e473c1378de2785da7800b3a0c502ddf5f923521de
  | 5, 9 => 0x72d6f02d75061f15e5f06edef1a01346813761ee4c5ed0605e6a58c7b177625a42701348deb28938
  | 5, 10 => 0x1a1e57e9e5719a27e5f83d5b7789f73a0e8521b97d97e3a14873c0b1a1821c5f57d17004df37c977
  | 5, 11 => 0x812302d311a2061a2055de0480e021c80b806007fc13289e8060687f9fd5bc13060a25f1fc7ed77
  | 5, 12 => 0x624dc04e0c04dc11a07382d3804e0a69df402df65de0902df1821ce1a07102da0358680607181c68
  | 5, 13 => 0x2e80b4e1e31a1770621381a124440b04c6881a116fe1002dc97ae0f1ca0e1c40b35a0d07dfb4e1df
  | 5, 14 => 0x8601365471144096fd745ddc41e41885d381a00b081e61e5e427216001e112868855e08501f409bf
  | 5, 15 => 0x1cc1387e1e6de135de1d3580b024bd8700b28a1b1a1d83140b02daf224796121a3bdbf030688651a
  | 5, 16 => 0x4c0c5dc0b88dbf02c5102e008881304e035bc6e02cc51cc0b64ca25dc89884c57e44a088d608220
  | 5, 17 => 0x5dc098b1778ad028862a061e88a5382f40c2240b2897d1a2281ca277d80b82c1889813896247b000
  | 5, 18 => 0x8c8730605e0016f6546e8c577358ef275d5658ef2705104d932263064c6802e2f1a1bb1c62e8b577
  | 5, 19 => 0x1a2181a21702cd67ce36289770620202e3502e3402c0989577046151c5fa08a331e4135dc0b030f5
  | 5, 20 => 0x2c7302e231a23b74c0b04e1f35977648718ea391ccef5dc201a2387ec5976d768dcb52720d1c574
  | 5, 21 => 0x600b3592302d928946863240224518fc228d0138d8008d8086187102c688f8718823d665818f21e
  | 5, 22 => 0x9123d8ae4202d7e5de175d5b58b2431a0d6615ff5ddbb89c1302c1364e42724180824102c1358626
  | 5, 23 => 0x92072870206480002d9735818289237fc1891e46719f572d861a0518ed6f3a0687fc682724391613
  | 5, 24 => 0x5dc0b5dd86271c992a495dc099080b7159a084ac6847102d0e8dd7902d8c1cc1331601270ef02d38
  | 5, 25 => 0x2c0b1c5a902c131c64e1b8686264d48d588960e04dc91c81f82a4c02d775180b0617773c8992ce8
  | 5, 26 => 0x614802653655b3948710d5b0946031a179942177ac0b718685de4f1cc791c9eb664224e068001b1
  | 5, 27 => 0x83068031d848c0b961761a257958f34e0a22d57702c2202c187adbf788e89565402d12031023a17e
  | 5, 28 => 0x7d25c5dc0b089927c40802dee02d381cc0b04d1a96e2f5bdff5c25a9640b5dd316b9c702c0002dc9
  | 5, 29 => 0x1c94802d23978a204c2295c18959e206089081fb024710025d3a1eb1c40b3a01382d9a6586806018
  | 5, 30 => 0x1ba2f04c0b02e5b674731a22f02c6b925ff274139820a0fe5f815896201302c6802c135e4d60621a
  | 5, 31 => 0x61465e4791c80b316151cce81e6643ce6302dcb271959882206193145771a2545e44c5c2141a261
  | 5, 32 => 0x4e06802c0b5dc4a02dfd3be5a2700b9980b84de871c0c02db37ee652880b08a606c068024a20897c
  | 5, 33 => 0x7b1129a92304dc05ddcf9a60302e0c2700b001ee5de682701399c131a0715dc7902d931a06804c0b
  | 5, 34 => 0x1a068778139b0189ae4c7a2230325c088734e0bd1a0139962382c0b04c139a14602dfa1c8711a051
  | 5, 35 => 0x5dc0b04d7e02c8c99d6f6ba4f88d3102e6f64813359939ba6d315775dd9304c20224130880904c68
  | 5, 36 => 0x227790c099da751e40b9d00b1a0221a27302c739a18c1c672895ec1e47944a711a02007e7027459
  | 5, 37 => 0x9301f9f0c5128f35dc1304c0c9ecbd02daf9ea238907104d932726e856794e278289703d59e044ef
  | 5, 38 => 0x7a068000d6378737240b48dbf1c81847c134e1841c67d02c0b02dff3bd777a0138cd232764702c18
  | 5, 39 => 0x5de565de22685775dc5e1a1e802c6804c0b024f35f4183bdcea041302c0b1659365a80044359fe7e
  | 5, 40 => 0x3580b84e5207c798e17e4e26f07dc902c13288681281f02e0b0806804e825dc0b65408750791ba53
  | 5, 41 => 0x48c0c352863a1a9a140b6fc0b02da4359e63bc0b7900b9ede1a12831a0006ba07060711a01343822
  | 5, 42 => 0x7152302c3fa208902c2002d9a025929818c6bd75a1d481cc135dc130317790e67270221c8229157a
  | 5, 43 => 0x4e000211a04dc45dc0b3bce827068021faa2c727e40b9a80b0601308a8aa24716e5779381327630
  | 5, 44 => 0x8577715581c87182c8973a8f02d7c00000a38730600b7262144a140868d5dd84a300b288d489468
  | 5, 45 => 0x1c4139698c024131a0001cd77a499d04c689edc9a440b02c7f02dcf06290060080249d358e82240b
  | 5, 46 => 0x6a6951cd775f8e86917448c137906895c68062619587931c0b5f14602c711ce94a4c13852059444c
  | 5, 47 => 0x7e1b04c0b07c0b7f8711a0511a00ba5d234c4a296cd664c0ba58095dc6e1a1de02c1302dcf02c18
  | 5, 48 => 0x2c0b06035224683a1c91a0a24e0c504c13944115e620a6512879c902c5122008a60791a01304c0b
  | 5, 49 => 0x97da02701802c9c8a80ca6c0b145997ec00080a23580b02068288bd1e57c02cd60000b1a1ffa689c
  | 5, 50 => 0x7a0737729d271791c81864db102d96994b502c4c518084e03f8da2102c3502c73a706e1451a7e1e2
  | 5, 51 => 0xd593711380240b69820178181a267681862701302d9304e600011a02cef314137ec0b04dbf02c68
  | 5, 52 => 0x2c685ddb7a813893018a7c0b04e351a0131c9eb1a0005c1b1a782202e6804c0b04c135ddec4480b
  | 5, 53 => 0x2d6f7fc725c0181e57748c09a845173d93025771d1615f24c9f5770d5381793802c0b88e6e9840b
  | 5, 54 => 0xa8c0c1e4e86240b83c2002c737a00002d932764f315b102ce804c0b02e9f02c3f062a2270d665868
  | 5, 55 => 0x350181e5bf960687fd77a95fa088681780b089893d58c1a0a20fc683be750000b5dea404d935dc13
  | 5, 56 => 0x89e89ec71060ef0d58002c6e1e479061860fc8e5dc0b626a702ea65dc0b8947206192031fe35175
  | 5, 57 => 0x99c0b88c73884685dc1304d5814538130355d6a865a3348dc902d3804e44088133d57751818518f3
  | 5, 58 => 0x8d813aa8135dc0b5dca29dc0b1a00b02c5604ea9352238d11202c35081771a23a1a01304d92778c5
  | 5, 59 => 0x2d776fead289385dc9d1640c2706817818002ac002210317702d38aae131c4131e4132240b31489
  | 5, 60 => 0x4c0b51821ac59302c0b02008222575dc892883fac2af04d9302d95ab868145f37b21195d021ac13
  | 5, 61 => 0x2c717b0686f61302c680801f2700c02df302c133a01302c0b04cef2881308ab2288d6724741a09d
  | 5, 62 => 0x2169d87948c79081120d5383141302d77
  | 6, 0 => 0x6f6c4b0ddeb0868656c1b02bf3153804ebeaf6bcaeebaae5a182da1ae20badc71adab5ad2b382e0b
  | 6, 1 => 0xab2d6b56b3b52d39462ab4ad175ad0aeacfb3998b34c5b32cb6baca77ac9b2234b1eb982cc5b1ac5
  | 6, 2 => 0xb0dde4e2ceb89a1b8643b82d25ddc0b3adf649956fede82c0bae6ddb72b56f6d4b6ed2b6ad9b62d7
  | 6, 3 => 0xbc2ef5dd751c6eebb6ecaceebbaae9b12d01a1aeba2e7062e664ae51c6ceb92e3718c5af013942bc
  | 6, 4 => 0xb16f7b500bbdab5bd6b364ab54e20b940c5af40b1a013bd1bdbcc0b82ec7bcad29e595b2e2abc6c3
  | 6, 5 => 0xbfecbbf99297edf6fcc51a2c3bf57707d9dace4302ecbbf2fb6feab82edaaf2faaf6d2be6f8ae5bd
  | 6, 6 => 0x64ad2c09bd68d95649f31c60b686b33160bb081fc05dcb700b82dc777177b2cc5b5071acedd64b00
  | 6, 7 => 0x77a51c2aecad5dcb7d92c26c8af192c21bdc03071c575b0f063159db941f31705c12b5b7303b52ce
  | 6, 8 => 0x7730f5df0ebda5fc35bd946d0c300bc12bdb5ef3c2e9f6bb094e1956569582ef26480bb7ab36f6ef
  | 6, 9 => 0x685bfa7f13bfd77acf126b9f3ae46871a8eb52cb062ac5d6dcbe71104f10702b577ac864aebb22ee
  | 6, 10 => 0xb2b04af20b64b10945f3bb6ca04ec1b39b5af6f7c36b965713bd273c0468b7315b86eeb9ec55df14
  | 6, 11 => 0x6f71975992c25c71c5f382eedaf1c7b2868af6d2649de04e51a900bb5868c6175c1ab693b17c5a8e
  | 6, 12 => 0x6f71eb0edcc4b1d5d5bfb8a51a91dec431c1a20bc6d9db5ad96b30fb64681a2bc93a0bb52b582f1a
  | 6, 13 => 0xbc323c880b8d2b91c6d4c169fad6e81a2ea6b99690ebd65471b9721af320685f3ad60bb971f8aabc
  | 6, 14 => 0xb5c13ad40b316ceb6068b56b5c122ac959571f13ae72404c0b94716aeef493a0b02d776486882ea4
  | 6, 15 => 0x71ef5c25bf04c135d5bfb7e5f6b1de316fdca6c4ca2d26bb27bf1bdb76daaf1b5c9acf7cd7765873
  | 6, 16 => 0xaf592ae40bcad92c920ba7f07b1ddcb0ecbcaae604e0bad6b31a1751a31068592a7d7704ebd4e2ce
  | 6, 17 => 0xcbf2e82d95c72c8779f31a32dcada1cb29fae725b50135d595af6dcb441382ed5c89926560bb0813
  | 6, 18 => 0xbb00b3172cc02e75dec707dae6b2dc676d0b59aec9729655a165413c9ebcb7013b4aff4e1f3cc068
  | 6, 19 => 0xc6192686be9472177b32cc6df8aabdb2e9f6f59282d38b52d8c3c6804ddc5de0b946ce9cec81a1f3
  | 6, 20 => 0xb459d77b13aeb18b3a0b5d6c8ccd77b20714e192af468b5eb3ae6cdc90c5b431804cc582eb3b96de
  | 6, 21 => 0xb480ba7ed2b760bc7079ae6cbb3e9fb3acc3160b1a175cd3321e6dc04e43a7c71b199282ed25dcc5
  | 6, 22 => 0x8a9bf31704b52d85ded082e43945bf6f6ce656deb193894700b7f1382ec8c5ecac0b18b70c5685c6
  | 6, 23 => 0xaf20bc32d97cdaeacee56f60bb7977b42d4ad2b964b366f413c329f942cbc8735acee96f6e5bcc0b
  | 6, 24 => 0x6f595b8ad46fc68b4daeb3ece772ccb49bd945951a250be868b1b13676c41e5deaec0bafdc71a300
  | 6, 25 => 0x6546804cc59380b64a9f1a29f8d3378ab32648716ba51bb87368eddad41304e43cb20b71ed28c2d7
  | 6, 26 => 0x1c63482d923170dbccc5661386f5c75dda3bfa0bb517704e30acd95656e9ce7146b975ce19502e51
  | 6, 27 => 0xbb60b6857777992b9538b033b1cec704f3a5e2b9bf9bd6b9a104cc5ae7141c6c571c130620b64b37
  | 6, 28 => 0xbb2c0c22c782edb77ab3cf295b49951a303ae6d8b3ad202d9db74685d41f8aaee64977316d75debd
  | 6, 29 => 0x3146882e0b82e51a7c0bc3a5177af6a5595bcebd5d6f05d47182ec802ef27701364aef649c76fdf3
  | 6, 30 => 0x82c71ab279a932db22e504ef05d6cb3173dba32882eff659bf02ed05decb82ec8ae6c5685f3be5f3
  | 6, 31 => 0x4eacbb0c531718c2f34ca2bc82d7704cc56fe0bb953868714b49a104ddc5de8eb20c564a51ae595
  | 6, 32 => 0xad313b2f281c473b4013b1f26b0adf82e0b1a177af6cd7cdbd685779462a771bdbc2c85dc0ba7ed2
  | 6, 33 => 0x75aa482f1382e2a5dd38b5685a7d7764a431a330b701f8c2304e2acb55c6c86d6655bd946c8a7f1e
  | 6, 34 => 0xae28e82d92a7f0994575778c5b7c1304f386ff0b315c73172b04dc6b5aca6f6f004f06316ed82f04
  | 6, 35 => 0x4e0c502f3f648c55dd925dddc5deac5d59282d7704d9d1e6a464abe64b3e9380bc31bd6f630c6332
  | 6, 36 => 0xc530d6569f6540b82c1371e0ba7c71b21f364a0b5d64e64b3ebe9bfb229f77a9f97d956f595ae177
  | 6, 37 => 0x1a2ed6fd75779a1c341304ee86872c771bd7020b82c13316ca82e2a649f364a0b04da19470c67471
  | 6, 38 => 0x77b41b0e515d7401a0799ce4331468cb20b5d41331479b220b64a436b99268df3946d55d60b4e2a4
  | 6, 39 => 0x2da17cddc6cb2c5d6346fdbd6f6acd08c5685bdbb4c5b0295649777ce519e47163d959386865aa4
  | 6, 40 => 0x68b56c8b29c7
  | 7, 0 => 0xd370ccf74bd1b43d3342d234bd2b49beb453170c82f43ad20baeabaafb48d1f46d1743cf744ad343
  | 7, 1 => 0xa7edfd1adfd3f3dd0e0bb8468d1747d1b4ad1adfd0b4bb7f0cd1b4ec96bab7f49d1adf316e1d22fa
  | 7, 2 => 0xd4a0bd4725d46b4cf74b82f0cbeb46b860bc9749d3a0bad34cd2725d1ab4d2349bea0ba7edfd1b50
  | 7, 3 => 0xb8749ce353d1b49d2f49d2720d430c82f4982f51316fad2f38d0adfb874bd36bed270cd134e6ff46
  | 7, 4 => 0xb7efad4ae1d4346d1750d260bd460b82efab7e9fc8349d1b47d2f43d2749d1b55d0adfd4748c9754
  | 7, 5 => 0xd1e0bd3b46b7e9fd2320d1b49aeb43b7f56ad2b4c974dd1b0cd16b4b86dfbeb4ad474a316e1c9747
  | 7, 6 => 0xd18c5afae1d0f46d0b0cafb25d16dfcb746d0b47ad348cf745d3a0bb7f4d31746c8346d2adf82eba
  | 7, 7 => 0xd5f46d10c5beb50d3f3dd469f82edf31745d274ea7f49d2f53b7f0cd1749d574ecb744afb25ad2b4
  | 7, 8 => 0xd0a0bd1f3dce2dfd1ee1d0ae1bea0bd3adfd26dfbeb3db8757beb49d40c5ad2fac32fad08c5d273d
  | 7, 9 => 0xd19bfc3325b7e9f3174531750c32dfd2746b7f20d229fc96bec334ec334cd1b42d22dfd1b46d420b
  | 7, 10 => 0x82efab7ee1d3a0b316b4b7f0c82f46b7ee1ad2e1d4ab4b7f25aeb44beadfd0eb4c3349b7f4ed4748
  | 7, 11 => 0x20bc30c5a7f0c82edfb7f2dd10c56ff0cbeadfbea0bc335782e9fb7e9fb874ea7e9fd1325b7f49
  | 8, 0 => 0xa7e9fa7e9fa7ebea7ebeafa9faeabeaeabaafa9fafabea7ebeafabeafaba
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 3 s ws hint
  | 1 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 3 => checkCutEntry dom_58 roots_58 7 s ws hint
  | 4 => checkCutEntry dom_39 roots_39 4 s ws hint
  | 5 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 6 => checkCutEntry dom_51 roots_51 4 s ws hint
  | 7 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 8 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 9 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 10 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 11 => checkCutEntry dom_55 roots_55 5 s ws hint
  | 12 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 13 => checkCutEntry dom_42 roots_42 4 s ws hint
  | 14 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 15 => checkCutEntry dom_15 roots_15 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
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
private theorem z4_400 : ∀ i, 400 ≤ i → i < 416 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_416 : ∀ i, 416 ≤ i → i < 432 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_432 : ∀ i, 432 ≤ i → i < 448 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_448 : ∀ i, 448 ≤ i → i < 464 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_464 : ∀ i, 464 ≤ i → i < 480 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_480 : ∀ i, 480 ≤ i → i < 496 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_496 : ∀ i, 496 ≤ i → i < 512 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_512 : ∀ i, 512 ≤ i → i < 528 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_528 : ∀ i, 528 ≤ i → i < 544 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_544 : ∀ i, 544 ≤ i → i < 560 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_560 : ∀ i, 560 ≤ i → i < 576 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_576 : ∀ i, 576 ≤ i → i < 592 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_592 : ∀ i, 592 ≤ i → i < 608 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_608 : ∀ i, 608 ≤ i → i < 624 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_624 : ∀ i, 624 ≤ i → i < 640 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_640 : ∀ i, 640 ≤ i → i < 656 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_656 : ∀ i, 656 ≤ i → i < 667 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 656 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 667 → Z 4 i = true := (range_split (range_split (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64))) (range_split (range_split z4_80 z4_96) (range_split z4_112 (range_split z4_128 z4_144)))) (range_split (range_split (range_split z4_160 z4_176) (range_split z4_192 (range_split z4_208 z4_224))) (range_split (range_split z4_240 (range_split z4_256 z4_272)) (range_split z4_288 (range_split z4_304 z4_320))))) (range_split (range_split (range_split (range_split z4_336 z4_352) (range_split z4_368 (range_split z4_384 z4_400))) (range_split (range_split z4_416 z4_432) (range_split z4_448 (range_split z4_464 z4_480)))) (range_split (range_split (range_split z4_496 z4_512) (range_split z4_528 (range_split z4_544 z4_560))) (range_split (range_split z4_576 (range_split z4_592 z4_608)) (range_split z4_624 (range_split z4_640 z4_656))))))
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
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1091 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 1088 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1091 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256))))) (range_split (range_split (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320)) (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384))) (range_split (range_split (range_split z5_400 z5_416) (range_split z5_432 z5_448)) (range_split (range_split z5_464 z5_480) (range_split z5_496 (range_split z5_512 z5_528)))))) (range_split (range_split (range_split (range_split (range_split z5_544 z5_560) (range_split z5_576 z5_592)) (range_split (range_split z5_608 z5_624) (range_split z5_640 z5_656))) (range_split (range_split (range_split z5_672 z5_688) (range_split z5_704 z5_720)) (range_split (range_split z5_736 z5_752) (range_split z5_768 (range_split z5_784 z5_800))))) (range_split (range_split (range_split (range_split z5_816 z5_832) (range_split z5_848 z5_864)) (range_split (range_split z5_880 z5_896) (range_split z5_912 (range_split z5_928 z5_944)))) (range_split (range_split (range_split z5_960 z5_976) (range_split z5_992 z5_1008)) (range_split (range_split z5_1024 z5_1040) (range_split z5_1056 (range_split z5_1072 z5_1088)))))))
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
private theorem z6_688 : ∀ i, 688 ≤ i → i < 696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 688 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 696 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336))))) (range_split (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416))) (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512)))) (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))) (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688))))))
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
private theorem z7_176 : ∀ i, 176 ≤ i → i < 190 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 176 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 190 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 19 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 19 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 6 → Bool) : Bool := (18446743801700544196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [9, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_126105__k10_aux

theorem PEqualNP.Outside.V_meta_126105__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743801700544196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743801700544196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126105__k10_aux.upper, PEqualNP.Outside.V_meta_126105__k10_aux.lower⟩
