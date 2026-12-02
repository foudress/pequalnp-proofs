import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126465__k10_aux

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

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xc30f030f33ff33ffc30f030f33ff33ffc30f030f33ff33ffc30f030f33ff33ff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xe30f030fb3ff33ffe30f030fb3ff33ffe30f030fb3ff33ffe30f030fb3ff33ff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_62
def pairsG : List (Nat × Nat) := [(10, 2), (36, 4), (14, 6), (38, 6), (10, 8), (14, 12), (44, 12), (26, 18), (52, 20), (30, 22), (54, 22), (26, 24), (30, 28), (60, 28), (30, 62), (36, 32), (38, 34), (42, 34), (42, 40), (44, 40), (46, 62), (52, 48), (54, 50), (58, 50), (54, 62), (58, 56), (60, 56), (58, 62), (60, 62)]
def r1sG : List Nat := [10, 36, 14, 38, 10, 14, 44, 26, 52, 30, 54, 26, 30, 60, 30, 36, 38, 42, 42, 44, 46, 52, 54, 58, 54, 58, 60, 58, 60]
def r2sG : List Nat := [2, 4, 6, 6, 8, 12, 12, 18, 20, 22, 22, 24, 28, 28, 62, 32, 34, 34, 40, 40, 62, 48, 50, 50, 62, 56, 56, 62, 62]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [33114701300226]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 5
  | 4 => 9
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf0672b01af26cfa18b9843c269a207c41204a601
  | 4, 0 => 0xf0672b01babf76f69c318876753aaf19229deab51d9d4d5609a458dd0131a26b01006fb5
  | 5, 0 => 0x85d3f3cd2e36920a1a3d9d910cca49c00c99170a01006fb5
  | 6, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a14140000000000002aaa80002aaa800011551155115511550000aaaa0000aaab55540000000000028282828000000004400440044004400
  | 0, 1 => 0xaa00aa00aa00aa01111111111111111002a802a802a802ad555555500000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x51031603514310332103
  | 4, 0, 0 => 0x5103b16a485744b1a34827042b1a451a945710485704
  | 5, 0, 0 => 0x8b7a3582b7a5857a955b71a585b7a5085704
  | 6, 0, 0 => 0x85b7a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xabcfbb755809403fc0ff01569a54a00fc03fff809402af34a94a965ab5
  | 0, 1 => 0xf4f3d7aaf5d7af42c30a15fffa54a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc883bb764410003fe0ff006efbfff007c03fffc1000322080019104000
  | 0, 1 => 0xf8e3c38674d1a341c70f1ffffc000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 7 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(10, 2), (11, 3), (36, 4), (37, 5), (14, 6), (38, 6), (15, 7), (39, 7), (10, 8), (11, 9), (14, 12), (44, 12), (15, 13), (45, 13), (15, 31), (26, 18), (27, 19), (52, 20), (53, 21), (30, 22), (54, 22), (55, 23), (26, 24), (27, 25), (27, 31), (30, 28), (60, 28), (30, 31), (30, 62), (36, 32), (37, 33), (38, 34), (42, 34), (39, 35), (43, 35), (42, 40), (44, 40), (43, 41), (45, 41), (45, 61), (46, 62), (47, 63), (52, 48), (53, 49), (54, 50), (58, 50), (55, 51), (59, 51), (53, 61), (54, 62), (55, 63), (58, 56), (60, 56), (59, 57), (58, 62), (59, 63), (60, 61), (60, 62)]
def r1sG : List Nat := [10, 11, 36, 37, 14, 38, 15, 39, 10, 11, 14, 44, 15, 45, 15, 26, 27, 52, 53, 30, 54, 55, 26, 27, 27, 30, 60, 30, 30, 36, 37, 38, 42, 39, 43, 42, 44, 43, 45, 45, 46, 47, 52, 53, 54, 58, 55, 59, 53, 54, 55, 58, 60, 59, 58, 59, 60, 60]
def r2sG : List Nat := [2, 3, 4, 5, 6, 6, 7, 7, 8, 9, 12, 12, 13, 13, 31, 18, 19, 20, 21, 22, 22, 23, 24, 25, 31, 28, 28, 31, 62, 32, 33, 34, 34, 35, 35, 40, 40, 41, 41, 61, 62, 63, 48, 49, 50, 50, 51, 51, 61, 62, 63, 56, 56, 57, 62, 63, 61, 62]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [51879698629122]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 24
  | 5 => 310
  | 6 => 1016
  | 7 => 471
  | 8 => 27
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbbb7319aa3ce4678a1ee8af897e271a795d163e594516e158604a4a77a7e250b657ec9e9610bbffe5e55c24e52311ce6472281843ebcd35a3eae231d3c22e882326846ac2e867a67267b820d10e497f40f42ba430ea5f64d0a58535b062d01a3
  | 5, 0 => 0x202215df1fa374681f6fc3b21f28f1341ecaf5b51e9ae4241e898b7b1e1770ee1da14e601cb36beb1c7420be1bbac18e1ba396481b9f19d21b4e573b1b0cecf81adb97be1ad780901884f18d181c7f3d1810b22917dcc9c1161a2ae215c1adb415b53d15149f7685145c9532144412d4128e697b11689ff81085c43a108474fc107366b70ef5be490e614efa0deebb280d213aee0ca3b5de0c82e2460b6c8a380b53457c0adbfcef0a0950f309d5b7da0964fa31094282e507e216aa07a3cf780774c59c07103e69070f1a6c06fe0c2706f4a64705b01a68054e459b04e5c91c04846526037dc5db0379704102e354b501aba82200c809da002d858e002d40db
  | 5, 1 => 0x3f5ffd963f4dc17b3edd64c83e7cfd773e5022ab3dbf4bd23d4da62c3cf59fa73c4d67603c22e8823b82200b3b3382d03ae786793a79ae4739a1f40a39324c8a38aa934f37a73a09378782bf377d550c377c4b01374d491936efd08436e5dfde36b3fc1e3661b93c362ac4b33568618935684a2d353f6c1d347411ee33ad9f403302adde32dec133301e87162f2108b22e2cb8672da882842da5124f2d46c04e2bfb3fcc2b686adb2b4a0d592b1e5bfa2aff29462abc02a52876af8928719cc828662f9f28298c5f27648cb0265c1cd7265b20f425b17e1824d3bdbe23e70d2423c2cb4123967b542393bfa6221c7def220760f521eb1a2d20f6b46c206cd366
  | 5, 2 => 0x66ea8aa766d1e1ee6607e9a265efa62764b65d7d637d187063348e9e628c04af627c5ab3620fd13e61b9585860eff95a60e8f2c65ff790525fb2627c5f9dcd7b5f36b74d5f1bdd035e6fe93f5d994d135c1280955bec86c15aa0d8905a5562c45a15fe1758d98ee657fafb5356aabcf656a0c8c15689d79053c7760a531087ab52f935f1523e22c3522df63d520079654fdad6a34f4048e64e450ecc4e365e8f4dda3d6f4d6cff914bab23f44ba9d3944b44d3064b2dc90d4b1d69fc4b188a204ade1ecf4a9a844a49b8554c49a20f4d49031bca48d558264735238a4653291c461ed5ab4561926143c60ff8432a6f80425a408d4214e22e41f0821e3fb9aa06
  | 5, 3 => 0xa0b912f49e7a03c59e0d9f059ccf51c89bb43a1a9b7113629b4f0aa69b3ac24399ed4e229964aa35991d69899858eccc97e627d99761f80794e97aa6910558ca8f1d9b308e9d7aec8d0042768c2b2e728b87878a8ae34ed18a7507db8a06607d8664f964801d1f6a7ff5d6d77fd938677eddad3f7ebea9697e52079f7e0ded267dca1f707da415e37d4f84c87c3ce6be793eb5f37877f4ca7759bcc275eabf4374e05fdb7465475473e5ef8372d5e19a7292d856727908407266037e7244b44f711d3d567093fb70703987296ff87d716f4e07bb6ec3f4ae6bd8b8136bb7a43d6b84d1ff6b3193436b0c50126aa70ad3693e4f6d68e11cb067573fdc66fa05b2
  | 5, 4 => 0xf9eaf3a4f1f11e72f07c7100f040aa51e838379ce2fbe19ee22d262ae0733226df46ab94deaa398cdbac9caddb3ce8f3d6ad4204d45d6c8ad4332cf2d35aacdbd2d94a41d2d5fc08d11fd571cdaccab1cd65d29ccb3f6d0cc8d04464c0defa98c0befbf0bed21ffcbc7d20b2bc17f101bb76c543bac9fdf0b4db7fa2b3d876b0b3d0e942b35681eab176c66aafdc6815ae054cd9ae050604ad6be8bdabf42e95ab23472daa9d6c06aa0dcb19a8f4dc64a8e26671a73ae25da5ef6a0ca5dfe605a5db8c64a4f0aecaa3988bfea2668840a1d8aa70a15dcf64
  | 6, 0 => 0x8f4d4d408ee83a708eb11d108c07176088b9c3708461754083a0ceb083137aa081c4a2e0816162107fe25ca07ca757607c7e419075016a50740f978073fa10a0730cf00071ebcc6071833180716072107103883070b6e2706b6b95906a21a96069232ad06533b14063e36ac0630c5f6061ec7a905cb649f05a617bc0573298d04f262f504eb4c5604beab8f047fab41047724df0462e13504498ca60434951c03fe10b503fce46503f54c9103e7973c0339c464030d87b602dd5a490253d81a0253055d023e59480207ae4701a8f8950181d8bf016a11250155cccd0135cd9e010d6c6700968b5f0091daa40045c7620012918d0010041b000f06370004ac72
  | 6, 1 => 0x12e6d71512a8906c128e14221258760311e6994611b02cb911a399c01182c6e9115a786411220af911154bd010fafe6d10ee9665108dfb00107ac0641044947410009c120ff03ee00fe9d28f0fc1a4240fb57c4d0f856abc0f7412130f47b66e0f26062f0ea891aa0e96301c0e88acf30e615dc80dbee7360db652000db0d3410da2053a0d9065190d8687440d7be6840d7a66490d58cc930ce919930ca4f57c0c82e2460c7aa9730c5be1980c247e450b84a1910b7562550b68d72b0b63c16e0b2e1c3f0b1419d90aa50bd80a9746080a973d500a9320a80a5a9dcf0a533d690a3edfed0a0aa76c09edd585097f4255095e84ee094dd46709296fa108f90273
  | 6, 2 => 0x1c2fe3651c1ae0421c0b1db81bdc203c1bce87a81bcba7ce1bbac18e1bb968751b7a5ef31b59c8011b086a1c1af56c211af080381aed5d0e1ae554351ac720e31ab002d21a81704b1a3d0b5f19f7a8a219f58fc019bc08a519a0f3ea19918c6519613621195f86c518e2799218917f9418847aa018622273183d5a6b17fb637317c46af217b900e11783d36c178028051772a8cc176c3e871746a36f16c4abdc1681cb8915e9c52315626a95154a7685153cb61614fea39314f3930214f14e7614d6810d14c746c714a376cf146dd67814498cb9143683af1411bdaa140f3ff2140ca09813ffc75f13f44c2613e889c513cb2f7d13b13c8e1305faff12f1e78d
  | 6, 3 => 0x264c5fbc2608ac4426057a5825c76fe9258767b8254dc78324ff914324c51141241a1c8a23f2d83323a8da942393bfa6235fe5c2233b41672323559a22fc9bdb22d3c4e0223769d3222ad20a21f924cf21f40ce021ebd28a21e938f621dc168d21d6c50b21accc34217ea905216cf3882164bab521090dae20e5fe2620c3fe2c20a75a51209e3dc920476526203d8d45200dffac1fc607481f859b9f1f511eb71f4a28031ed2190f1ec782ee1ec4c6df1ea9381d1ea7e76f1e7c64cd1e44f6091e3b1eaf1de98a6c1de8e6291de8a87b1d76f69a1d7550671d3ed48e1ceeaed11ce5c6641cce36d41cb356241c9d38f11c9cc1e11c66a8791c57593d1c512d17
  | 6, 4 => 0x3219c80331e54b5831dcbd10319da31831762d403173559f3161e8d8310afcac30b6f38d304a722b3003045b2f89bd162f6b818d2f5852db2f3aa9432f1dec322f16dd022eb12ca62e8a01fb2e3e0f752e3934a52e06d25d2dcc8ad42d8e5c692d6a1bc92d47d4242cce2c512cbb12112cb09bf72c9221e72c6de4ae2c03c04f2bf0eb492bc998c72baf016a2b8ad2742b706b942b4c1f9b2b42fd002ad82ba32ad692ad2abba3112aa184d62a34e6df2a1cd3222a188dc629b5cb38298caa2529767d2f28f8263928a3a141282d84df282848882803f7e72800d2b027f00c4127bf8f0327a4baaf274a42c52709954426aab89b26786960265b20f42652e821
  | 6, 5 => 0x3abe3cd43aae8b973aabda3c3aa6976c3a8d85f33a76ccb03a4ffc3c3a34dc653a2998c53a24acdc39df60663980cde939374a3b38f97f9d38650d42384c8851382d8de537ff5c8b37f9d83a37ee6b1137e0d1ff37bb361c37b7d27837ad689437a32bda377c2ced374262e23714e34c36ed2d8536e6415536df765936ba470a36abc34b366e59d6366617b53663445d3641940935f286b435e35c6635d3d2c835d00f68358460b73582312935389f9734fa509a34e1be4134bd92e334b9efcf34797781346fa32d344b14f134315bfb3417365833bf6f82338ed06e338232ca333c7658331278fa32c3ca6c32a284ca32998b1f327f6bf2325683a6322057b6
  | 6, 6 => 0x47610a6f47224d9e46f8474e46b6d1e44693772e467786b7465d31f0463c379045d63c9845c4616d45b76b0945701e22454771924516d08945166e0d44f09cfb44e3171544c7a78f449e3eac448e9c83448677754479c384446a564443cfd02243bcb8cd43b89a5d43b78a8843a1de0c434e492e4319ad1e42ed00d242a7b765429374d94208f6c04197cdb1416f32ca40fb2d0a40ea21b5407b06a440496947401a2aca3ff4e9a93fc476753f313b653f11611b3e12c7723de6e0fa3d75a8ac3d3209773cf58d303c4fdf293c3ea6853c394efb3c0af4733c0909523c0310b83bcc4b8e3bc2caa43bb597783b8f22933b850ae23b837b3e3b5aa5e83b2ae57a
  | 6, 7 => 0x52b0740e51e27bff519f63b851901126518ab04a5154845a507c18da5052d77b5051ca7b4fb5041c4f8a3cb44f63f1b24f5a6fd74f19e04a4ee62a904ed5fced4ed4afe64ec717c44eaa0a724e94ed784e90018f4e5bd89b4e26e7d94ddf91244db9c2c54d99e14d4d8440ef4d4787444d37755d4d0678c84cfa5fe94ce69ba94cd5e19e4ccd68b54cb7dd044ca1e3ba4c7d48184c4ad1124c2ce2ab4c2526b84c17e98e4bfbcd8a4bd5a2d24bd052974bab23f44b5882384b426e424b2870a74b225d2b4b1717fe4ad4adef4ab096b74aa4fd714a8eb9b74a5305234a48324d4a01e9b949a5c57f496afadf492e3a004926b510482f8177482ca65547a4f907
  | 6, 8 => 0x6032b98c600a5eb35fe464df5fc4a3aa5fb2627c5f903a615f71edf25f2296fb5f1f3ab55f16df6a5f0cf0095efe64d05e4f2e1a5d9e8de65d1b0d9e5d0a04985c9557ca5c7a379c5c72d0875c7050cf5bf5441b5bdf984a5b87b6615b45a6f85b33ec8a5ac80da45aa0c5925a28d6055a22bfbc5a1ac1b1599395ba594090be592a4abf58c204975896ffd45893c3525888cc4f587a0b74584b577d57b99de157abe87d57258dfa56ab69a856725a7b55db648e5575c0ad554c7d9d554b4d9955043c0c54b718e254aaacd3547d9430542533df5415eae5540cc15553ddd8b053c061ca53b9ba0953b79f1453b2e291538a35da5302a98252e9a95a52b2aaf2
  | 6, 9 => 0x6df384186dc5ca476d19a2926d11c6576cfe7e6f6cf1b3e06c5e9d666c375dea6c195fe56c1448fb6c11f35b6c0f9f3c6bfd053d6bdb4dfe6b9abc076b74c2336b5b914a6af1e3d06addaf2e6aca05646a74f2846a4ef8b069e1156069dd9e3669db693d699e398969627b626933682c6915d84d689eda7668813f98680a94f067f1c0c267a1484c678336c5677512fc676ecbc267510c2567186568670fc654667b89e26629043365bfd90d65b4e9b4655a28e46545fcf86539ae4665033ab064ef0a7e6475762d64744df66434c68c63dad59c63b6134d632d585262ef45bf62b51302628562b161f4dafc60c081b760956ca7605f770c604f4969603b2bc3
  | 6, 10 => 0x7baaca577b585cdd7b519ae07b3fdfaf7b0d0d717aef504c7ae691b17ad29b4f7a948b847a2788177a2269da79e743ee798360047901513c78fc834178d00fb678c7c25e7891b1e47838b07777f6313b779f2444779a8f9a772810cd76eb3c56769a59e27692210f76824124761c9d4f7603a2dd75ac588875300ff775151b7474e4160d74e05fdb743e98ef74391d8f740bdf8c73c2b00d73a019677398bb7d72c6820471fe05ed71ebaaed71e3024d71deedd171c71b6c7197b2e17183ab2f715db15b715349d87148469c70dba58270b1c02f70539c7b70259ab46fc7ff896f7cb01d6ef5db166ee7eb306ebef2bf6ea418756ea26eb16e8e9c7b6e89a2ed
  | 6, 11 => 0x8af19b8f8ae435ad8ac8737d8a7a9db88a7507db8a58178c8a26d9968a0a542789a3748f8990c85b897d0b8e88f21cc987b0934686e1f834868e67f0860035908577d8858572fab58534d079849fcae68498e7e784689b4d83db0476839ce2a7836e2af58363d7778338497982f9f12e82ee16fb82e41c9182771924822b0cab81fe614c81e621f5819b4b088160873d81414c0580f5fc9980ad4d1480a578c880a2987a80a23af1806137ac8003911d800254927f9e142e7f80b8e37f7faf457f21b3187ebb82c07e7658d47e6b005c7d9fe4397d88ebb87d5028a17d384bf87d3586167d19276c7cd889d67cc86c177c6b304c7c5a51ca7c421d837c043961
  | 6, 12 => 0x9b5bb1f19b2e8cc29af0fb9e9acde34e9aa8ebcf9a799d4d9a00616199fd434d99cced09997f147c99428cac993cbbb5992a33c9983f162998357de0973497569714711d960d6e4695ed34d695e9fdcf95cbdbf095bdb7e2958263799549daf89522500394e7b02b948d31c094831296944a0d62935f6e71934c359892f9ae429125faf8909a2c9a903f9c67902d5b0c8fe5ecd38f7e12498f1d9b308f1991328f1475508e92a0de8e6f71098e5c568d8e4fc69d8e4e62f08e46e4db8e26e5f78dfc48658da7185d8d7d85dd8d767f498d0eaf618ce6acb38cc5c1858c9ec0b28c833b648c6185ee8c4249a68bc8ed4a8bc7d28d8b92b1e68b02f4388afd75c2
  | 6, 13 => 0xb4be85ccb44ffd55b3af8b3eb33f5296b312af53b2d0bf70b20d440ab1eec3b2b1eaccbeb0b62913b0414e66b03b1c5fafd73875ae7a07f8ae3841bcade686adacd99b96ac614bdbabe61769abd72b8dab94a992ab7045a5ab6b39c2ab3c758caadf9422aad74618aa6c74bbaa31a266a9310235a8e26671a8ca7341a8a5a4fba89a1b07a76b4f4da70aed3fa6768364a626ef02a5cc4276a558c36da54674b0a505814da4a14780a4514186a3e292d5a3a8571aa37f1985a1de28c2a1d8aa70a18855f8a0c6eeada05847449f2064d99f1bbe409ed629319ed240d29e31fd9a9e2dbe589d51e9419d2187f39d1ba2f19cd00f1e9c887de89c86972a9b764a27
  | 6, 14 => 0xce889795cd7d885ecccc8a9ecccbbe75cc276f8bcb7a0fdfcb4b1321c95e30c1c927745bc8bf4a13c89ff666c7d3c155c7c54574c794af50c786c63dc77924bcc7733f8ec7581aaac74f6e12c7451d52c72557fcc6fa342cc660c4d6c605eb6dc5f6023ac5f236b8c463bb14c41c4a2fc3ef848ac3e39961c3cecc72c3a85e1ec364193ac360b222c346522ec3404222c2f3e102c29d9c4ec269577ec1c565cdc060a091bfdf6e4bbf5e8ac1bd9da15ebd47c05ebc34e820bb8a5aaabb6094a6bb5c03f7bb0cc330bab6ad22b9c41820b9653685b906c6e1b8287c85b7e1ad33b7d054ceb7c8f818b7c5596ab792a617b749d50ab69c3b95b693ed00b577a57e
  | 6, 15 => 0xff99db15fd03f230fc89bda6fb7093b6f914bcf6f80adb2cf7ccf98ff760f6a9f4785f25f1630055ec1879e4eb5fac7feb34bbdae98ce19ce95836c5e80451c6e4ec07f4e458c67ce1989ce6e112c699e0a810e3e0733226e054cacfde3480bcde0452eddd8b140bdcf7b9f8dcaf56b6dc240b61da94c404da383ba1d9e51144d96a2915d8879ee2d83c1955d78489b0d72af889d6d828a2d69b579cd5ef5dfbd56ff2f4d51a3e9fd43a869fd4332cf2d398fd13d33d2e2bd3039ce2d2f64747d28ab91cd228ce82d1adc1ced19c6925d11ef962d0a03cd3d0261881cf0466b0
  | 7, 0 => 0x122bc8a911c9fc591095a7d9108cbea2107ac0641038dfc110009c120fb8102d0f8db40e0f52f7e70ecd7e060e62c7b30e5b66e90de1f81f0db6ae630db3a33c0d7a66490d4e01930d359d660d31a8270cf973980c56f7340bacb27f0b8bbf6b0b5d6d290a6e47250a4a180909d69a71093db68008bba70d0879d88b081c4a2e0801277907f908f707540f0806fed3e006d9735906d33f7406533b140626d89105a02dba058c8cb80564122f05152b6504e60c590499b2c1046cf47e0451cc9a0402104d03edab490396e73d03490f6b0346c6ec02fbbdeb02cb099502c7e1c60218385101dd076b01c0cf2f0122554d00f26ece00f0843100e84b5e002f4827
  | 7, 1 => 0x241a19e723ca24ee23bebf2123b78f482385f93e22d42c9422ce1c66225227cd2232fccd21f40ce021da3c20216845b4212bd53220c3fe2c2075d0ad1f601c511eb180c41e586d1a1dbf2e791d26fbc01d0c61251c7f660e1c1160c61c0b1db81c02e4e51bb0c3a11b9b06e31b96e8611ae554351a93f4c61a28899f1a1b5c1a19e4b47719b15e681983ef5b19728323196939d21957081118bc18ae186b8f5c1862227317c2485d17a485a01780280516ed244d169ead13169873f5168319a4167ebc1d161ad833154a768514c25be7147be17a147387c81444561114352eb4141f8fdd140ddc3213b478a2131d3b5412a5f0cb1295c32812895f39126595bb
  | 7, 2 => 0x3e22f7d83de6e0fa3da2639c3d628f123d084ce73c394efb3c05e1c63bcc4b8e3bb392b23bb15d483b9517d93b8c25f93b5dde5d3b458d6a3a9cdd1a3a2919be3913ae5c3889bf72386dc67537f14df137b083fa375c328c36de1e223661bf2535e35c6635db23933595813635895b04356e0b5e34bd92e333ac4949339b920633513a60333c76583284d74d325683a631dfadd331c32ec331b30d7c313507a630f52efa30ecf62730c2219f2fcf65772dc35a212cc710002c9d909e2c5672462c4612372b5379482b42fd002ad82ba32ad2a9b429b5cb38292e66d9290f7cbd26f479f926c74c06264ce74e2564d1a62563fe1924f1d90e24c4815c244dff91
  | 7, 3 => 0x555e780a54d9f8a654bb116253cecfb753a5b30e538ed0be52bef5e2518ab04a51529dc4509cfade4fdd6dec4fb0e21d4f2308104e26b9014d37755d4d2f3c8a4d2885244cfebf194cd3f7294cccf8674c9baf514c8d80f44b8b4c2a4b550f714b36c4a049d837ae49c137dd48e4e5c048bd6fe848a30f48485c142b47e5621747a4f907479da6ee470ecdb24704685f46d9577146cd9c50469d1ebe4667b1cb461f18e845d1eda1452bb7f644efaef644aae8624433319843cfd02243c21acd42d860fb42a809fe4125de8a40fe68b240fd5c89409f8ab4408d4406407b06a44066f10e403d8a8a4027bccd400015073fd89f2f3f11611b3ef2c9303eca17bc
  | 7, 4 => 0x77d5519e77cffac577cbd18276d9479775a3370774e4160d740bdf8c72c2fd6271e3fb21717e297e711403f870f150466f1f7e7a6ef5db166ee55b736e13b8366d7b8cdc6bfb0bf96be2999a6afb3f026ad542766986998d67d73bec679e3ab8673423ef67108e526608c4136601c8f465870c2064da14d464bb1a686438425e63ff7f4762df65216271ccbe62615f4b61279f2a6107040460c081b7608a602b606aaea5603fd0125eec2d245ed2ab605e4f53365e4e7aea5db7a25f5d1b0d9e5d12d4cb5d017f515bf5441b5bcd8fcd5b8b47325b1760205ac80da45a0f56b1595bb8d458871ddb57c8fa58563d6c9d563a363755ffc22955fdc57d559741d6
  | 7, 5 => 0x9f439daf9ee8d9bc9de491ff9cee05e09c86972a9c26fc249c0a3ca09b5cbbda9b4c7f4299fd434d99cced099972845b993e76f19839f57d967edfc89668f5c09613053595feb81b956af0e495546bd09492ddb29242763791869cbe911bcb61902d5b0c8ed4acb68e82677f8e6f71098d8425078c97eb368c9260958c0b847c8b02f4388af19b8f8ae474e188c8f860881542e4878389bf872e5215872633628622955485a3bc0f853493fa84fccbd184689b4d84013fe783b31a7d824f20f6813e6f728128f3f38077f719804dee4d7dc3c7c37db3707d7c42909f7a9238007a6d1da779fc07f6795af5387945698778e9908978e4f5a278ba6f2e7838b077
  | 7, 6 => 0xd56ff2f4d533317ed51a3e9fd43a869fd11892cecedaf033ce16f6e3cd52d7cdcbd6d1cbcbcb9f73ca94fea2c9d81675c82a4e78c7abb727c68acfd0c66da089c58557c3c5825014c4cca2acc35ead5cc18ac36bc0a94172c09467eac060a091c026c9e4be769f18bb5f66ffbab4727aba427f45b9653685b9534e08b7f96484b7794bf6b749d50ab6270e0bb40748eeb37b151bb275c1e6b1838f47b14a7c74b0b62913b03b1c5fb0316723afd73875af0a244eae3841bcadf62d26adf473f8acd99b96ab7128a0ab5d1858ab2fae5aaabb0592aab832bfaa51426ea8fc3611a4e7f955a42a80b8a4234630a3ac4ce7a1d8aa70a0e18795a0c6aa12a022680c
  | 7, 7 => 0xff0a3806f9294428f80adb2cf7601a9af3b2e47feee8ad45ee9658e8eb7c0bb4eb406b8feaacf0ece8c274a3e78c552be5f2c308e149ac2bdf3cc41ede7c5035dccedae9dc95c869dc06615adb27b5cbd7fdd228d7ca020fd75bfcc7
  | 8, 0 => 0xe92497e1e5f2c308d43a869fc68acfd0c0a94172b749d50ab40748eeb03b1c5fa7eb8b52a4234630a0e1879577cbd18269904ec95d017f5146d9577144efaef63ef2c9303e51fe3b3d084ce73ba45360358f846f29b5cb38242a74e01957081117a485a0167ebc1d154a7685
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccff000000ff000000cccccc00cccccc00a0a0a0a0a0a0a0a0ff000000f0000000f0f0f0f000000000cc00cc00cc00cc00aaaaaaaaaaaaaaaa
  | 0, 1 => 0xf0f0f0fffffffffccc0ccc0cc00cc00f0000000f00000005555555555555555f0f00000f0f00000aa88aa88aa88aa88ff00ff00ff00ff00ecec0000a0a00000
  | 0, 2 => 0x33ff33ff33ff33ffa0a00000a0a000000fffffff0fffffff00ffffff00ffffffffffffff00000000f0f0f0f0f0f0f0f0ee000000aa000000aa00aa00aa00aa00
  | 0, 3 => 0xffff0000ffff0000a000a000a000a000fc00cc00fc00cc00c0c00000c0c00000ff00cc00ff00cc00cccc0000cccc0000fcf0fcf000000000a0000000a0000000
  | 0, 4 => 0xcc88cc88cc88cc88aa00aa0088008800f000f000f000f000ccc0ccc0ccc0ccc000000000ffffffffaaaa0000aaaa0000fff0f0f000000000ffcc0000ffcc0000
  | 0, 5 => 0xf0c00000f0c00000ffff000000000000f0f0f0f0c0c00000ff0f0f0fff0f0f0fffff0000f0f00000fffff0f000000000a0a0a0a0a0a000000f0f0f0ff0f0f0f0
  | 0, 6 => 0xffff0000c0c00000330033003300330000ff00ff00ff00ffeeeeeeeeaaaaaaaaffffffffcccccccceeee0000aaaa0000cccccccc00000000f0f0f0f0c000c000
  | 0, 7 => 0xffff0f0fffff0f0f5500550055005500cccc3333cccc3333c3c3c3c3c3c3c3c30f0f0f0f0f0f0f0ff0f0f0f0f0f00000aaaaaaaaa0a00000a0aaa0aaa0aaa0aa
  | 0, 8 => 0xa8a88888a8a88888f3f30000f3f30000fcfcf0f000000000ececececa0a0a0a033333333333333330000ffff0000ffffff000f00ff000f00a888a888a888a888
  | 0, 9 => 0xaaffaaffaaffaafff0ff0000f0ff0000a0a0f0f0a0a0f0f0ffff0000cccc0000a0a0a0a0a000a000fcf0fcf0fcf0fcf0aaaaaaaa88008800aaa0a0a0aaa0a0a0
  | 0, 10 => 0xf0fffff0f0fffffcccccccccc00cc00aaaaaaaaaaaa0000aa000000aa000000aaaaffffaaaaffffff0000ffff0000ffaa00ff00aa00ff00aaffffffaaffffff
  | 0, 11 => 0xcccccccc88888888eeaa0000aaaa0000f0f0f0f0f0000000a2a2a2a2a2a2a2a2ffffffff0f0f0f0fff00ff0000000000f0f0f0f0f000f000ffff0000f0000000
  | 0, 12 => 0xaaaaaaaaa0a0a0a0aaaa8888aaaa8888a0ffa0ffa0ffa0ff0000ffffffff0000ccffccffccffccffccc0cc00ccc0cc00eeaaeeaaaaaaaaaaee00ee00ee00ee00
  | 0, 13 => 0xaaaaa0a0aaaaa0a0aaaa8800aaaa8800a0a0ffffa0a0ffff33333333cccccccccc33cc33cc33cc33e0e0e0e0a0a0a0a0f0f0f0f0a0a0a0a0eeee0000eeee0000
  | 0, 14 => 0xffffffffcc00cc00cc00cc0000000000ff000000aa00000055550000555500000f0ff0f00f0ff0f000000000f0f0f0f05500000055000000ff000000ffff0000
  | 0, 15 => 0xa0f0a0f0a0f0a0f0c0c0c0c0c0c0c0c0fffff0f0fffff0f0aaa0aaa0aa00aa00ff00ff00cc00cc00a8a8a8a8a8a8a8a800f0f0f000f0f0f0f0f00000c0c00000
  | 1, 0 => 0xfc00fc00fc00fc00fff0fff0ff00ff00f000f00000000000aa88aa8888888888afafffffafafffffafaf0f0fafaf0f0ffff00000fff0000000ff00ffff00ff00
  | 1, 1 => 0xeaea0000aaaa00000f0f0f0f0f0fffffa8a8a8a8a0a0a0a0ee000000ee000000fff00000f0f00000aaa0aaa0aaa0aaa0333333ff333333ffaf0faf0faf0faf0f
  | 1, 2 => 0xaaaaaaaa88888888ffccffccffccffccfff00000ff000000fcfcfcfc00000000cc000000cc0000001111ffff5555fffff0f0f0f0c0c0c0c00000f0f00000f0f0
  | 1, 3 => 0xc000c000c000c000aaaaa0a0a0a0a0a00ff00ff00ff00ff0afafafafafafafafaa880000aa880000ffffffffff000000ff00000000000000aa80aa80aa80aa80
  | 1, 4 => 0xfcfc0000f0f000000fff0fff0fff0fffffff00ffffff00fff0f00000f0000000ffffcc00ffffcc00a0a0aaaaa0a0aaaa3333ffff3333fffffff0f0f0fff0f0f0
  | 1, 5 => 0xffff0000ff000000ff00ff00f000f000f0f0000000000000aaaaaa00aaaaaa00aa00aa00aaaaaaaa0033ffff0033fffffcfc0000cccc0000f00ff00ff00ff00f
  | 1, 6 => 0xf0f0f0f0f0f0000fffff0f0ffff0000fff0fff0fff0fff0fff0fff000000000fffffffff0f0f0f0cccccccc33333333ffffffffffff0000f0a00000f0a00000
  | 1, 7 => 0xffffff00ffffff00ff00ffffff00ffffaaaaa0a0aaaa00000000ffff0000cccc00cc00cc00cc00ccfffffffff0f000000000ffcc0000ffccfa000000fa000000
  | 1, 8 => 0xffffffffaaaaaaaaeeeeeeee00000000ffffffffcccc0000a8a8a8a888888888fcfcfcfcfcfcfcfc0f0f00000f0f0000aaaaaaaaaa00aa00f0f0f0f0f0f0ffff
  | 1, 9 => 0xffff00ccffff00cc0000ff000000ff00e0e00000e0e00000af00af00af00af00cccccc88cccccc88ffff0000ffcc0000f0c0f0c0f0c0f0c0f0fff0ff00000000
  | 1, 10 => 0xff00ff00fcfc0000fcfc0000aaaaafafaaaaafafffccccccffccccccf0f0f0f0f0c0f0c0fafa0000aaaa0000ffff000fffff000f5050505050505050
  | 1, 11 => 0xaaff0000aaff0000aaaaaaaaafafafaffc000000fc000000ffff0033ffff0033ffaa0000ffaa0000fffc0000fffc0000ffffccccffffccccff00ff00ffffffff
  | 1, 12 => 0xcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0303ffff0303ffff00ff00fffffffffffcfcfcfcccccccccf0fff0fff0fff0ff00f000f000f000f0ffffffff0f0f0000
  | 1, 13 => 0xffff00ffffff0000aaaa00aaaaaa00aaaaeeaaeeaaeeaaeeeaeaeaeaaaaaaaaaf3f3f3f3f3f3f3f3ffccff00ffccff00ffff3333ffff3333f3f3f3f300000000
  | 1, 14 => 0xffccffcccccccccca0a0a0a080808080ff00ff00ee00ee003330333033303330afafafafaaaaaaaa0000ffff5555fffffafafafa00000000000fffff000fffff
  | 1, 15 => 0xccccccffccccccff3333333333003300fafa0000fafa0000aaaa0000a0a00000f0f0fffff0f0ffff00000000fafafafa5555444455554444ff00ee00ff00ee00
  | 2, 0 => 0xffff00000000e0e0e0e0e0e0e0e0aaa00000aaa00000ffffffffff00ff00f0f0f0f0f0f0f0003f3f3f3f3f3f3f3ffafafafafafafafa0505ffff0505ffff
  | 2, 1 => 0x3030303fffffffff0f0f0f0f0a0f0a05050000050500000f0f000f0f0f000f0aaff00ffaaff00ffccc8ccc8ccc8ccc8f0f0f000f0f0f000cc0ccc0ccc0ccc0c
  | 2, 2 => 0xffff0c0cffff0c0c0000ffff0000aaaa5555555555005500afaaafaaafaaafaacc00cccccc00cccc0000ffaa0000ffaaff33ff33ff33ff333377337733773377
  | 2, 3 => 0xffff0000fafa0000cc00cc00ccccccccf0f00000ffff0000ffccffccff00ff00aa008800aa008800ccffccffccccccccaaaaeeeeaaaaeeeefc00fc00cc00cc00
  | 2, 4 => 0xffff00f0ffff00f0ffffffff0000ffffcccfcccfcccfcccffffffff000000000f0f0f0f0f0fff0fffffffffff000f000eeeeccccaaaa0000abababababababab
  | 2, 5 => 0xaaffaaffaaaaaaaafff0fff0f0f0f0f0f0f0a0a0f0f0a0a0ffffffff0f000f0000000f0ffffffffffcfcf0f0fcfcf0f05544554455445544ffff0f00ffff0f00
  | 2, 6 => 0xccccccccccffccffafafaaaaafafaaaafcf00000fcf000000f0f0f0f3f3f3f3ff0f0f0f0f3f3f3f35555550055555500f0f0f0f0ffffffffeeeeeeeeeeeeeeee
  | 2, 7 => 0xaaffaaaaaaffaaaaffff1111ffff1111eeaaeeaaeeaaeeaa000000ff000000fffffff0f0f0f0f0f00303030303030303a8a80000a8a80000ffffaaaaffffaaaa
  | 2, 8 => 0xff11ff11ff11ff11ff00ff00ff00cc00ffff0000cc000000ffff0303ffff0303000000000f0f0f0feeeeaaaaaaaaaaaaffff0000ffaa0000ffff0000aaaa0000
  | 2, 9 => 0xfaaa0000faaa00000f0f0f0f0a0a0a0a0000fff00000fff05555555544444444aaaaffaaaaaaffaaaaaaaaaaaaaaffffccfcccfcccfcccfcc0c0c0c000000000
  | 2, 10 => 0xffff0fffffff0fff0f0f0f0f0c0c0c0cff00ff00ff000000aaaafafaaaaafafa3333000033330000333f333f333f333fffaaaaaaffaaaaaaaaafaaafaaafaaaf
  | 2, 11 => 0xf0a0f0a0f0a0f0a0afffafffafffafffff330000ff3300000f0f0f0f0fff0fff0f0f0f0f5f5f5f5f50005000500050000000fcfc0000fcfc000f000f000f000f
  | 2, 12 => 0xcccccccc0f000f000f000f00ccccccccccc0ccc0ffff0000ffff3333fffffcfc00000000000000000000ffffffccffcc0000000000000000fffff0f0
  | 2, 13 => 0xaeaeaeaeaeaeaeaea8a0a8a0a8a0a8a0ffffffff05050505aaaa000088880000aaaa0000aaaaaaaaffff0055ffff0055aaaaaaaabbbbbbbbccccccccffffffff
  | 2, 14 => 0xfc00fc00fc00fccccc000000000000cccccccccc88cc88ffff0000eeee00000000f0000000f000fffa0000fffa0000fcfcccccfcfcccccaa22aa22aa22aa22
  | 2, 15 => 0x333333331111111155555555aa00aaaaaa00aaaa0000ffffffffffff0000ffff3333ffff555055505550555033333333ffffffffeaea0000eaea0000
  | 3, 0 => 0xfafafafaaaaaaaaafffffffffafafafa3333333300000000fffff000fffff000ff00f000ff00f000faaafaaafaaafaaa0000000055555555ffffffff33333333
  | 3, 1 => 0x30303030303030300000000000ff00ffc8c8c8c8c8c8c8c800000000ffff00000505050505050505fefefefefefefefeccccccccc0c0c0c0fafaaaaafafaaaaa
  | 3, 2 => 0xffaaffaaaaaaaaaaffffffff00ff00ff00ff00ff00000000ffffc0c0ffffc0c0ccccffffccccfffffffffafafffffafafff0ff00fff0ff00ffffff00ff00ff00
  | 3, 3 => 0xff000000ff0000aaaaaaaaffffffffcccccccccccc0000ffff0000ffffffff0f0f0f0f00000000ffaaffaaffaaffaaffffffffffffff0000000f0f00000f0f
  | 3, 4 => 0xffffaaaaaaaaaaaafffffffffff0fff0ffffffffffffcccc0000333300003333ffffffffffffaaaaffffffffeeeeeeeeffffff0000000000fffafffafffafffa
  | 3, 5 => 0x555500005555fffffffffffff0f0fffffff0fffffff0fffffffffcfcfcfcfa00fa00fa00fa00ffffccccffff0000cccc8888cccc8888bbbbbbbbbbbbbbbb
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc8340200401034021840102c2017401034021640100400154010040814406804000f40103402004098482201405804200f4030081c04401034020c40102c020a40480810074030080a0440180802004
  | 4, 0, 1 => 0x103402224108340200401034021e410008020440f8043c0f40e808380040d808340440103402104
  | 5, 0, 0 => 0x306424010028cc1212190c54261f1800420a1f0900820175048085e070028b8122d038014262c0900400a2b048080e105150182401002824040b038a5426060903800a1f0481c0028504808162700284c3e120089943e021289000a1f0900414235
  | 5, 0, 1 => 0x304804000ba84c3e12009014263f0084076a1303048023e509824243d00284c3e091e001426060080076a2e048e8020050480816071ca87c1202038e143e021280444a37048080e0050480816001b28081607110d543e1b0101c08a090102c68075
  | 5, 0, 2 => 0xf824040725a84c940b00841426060900492a13030480248504808160723a8248c0203801456090101c08a090581c2c0f50480c04070028248a0b0380143e09011100ea2b04808004350981824100ba84c24100b909426410080076a13030c002005
  | 5, 0, 3 => 0x99482407002824040b0610d4261f09004a2a1309004a0145048081607052824040b120014040b0393c6aa09270080e00509818040102282424021901d40c120100420a1309004001450f81c080f1aa824040726909424020084084a4c048080e045
  | 5, 0, 4 => 0xf968b201002960120203801412070015c1ea090102cac00503048020011a84c0c120284145c091d01caaa130f804a83b50981824040ba818240202801454090581c00a09030080843504808160729a84c561200841412020210c84a09010340e0c5
  | 5, 0, 5 => 0xf82404630228242407001914040b318006aa1303048c400509824243221a818240200811426060918402a130f848c05f500008160108204c12122f00545c092e81c00a1f0300802045099281a0100287c12022e10d412020580444a5b0f804203b5
  | 5, 0, 6 => 0x9818240137287c1202039b5412060101ccea1f04848006c50987c246b00287c12023501d42609349a00ea13030480a04509818240127a824040733909412020598800a020580400355098480e510a284c0c120099945c091d01c18a1f0101cca355
  | 5, 0, 7 => 0x3b87c247608287c0401080ed426060005c76a133a848020050480816073a287c24012a08d40c1201004a8a130481c007350f8480210392800040d008010260609004e2a130484810075048080e162ba9c024010008d454090581c2ca090102c0e6f5
  | 5, 0, 8 => 0x981802101da80816250080142601080ec84a1310048020c50f8080e7f1aa9dc0c123b00143e02009f820a133e82c02105158240407112824040b039f143e7b0101c08a1303048027a50984802003ca82404780380142609090440ea06090081c005
  | 5, 0, 9 => 0xfa190a0702284c3e1200a11412020581d06a1303014003b509824160741287c24100b88d412020381028a090681c000f540824040702282416002183d412020681c00a1f0901c00805150240e002ba87c1202038e5426091901c76a5a0102c02005
  | 5, 0, 10 => 0xf8084a0106284c248c008014040b038306aa8b048080e0050981802041da84c0c1200a29426060900112a130f848028850984802100a284c120b03935424020080028a090101c0015509818d20100287d0e020381142606090882ea2b0101c00355
  | 5, 0, 11 => 0x9818240511287c0404218d545c091d01c52a1f3da446200503048021011a8240407022414120203840aea02058340200509824248f03a8b8120700239412020681c2ca090102c2c435030080e041aa87c120203a3545c091d01c00a2a0482c0e6f5
  | 5, 0, 12 => 0x981824014ba824040d0386140c020380408a1316004003b5098480210482a58040b0080140c120280046a1303004a83b509818b201002a5412020381143e940900420a1f04808081750480816071f284c361249801426090901d24a130304802555
  | 5, 0, 13 => 0xf8240405022824040b008314261f038013aa1f0101cce35515824040733a86c040b03801426060900538a06090040823509880240100284c401200a6d534990900400a1303174020050480800432ba84c3e1200a6143e024280408a2b0480802005
  | 5, 0, 14 => 0xf8240e0407a84d46124984143e25008001ea1f048080ea250986c240050a84c240b0805d43e021280400a09010340e10509804003b0a28240c0200811426a00680400a13031293e005048080e1c0b284c240d0085941202039b484a1f048080e9e5
  | 5, 0, 15 => 0xf8080200532824040b039e945c091d01c20aa5048080e04503008160100287c12020099d426120088828a09010340e0450f824040e022824040d0010d404250680400a09012900e0051f824040702287c04071c0d5426020680400a060080076235
  | 5, 1, 0 => 0x17024740021a8255202038114261f5401c00a4e0101c0035504a9c040700284c0c120605d412020580400a13100480017503048022211a87cb4592b001426410900400a12010340200504808166300287c040d00801426060900400a130d84834105
  | 5, 1, 1 => 0xf8084a0108284c3a120e00143eae0100400a09012b40e1650f82404073fa84c0c1202831412020581d58a130f84802ab509848020055284c0c910080143e191280400a21048340e005048081a070f2824040b0399d4261f090282ea1f0480848045
  | 5, 1, 2 => 0xf82424b200284c12121901d45c091d01c44a135784802105588b82401082824040b0005d412025801c00a134c848022250981824000ba84c1a01000ed55e090101c08a090101d4442501094020021284c361a000ed43e5a1800400a09010340e225
  | 5, 1, 3 => 0x261f349800ea1f5a0944800509848020c0a287c0425008795661f0100420a0205a1402005
  | 6, 0, 0 => 0x987c24001b0d583eb40481c003b60987c1207002dd826090102c020060987c1212039358263f0901c003565b07c12020381196609030080e0060004c0c12009514261d0902c0e0060987c2434038d58261f5a8940e0460f82522070008d966090101c004260fa18042503801826090901c18146
  | 6, 0, 1 => 0x2d8fc1207000ed826be0900400426098481a07000d583e09090080ebd60f82402001d88d826090901c00bc60987c2407082ed9741f048080e006098242407002e582620048480e226098481600218d5826120581c021060987c1212039c5800130f804203b509819321200801826095c0480e006
  | 6, 0, 2 => 0x987cc6001d8d59661f04808004360f8480407060d583e09090080ec460987cb4120081182609619f800426098fc120700309826090901d824260987c242500811826a50901c0035609abc121203b0583e94438480e0060987c12c003801826120581c0835609a8c12120d001826bf030480e0c6
  | 6, 0, 3 => 0x5987c1202038118261f048480ecc61002424070008d8261f048499600609b281212038018541f048480e6f60987c24c900801826090330cfc0060987c0c12008018261f4881c003560987c125903831826090902c00176098240c1203b0583e09640480e0066387c12126301d98a2e048480e006
  | 6, 0, 4 => 0x987c24014f8418261f048480ed560481824070608d8541f048480e1060987c121212089826d403048020060987c12d30380182609690480e00609b441212038018264c04a440e0060987c1207680ed81212038308423609b3c2407000d5812120101c00ce60982424cd0380182609091a002006
  | 6, 0, 5 => 0x9b70121203801826096b0480e1060987d2c120005d83e21048480e0060f8242407001c99b609090080e00609b68121203801826d904848340460004c0c01000ed4261f00800763560fb6024070035d8261f0901c2c35609a8c121249801812d6090080e0060982424070833996a090102c0e006
  | 6, 0, 6 => 0x987c1212318018261f04b0cfc0460987c24076f8d58661f04848622260f82424070508d83e0909090002360f8480e4f1a88d8261f048480ede60f824040b00801826a5048480e4f609825ba12038018b61f048480e2260986c24070d001826060901c00bb60fa581202038118261f0484982436
  | 6, 0, 7 => 0x15024240700109826060901c183567007c1212038018261f04848ac2260f8242402038f9812120102c020060987c2401000d982612038306a4260484804072990998e130f848c00760987c12590392d83e094a0480e0c6098802407000d583e0909030862360f8240407000ed8261f0481cde3b6
  | 6, 0, 8 => 0x98b012120380183e09740480e0060981824014f8018261f04b9c00e66098242407003958261f0900400e4609a8c0c1203801826120681c02006150240c120380183e0971808fc006098241607110ed82612341800e00609824240b008418261f7101c00e160f8240e00078ed83e090901ca6236
  | 6, 0, 9 => 0x98242432038c58261f0901c14356588b81207000ed8267d0482c0e00609a180c120380183e9609008020060f82424560008d8260609034020060987d6a25038798261f75048020060987c12073a0ed8261f048480200609824240706241826e904848444360987c122d03801826090901c38226
  | 6, 0, 10 => 0x987c123a00801826af0481c003b6098242407003c1826ef0901c003561507c12120010d93413030480200609a94121203bb983e09010940e2260f82424011108d8261f048480eed60482c0e001d88d8261f09030863560982424074988983e090101cfc0060987c12127601d83e09758080e006
  | 6, 0, 11 => 0xf8258602038118261f0918c44356098240c07000ed8261f7a8480e0061f8240407000ed8541f048480e0460004c2401000514261f0484800f462d87c2407000d58261f0481de63b6098242407003c98261f0901ca63560fbc42407000d583e09039f8000f6098240e001d909826090900086ce6
  | 6, 0, 12 => 0x5984c0c12008018263f0481c203b60f8242407003e98261f048480ef96098240c12038f98261f7c0480e0060987dee1200801826096b048004360007c24010808d4261f09094021e61987c2431000d5826090901c08ce60987c129103bd98261f04848181760f82404070d011826090901c7c426
  | 6, 0, 13 => 0x987c1212003f98263f048480200604bc5fa1203801826a504848c6006098248207000ed8261f0484868016098ac121203bf18262b048080e0060987c2456000d5826db04848004360f825f60203801826096b0480e0460f8240407003998664c048486200643024040b03801826090d84834006
  | 6, 0, 14 => 0x9824245321909826090901c010060987cb401000ed826060901c020c60987c1200218ed826a0030480200609afc0c12028018261f04849fe0060987c24010805d8261f12804003b65d0b81212038018001303048022250987c2401110d583e12318006a2360982c0e001d8d58261f3d8480e006
  | 6, 0, 15 => 0xf8242402008318261f04c0c0e0060982586d63f0018260903800ae90609a9412120080182612302300e00609824240b0081183ee20101c003560fad02407000d58260909034020060987c12c3004098002a0482c0e0050987c12121f10d8261f0d8480e10604c04040b03801826960304802006
  | 6, 1, 0 => 0xf8240509038018261f04c20003b60982424071141d83e09014180e0060987c241a0084182681048480f0560987d86120084183e090901c440f609b64121a000ed82609030480e4860987c1291008018261f0901c020a68207cb4122b001826090901c346660001824010008d43e12008006a236
  | 6, 1, 1 => 0xf82424070043d8261f0901da03560987c130e038018261b0901c0042609824240b03c358260609004001760982424070005182681048480e006048480407081098261f4b048020460987c1207608ed82609094300e0060f82424073788d8261f048480f0b609824240b038018261f0484a14006
  | 6, 1, 2 => 0x9824240700449826090901ca01460987e22120810d83e0903a707623609824240b138018261f09005261060484816071108d8267d0482c0e1660987c2402008418263f04800863b60f8ac1202038018261f09094480060986c0c12038018261f0484801106588b8121203889826090101c08426
  | 6, 1, 3 => 0x987c24013b04183e090900820436098240c1200831826060906802006098198612008018262b048480e1060987c2463278d58261f0481e283b6098242401061098261f5a8940e226098242513001098261f048480a0c609abc12120388985609090080e0060f82424073a08d8263f0481c083b6
  | 6, 1, 4 => 0x48081607188018261f0d8480e04626024240203801826090902c680760987c123a03955826090901c011660f825c6020381182609090bc0e0060987c1259038018261f04808084360987cf691038018261f048480f1560987c36120010d8263f0482c0e0060f8480407000d58261f0901cde356
  | 6, 1, 5 => 0x987c2401278d58261f048480f1960993012120384182637048480e0060987c0e9c1d8d5826090902c003660481824070008d83e021281c02006098481607110d583f18090080e0060987c0e0c1d8d583eb51281c002360987cb4122b00183e12038001e356048480e002108d82717048480e006
  | 6, 1, 6 => 0xf824040b038318271103048004362d87c1207080ed83e092d1640e00609824240b038e597e090102c0e006098240e001db39812fd090080e0060f8240407003098260609005260060987c361203c6d8261f2d048022260987c1212008298541f0481c003b6098182402008018261f0484a34006
  | 6, 1, 7 => 0x902c0e001a88d8b61f04848020060f82424020393d83e09030080e0460987c125d038018261f03048001760987e3812008018121201000864260987c12120094d83e09788480200609825ac07000ed83e090101c084260f8242402039999661f048080e22609b6436120d0018001f0480802045
  | 6, 1, 8 => 0x9c7c12120380183e0909478002360982424102190983e09038001e7260f825281203801812120101c084260484a3a070008d83e5a09004002360f82424002188d826db0481c003b609825220b038018260609004ec0060f8484a010008d800090102c0e1050481824020010d826090901c44a16
  | 6, 1, 9 => 0x528480407000d58261f0484a420766c824241a0008d8b6090301c003b609a80120b038018261f0484888076098242407002418b6090380076426098241601000ed8261f04b0cfc226098240e531d9098267d0481c005760987c121203a718261f048480f206098182407000d5826090304820436
  | 6, 1, 10 => 0xf825867e0008d82609030480e66609824240b0391d8261f04c8c0e0069107c12020380183e090901d82236098248c12038018261f09000863565d02424ad0380183e0971848620060987c123a03831826090901ccc4260fad012120080183e090900808436598ac1202038018262b048480e046
  | 6, 1, 11 => 0x1987cf6121880183e09090080e7a69302424070041d8261f048486407604b482402038018261f03048021060987c12129280182609030480e4f60987d2c01000ed8264c04848004360f824042500801a481f048480e006821680c12038018261f04848488a609824240727909812020581c00356
  | 6, 1, 12 => 0x9826540b03801826120581c9e3560987c129103a5d8261f04848cc436098249c12038018261f04848183660987c121203ca582728048480e006049c024070008d8263f048480e0c609c9c2407000d58b61f0481c083b609825fa120010d82695048480e006098242407269098261f0484800176
  | 6, 1, 13 => 0x481824020395183f2e048080e00600024040b03811426090901c44ce60987c2407608d58268104848480060f824052d038018261f048489e4369607c12120380183e090901c012b60f8242407081c98541f048480e22600024040d03801426090902c0e0a60480816070015d826090902c48006
  | 6, 1, 14 => 0xf82424075588d826060900400426098240c120210d826090902c0e53604bc4240b038018261f04848c61066384c12123401d8120205cc00e0060987c121203cbd8261f030480a0060982424042190983e090901ca823609818240700801a081f2d0480e04609824240d038318261f619f800356
  | 6, 1, 15 => 0x987c133103811826090901c00796098b80c120080181212038019c2360f8242402008018261f04848026f609b6412120d199866090902c620060987c129103831962090102c0e0060987c3607000ed8261f09214020060f8480e0c1a88d8b6090902c0e0060484804070d08983e090101c203b6
  | 6, 2, 0 => 0x9824240b0088982658048480e0060987c1207004d183e0909009d8076048480e00211c983e0909004000f609a942400218d5a081f2d0480ec163e824040b038018261f04ccc0e00604b5824070008d90c06090080e006099f4120b039bd8261f048480f32609824240b2b00182609030480e7a6
  | 6, 2, 1 => 0x98801212038318541f0901c003560987c121203cd99622e04848020060004c240b00841426090581c000f6048180407000ed968090902c0e0060987c0c1200811812020380076426098242463001098261f0484802746099f4120b038418261f04805383b6108240c1203801826099a84802006
  | 6, 2, 2 => 0x9825ac1203ce583e12011800e00609ce00c12008018261f5a89402006098242401001098261f04928fc0060f82404014f8018261f0484a6e0060f8242400219c98261f048480a00604968040b0380183e090901c7c2360480816250380183e094881c62006098480e001ab39826090384076426
  | 6, 2, 3 => 0x481804073f00183e090101c083b60f824240203a298261f04848480c6000b8123a038014261f04848c60461987c121218a5d8263f0481c443b60987cf612038418261f049f8013a6048080e7e001098ee130304802006098240c122a10d826db0901c00356098240c120080183e090901c08726
  | 6, 2, 4 => 0x1987c1212188318b61f048480e9c60987c3612038898261f048480e6d60987c12123501d8b61f048480e0c60987c1207410ed826090901cce426099301207000ed826060901c013c66c87c1202038118261f038007635609cec120b038018260909068444360987c1210218ed8261f0901cca356
  | 6, 2, 5 => 0xf82404073f0118261f0481ccc3b604848040700051826090901c2c576099ec2407001098261f0304802546408242402038018267d0482c0e04609cf812120380182609031a40e00609824240b039bd83e09758080043609824240729a4182606094f402006099f4120b0010d826093481c00426
  | 6, 2, 6 => 0x48e8040b0380183e09090080e55609824240b039d18261f5a8940e8a6098240e041d909826090901d144260982416074e0ed8261f048480e8860f82404070208d826090901c201460f86c24070008d82681048480e1060987c1207278ed826090010c764260484816070003d82606091800e006
  | 6, 2, 7 => 0x987c24600010d826d90f8480210609d0012120010d8261f0901e7e3560987c12120394197e06090080e0060987c2463002ed83e86092140e0065987c12020399d8263f03800763560987c12690010d812120101c4442609824040b038598261f09004203b6098240c07020ed82609030480e8a6
  | 6, 2, 8 => 0x987c12124510d8261f0481c008e60987c2463060d5826b5058940e0060f8480407080d58261f3d8480e0463b87cb4120380183e87090080e0060f824b202038018261f048e80e0061702424020388983e09010940e0c609824248c0380182609091e00e0060f82424010608d826090901d58426
  | 6, 2, 9 => 0x98fc1212038018001310048020050481824070808d83e090101c014360987c12121a01d8261f09004fc1060987c1212a101d8261f0481d983b60987c0c01000ed826b5408940e0065b024040b038018261f438480e1060987c0407020d582741048480e0060987c1259038418261f04810863b6
  | 6, 2, 10 => 0x982424010033982681048480043609824240d038018541f048480200609930121203889856090901c00236098481625008018261f048481c0060004c0c12008314261f0900418356098240c12039558261f0901c2017609af82407003398261f090042023609d1012120380183e09090080e976
  | 6, 2, 11 => 0x4c3e120082942606438480e0060f824240203a71826090301ca83b6098240c5903801826096b048020060f824321200801826090901c081460f82528120384183e0909040862360987e8c1203801826092c81c0042609abc12590380182402038006a42609824240021851827450484802006
  | 6, 2, 12 => 0x981824010008d826090902c0e8360987c2549000d5826bf03048004360982404070015d826090908886426098240e1a110ed9c01f0481c003b60f825c612a4001826090901e3242609b3c1212038018261fa38480e0060987c12122a90d8262a0482c0e006098182407080d5812120102c0e166
  | 6, 2, 13 => 0x987c24010005183e120101c08356588b81212038318261f04848023e60987d0e120010d8261f04964004360987c121203d2d82609030480e9760987c121203d2982609489e00e006098b812121110d8661f048080e0460f8480407008418262b0901c00356098b01207000ed826090901d2e426
  | 6, 2, 14 => 0x987d6a2503831812060901c082360987c120700539826090901c014d609abc12120383182620048480e0060987c121203d318120609000862364d0253212038018261f048480edf609824240700055812120581c182360f82424072788d812940901c004260484800432108d8261f0904086356
  | 6, 2, 15 => 0x987c2407278d58261f3001c003b60987c121203d41826120010c6a4260007c0425008014261f61a1cfc00609a2c121203801827400481c003b60987c125903b0582609a78480e0060987c2407330d582609548480e0060987c0c120088982609030480e9c60987c12124b90d8261f0484820176
  | 6, 3, 0 => 0x98242407aa241812120101c0057609824240b0b10d826060901c083560f8242407111c9826e9048480153604b0c040b0380183e0609004002360987c121200549854090902c0e0060987cb4120083183e094a0480e04609d440c1200801826060901c021060987c121212001826120581c18356
  | 6, 3, 1 => 0x484804ad038898261f0d8480200609d5c1212038018661f04848620060f824240200841826a0048340e0060007c12070203d4261205834020060987c120700559826092ca900e0060987c12120394d8261faa848020060982424000b9098261f0481d143b609824240d038599661f048080e0c6
  | 6, 3, 2 => 0x99f4120b038898275d048480e006098240e001d8518261f0901ddc35609824240b038f98261f0481c015c609a041207000ed8661303048020060987c12c33f0318261f0481c015b60987c121203d6983e090918c0023609824040b038418261f0901086356098242407005658261f1281c01586
  | 6, 3, 3 => 0x9afc0c07000ed826a50901c9e3560981824010010d83eb5048080e0461987c12121a0c58260903888764260f8480e001a9c983e09010940e0060f82424010008d81212011a00e0060f82424070058183e090157c0e0060987c121203d7983e09710080e006048480401001098261f0484808176
  | 6, 3, 4 => 0x987c1222218ed83e090901cce2360987cf612038898260909000865760987c0e101d8d5ac61f048480e006098ac1212008018261f4381c003b6170242407005898262e0481c443b609824240d03861826060901ca83560987ec2120080183e091281c000f60987c2463000d5826090304802106
  | 6, 3, 5 => 0x987c1212b280182607000ec6a4260f8266207001c983e090010c7623609a942407770d58262b048480e6762d87c1201000ed83e7b0901c002360986c240b0380182764048480e00604848040b03841a80090901c0023609824040b0010d8261f0481d2e3b604a51ac1203801800130304802005
  | 6, 3, 6 => 0x588b812120380183e090901d5823609d002407000d58261f0918c020060f82425680059d83e090101c016660982424070e059812060102c0e00609824240736909826090901c4414609a04121203889826090902c020c68207cb41200801800090102c020050987c2407338d581202128340e006
  | 6, 3, 7 => 0x98242427001098263f0481c183b604848040b0010d8263f048480e1060987c121203da58261f049640e2260f8242402000d983e09010340e0060f8480407110d58261f5a8940e0060f824040700299826090901c0042609abc1212038018261f0010c763560484816070008d83e86048080e046
  | 6, 3, 8 => 0x9930121203db18261f4c84802006098242434039098b6090581c003b65987c12020380183eb4048484800609a941212038418260603804003b60f8252202038018261203800283560f8242407b588d8276a048480e0060987c12120010d8261f04848027a609824240d03841812060901c44236
  | 6, 3, 9 => 0x987c2422218d582609032440e00609826620b038018261f094680035609b641212498018263f0484800436030480e001a88d8261f04848684360987c12c33f001826060901c00ce609ad44a0d038018260903048003660f8248a120380183e0901004003b60982424320380183e090908886236
  | 6, 3, 10 => 0xf824240203829826090901e9642609930121203a5d826e9048480e2265f87c1202038118261f5a81c00a660987c121203c5182609090d0640760f8b8123a03801826090903400436098242407002a983e0901004fc0060987c24071c0d583e090101c620460987d0c2503801ada1f048480e006
  | 6, 3, 11 => 0x1987c121218841826090901c0173609930121203831826060901c022260f82424000b88d82772048480e00609826e2120d0018261f048484810663824040b0380183e940901c003560987c1212b810d826068084802006098240c01000ed8261f0481ede3b609a9412120010d8261f04848036e6
  | 6, 3, 12 => 0x9824240b00801826090901ca64260987c1207000ed8001303048001750987c121200ab1800090101c08425098240c1203829826bf0f848021066c824040b038018261f5a8944800609824242400109826120393c6a4260f824240200889812020581c003b609824240b3180183e0909008ac006
  | 6, 3, 13 => 0x9824240d0387983e094a0480e7a6098242578038018260903048022260f825e2120010d8260903048ac0060987c2407005dd826090901eec2260987c1212ba801812020581cfc0060987c12300380182774048480e006099382407000d586609090c400426098254e120380183eb4048480e106
  | 6, 3, 14 => 0x98fc121203889826090901ce8426098242407be90982609092b40e1660f82404c90380183e09010940e0460987c121289801826090902c0eac609a04121203a29962090901c017c6098242407005ed8261f048480f7a6048084a07001098001304848640750987c0e221d8d58661f0484801796
  | 6, 3, 15 => 0x9a0412120383183e09090c4017f60987c121203df9826d904848341060f825e207000ed8264c048480e00609824240d03889826b51281c00426
  | 7, 0, 0 => 0x987c13830901c00eb1098240c1203801e08130f824240702387c125a090080e0070987c1212039d800e130f827041203801c3e09090084a07003ac426090901c00427098240c129801c00e130f824240700605e08130f824240021b84c3e090901c000f70982425300380084e00098240c12038118261f048480e041abe00261f0484800437
  | 7, 0, 1 => 0x987c12129800086e133e8240c1203801c26090901c020021384c12120581c002370004c3e090901086c133e824240700109c0013528480e001ab04c3e090901c0a0075884c5c090901c00e134b080121203801c261f04968240708384c12120581cfc0070987c12121281c20e130f824240021e15c27840f824240700384c3eb50901c00357
  | 7, 0, 2 => 0x7c121203800e4c1304dc4240b03801c2609090940e0021384c3e090901f120070982710120581c00e130fa58121203829d62130f824240702384c3e09038c4003b70987c13870901c00f040987c121203b05f0c130f8242407003ac4261f048480043709cec3e090901c00e330987c121200801c2609030480e01003800261f0304802006
  | 7, 0, 3 => 0x5984c3e090101c00e130f8242407060edc00130481824072a304c3e09718480e0070007c12020380076c130f824240700811c00130f824246300304cfa1f048480e0470987c12120581c44e130f82424070041dc26bf0f8240e001db84c3e090900400437098240c121281c00e133e87c12120010dc261f0901c00355db84c125a0901c00427
  | 7, 0, 4 => 0x987c12120380084e130fabc121203801c00130f824240100304c3e092d048004370f824240b0380046e135f024240700109c261f048484a0021b8cc261f3d8480e0070987c138a0901c00e1f04c0424070008dc26d90f8242407063ac43e2e048480e0070004c12120386844c000987c1207080ed8261f048480e9c1db84c12064c8480e007
  | 7, 0, 5 => 0x987c1212038031ee130f82424073f031c261f5a8484a0700384c3e090901c4e0070987c1212038031ce130f8b8121203801c261f048480f8d00384c3e090901c018c70007c1202039f800c130f82424c903801c261f048182407003800267d0482c0e0060987c12120380316e1f048480407a4001c261f049682407023b14261f048480e007
  | 7, 0, 6 => 0x8204c3e090380076e000987c126903801826090964c0e002138cc26090902c0e00709e483e090901c00e130f8481607000d5c261f808480e001ab80026090301c003b60987c1207000ec6ae13c8824240b03801c261f048480e0c11b84f201f048480e0070004c1207000ec84cb60f824240203801c261f048480e9c00384da809030480e007
  | 7, 0, 7 => 0x987c2407000d72ae000987c1207020ed8261f048480e0072384d7e1f048480e2270987d6a090900400e7d1507c121203801c26090902c0e0021b84f281f048480e0075987c12120101c00e000987c1200218ed8261f048480e0050b84c13017e8480e0070987c1212038006ce000987cf612038018261f048480e311138002740048480e006
  | 7, 0, 8 => 0x1984c3e090901d2ee130f8240e01000edc0013048480e000a30002681048480e006099f43e090380076e0009824240b038018261f04b0c247e00384c3e96048480e1070fa5812120101c00eb10987c1207000edc2609030481a070038003e09090080e2260f82424071880046e130f8266007000edf2c130f8242407003acc261f048480e107
  | 7, 0, 9 => 0x987c1212038019ce000987c125903801826960481824070038003e120101c003560987d6a090901d14e330987c121203831c261f049680e001db84c3e091281c003b70004c12060901c44c130f8242407110d5d74130f824240700380026090901c444265984c12060901c00e130fbdc121203801d6613048480e0021384c3e09090940e1e7
  | 7, 0, 10 => 0x9ad502090901c00f040f82424070008dc261f4b024240021b84d6a090902c0e0070987c12120386820e130fb6c121203801c00130f824242221b04c3e090901c48007000240c120380046c1f048480e001a88dc3e09090080e1a00384c3f97048480e0070f82586120101c00e00048480e002108d966130f824240021bc10261f048480e227
  | 7, 0, 11 => 0x987c12120395800e00098182407000d58001f048480e0411b07c12120101c000f70987c12120380076e000f8252812038018261f6c02424070038003e0909000862360987c12120580400eb10987c121203889c261f048495a070038cc3e090901c620070987c12120394c84e130f826021200801f32130f824240700384c3e090901c01987
  | 7, 0, 12 => 0x98b812120386800e130f8240e001dd99c2609030480e1a00384c1206618480e0070987c12120380336eb10f82424070008de08130f8480e001ab80026090901c009060987c124a0900400e130f824240700889c261fcd024242700384c121203868004270982586120380084e000987c121203a71826d90f824240700387c12129801c00237
  | 7, 0, 13 => 0x4c3e09090002ec1f04e1c240203801c261f04848340021b84c12060901d260070987c12120380046e130f84a6007000d5c261f04968240711384c1206090080e0070987c12121281c44e131f87c1207000edc3e090901c020011b84c3e090901cfc0073e87c12120380046f9c0f82424070008dc00130f84800431ab000261f0901c02106
  | 7, 0, 14 => 0x987c13710901c00e1f048480f9e0008dc261f04e20240700387c12e3090080e0070987c12121880400e130fad4121203831c3e092d0480e0011b84c3e097d8480e0070987c121203801cce130fc70121203801c261f048480f9d00384c3e090901c340470987c12c30901c08eb10987c2407000d5c263f048480e001db84c3e123181c00357
  | 7, 0, 15 => 0x987d2c090380076e130f824240708109c261f0484a0c07003800261f0481c443b60004c3e090900420c130f9682407000d5c3e09090080e002138003e0909008020060987dc412038006aeb30987c1207000edc26bf0f824240100384c13010902c0e0070987c12121a01c00e130f824240203811c0013030480e0100304c3e120380400357
  | 7, 1, 0 => 0x987c1212008006ae330987c121203801c001304848020021304f421f048480e0070987f22090901c00e130fe80121203801c00130f824240500304c3e090901c015870987c56090901c00e130f82424070067dc261f04848c6001abc10261f2d0480e0070987c121203802cee130f8240c1203841c26090901c004283b87c5c09090080e007
  | 7, 1, 1 => 0x987c12070d00076e130f968240700801c26bf0f824240756384c3e121281c02007098b812060901c00e1304848160718801c00130f81c003b1ab688261f048480e0079c07c12120101c00f260987c121203801c261f048490a0700384c12c36b0480e007098240c120380084e130f930121203801c261f88824240700380026090304802006
  | 7, 1, 2 => 0x987c12120380348e139c0240c1203801c267d0f8242401003e8c261f048480e00709ce012120380084e130f824240729801d62130f824240100384c3e0909000878f70987c12060901c08e130f8b812120010dc261f0901c9e001ab84c3e09094c0020075984c3e090901c44e000987c1212008118261f04848160706384c3e090900086427
  | 7, 1, 3 => 0xf82424025681c00e130484816070015dc261f5a824240700384c3e09030480e5470987c1212038c418e00098fc121203801800130f824243403b04c3e092d0480200709ce03e090900086e13048481607000d5e44130f824240700384c3e12981800e0070987c12126301c00e000987c123a038018261f0484800431b3800261f048484e006
  | 7, 1, 4 => 0x5884c3e090901caae130f8240e001d909f4a130f824240700384cfa090902c0e007099f43e090581c00f040987c125903801d62130484816070038003e09090080e0c609824240b9801c00e13048480e0021339c261f97024240700380026090902c0e0460987c12120386844e135f87c121203831c261f0484a5a070038002609090340e006
  | 7, 1, 5 => 0x4c3e090909000c000987c2407278d58261f430242407003c10261f048480e0c70987c121200a7c00e135187c121203801c26092d048160700384c3e09091a40e0070004c12060901c18c130fd00121203801c261f048480e1011b80026090901c184260004c40090901c00c130f8b81207000edc26090901c003b21384f34090901c00427
  | 7, 1, 6 => 0x987c12120388884e13d387c121203801c261f048480e01063e98261f048480e0070987c12120010c46e130f825d6120010dc261f048480e000a384c3e81048480e007000cc3e09090c400c139c07c1207000edc26d90f8242407023800261f048480e5360982424070010846e130f8242407020edc00000f8240407022800261f0484818436
  | 7, 1, 7 => 0x4c3e090901da0c1f0484804070010dc261f04d54240700387c121203800478c70004c3e12318006ac1f0481824070008dc261f04848b2070038cc261f048480e1070987c12121281c18e000f8240425038018001f04848020011b04f541f048480e0070987d6a090909000e130f8242407d4801c261f048480fa800384c3e090901c08237
  | 7, 1, 8 => 0x2c45c090901c00c130fc4412120010dc261f04848680718bb1c261f0484a600771984c3e090900086e000987c1212039d18261f048480401003800261f0481c183b60987c12c30900400e130f8182407000d5c26bf0f82424070038cc26090901c004270000026060900400a130f824240718801c261f048480e00a1b84c3e090d8480e007
  | 7, 1, 9 => 0xd604c3e090901c00e000987c12120010d8261f5a8242407083c10261f048480e0070987c0c120380400f800987c121203801c261f0481c003b11be58261f0901c003570004c3eb51281c00c0009824240700109826090901ca60021380026af048480e0060987c13ab0901c00e000484816070008d82609094c0d00700384dd21f048480e007
  | 7, 1, 10 => 0x987d6a090900086fae0987c121203801c261f04b88240700384c3e0903048020070f8242407000ec46e130f824240700801c261f048480f76003800261f04b0cfc0060fe6812120380046e135a824240700109c261f04848c607003acc261f048480e0c709b643e1b0901c00e005987c1202038018260961848160700384f5a1f048480e007
  | 7, 1, 11 => 0x4c12120580400c13048484a0d03801c0013048480e53213000261f0481c003b60004db6090901c00c130f8240e001db09c261f048480e1a06384c3e0903800863b70f82586940901c00e1f04c04240203801c261f04a64240700384c3e090901c017f70987f3412038006ae330987c1207000edc261f048484a0700384c3e090901c44237
  | 7, 1, 12 => 0x1984c98090901c00e130f824240706109c26d90f824240100384c3e0909004003b70982424071880084eb30987c121203801d8e130f824240100384c3e090901c621070987c12120681c00e130f824240700299c66130f824240711384c3e093d8480e007098fc3e090901c00e130f824240700599c260903048160700384c1206808480e007
  | 7, 1, 13 => 0x130f8242407006bdc2609030480e001ab800264c048480e0060987d6a090901c44e135f87c121203811c261f048480e00bcb80026090901c20426
  | 8, 0, 0 => 0x987d6a090901c00e000987c121203801866130f824240700384c3e090901c002370987c1212039f800e136c87c121203801c00130f824240706304c3e090901c003b70987f34090901c00ec70987c121203801c001304848160700304e701f048480e0070987c5c090901c00e130f8240c1203801c261f048480e00213800261f0484802006
  | 8, 0, 1 => 0x987c121203889966130f8242407003800261f0481c003b60987c12121281c00e130f824240700801c00130f824240021b410261f048480e0070004c12120380084c000987c121203841826bf0f824240700384c3e090901c62007
  | 9, 0, 0 => 0x261f048480e006
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x3bbccbe6fe75fcff8a0001fc980003bbccb46fe75d4c054ac2402470c8fe2800078200003175fd2e43628ac3a28cb46f275d4ca5cae641a572ca
  | 0, 1 => 0x3a280b46f275d4ceef32f9bf9d7f3c400000782000035a3519be5a8d35c5d700078f80000a4c2e601a172c2fe28ff47f27fd4ceff80000340000
  | 0, 2 => 0xc5d734b90d8a2b0054800002400003bfffff87dffffc075fffe0367ffffffffff90d8a2b3175fd2fe3e7cfc3a2800006040000a082e401817242
  | 0, 3 => 0xffff0007ffe00000002c000007040fe28cb47f275d4c0650001a380000fe28cb47f275d4ceef0001bf98000fffffff90d8a2b000000000000000
  | 0, 4 => 0x3b38cbc6fa75f4ca082e401817242c400f407821f140eef32f9bf9d7f300000006f275d4ca5c80001a50000fffff4b90d8a2b3fef0001ff98000
  | 0, 5 => 0xc59400078e00003fffc0004360000c5d7f4bf8f8a2b3f8a02d1fc98303ffff00078f80003ffffd2e43628ac0152b0900908220e8a02d1a085450
  | 0, 6 => 0xffff00078f800031000d00400280001d700b80d802b0effbefc1b572eaffffffffffffffceff80001b500003bbccbe00c00283175fd2fe3e7cfc
  | 0, 7 => 0xffff0b47ffe0c0f5821191e488d113bbc341efe6a0300653029a3854f03a280b407060c0f175fd2fe3e28ac2972b9900908220054ac2402470c8
  | 0, 8 => 0x297289806954b0b175c001e3e0000fffff4b90d8a2b0effbefc03470e8c4433419018a0300003ffe0007ffffe280b47f260c0ca4c2e601a172c2
  | 0, 9 => 0x29f7b9b86ddcbbb175c001e3e00000152f4b8091f3f3fffc001fff80000152b090091c323ffffffffffffff2972b990695cb28a5cac241a570c8
  | 0, 10 => 0x3a28fff8707fffceef32f9bf9d7f32972b9906948220a08000018100002972fff8695fffff8a002ffc980ac2820ff40605fd4ca7dfffe1b77fff
  | 0, 11 => 0x3bbccbe06c54b88ede80001a50000c5d7f4bf8f8a2b0054ac2402470c8fffffff97deaebff8a3fd04002800c5d7f4bf8f9f3f3fffc001e3e0000
  | 0, 12 => 0x2972b990091c320a5ca2601a552c201d7b0b80d9c3b00003fffbc9a8ac3bffcbfefff5ffceef32d1bf9d7533b7afbd0695cb28e8a3ed1bc9f753
  | 0, 13 => 0x2972b090695c320a5ca2401a552420152fff8091ffff110cd07fcfff5f3a6bcb5ef3f5d7c075bc2c03470e8c5d7f4b90d9e3b0eff8001bfd8000
  | 0, 14 => 0xffffffffffffffce8a32d00000000fe28000160400035a34001e5a80003a28f4b8707f3f00000001a085450d60800079220003f8a0001fc98000
  | 0, 15 => 0x1d7b0b80d9c3b00653029a3854f0fffff4bfffff3f0a5cae641a572cafe28ff47f27fd4ca5cae641a572ca01d7f4b80d9f3f3175c001e3e0000
  | 1, 0 => 0xfe28ff47f27fd4fffffffffffffffc400f401000a000a4c2e601a172c23b7afff8797fffcede82d01e58303ffff0007ffe0000075c02fbffd7ff
  | 1, 1 => 0x29f600006d40000e8a02d01c1d7532972b990091c320e8a0001bc98000ffff00078f80000a5cae641a572cac44334b9018a2b0e8a2ed01c1f343
  | 1, 2 => 0x2972b990695cb2bfef3ff9ff9fff3ffff0007ffe0003ffffffe43628ac3a280006f2600031007fffe4affffc5d7f4bf8f9f3f00003d2e0007cfc
  | 1, 3 => 0xc0068215140a5cac2402470c83bff0bf87de0ebcedeaef41e5f3cb293000006840003ffffffffffa8acfe2800010000000a4c2e601a172c2
  | 1, 4 => 0xffff00078f80000effc2fe1f783afffff00bfffe02b3175c001e3e0000ffffcb47fff5d4c054ae6402472cac443fff9019ffffffffd2fffffcfc
  | 1, 5 => 0xffff0007ffe0003f8a3fd1e087c50c5d700010d80000a5cae401a572422820b900605c908010fffe0067fffffff0007ffe00031003d01e087c50
  | 1, 6 => 0x3a280b407060003ffffd2ffffa8acfffffffffffffffffffffe43628acffffffff8f9f3f0eef32f803000a0ffffffffffea2b31548001e2c0000
  | 1, 7 => 0xffffff47ffffd4ff8a3ffffc9ffff2972b09069482200003ffe0007fff019400a00c00283fffffffe3e28ac0000ffe0001ffcfb080001f890000
  | 1, 8 => 0xfffffff96ddebb8effbefc03420a8ffffffffffea2b0a5cae641a572caffffffffffffffce8a00001c180002972b990695cb2b175fd2fe3e7fff
  | 1, 9 => 0xffff00a7ffe02800003fd00007f5301d600068f00000e8a2ed01c1f3433bbccbc6fe75f4ffffc001fff8000c594f4a78e1f3c3175fd2e43628ac
  | 1, 10 => 0x6f275d4ffffc001fff80002972bbd0695cf2ffef32f9ff9d7f3c5d7f4bf8f9f3f3b7dc0005b70000ffff0007ffe0003121510be1a0c34
  | 1, 11 => 0x29f700006dc0000a5cae641e5f3cbfe280007f260003fffc007fff800cff7a0007fb60003fffc001fff8000ffffcbe7fff5fcff8a3fd1fc9ff53
  | 1, 12 => 0x3bbccbe6fe75fcce8a02d01c183030000fff8001fffc075c02fbffd7fffffffffffffffff175fd2fe3e7cfc01d700b80d802b3ffffffe5f7a8ac
  | 1, 13 => 0xffff00bfffe02b0a5c80241a5008829f6b9b06d5cba8a7dbe6c1b572eac5d7f4bf8f9f3f3fef3fd1ff9ff53ffff341fffea033175fd2e43628ac
  | 1, 14 => 0xffbcffe7fe7ffcc054ac2402470c8fe28ff47f27fd4f110cd06406280c3b7abbd0695cb280003fffa48ffffedf7fdb90d8a2b00003ffe0007fff
  | 1, 15 => 0x3bbccbfefe75fff110cd06406280cedf70007efc0000a5c80000240000c5d7ffff8f9fffc0000001b895652d68d426796a14c7f8a3ed1fc9f753
  | 2, 0 => 0xfff8000a2b0075bc2da3c74f8297200006940003ffffffffffffffc5d7f4bf8f9f3f3f9acfd65c7ab0fedf7fdbfefdfbf84823ffe040ffff
  | 2, 1 => 0x6f275d4f175fd2fe3e7cfcc48500078680003175c02fe3e00ac29f700b86dc02b0eef32f9bf9d7f3c5d7f4078f9f140e8a32d1bc9d753
  | 2, 2 => 0xffff0b47ffe0c0c0003ffe0007aeed68d466f96a34d4edeaef41e5f3cb3a28cbe6f275fcc0003ff40007fdbfe6bff5ff3ffd7f131cd0e416282c
  | 2, 3 => 0xffff0007efc0000e8a32d1bc9d753c5d70007ffe0003fef3ff9ff9fff3282089006054908efff2ffbffd7ff2972fbf0695dfeff8a3fd1fc9ff53
  | 2, 4 => 0xffff00bfffe02b3ffffffe4367fff3bbccbe6fe75fcfffffffe43628acc5d7f4bf8f9f3f3fffffffe3e7cfc3bfecbe06d40280a5cae641a572ca
  | 2, 5 => 0x29f7b9b86ddcbbbfffffffe3e7cfcc5d7b0978f9c323ffffffe5f7abaf00000b46f275d4fffffd2fffffcfcd68c466796234c7fffc2d1fff8303
  | 2, 6 => 0x3bbccbe6fe75fccedeae641e5f2caffff0007ffe0000e8a02d01c18303c5d7f4bf8f9f3f35a35191e5a8d11c5d7f4bfffffffceffbefdbfdf7fb
  | 2, 7 => 0x29f7b9906ddcb2bfffc103fff88043b7afbd6fb7df6c000002e00000acfffff4bf8f9f3f000000000000000297200006940003fffee65ffff2ca
  | 2, 8 => 0xfe29ff4ff2ffd5ff8a3fd1fc9ff53ffff0007ffe0003fffc001fff8000000000007060c0ceffae641b572caffff0007ffe0003fffc0005b70000
  | 2, 9 => 0xed720007eb40000e8a02d018102020000fff8001ffff5a3519be5a8d352972ffd0695ff6ca5cae641a577db3bffcbfefff5ffc065302803000a0
  | 2, 10 => 0xffff0bffffe0ebce8a02d01c18303fe28ff47f26a000a5cbf6e1a57efec44300010180003110cd06406280cff7ab997fb7cb28a5cae641a572ca
  | 2, 11 => 0xc552f4978b1f360effeefe1f7f3effe6b0007f3e0000e8a02d01c183033a280b46f261c4f1001101e080c100000fff8001fffc00000000000000
  | 2, 12 => 0x6f275d4ce8a02d01c183033bbccbe6fe75fcffffc001fff8000fffffff90d8a2b000000000005753ffbcffe10c0a2800000001bc9d450
  | 2, 13 => 0x3b7abbd0797cf2ca5cae641a572cafffffff91daa6b4a5c80001a5000029720000695490bfffc00bfff80242972b990695cb28eef32f9bf9d7f3
  | 2, 14 => 0x1d700b80d802b0eef000003000003bbccbe6fe75fcffffc001fff80000000f400001f143fffc001fff8000ffffcbe7fff5fcca18ae44185724a
  | 2, 15 => 0x31004103e4a8d152820b990605cb280003fffbc9ffff0000fff8001ffff5a3519be5a8d35c443341ff3ffd7ca7d8001bbd0000
  | 3, 0 => 0xedf7fdb96ddebbbffffffffbf7efec4433419018a033ffffd01ffffc50fe28f407f27f143b5cbf65fad7eda000000069221447ffffffe43628ac
  | 3, 1 => 0xc4433419018a0300000000000000029b4c9a6ee55bc80000001bc98000120802401020407ffffffffffffff3bbccbe68e153c3b7dee65fbf72ca
  | 3, 2 => 0xff7affd1695eb2bffffffe43628ac01d700b80d802b3ffff029fffd4f03bbcfffefe7fffffffff6fffffefeffffff47ffffd4ffffffd1fffff53
  | 3, 3 => 0x1d700000d80000a5cae65bedf7db3bbccbe6fe60283fffc001fffd7533a280b400000003fdebff5fedffdbffffffffffffffc00002d00000303
  | 3, 4 => 0xffffb9916ddcb2bffffffffffffffffffffffffffffc0000d06000280cfffffffffffebbbffffffffffffffffffff410d8a003ffffffffffffff
  | 3, 5 => 0x466800034d7fffffffffffcfcfffffffffffffffffffffffffffffec20fd07e25f94bffff2f9fff80a03bbc8986fe74b0bb5cef665a77ace
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb1bcc1e64e703cfff03801fc04000b1bcc0064e70001850280092470c8ffc0e007c010003c7038010000000b180c0064010001a5cae649a572ca
  | 0, 1 => 0xe3f1ffbffffffec6030019004000f1c0e007c0100025a3519b65a8d35f1c0e007cf90001a5c2e609a172c2ffc0fe07f01fc03c7f38019244000
  | 0, 2 => 0x4e7f3ff9bfefffd850280092440000e3f1ff83fefffc00fc7fe03fbffffffffffc0000003c703801f3e7cfcf9c0e0066010001a502e009807200
  | 0, 3 => 0xffffe007fff000185028009007000f1c0e007c010002c6030019384000ffc0e007f010002c6f3001939c000f1c0e004000000185028009004000
  | 0, 4 => 0xb1b0c1864850309a502e009004000f1c0e007c01f002c60300193840f000000003ffffffda5ca8009a54000ffc0e0040000003fff3801ff9c000
  | 0, 5 => 0xf1c0e007ce10003ffff8010000000f1c0e0064e10003ffffffffc1c303ffffe007cf90003ffff80100000006140a002491000038fc7fef3e7cfc
  | 0, 6 => 0xffffe0064e100013900f806c03f00003f01f80fe03ffe7fbe7d9a572cafffffffe4e703cfe7fb8019a54000b1bcc1e40000003c7038019004000
  | 0, 7 => 0xfffffffffff0c0e5a011816400d00b1bcde1e4e7fc32fe0f7879f843f00e3f1ff83060c0fc703801f3e40006972b992491000185ca86492570ca
  | 0, 8 => 0x6170a182495030bff0f801ffe4000f1fce0040000003c7f387992470c84e433e19b18fc3000007fe0003fffffc0fe07f010c0185c286092170c2
  | 0, 9 => 0x697fb9fa6ffcbffc7ff801f3fc0006140a002491f3f3ffff801939c0006140a002401c003c703801f3e7cfc6972b9924010001a5028009a470c8
  | 0, 10 => 0xe3f1ff8306fffec6f307990040006972b9926950001a50280098040006972bffa695ffffff0387ffc040ff6940be02601fc01a5feffe9bfffff
  | 0, 11 => 0xb1bcc1e6485030be7cb8019a54000f1c0e007c010001a50ae049a472c8fffffffc3060c0fff03f810000000f1c0e007c01f003ffff801f004000
  | 0, 12 => 0x6972b992491c321a5ca8609a540c2617fa1fa4ffc3fc00007fefffc000b1bfc1fe4ff03fec6030019384000f9f2f996695cb2be703e019807200
  | 0, 13 => 0x6972a002695c321a5ca8009a540006140bffa491fffd390cf86939c0f3b183c01e4190033c70380192470c8f1c0e006491c323e7fb8019bdc000
  | 0, 14 => 0xfffffffe4010002c6030010000000ffc0e00660100025a3500165a80000e3f0000306f3f00000000f3e7cfc968040059000003ff03801fffc000
  | 0, 15 => 0x6140a0024f9c3f2c60300193840f0ffffe007ffff3f1a502e009807200ffc0fe06401000185c286092570ca000000000f8f3f3c7038019384000
  | 1, 0 => 0xf1c0e007c01f003ff03f81fc07f00f1c0e0040000001a5c2e6092140c26f7fbffa797fffdbdfeffe9e5c303ffc0e007ff9000000fc07efc07f00
  | 1, 1 => 0xf9f2e006695000038fc7fe0c1bfff6170a182491c323e7038019804000ffc0e007cf90001a502e009a472c84e433ff9b18fffdbdfeffe9c1f303
  | 1, 2 => 0x6972b992485030bfff3ff9ff9fff3ffc0e007f010003c7f38790000000b180c006401000018047fe65abffff1c0e0064e103c000000000003cfc
  | 1, 3 => 0xb180c0064010001a5ca80092470c80e001e003f80ff1bdfeffe9e5f3cb6970a0026850003ffffffffc04000ffc0e0040000001a502e009a072c0
  | 1, 4 => 0xf1fce007cf9000038fc7fe0ff83ffffffe1fffff03ffc703801f004000ffffe007fff00018502e6492472ca4e433ff9b18ffffff03801ffe7cfc
  | 1, 5 => 0xffffe007f010003ff03f81f007c00f1c0e0040000001a5cae009a572006940b802695cb28000c7fe0063ffff1fce0064e70003c7ff87ff01fc03
  | 1, 6 => 0xe3f1ff83060003ffff801fffc000ffc0fe07ff9fff3ff03f810000000ffffffffcf9f3f2c6f30796c63f0cfffffffffff0003c703801f244000
  | 1, 7 => 0xfffffe07ffffc03ff03ffffc07fff6972a002695000000007fe00000f3003c01e00e603cfffffffff3e400000001fe0000ffcfe703801f804000
  | 1, 8 => 0xfffffffe695cb2be7fbe7d0000000fffffffe4e7000185c286092140c2f1fce1e7cfff3fc38fc0000c180006972b992601c803c703801f3e7fff
  | 1, 9 => 0xffffe1e7fff03cc00007800003f00f1c0e0064f10001bd02f809c07300b1bcc1864e7030bffff801ff9c000f1c0e007ce1f3c3c7ff87f0000000
  | 1, 10 => 0x3f01fc03c7f3801f3fc0006972bffa695cf2ffff3879ff9c0f3f1c0e007ce1f3c3e7cb8019a54000ffffe1fffff000e420100161a0c34
  | 1, 11 => 0x697fa0026ff0001a5cae649e5f3cbf1c0e007c010003ffff807fffc00cfff2e007f950003fff3801fffc000ffffe1e7fff03cfff03f81fffffff
  | 1, 12 => 0xbfbfdffe7e70fcc00f007800180030e031ff8300fffc00fc07effffffff1fce1e64e703cfc7ff87ff3ffcff000000000f803f3fffffff0c18000
  | 1, 13 => 0xffffe1fffff0001a5ca8649a540ca697eb9f26f7cbefe7cbe659a572caffc3fe1fff9fff3fff3f81ff9ff00fffffe1fffffc33ff0ff870000000
  | 1, 14 => 0xfffcffe64e703cd850280092040c0ffc0fe06601c8013900f806c63f0c6f7fbffa695cb2800007fe65abffff9f2f994000000000fc7fe001bfff
  | 1, 15 => 0xb1bcc1fe4e703fd390cf866c03f00f9f2e007efd0001a5ca8009244000f1c0ffffcf9fffc0000000fbf7efe968d406596a00c7ff03e01fc07200
  | 2, 0 => 0x1ff80000003c70380193c70f86940a0026910003ffffffffc07f00f1c0e007cf9f00139fcffe6c7bf0ff9f2f997efdfbf818347fe040bfff
  | 2, 1 => 0xe031e1bfffffffc703801f247cc8908040058680003c703801f3e40fc697fa1fa6ff03fec6c306193940f2f1c0e007cf9f002c6f3079901c003
  | 2, 2 => 0xffffe1e7fff000c00007fe00032ca968d466d9003401bdcafe49e573cab180c1e640103cc00007e40003fcaffc3fe1ff19fc31393cf9e6debf3d
  | 2, 3 => 0xffffe007efd0002c603001939c0f3f1c0e007fff0003fff3ff9fc07f006940a0026010002c6ff07f939c0f36972b9f2695cbefc7038019004000
  | 2, 4 => 0xffffe007fff03f3fffffff0003fffb1bfc1fe4e703cffffff810000000f1c0e007cfff3ffffffffff007c00f9fee1e66950001bdcefe69e573ca
  | 2, 5 => 0x697fb9fa695cb2bff03f81f3e7cfcf1c0e007cf9c323fffffff0c0030000001ffbfffffffc7f3801f3ffcfc968c466596234c7fffff81fffc300
  | 2, 6 => 0xb1bcc1e64ff03fdbdfee649e5f2caf1c0e007cf9000038fc7fe6c7bf0ff1c0e007ff9fff25a3518165a8d00f1c0e007fffffffe7fbe7d9bdf2fb
  | 2, 7 => 0x697fb9926ffcb2bffff983fffcd04f9f2f996695cb28000007e00000ffffffe007cf9f3f0380c7860c003006170a0024950003ffffe65ffff2ca
  | 2, 8 => 0xffc1fe0ff09fc13ff03f81fc04000ffffe0064010003fffff87fffc300000000003060c0fe7fbe659a572caffffe007f950003ffff8019a54000
  | 2, 9 => 0xf9f2e007e95000038fc7fe081020200001e00000fff25a3519b01880316972bf92695ff29a5cae649a57fffb1bcc1e64ff03fec6030010000000
  | 2, 10 => 0xfffffffffff0ffc38fc7fe0018003ffc0fe07f010001a5cae649a57efe4e432001b18000139fcffe6c7bf0ffff2f997f95cb29a5fee7e9a5f2cb
  | 2, 11 => 0xf1c0e007c91f321bdfeffe9fff3ffffc3e007f19000038fc7fe0ff83ff0e3f1ff9b6e3cde42010016000c00000001e0000f3fc00fc07e0018003
  | 2, 12 => 0x24e703cc38007800c00300b1bcc1e64e103c3ffff801fffff0cffffe1e4000000000000000003ffffffcffe400000000000000ffffcfc
  | 2, 13 => 0x697eb9f2697cb2d850280092470c8fffffffc1020405a5ca80092140006972a002695cb2bffff81bfffc0356972b993f9dff3ac6f3079fffffff
  | 2, 14 => 0x3c01e00fe03fec6f30010000000b1bcc1e6485030bffff8019bdc00000000000000f003ffcb801fff4000f1fce1e7cff03cda50ae049847208
  | 2, 15 => 0x1b18fc30180418265a8d356940b992601cb2800007fefffffff00001ff9b18fffe5a0118165a0d344e433e1bfffffffe7cb8019bd4000
  | 3, 0 => 0xf9f2f996695cb2bffffffffbf7efe4e433e180000003ffff801ffffc00ffc0e007f01f003e7cbe65fa57eca0000000196a34d7fffffff6c63f0c
  | 3, 1 => 0x40402001818f030000000003f80ffb1b0c1864e503c80000000fffc000060d06681020407e7fbe7dfbffeffb1bcc1e64e103c3e7cbe65fbf72ca
  | 3, 2 => 0xfff2ff96695cb2bfffffff03f80ff003f01f80000003ffff801fffc0f0b1bcdffe4e7ffffffffe65ffffefeffc0fe07ff9fc03fffff81fc07f00
  | 3, 3 => 0x3f00000fe0001a5cae64fffffffb1bcc1e64e70003ffff801fffffff0e3f1ff80000003ffcbfe5fe57fcaffffffffffffc0000007fe0000303
  | 3, 4 => 0xfffff996695cb2bfffffffffe7ffcfffffffffff03cc00007860003f0cfffffffffffcb2bfffffff9bdf2fbfffffe040000003ffcbfe5fff7ffe
  | 3, 5 => 0x66800034d7fffffffffffcfcfffffe07ffffff3ffffffff3ffcfff9c0f807e01f803ffff879fffc000b1bcc1864e70309bdcefe6fe77fce
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 432 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 432 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 432 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 432 then wireAt i else 0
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
  | 4 => 11
  | 5 => 85
  | 6 => 226
  | 7 => 110
  | 8 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd9f0f6e09346294a84c4817d5ae9be3e536ba5b952635e504cd4c53a2bfb3fcc1288dabf0b0ae6e10763c36e
  | 5, 0 => 0x796251bd7772f6f5769a59e275af0815752a96866e5d51ce6c4aecfa6a71f9b0686d9fcd61eb99c25c5d00ac5ba162df59f7508a598cfad058fb31fb5888cc4f559c31455310f6aa52551ca74e888c784e331d684d16c0564cb7dd0448e73e0e44562c514358496c433c0fa342622e1d3f1667423ea4f4373ce85dad3b837b3e384c885137d75f273551d9962d554f352be3b9102a7deda32a402fe622111631216cf38820e684e31e9adac31e6f409b1ce5c6641cd4ee081a93225316ebfee015c6355d1215c2f70e4a4b7f0d935ba708af9f6d08615c5707a44ce6073b92d40712685007093d2d067e8363030d87b602ea2e9102bfeed801b2583f010d6c67
  | 5, 1 => 0xf8bb3f60f57d0f13d33d2e2bb1520e00afaafb42acb88e57a9cd7977a62d9a92a5599f57a2ce64bc9c94103499bbc4409346294a9115ca028f40e4368c92609587774ac180b641ad7ff9323c7baaca577ad58f83
  | 6, 0 => 0x2564d1a623ca24ee23a42b1a22f803f7220765712112502420a8311d201ddecc1f601c511e88a4f51e7df9bb1e586d1a1dd2e05f1d1b97191d1577801c4478291bbefd001957576218c510ff185ae1601837dadf172c8858169aa3c21606bed513e846ea13812d7f1363b0d5131cc85012a5f0cb1295c32812482a4a1095a7d90f73cf570f6fde560ee65b990ece0e430dfece380d33d9280c76b2fc0c0e0fa50b9c2b040b7da8eb0ae213d90a9cf5a10a4f621c0a0a8943099008e7096402b7082a1dbb07e9e6e606d97359068dc3d4062f755a0567fa510524aa2c05054a850420f9b102d338cd027b432e01a37bd4013b890c00f0843100ea61a6006237a8
  | 6, 1 => 0x5ff422a35ea6652c5e953a605dd275755dbb58da5cb3a9a35a98a6df5891963b57d3b05156c1f2db569d4e59554b0bd853cecfb753a5b30e5310f6aa51b1826650fcb6f250acdbe6504385ab4fd63c634e9ea2b44c70991f4b0cf1054804f7a547692441472c86ac456dd5f343c21acd43a5743a433fa33f42d567a8417c5d42417ae7e73e51fe3b3da2639c3d2c4ded3a06291538d4e1af37698972371fff3136de1e2234eee8da340c055d33c91f57339ff4d33342e2e632008a2930f52efa300d79e53001770d2fcf65772eb1aa0b2e5f7ef52e281f2e2e2316352ddb3bc92cfd4cb22ce1779429e3b276295e8b8628e9a92227fdff8527ded55727cf0588
  | 6, 2 => 0xa56dac4ea2ce64bc9f439daf9ef465699decb6329c8b5c7e9b27740c9b1a9d6d98d8797d96ff863390e55c028e7926458c9260958c851cd58c0b847c8b34a47b88ea8d2f86fb32678684dd0d86795fc58622955484fccbd18478c23d82d742e7820143b28182b7597f9e832d7ee2a92a7de58d407db7bd7d7d9e80da7cd3b3e97acc2fde7a92380079bb57ff79a44cd97945698777bb55907772f6f5752c5d2774bf13df747f387c7344af8172d87a3471a0c8456fe5d5ef6eefbaa06e73c30c6e13b8366b3280ba6a7754776a34c3b469904ec96915364267a98919671c577f66bc1b0d6624a08364da14d4649ba03b64628586644c16fc61c65e3560804f1e
  | 6, 3 => 0xfc697111f36d449cf31a1c8cee9658e8e92497e1de24b03adc2494ebd11892cecf5bf13fcd752b8fcad5cd5cc9219cb7c563420fbfcb1458be50368bbda35685bc40c9c9b655270bb5630f5ab3e25f87b2a00218b18a9ed7b0167aacaf4f6175ae5456afad43ce30ac6ef4bfab40bcb4aab832bfaa9b79a9a8fc3611a8255610a7eb8b52a5da4240
  | 7, 0 => 0x6013f4555c8aa9605ab5abb15a910ab556713ef955a9608454f61165545c920b516466394f85907a4f1c75a5448b584243283045417604ab401f2b8a3ff13d583f1911403e51fe3b3d7b1e3a3c5cd0913ba4536039dbea5038d4e1af358f846f34d1c21a2ee5f83b2ebcdb922eb1aa0b2e10e0672aa9504827ded557242a74e023a42b1a2370825c20bd10b4200eb3ab1ed943511c91f0b51c4478291adb2820196926bf18b98c20189246be17c518941772225813ec0a3311f546a6106602d20f88aeee0f1faec60eccb7400e56808d0dbed9ef0c11c00d0c0c577e0ae68dfb0ae213d90a5133e109d73f8709c8d28f07852a5a04b0d4b102f5fddb007bfa2a
  | 7, 1 => 0xfebb539ef8ec2452e92497e1e8ce564ce0501fead916e5cfcf5bf13fc9ad816cc563420fc43bc065c169a7a0c11b76cfc08ae272b8db3bf4afe37ca7af359018aa7319c3aa454a00a7eb8b52a3bebdf89fd23c049bea8a5f9b6fcb9a9b0e75849244de838b3625d88b33f1af8a713de386fb3267851f22be84135e958302b3d680cb92077f9e832d7b7c8fb079ff8fe976abcfae76a492f1764d3db569904ec968364bbd67a989196722ad00664a2e4d6285b1696139bdd8
  | 8, 0 => 0xc43bc0658302b3d6448b5842196926bf
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x106210000008410800006a0a0400003510420000188401000005031080000821004000002012200000a001100000c4410800002819040000144502000020801100000c820080000640a0400001400e200001882810000080038800004000c40000058082000001086100001040288000004190400502000e300040908218031008140c020840810600c841008300821884018002050310c018804208600c841080300
  | 1 => 0x62080000002004000000004200000000e1000000082080000000484000000014200000000c100000002808000000320400000000c20000000000000002c40100000c5200800002420840000204082000020862100000c402080000040144000020012200422084018000081140800006001040000204802000002c28100001040208000086100400001400a2000018228100000d514080000040a04000034050200
  | 2 => 0x10410080000240a04000041006200000000408000000300400000021820000000d0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x203860a042010608080
  | 5, 0 => 0x323879d3834d9a246490f305cb1520509921244490063c70d182c509
  | 5, 1 => 0x36b492c1ead32a5258b2434a079b4e3c7a64a907a330890a03e7890f
  | 5, 2 => 0x1a3c40db33ccd927628082642689b05eb9419
  | 6, 0 => 0x6cf20366ed9ebc76e9a347cd1a347ef9eb668f1a3b74e5c3768d9ab4
  | 6, 1 => 0x6ed5a377cd1b4380f9a376ed1eb468dda3c6cd87bc7ce4cbd84d60b6
  | 6, 2 => 0x72d1d346ad1a3a7ad9ebc36d1c366b0de346e3db3478d22378249a0f
  | 6, 3 => 0x68ddf3482edbb71ea1b396af9b926ad9bc37ed9bb468ddf3e68e9f39
  | 6, 4 => 0x68ddbb97ed1f3786f9bb974d20b47d0df2768d1bbe68fdf3e7cd1a34
  | 6, 5 => 0x68eda4076f9bbb86d1f346ed1ebd7ed1f926cf1a3c68f9a3f8adda12
  | 6, 6 => 0x76f1a0d24d9a376901a4668f9db726fdd427d0083f7d01a346ad5a36
  | 6, 7 => 0x1a3c
  | 7, 0 => 0x68d1cb47cd1a3f68e9a3468d1eb472d1a3f80d1b3c68d1a3474fda37
  | 7, 1 => 0x78d1a3468dda3f68d1a347ed1a3e68d1a3468d1a3468d5f3468d1a34
  | 7, 2 => 0x68d5a3468d1a3d7cd1ebc68dda346ad1bb478d1eb468d1a377ad1a36
  | 7, 3 => 0x1a3468d1a3468f1a3468d5a35
  | 8, 0 => 0x68d1a34
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
private theorem z5_304 : ∀ i, 304 ≤ i → i < 310 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 304 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 310 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 z5_256) (range_split z5_272 (range_split z5_288 z5_304)))))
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
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1016 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 1008 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1016 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 z6_496))))) (range_split (range_split (range_split (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560)) (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624))) (range_split (range_split (range_split z6_640 z6_656) (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752)))) (range_split (range_split (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816)) (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880))) (range_split (range_split (range_split z6_896 z6_912) (range_split z6_928 z6_944)) (range_split (range_split z6_960 z6_976) (range_split z6_992 z6_1008))))))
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
private theorem z7_464 : ∀ i, 464 ≤ i → i < 471 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 464 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 471 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 27 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 27 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 6 → Bool) : Bool := (16361299337239540735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [10]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_126465__k10_aux

theorem PEqualNP.Outside.V_meta_126465__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16361299337239540735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16361299337239540735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126465__k10_aux.upper, PEqualNP.Outside.V_meta_126465__k10_aux.lower⟩
