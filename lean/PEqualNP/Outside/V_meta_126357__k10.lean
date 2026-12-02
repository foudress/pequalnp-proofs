import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126357__k10_aux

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

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xcc00cc00aaaaaaaacc00cc00aaaaaaaacc00cc00aaaaaaaacc00cc00aaaaaaaa
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfcf0fcf0fafafafafcf0fcf0fafafafafcf0fcf0fafafafafcf0fcf0fafafafa
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x4400cc002222aaaa4400cc002222aaaa4400cc002222aaaa4400cc002222aaaa
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf4f0fcf0f2f2fafaf4f0fcf0f2f2fafaf4f0fcf0f2f2fafaf4f0fcf0f2f2fafa
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 1), (33, 1), (2, 3), (35, 3), (8, 9), (41, 9), (10, 11), (10, 42), (34, 42), (35, 43), (40, 42), (41, 43)]
def r1sG : List Nat := [0, 33, 2, 35, 8, 41, 10, 10, 34, 35, 40, 41]
def r2sG : List Nat := [1, 1, 3, 3, 9, 9, 11, 42, 42, 43, 42, 43]
def mpG : Nat := 0xfff
def pool6G : List Nat := [38633818095873]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa58f7cc9
  | 4, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f00c0c00000c0cf0f00000000c0000000c00a0a00000a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcf03ccf2a0c0a2a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0fccf80fc0a7f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 5 := by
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

theorem low_43 : Lower dom_43 roots_43 goal_43 5 := S_43.noCircuit

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_43

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 1), (33, 1), (2, 3), (19, 3), (35, 3), (8, 9), (41, 9), (10, 11), (10, 42), (27, 11), (16, 17), (19, 17), (49, 17), (24, 25), (27, 25), (57, 25), (26, 58), (34, 42), (35, 43), (40, 42), (41, 43), (59, 43), (50, 58), (56, 58), (59, 58)]
def r1sG : List Nat := [0, 33, 2, 19, 35, 8, 41, 10, 10, 27, 16, 19, 49, 24, 27, 57, 26, 34, 35, 40, 41, 59, 50, 56, 59]
def r2sG : List Nat := [1, 1, 3, 3, 3, 9, 9, 11, 42, 11, 17, 17, 17, 25, 25, 25, 58, 42, 43, 42, 43, 43, 58, 58, 58]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [65125579030785]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 9
  | 5 => 75
  | 6 => 30
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcb76de189c1c4f869625b77364b282615b12e9f83b69b7bb2b402ba121badf181ca848e8
  | 5, 0 => 0xdba06a32d88f1b14d83b7632d770c281d5034582d43dba4ad1d52bccd0fd7416cf7e460ecc317199c62be9b5bec13e3dbd46e009bb78fa15b861033dafd6acada576a76fa30e18f1a17fc62f9d149ed09113e5438e23c449810f99d27a238b65797e9de378c159567539f7f96ecbae436b7ed9ce670f24d1670c46a464a3b8265ffd09795fa284fe5e0ea6725bafac8c5862d8175475dc9051d0012b518fca974d507cb84cbd6afb4af2a4bb4a0ded9149ce25c844c40fa442a53907425b812641b5917138c9eb1633a9b2a933765fcb31a80ded308138b12f4793972f3f7f6f205d02071c2b91e017bf90de0d4100500bb75ff10bb58c450b2302c003876782
  | 5, 1 => 0xfe4558e9f9d48034f508459ff0dd32ccec490353e5ece2a2e3c4be77e1adeda6df455f28ddc13115dd9e4c51
  | 6, 0 => 0xff8168a2ff13f26afe4558e9ebb17d13e4fac21be292339dcf7e460ec093b47ebc640ccdbc5f363eb5f0be62a967b5099d544d899374a8b29113e54389a9dbc07d6da2187a230fa47407ca1a6ecbae436cb2dc48638b81de5bafac8c4638bc0343cbfcf33d562263104786800f0260ba0d6ebd470bb58c45
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f0000c000c000c0c0c0c00000000f0f0f0f30f030f030f030ff0f0f0f00000000c0c00000c0c0000c000c0000000000a0a0a0a0a0a0a0a
  | 0, 1 => 0xf0f0f0f0f000f00f000f0000000000c0c0c0c0c0c0c0c505050505050505808000008080000f0f00000c0c0000f0c00000f0c0000c000c000c000c00
  | 0, 2 => 0xf0f00000f0fc080c080c080c08a0a00000a0a0000f0f05050f0f0505303030303030303f000f000f000f000000c0c00000c0c00c000c000c000c
  | 0, 3 => 0xe0e0e0e00000000f0f0f0f0a0a0a0aa0a0a0a0000000000f000f000f000ff0f03030f0f0303f0f0f0f0c0c0c0cc0c0c0c08080808c0c0c0c00000000
  | 0, 4 => 0xe000e000e000e00f030f030f030f030000a0a00000a0af000f000f0f0f0ff000c000f000c00c0c0c0c0c0c0000f000f000a000a0000f000f0f0f0f0f
  | 0, 5 => 0xf0a0f0a00000000f000f000c000c0000f000f00000000f0a0f0a0f0a0f0aa000a000a000a00808080808080808f0c0f0c0f0c0f0cc0c0c000c0c0c00
  | 0, 6 => 0xf0f0c0c0f0f0c0cf0f0a0a0f0f0a0af0f0f000f0f0f00f0f0f0f0f0f0000f000f000f000000e0e0e0e0e0e0e0e
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc718040c220c40c800b40ca20040c9200408800541c600540c200440c20404
  | 5, 0, 0 => 0xdb4804d5a1d260050c7499014349808050d20135d431d258051d234c1543480553548d08015431d231350d448d014348201350d234045431cd20050c7340414f1ce3405
  | 5, 0, 1 => 0xc74a201431e134051ce34015431d201350c72004d431cd02050c734011431cd31c51d27cd01431cd04050c73804d43482200578748d75523405c550cd08071523405455
  | 5, 0, 2 => 0xd234c5d4348d54c51ce34075431d2a0050c734071431e734050d2342315e0d235550c798d014348d02550c790d014748d00551cd20015431e334050cd01c5d4334055c5
  | 5, 0, 3 => 0x308801031ec36b50d448d31431c802a51e4340154338d01750ce34055431e920050c748d31431cd20c50c79804d431ce34c50cd08801474804c556831c8014338d0805
  | 5, 0, 4 => 0x31ce34050c7c4d01436d234051cd01c15431d2c2a51ef48d01431ee34050cd2005d4334801550c701371431cd02d5
  | 6, 0, 0 => 0x31cd01c50c748d01d60f41d234060c748d20060f31d2340600748d00550c748e34060c748d60060031d201350c748d00560c748d02b60c748d0136c831d234060031d234050c74b034060031cd2005
  | 6, 0, 1 => 0xc748d01c60c7b1234060031ce34053c31d2340600348d017500348d01550031d234c500348d08050c748d02a60c748d00c60c7a5234060f51d234066831d234067831d23406
  | 7, 0, 0 => 0x31d23405
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xf0ff044852e3002df5adebc7fff4829585282240000134da5a
  | 0, 1 => 0xfff9f96e20102ce9738cb25a59025047876823c3d411214380
  | 0, 2 => 0xf00fbc952e6241b411ebffad4c5a31ee78f800c032846081c
  | 0, 3 => 0xbb48297fb696a6920a4461c1ffcff35fff6f7acc9431660010
  | 0, 4 => 0x98e1e06e7df8c2800a5b9efedd0f1c059d2863718480477fbf
  | 0, 5 => 0xde48296e70f008c2025bdfbfa9861204912863ffd7f9614b88
  | 0, 6 => 0x3cfff39f5fe5afcfff47fff96b73c48177dbde
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe0fe007fc0e7001fdfe00fc7fff80807040003fe020034feff
  | 0, 1 => 0xfff1f07fc0403fe0739cb0100000000704000383c001ff0380
  | 0, 2 => 0x1f01ffffc0e7001f801cbfd00007e31fff8f807c073800001c
  | 0, 3 => 0xff80807fffffc680000001c1fe0fe31ffc0e73fe0739ff0100
  | 0, 4 => 0xfff1f07ffff8c6805fffffffffff1c07fc0403ffc7c000feff
  | 0, 5 => 0xff80807fc0e00000001ffffff1a71700d00a73ffc7f9ff0380
  | 0, 6 => 0x3ffff39f5fefffffff07fff403ffc201ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 54 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 54 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 54 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 54 then wireAt i else 0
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
  | 5 => 18
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdba06a329c175748434ce06b36fa02be
  | 5, 0 => 0xe4fac21be292339dd640d3c6c093b47ea828d88ca00ddc398f5fb4df7b1901bf795292f6730a8292641c84cb60dbd0ff6085567049a5ccad480b13b74006344428402ab70f0260ba
  | 6, 0 => 0xdf9b2bafdd329d31bb341e1278f12a1a77130625
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8410048100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x54
  | 5, 0 => 0xa6aaaaaaa
  | 6, 0 => 0x2aa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 75 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 75 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
def pairsG : List (Nat × Nat) := [(0, 1), (0, 4), (33, 1), (2, 3), (2, 6), (19, 3), (35, 3), (8, 9), (8, 12), (41, 9), (10, 11), (10, 14), (10, 42), (27, 11), (16, 17), (16, 20), (19, 17), (49, 17), (18, 22), (19, 23), (24, 25), (24, 28), (27, 25), (57, 25), (26, 30), (26, 58), (27, 31), (32, 36), (33, 37), (34, 38), (34, 42), (35, 39), (35, 43), (40, 42), (40, 44), (41, 43), (41, 45), (59, 43), (48, 52), (49, 53), (50, 54), (50, 58), (51, 55), (56, 58), (56, 60), (57, 61), (59, 58), (59, 63)]
def r1sG : List Nat := [0, 0, 33, 2, 2, 19, 35, 8, 8, 41, 10, 10, 10, 27, 16, 16, 19, 49, 18, 19, 24, 24, 27, 57, 26, 26, 27, 32, 33, 34, 34, 35, 35, 40, 40, 41, 41, 59, 48, 49, 50, 50, 51, 56, 56, 57, 59, 59]
def r2sG : List Nat := [1, 4, 1, 3, 6, 3, 3, 9, 12, 9, 11, 14, 42, 11, 17, 20, 17, 17, 22, 23, 25, 28, 25, 25, 30, 58, 31, 36, 37, 38, 42, 39, 43, 42, 44, 43, 45, 43, 52, 53, 54, 58, 55, 58, 60, 61, 58, 63]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [65125579030785]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 133
  | 6 => 796
  | 7 => 503
  | 8 => 34
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x761afbe070b0a92e6ed1faf26db82b736d05163e6bd8b8136ad52c306a20b1336a0153b268954f3568301be165d43b2a638663145ee9c17e5df29e175aa0d890591fd7ea58c66b465674d974552752f95486b9c8531e4115523c64f0520114ec5191cdc3503a522c4ba9d3944b48be894aa9683f49a20f4d498f24d743db8114405d99ae3ee260a53ed7163d3a66654737c4424d377d550c377c4b013090d774305209ce2f9e0ee42bc6ccf92b2025342a8619f7280e389427dff08726b20c68209ef850202215df200a6dfb1c760a721add223c1a532a721425164313c1caed13a1d0af0d213aee07fdc6b1070dee7b06f786ca015294d5009ea894004b9c94
  | 5, 1 => 0xf90360c5f36ce76ff198855cf0d1d188eeabe66ae9e52fb7e785095fe3c3919ae36c3802e2e9777de2d8aedde275149be22d262ade68e372dda24e6edd1a5b1cdccd9237d2106174d1f262f0d0a4dc75d0044344ce608396cba49ca0ca5b5c04c85df798c626f1bbbf6da3cbbd444f2cbc17f101ba346190b658be58b5f4bb75b5e3eec3b5a82bdcb4db7fa2b434601db34e2ea8af2aa0d3ac0e60f0ab3482eca9fc47a6a73ae25da5668be79f36a4059aebf8b19ae8a12d99ce5dc599bd0b2a96e03c87922cc4e88fa29fbf8f4176b68d9d372a8d6d20ac8aa59e3589fdc4538737c2c2836aa76e81b32a0280d0106280aeda407e6596317cd01e51770a69c1
  | 5, 2 => 0xfee830eafd30b37efb8ce045fa049c1ff962d65f
  | 6, 0 => 0x151b48d314a1cfb5146a44261411bdaa13e889c513a7d65e138d7ee11350867912b7be211182c6e9118011c210ee966510dad04710da9862108dfb001049dbe50fd3d8060ef87a470eb666580e615dc80e3592780da2053a0d8687440d5091710cfce16c0c991db30c8310380c76b2fc0c5be1980c2387bb0ac0be340a79bee60a097ad40a07784409ea47b109c4cc4209aec156097f4255095022a3091534c508eb11d108c07176080be2c50784074c06fade3206a5dad80670b57b05d3148b05a617bc05810d2f0573298d0567fa51054819710545f51c04ad5dac0463cec10462e13503fe10b503a9e6a00334891e02c256eb027b432e00deecc100331a62
  | 6, 1 => 0x264570c025eb7b9e25eb29f22562696725272f9b24ec15a824ba5538239f7898232a0c2122fc893722e4e37422b577c8226f084f223af35121f0559321e938f621dc168d21d6d2582144cc8d212acd6b210a657020d3d93220d35b4c20c3fe2c203f2ac82039fdd7201ff6092014b8841fbbaa661faf4e611f739ae31f118f3c1ed2190f1ea7e76f1e44f6091d7550671d62fcac1d5946d41d3fe4641d3ed48e1cc96ab41cc613301cb356241c7283ac1c47a89d1c278e811bdc203c1b2db0c519f7a8a219ecd0ff19b01e5c19af0e96196a0dfb18e348b818de54db18917f94185ae160184ac7a21795125817744cf81658ec56160f3cbd15e9c523152bd00a
  | 6, 2 => 0x38650d42384e102a3837a2003812817f37c160c637a07e2a37682bf9371fff31370418c436d9930836ba470a364134b435e23bea35bd9f703502ba7d340c055d33bf6f82338dc01b336244373342e2e632b9d01932998b1f32637ebb32008a293194c23a3140e9f630cbeef930bf5dbd307c371c305bb51230341d6c3022c3092fc80fa22f92a96d2f89bd162f16dd022ec74e062e8e7d722e41a82b2d11f4ef2cfd4cb22cb0be4c2c9221e72c6a91792c2932a42c1701f52c03ea872b8ad2742b1ed7f72afc2a3f2aef28452ae868082ae33e892a0b41e2296aeeae294cfc6728ebeb2e282ee93e27e213f72732ef8026f8336326f7b5b5269ebefc2675e936
  | 6, 3 => 0x4de7ca974db9c2c54d7943df4ccb94924bf0c2b24b3334694b3060ba4aed9eef4a9cb6bd4a70c6a14a4557164a01e9b949ed531c49bb56c149aef55f499b52454947355048b02b114892e826481c977a480463be47b0d43a4798997147890a41478836634762397847610a6f4717e5ee47002c1946f6bec946b1fac5461c0ba245f52ae245c4616d44bf6a314421a80f433fa33f42d567a841e115bd4197cdb1417c5d42417ae7e74132ad3240af26a14098909f40599961405380cd401912e63fda45403f6b1e0d3ebf5c103eb076c03e5524fa3e2392583db999d53d3e0b653cf58d303c6c359c3b97b0ca3b3a508c3a38fc6b39cae7463981f4fc395f96ae
  | 6, 4 => 0x613519886130f73c611a093560d4322560d274e95ff2ab2f5fdc5a085fb4db715fae7b465f4b7adc5eab043a5e941ea35e8475ba5dccc0115d9e8de65d03b9ec5ce42dd15bef18b95b47c9e45b2ccf515b141d745b0a17b25ad0f9fb5ac80da45a40b6a75a2cc3f4592a4abf58ebe6a858d7e68458ac9326584b1bb357d8b51657cb27ca576d2bdd56c1f2db559d70d8559b095255852e0a55815198557784d6542a3bbc5428bcff5336b8fd53206485531098e052ff7b5d51b439c450579853502268c04fd63c634f94a12f4f88a1e74f5a6fd74f2fdf824f2cf1304f0fbf454ee02dc94eda045e4ed591294ed4afe64ec63f784e6a9c174e5f51af4e2f66ed
  | 6, 5 => 0x75482a50752b507674e05fdb74b13bf6736c3eab734eb67d73304e4973241c6272d87a34723ff34271a877d97199af0d7185bca8712651f170c4460b706b7940703bd37270259ab47021ff986fa51e8b6f0092436ea170016e7d846d6e4f82836e13b8366df384186d55df3e6d51290c6d2d21246d19a2926d0b3b426cef22496c62451b6c5e9d666bc2a1ba6a64b1d76a2c09ed69627b6268e6e194687c5bf36873b16a682a219667b86005676ecbc2675d9f526750c41e6724a55566e4cb6d667b89e26607dfb5654da478650a986e64f83f6464ef0a7e64b620e06412729763e8e7d0630292db62d8cb5d62a67c8762874d60628562b1627b8a146142b9b0
  | 6, 6 => 0x8be73fa38b34a47b8af32bff8a7a9db889740419897085be88b1ba0b888a45368888a2cb8882796087f0511687846d87862eae4f8604fe9385cc621c857ae7078575735184bd5b5584b0bada84952cea8490d644844be85c8449668e83fd490b830151a382ff72158277192482290e9781b32a02819b4b088182b759816954e980ebca7980c5a2ed80c37e988095c4a28073565a804f11817fd3c6617f5b88137e78e3fe7e6c2e5c7e6b005c7e5126a67d7f8f387d68889c7d4066e57cd01e517cc86c177ca1bd6f7c8d51b07c03a7627bdfce387bba2dba7badea667b3592ae7a2269da78f9477078b9448077a0a24a776a2b537736eea37708f46876fa9cc9
  | 6, 7 => 0xa3c502e8a3aa8a42a3a81e18a3868c16a34fd1cea3151070a2ed8674a2dee76ea298a4bda27c6a53a2753f31a24744f6a17ca737a172db3aa02ac64f9f4e632f9ea6c2f29e626cf09e2dbe589dccd3d09cfbd14e9c99b40a9c224ca49bded6e69b726d579b52b2589ae36f199aafff8f9a42f02f9a40fedb99cb321b992c3d6a989e750f985f075a9795112096dd110f9602884695bde9ff958dbf9b957f42b2956a5a7b9508b3e094d62c7994ba7f1f942750119424117593e16aa7934f2dc492f6b09392d67fed92ca3ece92b50c7c91fdb4dd91d7069f91813d5e90584bd49048e8fc9016c9598eaf31548e8f081c8d71ad8a8d1e824a8ce6acb38c086787
  | 6, 8 => 0xb9a1b450b9859354b8a2345fb88f1005b87316acb815073db7c5596ab792a617b763de43b73c469db635e234b6187b80b5e3eec3b5a38e03b58cdd66b541d441b533f09fb4be85ccb36aadb2b324fe99b2a00218b2831dfdb22f7bd1b1136b13b10ab2aab102daefb0167aacafedb434af81c9c5af7ea0c3af3e8a8faf272989aeb1faadae651889ada43efcad81abe0ad818e10ad40cc1bac638bfaac637b96ac0e60f0abe61769ab94a992ab8a10aaaaf860f8aade38c3aaa346bbaa44d782a9e4dfeba97bb3e2a9015025a8a6d92aa88f7e6ba6eaefdba6661967a5da4240a54674b0a4c46b8ca4bc745ba4acb5aba4a14780a41a194fa402fa5ba3e292d5
  | 6, 9 => 0xce8e225cce7d04d9ce766a17ce6a62a9ce4f4ae3ce12a4a5ce006666cd029b64cccc8a9ecc86da42cc43ba15cc334abecbf6981bcb51ca87cb347149ca523962ca011952c9519f0ac85246a6c803b5f7c7e3c5dac76e4c2ec6bcc5edc6b0bde5c626f1bbc607f014c5ee501dc5b523b6c582e40ac576664ec50cae53c4f074e4c45ac750c3ad355fc34e45f3c3409628c3404222c33f8a11c2c2898fc1fd94bec1964000c18412e0c1438dfbc13bbc25c13a3941c121ee93c07b2f9dc007bf31bf3fcb31beb94159be8ebb71be1c63a8bc9980eebc4585d5bc43d74abb9554cdbb3f33fabb36abccbadaa50dba5621fbba4fdb03ba39020eb9ca41e6b9aeb3f6
  | 6, 10 => 0xe101f31ee0cb2df4dff1c629dfb141e9df4a8428df4942a5de4b633fde3a34dcde3480bcde026f3ddddfa147dd8e5cf5dd580b4fdd10cae8dcd3ad96dcb2a304dc6cee84dc51bba1dbf3d042db6628e1db3264eddb23ff99daba50fada79bc26da3fbdddda11e004da07a48ed96a2915d951adb5d947d6bcd7e1cc10d7a2db09d7328f67d70a00afd6f3b692d6d828a2d636b048d61631a8d60d5a50d59bfc3bd4eff3c8d440beb0d436cf52d3de86efd3af67b4d362a44dd2b65212d23889ebd222218ed217c42fd1fbba63d0b98d7fd0a4dc75d094225ed000bef7cfeb0639cfd59828cfd29977cfbf8630cfa6467bcf93d6a0cf6ae6fbcf16e621ce905f94
  | 6, 11 => 0xf65e2a99f6045146f585ad9ef4fbad49f459523df4567f24f421cbc3f3ea5d73f3c5c504f2962ebaf1deac57f1165178f110280df02ec572f02bbb01f0244f72ef9917deef6fa907ef4b19afee5322d1ee108515edde2a89ed8ac93fed644c6fecfed277ec55cda9ec12929beb9e1ad9eb6474eceb1a9bc8eab6bd44ea72c138ea3b5d21e9e6f7e9e9c4d5cfe9200cc7e8829fbae83e85a5e7fc7670e7e5867ae7b1ad2de756418fe74e08bce68f2b45e64c55b1e6330409e563d517e55a1beae50d3a86e4e004dee4db98e8e4969750e47e070fe38763b5e34e74c9e313be0fe31268b8e2a22ed1e2765d23e1c1513be1abb9bde1856931e164f719e103b05a
  | 6, 12 => 0xffe602bdffc21017ff74fe66ff0d80a2fe2c1ca4fd782a87fd30b37efd03f230fcfe3153fc02cecffbbc7d94fba10950fba0428cfb964055fad3ffe0fac5e212fa99b34efa9321d7fa5536aff9adc6faf9a8b337f9963cc4f9156a32f8fd18b4f84acf01f7aac0bdf72a28c9f69e9d1f
  | 7, 0 => 0x241a19e723bebf21235a193a22f2b39022687957212bd53220c3fe2c2039fdd71f97a2cb1f601c511f0415921ed943511db36f6a1c91f0b51b9b06e31b96e86119728323196939d2194d07b4189246be17941e37168319a41658ec56159b56a615303b8814c25be71435991e14352eb413ec0a3313b478a211f546a6106602d20f88aeee0f52f7e70eccb7400e62c7b30dd0f89d0db6ae630db3a33c0c11c00d0a5133e109d69a7109c8d28f08bba70d0801277907852a5a07540f080670b57b0626d89105a02dba058c8cb80545f51c0544cdf604dec3a60499b2c103edab490346c6ec02f5fddb02c7e1c601dd076b01c0cf2f00f26ece002f4827002e4456
  | 7, 1 => 0x409f8ab440971809408d44064027bccd4004728e3ff9d5ab3f1911403ecbcf6f3eca17bc3e22f7d83d7b1e3a3cc117773cb817103c5cd0913c05e1c63bcc4b8e3b8c25f93b41294f3aefec363a9cdd1a3a36cad538f32a203889bf72386dc6753849566837c160c6376a4f6935db239335895b04357365643547cb62352ef43835031cd034d1c21a34bd92e3335a9b0e33513a6032b9d01931c32ec3315f0dca30bf5dbd30b17a1b30a941483092a0e2300c253e2ff00c9c2f57be142ee8372e2e00a7792d6782ad2cfda1512cf45da32ceb381e2cc710002cbbaac62aa9504829f7564d28f2496d28a5bcb426b60929257200952563fe192538d78524c4815c
  | 7, 2 => 0x608a602b6013f45560124fe05faaa4325f10dd595e5337df5e0c87405db7a25f5d3edab75c7dc4e75bcd8fcd5ac80da45a910ab559bf3e13597ff8b957f3a3ab57c46348571071d5563d6c9d563a3637561e30b355fdc57d55e7a0d6538ed0be537f76e65320648552e2f8d752b235145271400e526f455b51b439c45169512f50c1bb7d509f8ca34fddd8694f2308104ef3597f4ee02dc94def43ed4dabcdca4d7943df4d2f3c8a4cfebf194c11abda4b8b4c2a49d837ae49c137dd48be36e948a30f48480463be47e5621747b0d43a479295b9470ecdb246cd9c50465969df452bb7f64433319843cfd0224317ab4442ea7fa94298d5fc417604ab40c92568
  | 7, 3 => 0x8682d83b861a5c8185db4289859d96c6857f37778547b55084fccbd184689b4d83896c4183490ab0824f20f68130b34b80c37e988077f7197f559c8a7f2d59fd7dd7bdf57c3a52057b7c8fb07b4d097e7a98c06579ff8fe979fc07f678e4f5a277b25d08776a85b4773a3b4c76abcfae75a3370773eac0f8739f2b3971e3fb2171cfa26f70f15046705ab05b6f36b6b86f1f7e7a6ee55b736e13b8366e0cb12c6d7b8cdc6ccb22516cb455396c96dad26afb3f026ad54276687c5bf36874221a686021f667e36ec267d35725679b211f6753633c6722ad0067108e5267103ec56671e414664a2e4d6608c413655e0be16525ac4a6438425e62df652162125aeb
  | 7, 4 => 0xa5dd0329a5c07eeda57cea9ba50f6f2da42a80b8a3ac4ce7a32c9765a304b735a2753f31a1f4e361a022680c9f1d56679e626cf09e60f45a9deb9d439de491ff9dd97e959cee05e09ca6bdbc9c26fc249bea8a5f9bca85189b8d905f9b8b6b209b0e75849b0a60c19b0132a199d4553f9972845b98fd6fd7988b180e9839f57d97a095a997941ecf967edfc8966e67f095feb81b956af0e4956a5a7b955b050b95495973952bd6ec94dbd1b49492ddb29244de8390dec3a2909436919048e8fc902d5b0c8f0950aa8eda536f8d8425078cea63e38cac4f718c5859c38c29f8e18c0b847c8b8c33598b3625d889e954c8895dd9a188c8f860878389bf868acfaf
  | 7, 5 => 0xc82a4e78c6b0bde5c66c1ee5c660988fc5f4e2d0c5ee501dc3753fb4c3101f35c2d474bfc28c98a4c2157f87c169a7a0c088584ac026c9e4c001045bbfb0bb14bf75efa6bebd2cbbbe620e8cbd15572dbb9f4a6ebb969c62bb8d2bc0bb70a784bb5f66ffbaf4e799ba427f45ba2b822dba11faf3b9daa94fb8b93da7b8b4dfccb6e02c80b6498d71b5c668b8b53fb63ab52d978cb523cd87b5111350b37b151bb275c1e6b2554b98b14a7c74b0bd8805b0b06ff8b084e60eaeaf7316ae08364cadf62d26adf473f8ad7136f2acd99b96ac840cc0ac584a90abb1a6e8ab7128a0aabb0592aa6baa8ba9536d8da8aceb64a86f1acca7de7870a77db8c7a5ef21d7
  | 7, 6 => 0xe59e6d1ae50d18f3e4e004dee4386609e3c8fa22e3412cc1e2afe6ece2a22ed1e27a972be183f5d5e173acfee128ecdfe0cb2df4e08821eae061e7bde010dfbadf47c1a2df1c1212ddda770fddaadc85dd88a1d8dd09d483dc51bba1dc06615adb7c6105db4ac3addb3264eddb2c04c2dada05f9dac958abdabcacbbdab6ff36da288db6da067d68d982c8fbd916e5cfd80e38fad7c5a81ed7bf7eb3d77ae2dbd5f72ec6d35f5289d2c7c583d2b37aa2d271ba71d24ac501d16613ead11892ced111535ad0bc3a17d07dc621cefd33afce8e225cce16f6e3cda49f1acbbcb7cecb78c448cad7f953ca62e07fc9d81675c9ad816cc90dcec6c8d430ccc87c4895
  | 7, 7 => 0xffb3f673ff37a300ff123350ff0a3806fee73185fe7f2f72fdf4a2a0fd76da79fd1304b1fcbe9363fbadfa39fab21684f9ceb022f9a8b337f8ec2452f8d80eccf80adb2cf8037aa5f46969daf303c3f4f1dccc71f0ef3257f08a2e90f06727cdf0457ffef02ec572efb5a3deef2e9b0feee8ad45ee9b0dd6ee18b783ece046c1ec663512ec4ae460ec01c0ebebf3dd49eb7c0bb4eb5f51f7eb406b8feace13c6ea7e1bbfea5d0618ea2a9a5cea079399e9e3dfc4e9cd0bffe9877a69e9430aa7e90f7b20e8f3ed30e8a202a5e78c552be72b167be6c17bf1e6527f1c
  | 8, 0 => 0xf9554771f61649e1ee12c54deab44034c708d5a6c43bc065c0a94172bc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959311a7b38302b3d662a89ff75df820a75d017f514e31041e46d95771448b58423ef2c9303e51fe3b3ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d0bc672780566de44
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000cccc000088880000aaaaaaaaaaaaaaaaffffffffaaaaaaaaf0f0f0f0f0f0f0f0cccc0000cccc0000cc00cc00cc00cc00aaaaaaaa00000000
  | 0, 1 => 0xffaa0000ffaa0000cccccc00cccccc00ffff0000ffff0000ff00ff00ff00ff00cccccccccccccccc55555555aaaaaaaa888800008888000000000000ffffffff
  | 0, 2 => 0xffffffffcccc0000cc00cc0000000000cc00cc00ffffffffff00ff0000000000aa00aa00aaaaaaaaffaaffaa00000000cccc3333cccc3333cc00cc00cccccc00
  | 0, 3 => 0xeeaaeeaa00000000ff0000ffff0000ffcccc4444cccc44445555555555555555aaaa0000aaaa0000337733ff337733ffffff0000cccc000033ff33ff33ff33ff
  | 0, 4 => 0x33333333cccccccccc33cc33cc33cc333333ffff3333ffffeeeeeeee00000000cc00cc00cc000000ffffffffcc00cc00dddd5555dddd5555cc00cc00cccccccc
  | 0, 5 => 0xffcc0000ffcc0000cc88cc00cc88cc000000ffff0000ffffff00000000000000cccccc00cccc0000dddd0000dddd00002222aaaa2222aaaaff00cc00ff00cc00
  | 0, 6 => 0xff000000ff000000333333ff333333ffff000000ffff0000eecc0000eecc0000cc00cc00cc88cc88eeee0000cccc0000ffffffff8800880000ff00ffff00ff00
  | 0, 7 => 0xaaaaaaaaffffffff88880000aaaa5555aaaa555500ff33ff00ff33ff7777ffff7777ffffcc00cc0088008800ff00cc00ff000000cc000000cccc0000
  | 0, 8 => 0xaaaa000088880000ffff00000000ffff33ff33ffffffffffcc00cc00ff00ff00cc880000cc880000cc88cc008888000033ff33ff33333333ffcc0000cccc0000
  | 0, 9 => 0x33ffff0033ffff9999999999999999aaff00ffaaaa000033cc33cc33cc33cceeaaeeaaeeaaeeaa8800880088008800aaaaaaaa55555555ffff000088880000
  | 0, 10 => 0xffff3333ffffaa880000aa880000aa55aa55aa55aa55ffffffff55555555ff00ff0000ff00ffffff00ffffff0000aaffaaffaaaaaaaa55aa55aa55aa55aa
  | 0, 11 => 0xff00ff0000000000000000ccccccccffff0000ffcc000033ff33ff00000000ff880000ff880000ff00cc0000000000cccccccc333333336666666666666666
  | 0, 12 => 0xffccffccffccffccaaaaaaaa888888880000ffff0000cccc0000ffcc0000ffccffaaff00ffaaff00eeeeeeeeeeeeeeeeeeee0000eeee00008888888888888888
  | 0, 13 => 0xcccccccc88888888ffff5555ffff5555ffffcc00ffffcc00ff00ff00aa00aa00ffffff00ffffff00ffaaffaaffaaffaaaa00aa00aa00aa00ff00ff00ffffffff
  | 0, 14 => 0xcc00cc00cc00cc00000000ff00ff00ff00ff00ff00000000cc00cccccccccccc88cc88cc88cc883333333333333333cccccc88cccccc88ffff0000aaaa0000
  | 0, 15 => 0xff00ff00ff00ffaaaa2222aaaa22225555ffff5555ffffffaaffaaaaaaaaaaaa00aa0000000000ffff3300ffff3300ffff0033ffff0033ffff2222ffff2222
  | 1, 0 => 0xffffccccffff0000cccccccccccc0000ffccff00ffccff00ff00ff00cc00cc00ffff5500ffff55000000cccc0000ccccee00ee00ee00ee003333333333330000
  | 1, 1 => 0xff00ff00ee00ee000000000055555555ffff3333ffff3333ff33ff33ff33ff33ff00ff00ff00ffff22222222222222220000555500005555cccccccc00000000
  | 1, 2 => 0xdd00dd00dd00dd00ff33ff3300000000ff00ff00cc000000ff00ee00ff00ee00ff88ff88ff88ff88ffccffccccccccccffffffffcccccccc0000aaaa0000aaaa
  | 1, 3 => 0xff33ff00ff33ff00ccccccffccccccffffff7777ffff7777ffffffff111111117777777777777777cccccccccccc8888555555550000000000550055ffffffff
  | 1, 4 => 0xff00ff00ffccffccffffff00ffff0000ffffffffff000000ffffffffff00ff00ffffffffffff0000ffff000000000000ff22ff22ff22ff2255555555ffffffff
  | 1, 5 => 0xffff0000aaaa333333333333ffffaaaa0000aaaaaaaaff33ff3333333333ee00ee00000000000000ffaa0000ffaaffffaaaa000000003377337733773377
  | 1, 6 => 0xbbbbbbbbaaaaaaaaccffccffccffccffffffccccffffccccaaaaaaaaffffffffccffccffcccccccc00ff00ff55ff55ffff00ff00ff55ff553333333300000000
  | 1, 7 => 0xccccccccffffffffffffffff00ff00ffaaaaaa00aaaaaa00aaff00ffaaff00ffffffaaaaffffaaaa00ff00ffffffffffff33ff33ff00ff00ffffffff00550055
  | 1, 8 => 0xcc00cc0000000033330000333300000000eeee0000eeee5555000055550000ff33ff33ffffffffaaffaaffaaffaaff00aa00aa00aa00aa0055005500550055
  | 1, 9 => 0xff000000ffbbbb3333bbbb3333eecceecceecceeccff00ff0033003300aa88aa88aa88aa88ffffffff88888888ffaaff00aaaa0000ff00ff00ffaaffaa
  | 1, 10 => 0xdddddddddddddddd333333337777777733333333ffffffffeeeeeeeeaaaaaaaaffff1111ffff111111111111ffffffff00ff00ff00ffffff0000000000ff00ff
  | 1, 11 => 0x88888888aaaaaaaaff11ff11ff11ff11ff00ff33ff00ff33ff00ff00ff00cc00ffffffaa00000000ff00ff00ffffff00333333332222222200ff00ff00ff0000
  | 1, 12 => 0xffff0000ffff5555eeeeeeeecccccccccccccccc88880000cccc8888cccc88883322332233223322aaff0000aaff0000ffffffffffffaaaaff00ff00ff00aa00
  | 1, 13 => 0x55ff55ff55ff55ffffff3333ffff0000ee00cc00ee00cc00aaaaffffaaaaaaaaff00cc00cc00cc00ffaa0000aaaa0000cccc0000ffff0000cc88cc8888888888
  | 1, 14 => 0xee00ee00ee00eeff00ff0055005500ffff0000ffff3333ccccccccddddddddffffffff333333333300330033003300ccccccccccccffff000000000000ffff
  | 1, 15 => 0x5500550055005500005500ff005500ffffff0000ffffffff00000000ffff000011ff11ff11ff11ffffff00ffffff00ff00ff000000ff0000ff00ff00ff33ff33
  | 2, 0 => 0x4444cccc4444cccccccccccccc00cc00ffaaffaaff00ff00000000003333333300ff00ff33ff33ffffaaff0000000000ffff0055ffff0055ff55ff55ff55ff55
  | 2, 1 => 0xffff5555ffff0000ccff0000ccff000000ff00cc00ff00ccee00ee00aa00aa00ffff4444ffff4444ffffffffffccffccffccccccffcccccc3333330033333300
  | 2, 2 => 0x33003300330033aaaa0000ffff00000000888800008888cccccccccc88cc88ffffcccc000000004444444444444444eeeeaaaaeeeeaaaabbbbbbbbbbbbbbbb
  | 2, 3 => 0x333300003333ffffffffaa00aa00ee00ee00cc00cc00ffffeeee00000000aaaaaaaaaa00aa00ccddccddccddccdd00ff00ff00cc00ccff00ff0088008800
  | 2, 4 => 0xffaaffaabbbb0000bbbb0000ffeeffee00000000cccccccccccccc00ffffcccccccccccceeaacc00eeaacc00eeaa0000eeaa0000ff00ff00aa000000
  | 2, 5 => 0xffffff00ff00ff00ffffaaaaffff00000000ffff00000000aaaaaaaaaaaa000000ff00ff00aa00aa00000000eeeeeeee1111111111111111cc000000cc000000
  | 2, 6 => 0xffeeffeeffeeffeeffccffccff00ff00ffffffffffffff00ffffaa00ffffaa000000ff000000ff00ffff8888ffff8888ffffffffaaaa00008888888800000000
  | 2, 7 => 0xffffffffffaaffaaffccffcc00000000ffffaaaaaaaaaaaaffffffffffffccccffffffffeeeeeeeeffffff0000000000ffaaaaaaffaaaaaaffffffaaffffffaa
  | 2, 8 => 0xff00aa00ff00aa00ffffffccffffffcceeeecccceeeeccccaaaa8888aaaa8888ffffeeeeffffeeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x187c040102a81c3c030581540e030e80438a0701814361a50386406050c285c06020b015406020a81410a0d0a00c161350900c040102a81c18030881541a030801410a070780c1c05506830060b05280c02050482140e03030040aa040180802005
  | 5, 0, 1 => 0x38b0062b02a81c062a0087140e030081452a030101430085038a006020e283418030289d40e0d018980aa03008144a08501890040102a83424030701540e030108c0aa070c80c2c0551100c041602a81c1a030286940e031080438a070180840055
  | 5, 0, 2 => 0x38d4062002a81c06340081541a031007010a0d018b80a0850680c660504281c06210081540e03190040aa03010580a0050380c02090e28c406020081541a030581460a070187402055018082c0504281c5e03008714062e0286c10a07018800a2d5
  | 5, 0, 3 => 0x18800a1b04281c800300815428030586c7ea040380c020950c80c02050428dc060e0282147c0d018040aa07018a80205503830060b1ea81c0602028f140e030081476a070180874055038e4060202a81c06201c01540e0d0188026a071b80c0a365
  | 5, 0, 4 => 0x3920060102a81c06010291d40e03010540aa460600c160551f00c020504a81c6e031581540e030107030a070680c840550380c040522a80c04440282141a031001410a0701804382550380c860102a81c06420286d40e030081412a070680c0a415
  | 5, 0, 5 => 0x380c04050c281c1a030594140e03008149ea0706830064e503900061602a81c06050486140e03008144aa03010800a0850380c164d02a81c5e030286140e0d018b838a070680c0a4c50380c960225281c06020b07140e031706c38a0d0600c16495
  | 5, 0, 6 => 0x1808021c04281c06010295d40e0d0188038a070680c5c05503834063302a81c06010295940e0d0182caaa540a00c161b5018800a2d04281c06020b01540e030b01412a070c80c021c5038dc060e0e2834a6030581540e520182ca2a040380c5c1b5
  | 5, 0, 7 => 0x3974060102a81c062e0282540e031001436a170680c2c0550380c2c0512a81c060202971450030101410a072d80c0205501880700504281c06061d01540e5a018080aa0d018802608506830065902a81c06050c09546a031001410a070683006585
  | 5, 0, 8 => 0x7018088805503834062002a83406052082141a030a814bca2f018040a085
  | 6, 0, 0 => 0x39b418030101580e0d3600c161c6039ac6e030587180e6a0182cd22d60680c16440282181a680182c0a0860399c06020081580e0d018040a66603830060b0299580e0c0182c0a6460380c16020087180e0c019883660603834c6030587180e0c01988c26060383418031581580e520182c0a5f6
  | 6, 0, 1 => 0x3850060b010718180312184160560383406730081580e0d01804c01c60380c04010292981803058705a086038300605129c980e0d0182c0a45617830060b0282180e0d0600ce20560000c04010282140e700600cde0560b81c1a030081581a0c0187c16056039b818030581580e03058080a5f6
  | 6, 0, 2 => 0x2030060b0100180e0c0182cfa1c603834f803059ed80e280182c04056039e818030581580e790600c1605603834ce030286180e780600c160560380c04010286180e0305814ee2d603834060b0e06180e0d3500cd2726069a0060b029d980e750182c040560600c480b0286d80e0d0182c0a746
  | 6, 0, 3 => 0x3a0c18030587180e034082c0a1b60383006053920980e6d1b80c160560380cc2810581580e0d01814e477603830060200871808073180c161b603834180302a0180e0305870fe2d603834060b0a81580e2f0182c0a7f60600c16050482180e0c0182c0a7e606830061c3902180e0d0a00ce6056
  | 6, 0, 4 => 0x3948060b029fd91a0c01814e408603a300602029c980e0d4580c1605603834060102a2980e0d3600cde0560380c1605049fd80e0d01870e47f603830060b0da2580e0c01a200a09603a1c18030101580e0d3a80d0c05606830062405815808073600c161b6038350a030081580e840182c0a1b6
  | 6, 0, 5 => 0x383c1803029c9922190600d100560383050030101580e0d4a00c160560383526030081580e0d0192c026060380c04010b01580e0d4900c0205603834064b0592980e0d0182c2c1c6488340688029fd80e8d0600c161c60383006053924180e0d018080a186038351e030581580e0c0182c368e6
  | 6, 0, 6 => 0x383418034f01580e67018040a2d603a741803058159380d0600c1605603834060102a6d80e0d0600d340560380c16010e0b580e0d4200c16056038bc060b0081580e0d01a04160560380c1c02008158a80d0600c1699606830060b02a6180e0d01a5c161c6038352c030581580e0d4a80c16056
  | 6, 0, 7 => 0x39a81e03059a5946a23a80c160560201c1a030098180e0c0182c363f6039b0060b0286d80e0d5080c0a72606850060b02a8180e14018082c05609030060b0101580e0305814be2d60683006860282180e0d4f80c0a72603900280305815922070680c021c603a340605391fd80e6b1b80c1c056
  | 6, 0, 8 => 0x201c1803059f580e0d5380c1605603a986e030581580e0d01a180a7f65283428030581580e0d01814e45f60380c02050d98180e750182c0a2d6039b818030e1c980e03058040a0960383406010e1c980e140182c382d652050060b0101581a8c0182c0a086038bc28030581580e0d0600cde1c6
  | 6, 0, 9 => 0x680c48ab0581580e0c0182c3a1c60383418030707180e0c0182c0aaa63400c16020282180e140182c0a0960383428030e1c981a03058800a08602030060b000b59520d0a00c1605603834180302aa180e0d018082c0560380c16050d86180e8d0600c040564883406880081580e280182c0a2d6
  | 6, 0, 10 => 0x3830060b02abd80e0d0600c0aae60380c04010287180e0d0600c16ad603830060b0d87180e0d1400c0a7264883428034401580e0c01984161c60383006623002580e8d018040a726038355803029c980e0d3600c160560b81c06020081580e0d3a80c0a7260600c0a1b3902180e2f0600c02056
  | 6, 0, 11 => 0x3ad450030101580e0c01988046060380c0a1b391fd80e0c018040a09603834060b0286180e8d0a00c0a7260383006210587181a0c0182d683f60201c18033786d80e8c01814e42d6038341803598158620d0600c1605603834060b02ac980e0d5880c1605603830060202ac18080d0600c00726
  | 6, 0, 12 => 0x600c480b0101580e8501808020565f034060b0297d80e0d3500c16bd60380c16bc0286d80ebb01808020560680c16055d17d80e0d0182c38ba60683006200282180e03058580a1b6038357203029c99700d0600c160560383406860081580e0d0600c16b760383006b601015946a20182c0a7f6
  | 6, 0, 13 => 0x683006240298180e190600c0a7260398c062e0286d948140182c0a2d6069a8060b3482180e0d0600ce61c64881c06010286d96a0c018080a08603834060b6130580e0d0182cd2c060383006bf010158440701808020560383428034301580e830600c1605609030060b028b581803058144a086
  | 6, 0, 14 => 0x3830060b02b15946a20182c0205603a54060b0101580e03058144a7f603834060b0b01580e8d0600c16056039b8180305b1180e0c01a200a2560380c02050d9c981a120600c0a7264883508034401581a0c01a200a6660383586030581580e0325808020560383406010297980e0c019bc0a1b6
  | 6, 0, 15 => 0x385006050d9c980e0d0600c165164881c1a030081580e0d0182c0ac763400c160516821818030581504086520342803029c980e0d01a5c1605603834060102b1981a0305814ee08603a10060b01015818350182c0a08603834060b5e01580e034082c040560b83418034401580eb5018080a7f6
  | 6, 1, 0 => 0x6501c1a030081580e0d01a040a60603b24060b0286d8080701808020560680c161c3f82180e0c018380a1b603835900305815946a20a00c160560201c18030586d80e7c0600c161b6069a82403059a581a0c0182c260860383432030081580e0c018a8161c603830060b028a580e0d4600c02056
  | 6, 1, 1 => 0x380c02053002580e03058040a25603834060102b2d80e6a018080205607830060b0282180e0d3400c161c606850060b028fd80e0c01988c02d6039b81803029c981a68018800a0860380c16053fa0980e0d018040a7260600c16054802181a6801814e40860383418033781580e0d3180c5c056
  | 6, 1, 2 => 0x380c16050dae980e7a0600c0a72603830060b6701580e0d6480c160560380c16053fa4180e780600c0a72603830060b0e81580e0d0600c1c056039b0060b010159480d0182c0aba6038bc18030587180eb501808020560383406cd0081580e0d6600c160560001c06020087141a120182c0a696
  | 6, 1, 3 => 0x340d4060b028218240f0600c1605603830060b0487181a0305814be0860380c04010282182e0d0a00c160560383524030b0158dc0c0182c380860699c06010282180eb50a00c040560680c16010e02180e0c01814fc7260380c04010298180e140182c0a2560383c060b029fd818031202c0a2d6
  | 6, 1, 4 => 0x3b4c18030581581a680182c260860600c04053902181a140182c3808606830060b02b499220d0600d101c603834b4030581581a0c018900a72603834060b02b45800071400c0405506850060b02b4180e0c01884160560380c160102a0980e370182c0acf60383006730286d80e03058080a186
  | 6, 1, 5 => 0x6850060b0007180e0d01ad80a77603834060b0297180e03058040a90603a3418030e1c981a280182c0a08603850060b02a0980e0d0182c0aba60383006d40586d80e03010040a006039b8060b0e1fd80e840182c0a2d60383406053006180e0c018040a256069d4060b0282180e034082c0a2d6
  | 6, 1, 6 => 0x3834060b02b618440d0a00c160560398c06050d9c980e0d01b5c021c60182c0a1b3f8219220d01a202c056038350803029c981a03010040a0860383418033981580e0d01a040a72603834180302b5980e0301014e47f6038352c03029c980e700600c0a72603830060202b5580e0f0182c02056
  | 6, 1, 7 => 0x6b68060b0282180e680182c0a1b60001c5e030081541a8c01814e408602034180305a8180e0f0a00c160560b83006880101580e0d0600d0c1c602034060b001fd80e0d0600c0ad96038340601029dd80e0d3500c1c0560380c16020b01580e0c018080a18603850060b02a4180e03058b80a1b6
  | 6, 1, 8 => 0x3835bc030581580e03010040a7260c830060b0282180e0d0182c5c05603835ba030581580e0d3180c0a7260380c0205300b580e0c019bc0405603835b803058158d60d0900c160566d83418030581580e0d018580a606039b0060b028b580e0d4600c161c6039b8060b00871922070180802056
  | 6, 1, 9 => 0x2a01c18030586d80e0d0182c8805603834d0030581580e8d4600c1605603830061b0e1c980e0c018b80a1b64881c1a030286180e0d7000c1605603834d803029c980e0305814302d6039ac6e03029c98060b008143608606830060b6f82180e6e0a00c161c60201c18030582580007018040a095
  | 6, 1, 10 => 0x69a028030581580e0305b880a7f60a00c16050d8219220c01a200a1b603864060b029fd9c2070600c161b603830060e0101580e190600d10056038500602029c980e0d01aac160560600c0a72168218080d0182c0200600034062002821546a20600c161c60383418032598180e0c018082c056
  | 6, 1, 11 => 0x383418031701580ebb0600c3672637030060b0282180e03029c8fe2d60b850060b0101580e0c01b940a1b60383406e40081580e0d0600c0ae360203428030580181a7c0a00c160060383006053e9c980e0d0600d6e72606848060b029fd80e6e0600c161b62a03428030587180e0d0181430726
  | 6, 1, 12 => 0x39b8060b029fd9940d0600d100560383006860286d80e370182c1c0560380c160202ae980eb50600c041c60383428037401580e0c0182c3825606850060b02821922070680c2c0560380c1616028b580ee70600c160560394818030581580e0d01b980205603a34180302b198280305814001b6
  | 6, 1, 13 => 0x3834180305bb180e0c019bc0a2d60383006023981580e8c0182c0a1b60680c16150282180e0d018580a72603835d6030581581a120182c0205603a341803029c980e0d0600dca05603ba828030581580e0c019cc860560600c16e90282192207018040a2d603864060b0081581a0c01988c0086
  | 6, 1, 14 => 0x383418037881580e0d0600d0c05651030060b02bc180e0d3500c16ef60380c0401029a5808070600c36726021c018030580181a120a00c1605603830060b0e20980e0d01988c07f60383406d70081580e0d0182c3877603bb818030581580e190a00c160560380c0205390b580e037682c0a1b6
  | 6, 1, 15 => 0x386418030081580e0d0600de80560383418036a18181803440080a08603830060b0e24180e0d0a00c560567981c1a030081581a031202c0a7f6038306e030701581a030f82c020560383518030581580e6e0182c02056039b406020081580e0c018380a2d6038500605390b580e0c018080af26
  | 6, 2, 0 => 0x600c161b040fd80e0d01acc0a5f60383006ce029c980e6e0a00c1605603834060b100158c6030581436086038359803029c980e0f0600c161c606a10060b0282180e0d01bb4160560680d020b0282180e0d7b00c161c603bd41803058158060b01014fe0860383406050c1dd8e00c0182c0a086
  | 6, 2, 1 => 0x3835180302bc980e0d0182c0afb603834060b1181580efa0182c0af9602034d8030580180e0d7c00c1605611034060b0b01580e0d0182c0af760001c06010289540e700182c0a7f60683006bf0297980e03440080a7f6038300661029c981803440080a0060383406620098180e680182c04056
  | 6, 2, 2 => 0x358dc060b0282180e0c019cc0a2d60182c04010282180e6a0182c3669606830060b0023981a630182c0a0860680c480b0081580e0d0182c385f62a03428030581580e0d0a00cc460603834064b059a580e0d3380c021c67e830060b02bf181aa70182c0a0860386508030581580e0305815742d6
  | 6, 2, 3 => 0x383450030587181a0300814c008603834f803059a581a1401890160560383418031001580f020182c0a1b606830060b5682180f010600c1605603834ea0305871818030586c38086038340605392e980e0d8000c16ff60001c06020286140e030581436fe60383006020e1c981a6c0182c0a086
  | 6, 2, 4 => 0x380c161b0e1fd8180305814fa0860383406020087180e6b0180802056069b0060b0280180e0c01c18040560680c16050c02181a0c019884860606c1428030581580e700182c020560380d10020081580e03058143677603834060102c1180e0d0182c0b0360a00c1602028219220c01a2004056
  | 6, 2, 5 => 0x3c2c18030587180e0d8100c160560600c04010282180e0d3500ce66960383406b3029fda14070680c02056038361203008159760c0182c36086039c028030581580e0d0600c0b0860182c0a7f1682180e0d0182c0afe60385006880101582803058080a00603834060b2897d80e0c0182c0b076
  | 6, 2, 6 => 0x3aec060b0d9fd80e038702c0a7f60680c0a723f82180e0d0182c0b0d60383006860101580e680182c0a2d60380c16053e9fd80e0c0182c0a8260001c06020b01540e035b0080a7f603834060b029dd818035f8080a08603834070c0581580e0d01989026060001c062e0286d40e0d4600c38726
  | 6, 2, 7 => 0x3830060b02a4180e0d3400c0a7260203418033780181a120600c161c603a351803029c980e0d0600c0a3665201c06020081581a0312204160560386418030587181a03058580a086038340673029a591a0c0182c0a08603a30060b0101580e03010040a7f60680c02050417980e0d0600c16136
  | 6, 2, 8 => 0x38bc1803029c98620d0182c020564883406010282180e0305814365f60001c1a03170154060b008145a0860383418036bc4980e0d7b00c1605603834066f1d01581a0c01b99100560380e22020081580e0d3400c400560399c06010286d80e0d0600e208a603c3c18030587180e0305804361c6
  | 6, 2, 9 => 0x383542030581580e750182c0a1b60a00c1605168219220c01a200a2d606830066f028219460701808020560380c1601029f580e0f0600ce605603850060b0d87180e03310080205603a34060b029fd81a03058580a00606b20060b028218080c0182c3608603830061c390b59480d0a00c161c6
  | 6, 2, 10 => 0x3850060b029f580e0d0182c0a5f64881c320300815808070182c367f6039b818030587180e0d1780c0205602030060b0006d80e0d018800a08603834060b289fd80e0c0181412726069a0060b0e02180e0d0600e2805603aec060b0086d80e280182c0a1b603c4c18030101581a0300814e4086
  | 6, 2, 11 => 0x385006020081580e0c018080a7260383630030581580ebb0a00c161b606830060e0282180e0c0182dd82d60a00c1605000b580e0d019bc0a7f648834180302b5581a1401814e408603a9858030581581a0c019bc0a00603834060102c5d81803058162c08603830060b02c5580e681a80c16056
  | 6, 2, 12 => 0x38300686028b580e0d1400c160568e03418030581580e8c018143672606850060b02c6d80e8d0182c020560383418038d01580e0d018040a0960383558030581580e0d3a80c1605603834068611815818033082c0a08651a8818034301580e0d3400c1613603834060b02c6581a140182c0a5f6
  | 6, 2, 13 => 0x3834071d0581580e8d0a00c160560380cc20b029fd80e8c0182c0a2d60001c32030081540e6a0182c0469603bb81803029c980ea20600d0c05603834060b1d015800071b80c1c05503834060e029fd80e703600c16056069f018030580180e0c1b80d0c0560383472030581581a140181400726
  | 6, 2, 14 => 0x3c2c18030581580e03058080a7760383418037401580e039082c0205609030060b0286d80e0d5c80c1605603834066f0081580e6b0680ce60560680c16055d02181803058083808603c80060b0286d80e0c018080b1f68f03428030581581a0c01890161c60201c060b0086d80e0d0182c0a3c6
  | 6, 2, 15 => 0x383418039201580e671780c020560383508030587180e0d01a04161c60380c16020e1fd81a030581400ba6039c018030587180e0d0a00cde0560383006880107181a0c019cc0a08652050060b0286d808070a00c161b6039f028030586d80e0d4600c0a72603c8c1a030081580e039102c0a1b6
  | 6, 3, 0 => 0x79834180302ac181a0c0182c0b2760383418033126d80e0c01c980a726038340673029fd946a20600c0a72603c3c1803058158d00305814360860684818030581581b250600c160560380cc20b0081580e0d0600c16df603830066f0301580e0d9000c160560398c060b0d87180e0d0183802056
  | 6, 3, 1 => 0x683006d40580180e0d0182c0b2b60385006610581581a0c0182c0b2a60684818033981580e03440082c0560001c1a031001541a0c01a200b0460383428030701580e0d0600cc12960383407220581580e6d0182e50056
  | 7, 0, 0 => 0x38341803058380aea303a88180305815c0e6717830060b02b8001a680182c0a08603836000c0182c0ae0706850060b029c9c0e0d0600c0a72583a8c0e0c1b80c16057038341803058580ae0706830060b02af5d46070600c160516b81c1a0c0182c0a8e75201c1a0c01814e4e070600cc40b028b5de6070683006053938000e140182c0a1b6
  | 7, 0, 1 => 0x3834060b029a4fee0706830060b02cb5c000706830066230301c1a0c018040a72703830060b0286c38e070680c16053f9ddc0e0c0a00c160516b81c1a0c0182c0a3f70201c1a0c0182c38ea3038341803029c9c0e0d0600c1605963a440e0d0600c0205703834180331014e4e0d0600c160534821c0e0c0182c020516b8000e6e0600c16056
  | 7, 0, 2 => 0x38341803059cc0ae0706830060b02b41c0e0d0600c16600e381d760c0182c0a1b700030060b0101410c1703834180305815c000d0600c480b02b01c1a0c0182c0b12703cb81a0c0182c0ae07068302803029c9c0e670600c160202ba440e0d4200c1605703834180305814cce075a834180305871c0e0d0600c0a1b39381c1a6a0600c161c7
  | 7, 0, 3 => 0x3834060b029fcbee0706830060b02ae9c0e6d0680c160102b81c1a0c0182c001c70001cc6030581436c0706830060b02bc9c000706a10060b02b0000e0d01a04160560001c060b01014fec00039c0180305815800070600d100202b01c1a03058040a6970201c1a0c019bc0ae0706830060b02cc1c0e0d0600c161c04381e5e0d0600c16057
  | 7, 0, 4 => 0x1c1a630182c0ac070680c1688029fdc0e0d0600c960b02b81c1a0c0182c0a82703835260c0182c0ae0706a48180305815c1a0c0182d100500381c1a0c0182c389970201c18030581436e0706830060b02a29cd60d0600c16050438880e0d0600c16057038350a0c0182c0ae0d0600c168802821c0e0d0a00c160534baf80e0d0600c16057
  | 7, 0, 5 => 0x1c1a0300814c0c0706830060b02a41c000c0182c0a2d04301d6a0c0182c0a1b70383418030581666e0003830060b0d8719220706830060b0e381cce0c0182c0a2d70001c1a6c0182c0ac00039ac6e030581580e6b0680c16053fb81c1a0c0182c0a9b7039a818030581436e0799034180305815e62070600c16050db8000e030580802056
  | 7, 0, 6 => 0x48834180305a200ae070600c16050d821e620706830060b02bcd40e0d0600c160570001c180305814fac070600c16050d981d480d0600c160504381c1a670600c0a72703cd01a0c0182c0ae0003834060b0286180e0d0600c161c393834180305814fe08703834f80c0182c0ae0403834180305981c00070a00c160202b28c0e0d3a80c16057
  | 7, 0, 7 => 0x5183418030581410e0753034280305815d48070680c16053fb81c1a6a0600ce60570b81c1803058080ae0735834060b00815c080706830060b0038000e0c01808020560683006620581410e0706830060b83015c00075d830060b0db0000e0305814fe2d603834060b440040ae5403834180305871c0e0d34030060b02b8001a0c01814e4086
  | 7, 0, 8 => 0x5181c1a0305814fee0003834060b0b01580e0d01ad816053fb8000e8d0600c160560683006bf0581410e07068300602029c9c0e0d0198816053fb81cd60d0a00c1605706830060b0081410efd06830060b02821c00070680c0a723fb01c1a140182d1005703830060b0101438e070600c16050006dc0e6e06830060b0e381d1a0c0182c0a727
  | 7, 0, 9 => 0x3834060b0286cfee0706cdc180305815d48070680c160102b81c1a0c01b501605703a141803058080ae000201c18030586d80e0d0600c16053b381d760c0182c04057002440e0d018040ac070680c1601029fdc1a0c0182d68050438000e03058040a2d60683028030581410e0706cd8180305815c0e0d0600c168602b83418030581436087
  | 7, 0, 10 => 0x38341803059a438e070600c16050d9c9d480706850060b02b81c1a0c0182c0a5e7038340662058040ae070600c160516cb5c0e0d0600c16054cb81c1a140182c0a7f703836720c0182c0ae00038340601029c981a0c0a00c160500381e700d0600c160570001c2803058145ac0706848180305815c000706830066f02b2440e0c0182c0a1b7
  | 7, 0, 11 => 0x9d81c1a0c0182c0ae070600c16050e0b5c0e0d0182c02050dbb280e0d0600c160570201c1803058080aea303834280305815c0e0d3400c160504381c1a8c0600c160570001c18033082c0ac0706850066205815c0f3a06830060b02b8000e0d0600c1c0560383418030587188e0789834180305815c000706850060539328c0e0d0182c02057
  | 7, 0, 12 => 0x383418036682c0ae0706830060b02b05c00070600c16020e31500e0d0600c1605703830060b0298012e070683006050e1c9c0e0d510300605393834180331090160570383428030581436e0706830060b02b2dc0e0d0182d84053fb81c1a0c1b80c0a727039a81803058080ae07068300605390b5c0e0d0a00c160102b81c1a0c0182c0aef7
  | 7, 0, 13 => 0x38360a0c0182c0ae070680cc48105815c0e0c0182c0405043834ce0c0182c0a0870383418031202c0ae07068300605393c9c000706830067302b01c1803058080a607038341803058163ee0706850580305815c0e6e06830060b02b81df40d0182c0a7f77081c1a0c0182c0ae075d830060b028b5c00070680c16055d301d6a0c0182c04057
  | 7, 0, 14 => 0x6830060b0101410e0403830060b028b5c0e0c0182c0a2d48381c1a140182c0a7b700034060b029fc10c07069a81803059a5c0e0c0182c0a2d99b81cd60d0600c161c703830060b0101400e070600c16050d9a5c0e0d3380c16053fb81c1a0c01814e48a703834180305a2038e04038341803059a5c0e0c0182c0a2d41381d760d0600c0a727
  | 7, 0, 15 => 0x4881c1803058080ae0706830060b0e1fdc0e0d0182c04053fb81d6a0c0182c0a2d703834180305871fee0706830068801015c00070600c161c16b0000e2f0600c16056000000e03010040aa04038341803029c9c0e6a0600c160516b81c1a0c0182c0a7770001c1a680182c0ad3c03834180305815c0e0d0182d101602b81c1a0c01b5c161c7
  | 7, 1, 0 => 0x2441a0c01a200ac0706830066205871c0e0d0182c02050c381c1803058145a08703834ce140182c0ae075a8341803029c9c00070600c160504b01c1803058080a7270001c1a0c01870e4c070680c160102929c0e0c0182c0a6016b8001a03058040a08603834d40c01814e4ea403834180305871c0e6d06830060b02b81c1a670182c02057
  | 7, 1, 1 => 0x3428030581400c0706830060b0297dc0e0d0600c171002b81c1a670600c0205703cf41a0c0182c0ae0706830060b00871c000746830060539301cd60d0600c1c05703830060b4401436e070680c160200815c0e0c0182c0a0016b81c1a0c01814e408703834180302980e4ea303834180305871c1a0c0182c0a081fb8001a140182c0a086
  | 7, 1, 2 => 0x6a8818030581410e0d0600c1605043f1c0e0d0600dcc0b02b83418370182c0a08703834180302800e4e0706830280305871c0e0d4600c160539381c1a140182c040570383418030581636e070680c160194015c1a0c0182c0a2d04381c1a6a0182c0a69703a1c1a0c0182c0ae0706830060b0d871c0e6b0600c16050db81c1a0c0182dc8057
  | 7, 1, 3 => 0x3835440305814fee070600c16050d9fdc0e0d0a00c161602b81c1a0c0180802057038346e0305814fee9103830060b028b5c0e6a07830060b02b81c1a0305814fe2d70001c1a8c0182c0ad1e03834180305815c0e0d060a0060b02b81c1a03058042c0570001c1a0c01a180ac0753034180305815c1a0c0182c0a1c04381c1a0c3a80c16057
  | 7, 1, 4 => 0x383006623082c0ae0746834180305815c0e0d0600c160578380146a20600c1605603830060b01014d2e0706cf8180305815c00070600c0a1b39301c1a8c0600c0a7274881c1a0c01814e4e070683006d705815c0e0c0182c0a7216baec1a0c0182c0a0875201c18030581436e0706830060539319c0e0d0600c160594b81c1a0305814387f7
  | 7, 1, 5 => 0x383418030581560e0737030060b02871c0e0d0600e220b02b81c1a03058040a1c7038354403058040ae040383418030586dc0e0c0182c02050db81c1a370182c020577981c1a0c0182c0ae070680c1601028b5d7c070680c16053fb81c1a0c0182c0aff703aec1a0305814feea303830060b0286dc0e0c0198816050dbcfc0e0d0600c16057
  | 7, 1, 6 => 0x3834ce0c0182c38e0003834d403059a580e0d0600c16056038000eb50600c040560383428030581438e0003830060b0289580e0d51050060b02b81c18140182c0a1b70383418035b02c0ae0735834d40305815c0eb5068a0060b02b81c1a0c01988166070203418030581410e07068506e0305815d480d06050060b02b81c1a140182c0a2d7
  | 7, 1, 7 => 0x3834d40305814fee0003830060b02a0980f4006830060b02b81d760d0a00c160570383428030581574e0003834060b029dd96a0d0600c160504381c1a0c01afc160570003418030587010c2203834060b00815c08070680c16053fb8101a0c0182c0a007069a018030581410e0d35030060b02821c0ebb0680c160102b81dfa0d0600c16057
  | 7, 1, 8 => 0x3834060b02980fee07068300605349c9c0e0d0600d100530381c1a920a00c160570001c18030581520c0706830060b01071c0e6b0600c160202b834d4120600c1605703ad41a0305814fee0003834060b0e1fd80e0c0182d100202b81c1a0c0182c0b04703830060b029a45ae0d0600c160530021c0e0d0192c160102b81c1a0c0182d68057
  | 7, 1, 9 => 0x1c1a030580438c0706c00180305871c0e0d0600c16c202b81c1a0c0182c0a7b70383418030581682e0403834280305815c0e0d3e050060b02b81c1a6a0182c02057038341803058159ee070680c16053f821e140706830060b02b8341803058140008706830060b02820ece0706c24180305815c08070680c160102b8000e0f0600c16056
  | 7, 1, 10 => 0x38300711058080ae0733830060b0286dc0e0d35050060b02b81cc60c0182c0a1b75201c1803058080ae070600e840b0286dc00070680c16052fb01c1a0c4200c160570383418034082c0ae0706830060b02a81c000737030060b0e30000e0d3380c0205603830060b01014fee075a834060b00815c1a0c0182c0a082f381c1a0305814007f7
  | 7, 1, 11 => 0x5181c1803058080ae070680c16053fbe5c0007068a0060b02b01c1a0c01c400a727038300662058080ae0754834180305815c0e0d0182c02050438000e0d3a80c1605600030060b0286c10c9106830060b02821d4a0706830060b02b81d6a0d0a00c160570001c180301014e4c000383428030587180e0d0182c020530381df40d0600c16057
  | 7, 1, 12 => 0x39ac1803058145ae000380c16050d9fd80e0d0600c161c89381c1803058080205703834060b0081400e0706830066202981c00070680c040102b2440e0d0182c0a7f703834c60c0182c0ae0706850060b02821d220706830068802b81c1a0c01d081605703830060b440145ae0d0600c160539021c0e0d0a00c1605303800080d0600c16006
  | 7, 1, 13 => 0x383428030581400e0706830060102981c000706a30060539301c1a0c0182c0a4a703834060b029c8fee0706830060b02b55c0e0d0600d100539381c1aa20600c161c7038341803058162ee07068306e0305871c0f4306830060b02b81c1a0c3600c16057039ac18370182c0ae9103864180305815c080738030060b02b81c1a0c0182c382d7
  | 7, 1, 14 => 0x2901a140182c0ac0706830060b37815c0807069b0060b02b81d1a0d0600c0a7275201c1803058145ae000380c16010286d8000d09030060b02b01d760d0600c161c74881c1a03058040ae000386418030581580e0c0182c0a7f16b81c1a0305814fec170383418030581430e07358341803029c9d460706830068602b81c18140182c04057
  | 7, 1, 15 => 0x791834180305815d220706850060b02b81c1a0c01814e47f70383418030581512e0706832880305815c0e0d0182c02053938000e0c01814e42d6
  | 8, 0, 0 => 0x1c18030581436c9103834180305815c0e0d0600c160500381c1a0c0182c0a08703834180305814c0e075a834180305815c000706830060b0e301c1a6a0600c160570201c1a0c0182c0ae075d834180305815c0e0d0600c16050e381c1aa20600c160570383418370182c0ae0706830060b028b5c000706850060b02b0000e0d0182c02056
  | 8, 0, 1 => 0x3418030581410c070699c180305815c0e0d06050060b02b81c1a0c0182c0a1b7038341803058040aea303834180305815c0e0d0600cc40b02b8000e0d0600c0a7265201c1a0c0182c0ae0706830060b029fdc00070600c160516b01cd60d0600c1605703834180305a200ae0003830060b0101580e0d0600c160534b81c1a0c0182c0a727
  | 8, 0, 2 => 0xe0d0600c160202b8000e0d0182c0a7f6
  | 9, 0, 0 => 0xe0d0600c16056
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfffff8820244c72004492020e4b994cb2264fffffccb2264000000000000c720074d2020c02007403c00e4b990820244
  | 0, 1 => 0xfca007fb2020c720074d3c20ffe007ffe020f83e07f03f80c721e74d3c781b466c492020c420044920200000077dfdbb
  | 0, 2 => 0xffffffcf2264c02000000000c020077dfdbbf83e00800200e03804c92220fcbf90820244c73e1f4d23a7c020074d3c20
  | 0, 3 => 0xe4b990820244f821fff0205fc720674d3c381b466b34dd9be4a004cb20203bdff8b6c3dfffe007cf20203fdff8bfc3ff
  | 0, 4 => 0x38de1fcf3e3cc0e01f42fc0738dff8b2dfdfe7b9f0820244c02007402000ffffffc23e44df666f7dfdbbc020074d3c38
  | 0, 5 => 0xff2007fd2020c42007493c20001ff8001fdff82000800000c720074d2020df60077de020209990820244f82007f03c00
  | 0, 6 => 0xf82007f0200038dff8b2c3dff82007fde020e72007cd2020c02007493c20e7a007cf2020fffffcc2224407c1ff723dc4
  | 0, 7 => 0x4492020fffffccb2264e4a66ccb3dbb07dff80fc3ff3bdffbb6dfdfc02004402000f82007f02000c020074d2020
  | 0, 8 => 0xe4a004cb2020ffe000821d9b3fdfffffffffc02007703d80c42007492020c420044920203fdff8b2c3c7ff2007cd2020
  | 0, 9 => 0xdff802dfdfdc678c79e1e3e7e1fccb20643f1fe0bd03f8e4b997cb3e64c02004402000e4b993b6dfdfffe004cb2020
  | 0, 10 => 0x1ff830dfdfe42004c92020e3786cc4e21bfffffbb6dfdff83e008dc23bffe1ffffe064e7f9fccb22641c87933b1de4
  | 0, 11 => 0x7c1f80200440000074d3c38ffe007ff20203fdff8820244fc2007f92020f82000800000c721e030c1c3239873861e1c
  | 0, 12 => 0xff3fe7fd3ff8e4b994cb2264001ff8001e5c001fe0001fd8fcbe07fb3fa0e7b9f7cf3e7ce7a007cf2020c42184492060
  | 0, 13 => 0xc721e4492060ffe66ffffdbbffe007fffc20f83e04c02200fffe07ffffa0fcbf97fb3fe4e03804c02200f83e07fdffbb
  | 0, 14 => 0x701e00d0078000007703d80f83e07f022000701e74d3c78c42187493c6038de18b2c387c721874d3c60ffe004cb2020
  | 0, 15 => 0x7c1f80fc07fe4b814cb22241b5ffb34dfdffcbf94cb2264e03800800200fffe07ffe3a0ffe01fffe027fff817ffe224
  | 1, 0 => 0xffe1e7ffe060c721e74d2060ff3e07fd3fa0f83e07c03e00ffe607fffda00001e0001c58e03807c03e0038de18b2c204
  | 1, 1 => 0xf83e07c03e0000000334dd9bfffe1fffe3a7f8fe1ff2ff87f83e07f03f9b209810820204000668001d9bc721e0000040
  | 1, 2 => 0xd82607703d80f8fe18820204f83e07c02200f83807f03e00fc3f87f93fe0ff3fe7cd3e78ffffffcf3e7c001990000244
  | 1, 3 => 0xf8fe07f2ff80c721ff4d3c7ffffe7fffffbffffff8b2c3c73bde7bb6df9fc721e74d20601b466800000003406f7dfdbb
  | 1, 4 => 0xf83e07fd3fb8fffe07ffe220fffffff22244fffffff23fc4ffffffffe264ffe000820000f8be17f23f841b466f7dfdbb
  | 1, 5 => 0x1ff800024438de18b2df9fe4a004cb2020f8fe18b2c387e03800800200001f90001fc4fff9908202443bde78b6c39f
  | 1, 6 => 0xfcff9ccb2264c7e1ff4ffc7fffe1e7fffc78e4b997ffffffc7e1ff4f3c7c07c1fb3fddfff83e07f4ff9b38de18820204
  | 1, 7 => 0xc721e77dfdfbfffff88fc27fe4b804cb2220e7e1fccfe07ffff997ffe26407c1ff7ffdfff8fe1ff23f84fffff886c25f
  | 1, 8 => 0x701e000004038c000b2c0000019f0001e5c1b400334c000f8fe1fffffbfe7f9fccfe27f0481900b006403406804c01b
  | 1, 9 => 0x1f800005ffcfe1cfbe3a7e739e7cd3e78f83e00b00380e43984c92260fffffccb2264fcbe04cb2220f83e07f93fa0
  | 1, 10 => 0xdf67ef7dfdfb38de1bb6df9f38de1fffffbfe7b9f4cb2264ffe60fffe1a318460f7dfdbb07c1f80fddff0000000dc03b
  | 1, 11 => 0xc42184492060f87e0ff0ff83f83e1ff03f87f83e07f03e00ffff90820244f83e07fdffa038de1882020407c1f80fc064
  | 1, 12 => 0xffe007fffdbbe7b9f7cf3e7cc721e4492060c721874d2060389e10b20384e7e004cfe020ffffffffe264f83e07f02200
  | 1, 13 => 0x1fc7fb3fddfffffe1fffe224e02007c03c00e4bffccb2264f82007c03c00fca004cb2020c720077de020c42184492060
  | 1, 14 => 0x781f00f007cf83e03b01f80ffe007ffe1a3c721e77dfdfbfffff8b2c3c7381e00b00380c721e74d3dfb000000001d9b
  | 1, 15 => 0x180603301d800341f804c05fffe007fffdbb0000077de0201fc7f83fc1ffffe1ffffe07f07c0000fc020f83e07f0ff83
  | 2, 0 => 0x301e3041c58c721e7403c40fcbf97f23fc400000030c18307c1f83fc1fffcbe00820200ffe06fffe03bfb7e6ff4ff9b
  | 2, 1 => 0xffe66fffe020c7e0074fe02007c1e00fc078e03804c02200ffe067fffc38ffffffff3ffcff21e7fd3c7838de00b2c380
  | 2, 2 => 0xc01802c007e4a007ffe020000180000040c721e7493c60ffe1e0820040030063041c18e7b997cf2264fcff9cfbe3e7
  | 2, 3 => 0x1e18000387fffffcc22244e03807c03e00fff9f0820244e4b994c22244c761ef4dfc7b07c1f80f007cf83e04c02200
  | 2, 4 => 0x7793da0fce004fbe020ffbff0820244c721e74d3c60ffe1e7cf3c78e4a007cb3c20e4a007cb2020f83e04c02200
  | 2, 5 => 0xfffe07f23f80fff997ffe264001ff8000244e4b994cb226407c1f80b00640000074d3c3818460830c183c02007402000
  | 2, 6 => 0xffbff7ff3ffcff3fe7f03fc0ffffffffffe4fff807ffe220001e00001f80ffe187ffe060fffffccb2264c42180000040
  | 2, 7 => 0xfffffffb3fe4ff3fe0800240fff994cb2264fffffffffe7cffffffcf3e7cfffe00820200fcb997fb2264ffff97ffffe4
  | 2, 8 => 0xf83807f02200ffffe7fffff8e7a1e7cf3c78e4a184cb2060fff9f7fffe7c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffa001000cf0006080000a4b994db66edfffffedb76edb5d4bd2c8912cf00070c0000ca2b47003c00a4b990000000
  | 0, 1 => 0xfe8007fb4000cf2b470c3c00ffc007ffc000fa3f47f03f80cf2be70c3c785b466edb76ed840004080000000005ffefff
  | 0, 2 => 0xffffff0c1000ca2b42001000ca2b47fffffffa3f42001000a03904db66edfebfd2001000cf141f0c0387ca2b470c3c00
  | 0, 3 => 0xeebbd2001000fa00bff0007fcf02670c18105b466b249912a48004db400031d4b8f7c3ffffc0070c000035d4b8ffc3ff
  | 0, 4 => 0x30d41d0c2c78caeb5f03fc0730fff8f3ffffefbbf2001000ca2b47001000ffffff003c00df466f2c9912ca2b470c3c78
  | 0, 5 => 0xff0007fc0000ce2b47083c00003ff8003ffffa0002000000cf2b470c1000df40072c800020b990d366edfa2b47f03c00
  | 0, 6 => 0xfa0007f0000030d4b8f3c3fffa0007ffc000ef0007dc0000ca2b47083c68ef80070c0000fffffe00340005c0bdf02f80
  | 0, 7 => 0x4db66edfffffe081000a4866cdb591205d4b80fc3ff7bfffbf7ffffca2b46003400fa2b47f01000ca00070c0000
  | 0, 8 => 0xa48004080000ffc002002fff35d4bdffefffca2b47f03f80ce0007080000ce2b4608100035d4b8f3c387ff00070c0000
  | 0, 9 => 0xfff803ffff946d8c28a56aa5c0bcdb40003514a0fc03f8eebbd7db7eed802904002400a4b991248912ffc006080000
  | 0, 10 => 0x3ff8f3ffffa40004d80000a1792cd4a692fffffb249912fa3f420fd07fffc0bfffc000a5f9bcdb66ed5e86d32b596d
  | 0, 11 => 0x5c0b80000000000050c2c78ffc007fc000035d4b8000000fe0007f80000fa2b42001000cf2be2f3d3876b9273d75a95
  | 0, 12 => 0xff3fe7fc3ff8a4b994082468003ff8003c78003fe0003ff8febf47fb7f80efbbf7df7efdef8007df4000842984082468
  | 0, 13 => 0xcf2be6083468ffc66fffd912ffeb47fffc00fa3f46d03680ffff47ffff80febfd7fb7feda03904d02680fa3f47ffffff
  | 0, 14 => 0x500a00c0078000005f02f80fa3f47f010000500a50c2c78ce2bc7083c6830d418f3c387cf2bc70c3c68ffc006db4000
  | 0, 15 => 0x5c0b80fc07fa49014db42855b7ffb24bffffebfd6db76eda03900000000ffd407ffc380ffc01fffc007ffd017ffc285
  | 1, 0 => 0xffebe7ffd000cf2be70c1000ff3f47fc3f80fa3f47003c00ffc647ffd900002be0003c78ea3b47d03e8030d418f3c000
  | 1, 1 => 0xfa3f47d03e80000001248912ffd41fffc387faff5ff3ff87fa3f47f03fff209010d34285000668001912cf2be2001000
  | 1, 2 => 0xda2f47203d00faff5a001000fa3f47001000fa3b47f03e80fe3fc7f83fe8ff3fe70c3c78ffffff0c3c780039900026ed
  | 1, 3 => 0xfaff47f3ff80cf2bff0c3c7fffd67fffdb97fffffa2091027bd67bf7db97cf2be70c34685b466a00100001402dffefff
  | 1, 4 => 0xfa3f47fc3ff8ffff47ffd000fffffff01000fffffff03f80ffffffffd000ffc002000000fabf57f37f855b466fffffff
  | 1, 5 => 0x3ff80036ed30d418f3efffa48004db66edfaff5af3d387ea3b42001000003fd0003fedfff99200000031d438f7c397
  | 1, 6 => 0xb4fd9cdb66edcfebff0ffc7fffebe7fffc78a4b995ffefffcfebff0c3c7805c0b92fc97ffa3f47f4bf9230d418000000
  | 1, 7 => 0xcf2be7fffffffffffa0fd07fa4b904db6680a5c0bcdfc07ffff997ffe6ed05c0bdffeffffaff5ff03f80fffffa049012
  | 1, 8 => 0x500a000000030c000f3c000003bf0003efd5b4003248000faff5fffffffa5f9bcdfe6ff0480900b406d014028048012
  | 1, 9 => 0xb800007fb4d41cfbc387ef3be7dc3ef8fa3f42f01380a43984d826e8fffffe083468febf46db5000fa3f47fb7fed
  | 1, 10 => 0xdf6fef2cbd7a30d419f7cb9730d41dffefffefbbf6db76edffc40fffc10210440dffefff05c0b80fefff0000000fc07f
  | 1, 11 => 0x842984db66edfa7f4ff0bf82fa3f5ff03f87fa3f47f03c00ffffd2001000fa3f47ffff8030d418d3428505c0b80fc000
  | 1, 12 => 0xffc007ffc912efbbf70c3c78cf2be6081000cf29870c2468309410f34385a5c004dfc000fffffffff6edfa3f47f03680
  | 1, 13 => 0x5fc6fb2fd97fffd41fffc000ea2b47d03c00a4bffcdb76edfa2b47003c00fe8006db4000cf0007ffc000ce2bc6083468
  | 1, 14 => 0x580b00f407dfa3f43201900ffc007ffc387cf2be72cbd7afffffaf3d387301400f00380cf2be70c3fff000000002fff
  | 1, 15 => 0x5a06432019000140b804807fffc007ffefff000005ffc00015c4b82fc17fffc0bfffc07f05c0000fc000fa3f47f3ff87
  | 2, 0 => 0x4b2be3043c78cf2be7003c00febfd7f03f80000000f3c38705c0b8ffc3fffebf42001000ffc02fffc012fb7f6ff4bf92
  | 2, 1 => 0xffc66fffd000cfc0070fc00005c0a00fc078ea3b46d03680ffc267ffd810fffffffc3ff8ff2be7fc3c7830d400f3c380
  | 2, 2 => 0xc01803c007a48005ffc000002980002468cf2be7083c68ffebe20010004b0263041810efb997df66edb4fd9cfbe7ef
  | 2, 3 => 0x1418000387fffffed03680ea3b47003c00fffbf2001000a4b994d02680cf6bef0cbc7a05c0b80c0078fa3f46003400
  | 2, 4 => 0x5fb6fedb4c004fbc000ffbff2001000cf2be70c3c00ffebe70c3c78eeab47db7c00ee8007db4000fa3f46d01000
  | 2, 5 => 0xffff47f03f80fff997ffc000003ff8001000a4b994db400005c0b80b406d000005df6efd104408208102ca0007000000
  | 2, 6 => 0xffbff7ff7ffdff3fe7f03f80ffffffffff80fff907ffe680003f40003f80ffe987ffe468fffffedb5000842980000000
  | 2, 7 => 0xfffffffb7fedff3fe2001000fff996db66edfffffffffc78ffffffdf7efdffff42001000feb997fb66edffffd7ffffed
  | 2, 8 => 0xfa3907f02680ffffe7fffff8efabe7df7c78a4a984db6468fffbf7fffefd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 325 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 325 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 325 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 325 then wireAt i else 0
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
  | 5 => 94
  | 6 => 617
  | 7 => 418
  | 8 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbc86279ab9a5d5fcb95532d2b0594e56ade6813ca97248a6a6c86e98a4ad2732a14b5881a06c006c9ef4c571987c41f68b87878a869e74f683896c418011e8d07ef391e87df164147be6fdce79df0b9174e05fdb735b63c67325bda172b61a9b7207ad5967daeb54630292db613858ad5f8afe8c5d77f26e532cd79052efd12652c07b465200796550d3a63148e3e7bb4814a1df43af17cf416053293b4f144b382d207a33668e1b323a2ff030d129912fb6e6292d21275b2c4ea39322e6f98920cc9599208e26991c2dab991b88cad61875738e174faa0b16b898c613b04d98110ae01c0ff09cb40c1e81d50bdb13370af223aa066fdee70281425800c7dd24
  | 5, 1 => 0xfa26355ff7b76598f74ba35ef6f24f51f440be90f1627e51edef0fbced8536d5ec5d61d8e9c2d3d6e8a8906ee8829fbae77a5627e756418fe744279ddf8a97b1ddc74e36dc0f6aa5d97fd0decfaa430bcee58d35cdaccab1cc971863c7b40cb2c5e2c9adc50cae53c2f55389c0f95fccc09c514ebfc44e3c
  | 6, 0 => 0x1840c5c11829c7f81783d36c16f887fc165bdebe15cd944a1599c29414fe15a014f031fe13caa78d1326ef1112cf574f128950051262f609125200ae123f5f5c12097dca11b3f3e41194ac461118818310d23e7e108e812e1026e406100e76b80fa4d98d0e8fbbed0e36f3070e19fdda0dc3c47c0d68ee1a0d1f77070c9516f90bd2184b0bc672780b2ce671090ca4c60906a4b0088b9c37087be6f907f9458e078fdbc1073fa10a06ad6fad06a7313a067a8ac3063e10ec0566de440502b60f04c35fa00478b5ba0467100f0424040503d65aae039ed4340338bba2033381ae02ebbf0e02b06b5e024acd7f0208f23601eb76ea00eab9c300391bec00149251
  | 6, 1 => 0x3077d995305063bd2fc3f33f2fbd2af52f09ce382e2b84782e00a7792d861d322d7eac952d5e858c2c431ba12c32b39c2c20cee52bef8c1d2baf1c552bac739c2a6115a22a5b39b22a0c979629c9f84529676491295d96c12815e41d27bf8f03276b60322735aa022723ec6526c80b162640d438260ff32325b020212557a027242f2f082411b25923ca2671239ac1632268795721b9d61d219084bb218741e7217ccbbf2113e11420ffcf5a201533ba1f601c511e7582b81e552ad01dac9b8d1d6a923d1c472a251c0018a91bfc812f1ba6bd471b086a1c1a0d025e19b9c86819a9dd701986834519797525197210bd192ceebe18fc4ac618e8e4391890382a
  | 6, 2 => 0x4b746ffc4b3259c04b1c90fb4b1232b74b03fab749f2b53b49d47c1048d89101485ac8da46fbf37746f8474e46045b7245dc9cc345d63c9844d2c58c44b29e83448ca1984487986f445fe04743d5dff24374e7dc433384e642fbfe6c42eec98d429ff7ad429b088e4208bd1b41e2dc33417d929a3e51fe3b3dcdc7363ccba3f23ca962cd3c8d1f363bd359983bc2caa43b8347ff3b6048b83b23193a3b12b3d33a36cad5394b9ea739412f0239385a323858e71537ea597436aff7f1365d0a7f358231293573b6b635620a203500b48434b0fa6034535fe23424537933c44d7f33502589331ee5ac330b986832caf5f43268995b319da318315af5bb309887f3
  | 6, 3 => 0x62780c986267b18a6248b6b861c5d6cb61c4a062613cdab76117005560e19024605cf992600b42b25ee8cc6e5ed778485e683b8d5e4b3d0d5df820a75decdca85dd2acf05d3edab75b5d42e15ad8fd485ab5f3b25a481ec659d2d7795969d506592618fc58e3ad7d58d0df4a589efeeb588e546458036497578cf421578200635743c5bf57016a5f5655b2345635be1d55285395547743d5545b3fd8544d5c3652841949527c935652554dc1519c89945154a3dc50fcb6f250edc22b50c8b273506d52fe5069270750350d145029e37d4f8a3cb44ec362894e226b744e1897b44da55e4c4d99e14d4d4c66a74d24cf014cbb13d64ca1d2c24c120f084b7565ca
  | 6, 4 => 0x7dd684707d1bdad47c6007d37bdf4d8c7ba34c1e7b95687c7a3dd81f79cc258f79a8eca57976ef1678e495da77b85753774aaa7a76bc46a0760d22297603a2dd75d13e9275501bdf74ab750f7487a0df727c0fe472593bdc71fd351d71c71b6c71976acb711aed51711801ef711525fa709711a66ff02cf26fad8df56f1339fe6e280cab6debd47b6d4c67b86cd020406ba7ec8d6ba045d96b4cb6556b1dec386aed43bc6ad87c2c6a8d3dc26a7b912c6a440ab269e803f369e36b2f6993e63769904ec969520be1693b83b468a7533068a4a5e5689eda76684ea6b86821124f679acdac676bb23d66c490a265e34e396502367b6478e7f86452eb0d62b51302
  | 6, 5 => 0x9aa9f3c599926f04998f8026990056b998aadf4f985d324096f59a3b9588eb7e94148a629311a7b392e8521f92da417c92c9c2889294c29b91c4eefa91af9a519118537990743dc5903715b28ed3f9808ec56b198eb6f0478eb3be838e0cb6028db8853a8d91f6e78d799f868d2fea608d12b12d8c5859c38c183e0e8b7297bf8b6f39408b6e36028ae435ad8a41daa18a0a542789afbdd089ae4d6888d60512884d50ea87f5190087b6b26e87a505d88747936286b3f71486b039ef85b2efa4851ab93684689b4d837eafbb82a54f27823e560d8103242c80e7ff2e80dabcd2809d6c538081de638038e4a0802bb9c37fe70b317fa181447e63efbf7dfecbd4
  | 6, 6 => 0xb2ccda3fb2ae9b94b28063e8b2691386b25b0c10b2003480b03b1c5fb037fa42aff43bdeafc8fa0bafa76697af4f6175af2f8ca2af16b136af11b012aefe995eaea5e6caae7d00e3ae7a07f8ae303314ae2c1596adc12d2fad0c5bd1ab16eba0aaef75c8aa939139aa2d0800a9f2886ea9848326a97cebcaa9760745a898adeca8255610a822c918a8047d68a7f11084a76b4f4da7254e5ca7132ca2a6768364a66877f9a5abfc05a4e102aba4ad594fa463e71aa45f60b3a2fbe49ea26b989ca1d94d54a1b5005aa1745b989ff203389fd554459fae04fb9fad54a69f67cab99e0452e69d6407ef9d552e6f9d25729c9cc04a059c9828259b6995939b5bb1f1
  | 6, 7 => 0xd0dca541cf4d8903cf4c89aecf171212cebcd3a2ce8da3e4ce6d5aa2cdd23802cca63ef8cba76cf9cb96fda6cb808819ca9136ffca7d110dc9463299c92e116ec91ebcc1c89d7b8fc7e9128dc78c2571c6e0e6b4c6b94f0ec67791dfc611214cc58c89d2c58437c1c57f7335c57caec6c572457ac4c6d9cdc46c46cbc463bb14c42a308fc2ab7df3c1fe4f0bc10cd7c1c0907384bf711cd0be674599bdd093dfbdca9c5bbd1b77e4bc5e719abb969c62bb8a5aaabb2c7caabb0d12b6bacc76b0b9d31f25b98a659fb9063c96b8fa8418b8f7a697b8237bb5b7edea51b78ab6c0b749d50ab6bbe3b0b642d374b63ed77ab55e2d92b5574ab1b3604a54b328f816
  | 6, 8 => 0xeb6db66eeaaf6d5eeaa527b1ea4ca000e9fd368ee98a3238e984acffe9465b51e8637a06e7fcd382e7e9b955e799eaf4e657861ae5a1766fe59a4bdce542f83be46cfc39e458c67ce4426b92e3267a97e284840ae2590ed6e1f673ebe1b5925ce1989ce6e0b13948e083ed48e08348c9e04e48dcdfd4f29fdf51794edf327e7ddf04a407ded39394dec3fd5bde4beef0de34ddddde30397bde0d6805dde8bf08dde76b1adc49930fdb408d87db2cd75ddb11496dda8d8562da218f56d8bdf00cd7f5eb5cd78489b0d77b8fedd761bad8d73c4824d6a70273d5348835d4cd4329d39be04fd380ee13d32693c9d2f6b228d2e04dfdd27d8efbd20f1571d11892ce
  | 6, 9 => 0xffed9dbcffebe080ffd2bb21ff213a97fece4708fec7e6ddfeaac673fea72385fdf2115cfdc46fd1fd774b2efbd2d61afb35370efaf320d2fad792e2fa97a439f837603df80adb2cf7bd89f7f7029199f6b5bc52f6959549f65438a0f61649e1f59a7873f4b474e9f4938c9ef36d449cf34bcd0cf2a008caf22a0477f15b8c7befa703a7ef12d323ee73db6eee33a417ee12c54dedcb5dd0ed663ec5ed592d92ece691ea
  | 7, 0 => 0x1eb180c41dbf2e791d4bffee1d0c61251cf1298c1c7f660e1c1d526b1c1160c61c02e4e51b9118e71ae554351a01f53119e4b47719ce3c5219b22bfc19b15e68196926bf18b98c20186b8f5c17c2485d1734dff0169ad4dc167ebc1d161ad833147ef837147be17a147387c814445611141f8fdd140ddc3213a260fd132809e3131d3b5411ecc40711c9fc590f741bf20f1faec60f1633bb0ecd7e060e50224f0de1f81f0dbed9ef0d40c0c30d359d660c0c577e0b8d2fd30b8bbf6b0ae68dfb0a4a18090a42f49509bdaa1609ab8b68098a3f7e093db68008692cc307f908f7070102910700687906d33f74052b8f990451cc9a03343bea022dc36b012250d3
  | 7, 1 => 0x47c656fb477294e646e757da46d957714541e84844aae8624488eff6443935d242d860fb4236d88a414037344125de8a410be4d840fa3842400015073fd89f2f3e8587753dad5fbf3d0508da3cf2ea2c3b9517d93b4067bb3a1a9e38395780d438f6b3ae375c328c372ddac8366d394b35982e9534dfdb9933ac4949326fbc01322f8ea531c1895d31b30d7c31701ec5308358cd300da5172f6254932f474c872ee5f83b2ea681922c9d909e2bf8d6b72bcffa712b61f5292b5379482b180f542902c05f28ca102528b52a302818739c26c74c0625e407c62521fe0624f1d90e2358f6eb2331811322af2a832290b61e21f40ce021da3c2020bd10b41fe30b43
  | 7, 2 => 0x6e7107e06c62464a6c50279c6c33a3606bee9c076a9da52b6a75398c69da458569904ec96986998d6977dba8690b0d3968f8c50e68c0f37f68273a5d679e3ab867416bb96689a5d16640f86d64bb1a68644d1520643af67263ff7f4762a89ff7628eab4b6288740162615f4b625e958d61ede0566162aa7e60c081b7603fd0126001d5a75f40357b5eec2d245e4f53365e4e7aea5bff01595b1760205ab5abb15a24f22f592b668a58bcfd2358871ddb56aa60d9560409b2555e780a54bb11625310cae852fd234e51529dc450d632f7504acca54f85907a4f1d7d8f4f1c75a54d5602a84cae6cf64c8d80f44c50a0f34c4e66fc4b5b950a4b550f714b0d4654
  | 7, 3 => 0x96f519d9959764f295546bd09504611494ea215094e23c7194acc9529479d4429477c98792a935379242763791ffdd0791ebe8bb91bd45d291869cbe914b1dc691360aec8f6f46a38ed4acb68e9d72eb8d8707468b9a7c8c8b1d15ca8ac1d32889d6b79188ac1915889ee77a8888a3fa8861fe138828e6b787263362868841c18644821285cf5b4385b3ccb185a3bc0f85203f7884613cd484135e9584013fe783f3378c83b31a7d83199136824ebd7681c95283819402c28128f3f3809d616c807372d07db0481d7ac3e1087a5ac633795af53878ba6f2e7831aaa377505f967723946b76b2c08a7670aa4e7357372d7278be2071cce6397011161a6f0e6341
  | 7, 4 => 0xc08ae272be769f18be18920abdb86e86baf2a1aebab4727ab97ac3e0b90cbe98b8db3bf4b7f96484b7794bf6b75d58fdb6ad89ceb5a1bf82b4f2b450b49043bcb1838f47b158ad0fb0fdc4c9b0f14032b0316723affa9edcafe37ca7af359018ad8c8e58ac719787ab478d89aa9c248faa7319c3a99d0106a8fc3611a8dc0f08a888922ba87a7848a7e56db2a79e5861a6ea9da8a6bea662a69e95f1a64e8b36a4e7f955a45bcc45a3dc3944a3bebdf8a1ad3066a14d2a6ca12a23a9a0cd3e61a07a6a93a05bcc13a039bc459facb8849e86591b9c31e4e49c0a3ca09b63f5489b4c7f429a6daa2d99d276fc992a25099914f27f984600d198440b22978477cd
  | 7, 5 => 0xe9a376e3e7d7a280e725d2a5e703cb5fe66acd38e60ac73ee5116fb3e45de151e445238de1f09bdde1edd638e0c63e71dfb8f64bdf3e7096de7c5035de6748a4ddf59614dde38353ddb2f137dd93ff54dd44ebefdcf66048dc851221dc5b1b28db08c38bdae5b725dae1e332da5e734eda5a94e6da5501c4d96a6624d8dedc62d7c3a15ed7a32b09d71460e3d6a4388cd6363344d5fbd361d4f48f2ad3d6fe7ad358ca24d2517d30d175aa0ed15e3226cff609b7cef2f817cdef810bcde6a237cdc8ba32cd52d7cdca94fea2c98e47ffc972257ac8a2587dc7bf284bc7abb727c5ca4838c58557c3c5825014c4cca2acc47d69b0c3827a75c18ac36bc09467ea
  | 7, 6 => 0xff33d146feeb374ffdbbdf89fda7dea2fd95bff4fc4e4806fc3c9b70fc1af5cffbe33d83fba0a51cfb1f0ac0fabd7400f71c65bbf5bb619bf3daa720f3caa704f2feec90f29bf981f071128bf00c28baf0052a5bef073491edbd194fedacebaced95a377ed6973f8ec58a0dbebc575f6eac36ef1eaac3b0beaa4b7c1ea15c0d4e9a9cac8e9a59627
  | 8, 0 => 0xfe971ab2f92dd199e5f2c308d43a869fc68acfd0c02871debc896e54b4743d2a9437159c8ff96af68f8b65ae8d2c30e477cbd18269904ec959e4d2204dcf06ac44efaef63d084ce7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2c62100001484348000042024400004200e2000012820900000c40188000084004400003100a2000029880900000c0028800006a1024000031084200001926410000108400800000000000200531052000029082900000d5018801086a080600d821484300c418a6218031084008c03084a82460000000c41014202c6218000000130407084a9806018c41484300642886498031114210c018842024600c405884300
  | 1 => 0xc0710000105210800000501c400002100e2000002c6010000006048800000b10840000420c4200002086210000014038800000702440000420c02000021a86100000c0008800006000c400000081220000290809000008430080000620244000010440200000a80710000054028800004a80c4000042006200002100910000144434800004208040000520c52000018a62100000c0048800008a08240000254c0200
  | 2 => 0x508000000038400000000c2000000108100001a820100000020188000000000000000080e200001a8429000000a0488000082a0840000059082000018801100001443248000084a104000051101200001a820900000840088000080a004000045084200000040510000095048800006a8044000020480200002884090000114028800004200c40000450812000010a4210000006028800008098040000304c0200
  | 3 => 0x105100000008008000000100400000018a2000000081100000004008000000048400000018820000000c010000000648800000021440000001082000000104100000008088000000008400000021820000000c110000000640800000043440000002122000000041100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x140c68c122c48510101820a045081200405102038604142000608080
  | 5, 1 => 0x8281801630488103440c0c2c0870a1c508101440112244081a2c201
  | 5, 2 => 0x408101c28410244820a206880630281001c40b1234488141410c
  | 6, 0 => 0x509cda64a4522344450a03e78e8f386cd19305cb15284c911224078e
  | 6, 1 => 0x22a59b262c0a2f26a4a145ca84205ab158f546c8a3227c4162851488
  | 6, 2 => 0x6055a414101fb67cbdebc22ed03a5c39c952044c1156e1bb610d5a14
  | 6, 3 => 0x10f1238932489e608a64b7438d11232a4919051ca38f1a2c43f0e125
  | 6, 4 => 0x5b244159ca10292334a369894e409688b45293611a1104c3f58215aa
  | 6, 5 => 0x6466934204943fa3188a0930e72e884c79b8a60b906e9e8199ec1f11
  | 6, 6 => 0x84519402c5179328464209335f912245eca49508a33c20f22a91299a
  | 6, 7 => 0x5a529ac228603a7a44a568e8111d7645ca9a525ac9aae2a252328a11
  | 6, 8 => 0x3b690111f3071bacd16982edd035b286c5758fc8d183088a994ba210
  | 6, 9 => 0x22a2d125e4ce9422b10111d14e1123408a7825db917b2653eb729e5b
  | 6, 10 => 0xa63cd982e51b919849abd38a5d3276468395a85e4f4f548b84ad6914
  | 6, 11 => 0x1c508c340f9e1164b66195238a4767008bb749a15672c4fbb4046a2b
  | 6, 12 => 0x813ebbe7a5183a2349dd0512a43982448b83f592b58ac8e116741793
  | 6, 13 => 0x6d31a111c45acfb746d11872e41d28461149d4889156455142844a58
  | 6, 14 => 0x50693478d267148a72811232e6d3b1047578ef90a374f15334e56a30
  | 6, 15 => 0x32c6b912c38a2e8d297c39b3835348467883c88ba949188d6a465891
  | 6, 16 => 0xb4da8cb11217118840d27aa20a47b044457b73521d232aa1e234d491
  | 6, 17 => 0x9526aab88aa5261cdd838b0488d66844a5525227d1228ca291cfed9f
  | 6, 18 => 0x9c456a24f5509122cedda6252b4a2a7489122d9358af2ca35a3694a6
  | 6, 19 => 0x4628cd64986c4896
  | 7, 0 => 0x237336dd98b5eaba4705e23a7411cf77365bf97263c586f60bf7aedc
  | 7, 1 => 0xc2476e4db7c8dfbf72f5cb39efe6cdb88d9d9bef11c9b88ddc1bb4ee
  | 7, 2 => 0xb972e6cd3a6e71d99af70d3a74eed3c88edc59f6e023c76e6ba46ff0
  | 7, 3 => 0xc9caeeebdbaeed23b3a11dd7c8dee7ab365b38ef6cdc4775cd5caef3
  | 7, 4 => 0x23c2c9123a7859239f711b967559bf76f91d39b666e97f35dda46f6e
  | 7, 5 => 0xdb9b2ecdd8f768b246f5fcd7395ddfb6ce6cd976dde38f4dccd7af91
  | 7, 6 => 0xba46f91d1b3365d97b763d3b2f74cfbb359b9674edc9b2e6fbfcf4e4
  | 7, 7 => 0x237f0e9cc474ded776edee3b88e6d1cb270db7afdde247667d772cf0
  | 7, 8 => 0xd5b3a5d23677f0d384891bfb79dc238b3e6c1cecdccda775de7848f2
  | 7, 9 => 0x237ae6dd99b6ede7afa5cdb748ecdd7f4ec23d2cf2bb8ae60b3c736c
  | 7, 10 => 0xb3848debdbefdecdbafece3ab36f23748dfddb35f4b37715fd047711
  | 7, 11 => 0xc7b2e11bfb6f59d376ce9c572ceedb82eedbbb2cd9d576f59d97f4e9
  | 7, 12 => 0xdb9b2eebf731d9bd7b5e9d1b7611ddb6e6b23bf65eb3a3711b8476e9
  | 7, 13 => 0x8e1
  | 8, 0 => 0x2cd9b366cd9b366cd9b366cd9b366cd9
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 133 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 133 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z6_784 : ∀ i, 784 ≤ i → i < 796 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 784 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 796 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))))) (range_split (range_split (range_split (range_split z6_400 (range_split z6_416 z6_432)) (range_split z6_448 (range_split z6_464 z6_480))) (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split z6_544 (range_split z6_560 z6_576)))) (range_split (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672))) (range_split (range_split z6_688 (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784))))))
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
private theorem z7_496 : ∀ i, 496 ≤ i → i < 503 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 496 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 503 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 34 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 34 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (17649885051463334650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [9, 11]⟩, ⟨.not, [8]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [2, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_126357__k10_aux

theorem PEqualNP.Outside.V_meta_126357__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17649885051463334650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17649885051463334650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126357__k10_aux.upper, PEqualNP.Outside.V_meta_126357__k10_aux.lower⟩
