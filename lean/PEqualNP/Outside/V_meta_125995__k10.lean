import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125995__k10_aux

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

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x51b351b33333333351b351b33333333351b351b33333333351b351b333333333
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x51b351b3f333333351b351b3f333333351b351b3f333333351b351b3f3333333
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_47
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (6, 4), (7, 5), (7, 39), (10, 8), (11, 9), (41, 9), (14, 12), (15, 13), (45, 13), (14, 46), (34, 32), (35, 33), (41, 33), (35, 39), (38, 36), (45, 37), (38, 39), (38, 46), (47, 39), (41, 40), (42, 40), (42, 46), (45, 44), (47, 46)]
def r1sG : List Nat := [2, 3, 6, 7, 7, 10, 11, 41, 14, 15, 45, 14, 34, 35, 41, 35, 38, 45, 38, 38, 47, 41, 42, 42, 45, 47]
def r2sG : List Nat := [0, 1, 4, 5, 39, 8, 9, 9, 12, 13, 13, 46, 32, 33, 33, 39, 36, 37, 39, 46, 39, 40, 40, 46, 44, 46]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [51879698497536]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 2
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x57d695dc41b85941
  | 5, 0 => 0xef3886a8d975ad84cec1e1d5aeeb55037bde9db249b826cb3b576e79058fe465
  | 6, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000555500005555ff000000ff00f0f000000000ff0000000000f0f00000f0f0cccc0000ccccaaaa00000000
  | 0, 1 => 0xffff0f0f00000f0fc0c00000c0c0333300003333aaaa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x5410432104
  | 5, 0, 0 => 0x7541855218c57518b5751a85752895752105752185752165
  | 6, 0, 0 => 0x752185
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfffd200cd1925fc93f831f0400fc912031f0f1cb76edff32e480
  | 0, 1 => 0xb7f383c38e1d0b1c489120332e6da
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffe043e91925fa03f839f8810fa020039f8f1ca72204016e010
  | 0, 1 => 0x7ef181c38e9c881058ddfbc16e6da
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (6, 4), (7, 5), (7, 39), (10, 8), (11, 9), (41, 9), (14, 12), (15, 13), (45, 13), (14, 30), (14, 46), (15, 31), (18, 16), (19, 17), (22, 20), (23, 21), (22, 30), (23, 31), (23, 55), (26, 24), (27, 25), (57, 25), (26, 30), (27, 31), (61, 29), (63, 31), (34, 32), (35, 33), (41, 33), (35, 39), (38, 36), (45, 37), (38, 39), (38, 46), (47, 39), (41, 40), (42, 40), (42, 46), (45, 44), (47, 46), (50, 48), (51, 49), (57, 49), (51, 55), (54, 52), (61, 53), (54, 55), (54, 62), (63, 55), (57, 56), (58, 56), (58, 62), (61, 60), (63, 62)]
def r1sG : List Nat := [2, 3, 6, 7, 7, 10, 11, 41, 14, 15, 45, 14, 14, 15, 18, 19, 22, 23, 22, 23, 23, 26, 27, 57, 26, 27, 61, 63, 34, 35, 41, 35, 38, 45, 38, 38, 47, 41, 42, 42, 45, 47, 50, 51, 57, 51, 54, 61, 54, 54, 63, 57, 58, 58, 61, 63]
def r2sG : List Nat := [0, 1, 4, 5, 39, 8, 9, 9, 12, 13, 13, 30, 46, 31, 16, 17, 20, 21, 30, 31, 55, 24, 25, 25, 30, 31, 29, 31, 32, 33, 33, 39, 36, 37, 39, 46, 39, 40, 40, 46, 44, 46, 48, 49, 49, 55, 52, 53, 55, 62, 55, 56, 56, 62, 60, 62]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [69540872454144]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 3
  | 4 => 196
  | 5 => 854
  | 6 => 1846
  | 7 => 834
  | 8 => 43
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf721c54cf2c430ec7b5a7d08
  | 4, 0 => 0x56199c12547830655195851549e4d7e348ec645648d770c548589fdf468ef59445fb311d43aca85c40beae523f2156003ea906f73cb14ae73bec1b113b9176683b82024e3a62ec7d3a20445d3968db9434e484cf33aa14593287160d311486692e93a3b42d2189c02cf4e8f52cdeeb1b2ccce3342b10ebfe295b611927ce3d2e2743049124e5812524c8de8d20f9dca4208dbce71fb08e3d1db977c01c1a419f1b2cd8af1a970d5919127a9518824c891712943116b962c414f42e641226a0711192dbfa0f8dc6a2098c566e098c2b080921c81a082515d307f4cf90072ebc4606cf014103dbfed403a29f5802fb5da801ac01bf016aa5940169d83d0149c201
  | 4, 1 => 0xae6842bfae3b994aad2c7432abb6fe85ab1a8357ab041caca978ac92a632d75ba5fa394fa1621f349fb323a59f4c64a5997a189b97cbc196950a6b5c94487bd593b4b75e917747f39158082e90f5be6390d2e4f49061f9ec8e7834938e485b628c0732578bba93cf89f31de78863565287f0dba687bd926a8703f75f8541452f850ce0e283f1db888369515f833a1a5d80409c4e7c1d12797c09ef627adb10017a6f613b79bf8d5a7714e75a765f07c67558557a74f615bc7394d3ca7285bd0c70a8e568701ee5136e226a636c3903c06b72fe016993f5d26990ea2b66dc916065b3dd82653c78b25f72edf15e9b93e15d1ddcb25966bf2d58a7d21c5745dcaf
  | 4, 2 => 0xfba38a91f9da5c1af985c85af7b29274f6e33090f6cdb14ff6aaa9baf538e224f27b2732f24780e2ee3a8feeed6ca9e6ed6be115ed05eae6ec8cad80ebf8e909ebaf5553e999e73be96872dfe58547d7e5270700e3fb3a95e3707b9bde55361fdc228410d89beb22d5a98170d43b2201d314f0acd2c66723d2263879cf406f4fce6568d0ce07cfaacdd86de1cd44a96acac8c648ca766fe8ca075116c9ec4ebbc9b002a0c8ffdc83c598e93ec07104c5c020baaebfa0d59cbd08bb54bbd2a4c7bb5dece2bb199eccba3b494fb9d08e5ab97e1f03b9753605b8c8e7ebb77ba81db74a706cb4c6d87db3de46d6b3cdcf0cb2f5fef3b2555ab2af7e8611ae7db4f6
  | 4, 3 => 0xff66e78afe3d130bfe1ec0eafc21c900
  | 5, 0 => 0xf5dc0010eb1b79c0e9011670e87fdd00e5f6a2e0deb7fa00d9e3e910d58fe950d5272d40d47f3c80d1c26870cc80eb60cab8de50ca3b5de0c76f3810c65b8cc0c01fb6c0b0faa1a0a6a92680a56a41f0a2c88740996b435093d0621090d93ad08bb245608b23b580885f353088525fc0880e9ed085b3c1d0838b244081c93390805ed3e07c777a6072ed4e3072ebc4607093d2d06f786ca06d22cb1069c6f1f068775bf0647c893064691e405f6c36305d45c1a05c2038905b4041c056d256d040af21103ec302a03dbfed4032f1159030ad45f02e354b502d056d102840427023304460193ff2c014df9dd013d944b00f5082600e10597009987de0033605b
  | 5, 1 => 0x2172dc9621633dcc215a525b21558846213466bd211259a120ef976620c68de42092ba48207ee90d203c29c61fc485091e8e61051e7d74a21e37ff441dd65f851db977c01da26e231cea487c1cdf36191cb3ff1a1c81aebd1c67a8691c1e0e7f1bf836d21bd5d6d61b8d1cdb1ad57ffb1a077bf21a05cb9b19f264e119ee1c6d19baacf41944566918f3945b18ed07f3189c3b5f184f101c183ce1d617900ecf172e8a301729469916edbce216dd421f1683b506166fb70c162c3046156737501504d43414d5ee9114abe27d149936eb147e2a2913c6ec3913c61ab3131f2acb1301db7312b9c79e1259250c123bc82911d1574411098324108e28ae100d591a
  | 5, 2 => 0x3222b77b31e7771b31ab658b3056ebe9301e82c02ff049592f8460672f4f479b2f49d6a12f12b8732e8c79f92e38a23d2dcee18c2d8c71af2d2189c02cc5c6442c77dd212bf307ed2b80f56a2b5f89632b2faae92b2d710b2ad756fb2a76f0762a54f2582a14a9822a05f75c299c872c296be5f72952ef8329272ca028fbcd0b28e09fee28d315f028557a0a28431f6827e5f26427dab39927d8f07526c028e12667e89d2639daee25c3243c24e686c324d34d5924a06b0f242f621f2424524423db0e5a2384a0ae2378275422d20e3222c97235225a30402242fc4d223ed18e2216448522036c7621c66ea721abaae021a61e1821a2cf45219af78a2195c48d
  | 5, 3 => 0x4ba9d3944ba321f94b5ece534b47e94d4b390db64912b8d548d7a85448c2cdad487505f44807318e47af6eb0479d9f5046ef97c746e576a24693eecd468ef594462035e3460ab6a245fb311d45c094b145aa1822457a831344a812af4475e7774409321043413f47417fea5540beae523fc932a43eeb79233e862d1e3d74b0353d5066023cd184523ca9af393c98949b3c42f0393bd58b3c3b5d0c793b35ee5c3b2d37a03b1b682b3a9927703a8a167538d6ec8e3831f0eb377d550c377c4b01373138b036b60e013699d58a36726b6436263247361d732f35d7aa443560dd663551d99634c24d2a3491f4c433be346633383fe8333269c832ad80ee3287160d
  | 5, 4 => 0x6037f8b3602409665ff54e6a5fc31fdb5f72edf15f19398f5f0c0fab5ddf194a5d6cc0e75cd56b4d5cb4ffbc5ca290f85c8e82ab5bafa1ca5b71e92e5af586d35a5991b259df37c559de534d59bb81ad59adb9cb59a1a7c35990349f592b16bc58cc5cb958c95bc158c9305b57c850935685cad25683792f566bc1995656fa7155f238855534b0c5551d0ee7547d1b9b546b51c75455f560538a871f531ca0a553190427530e24c4526d1a7852560d1e523addad523862fb52138a7f516db755513775a451203e855106354c5086c754505aa0e05054c67c4fed45684fadc8374ed33ad94e9c17204e9a8bd84e7c01ee4e205e484dc249694d5bc63d4c00a26b
  | 5, 5 => 0x757dac7d75664a61750bd3bb74e9e806740f5c1c7374b79e73729f7c735fd610734d227872e2ea1a72d28dc472b2a4d0725905ac7146a6f5710b9ed9710271e970a0b5bf7077da627036e1f7702dbfb96ffc828e6fcac23a6f043c146e8550bb6de744b86d725c046ca9c51c6c76d7f16c66792d6c1efcee6b8b3d6d6b5746f26b36e4596a822bc66a69de026a1f9e9269f9e5e269d412ac69aaa5ed6990ea2b694e0dfb68f52d8c684f7fe867c340c167bf51dc67bb2b8e67b48127665ff8b6664f998465f66817651522c464bd63176497d1cf6472c28c643133b76307f56962be5a75629ac9b761fef53761f6614e61f22f51610fedb96102749360cfe14d
  | 5, 6 => 0x880cd53787c397a487477d7786d387fa86873e08863594b4860fdb958601111d85e81be485746bab8513db74850ce0e2850a517084b5d6df84768cf984423fb1843a7c6984218a2283b9acd58371a2b682e719ac82b82afc823c2b128227be968215dfbb81c41b6080b30f6a80a708db8057e1a080518bbc802081237fae4f277f751eae7dd8dc2f7dd0a9077d4f84c87cac07e37c5e8f137c1bf06e7b7858707b417c8e7ae3bcb67adb10017aca4c297a71f4737a4df15179bfdb0979b6106a79ac8e2e793eb5f3792e090478c74a047898666c7890dd3c78382518780f9242779883e576eb9e23768c9c31768009e4761cff4775fa0ed875e37a8975b53774
  | 5, 7 => 0x96e9cd4b96d8ac7996be3ead969d3fc3959cd5f59598b965955271d39538367094d49632948c5e89947f0ac194703f7e944092cc940e952993cb8b1593b62eae937d4dc69370d8c4934b73b99337c69e93226a37930aa84692f9046292e9adaf92db8b8891c655dd9173c3cd91525cf4914537f590f68d7c90d3e17690a3f5729031af598ffbb3a58f92209e8f8a9dee8f5eeca88f40e4368f3970968ed7b06c8e81d3b68e5e5b538d9eb89c8d9a70288d8f9ef08d34b1dc8ced34238c870ca08bee503a8bd040118b893a9c8b60d76e8b4da8318ace7bbb8a9a109d8a9255548a81c4568a1c0ac789fe0e4c89d80c0a897f6b43891b7dff89138b0b88f96b70
  | 5, 8 => 0xa983fdffa90b95a7a80f51aea77a822fa7024e10a6f1b881a682e202a62d60cda59ff399a5402875a52bc213a504e7f5a4cdb78ca45f19c4a44d62c3a4170507a3f15547a3b535b8a39c13d6a36a9c85a3395041a32ae7ffa2fb9b56a228ea38a138c56aa1199c24a0d28a68a07c2ff9a03ad7ba9fb323a59f5587b89f36a4059f13ce9d9edbfea49ed9c4c69ec1c3419e8c9e819e84a1d29e3b123c9e27d1409e2503899e0146139d48dae79cbf585a9ca820c69c98c7089b64afd59b54dc559ae1e5af9ac6cb4b9aaf159699bd0b2a99a61f199985407699614e3d9921dd36991bbafb98cab5cb98ca9fc69887f6849814761897cbc1969795a53297589626
  | 5, 9 => 0xbdd01e82bd461e2dbcc79eacbcbf0c90bc4e3afdbbd2a4c7bbca765bbb9b0932bb6664b8baeb9b43bae0263eba3b494fba346190b9d8832fb9753605b930d684b90cc77cb8d0fb25b8cdef7eb88c3419b8790305b8398015b710db86b6bb2eecb5ecd57fb5a82bdcb58b0458b57ad8e5b563b357b5591108b4f0e2d5b4797e05b45bee18b434601db411843ab365fd19b2e12829b28d8733afdc6815afbdefd3af5cbbdcaef200e7aec8f765aebbfad4aeaff344ae6842bfae457b2badf67b8aadeea3cfad3a45c1ad183c1bace6668dacd29552ac72b191ac3ed0dbac2a222bac1bfc25abd3c5aaab23472dab18315caa6261bcaa4808eca98f3b21a98c749a
  | 5, 10 => 0xd2c58d4ad266f784d0bbe69bd07e7903d05cde55d04896aed031055cd0141964cf7da1a1cf53b84cce9d8ea8ce292b9ccdd3969acd8dff32cd67d568cd5a0d86cc78fc71cc6cd19bcc5e80f4cc3376cfcbded1bacbacac69cba49ca0cb46f4b5cb31ced3cade1b13ca658e24ca181554c9be3d23c9ad5e76c8ffdc83c8fb02cfc840b439c8373744c7b8fd94c7b0b8bec6e78f45c6e6c674c6d2bed0c680d045c651ecadc6196e33c60260d9c59c0d19c49223abc47c9efcc4331b0fc3b1d86ac356d579c314cc9ac2f2f18fc2c6a354c2c617a9c2577c4fc22855a9c1c2c25fc1b489abc0f510e5bfe5eabbbf5bea66bf250260bf002d36be92805bbe444246
  | 5, 11 => 0xe2bc85f5e2792422e245e4cae22d262ae1fa190de16fb4efe14f56bee11eafbfe110f92fe0dbf078e0cf44cfe0b44d46e055f6f4e0232bace0155b4be0124045e00fea47dfd1598cdf9eff3fdf704ceadf2d496ddf26dab1df0a49c9def32758de9e810dde7f4148de394397ddd37306ddb539e6dd73eacadd1a5b1cdcfa61b6dc764307dc52f867dc2b5968db4437aadaee381dda899927da0805d4d961f15ed930233ad8fbdaeed8e1cce9d8c1767fd8023269d7f6ce3ed7c5c9edd79b7aabd707fc35d640fcb2d5a2b509d52fe9b7d52a50a3d48d0e3bd482221ad47e4a82d449e635d426ce6bd4031af5d3a1a225d3940e78d32ee0dbd313061ad2e79b12
  | 5, 12 => 0xf92dfbbaf920bf66f8b5b1e5f879b5c9f7f091e1f78b2b12f6bd129df6647eb7f5ef7deff5373ea2f50e2943f43afee5f40a9164f4082d6cf2b3a4fbf24d1857f23fe90cf23ccb7df20fac63f0c66ed1f09f2487f09253baf017791eefec8896eef028f8ee8969f8ee5dc19eee1c3422ede147a3eddaa72aedd31673edc9793bedb74f03ed886fabed20460decfe9148eceefe3bec8ba4f8ec6db5f3ec16cc20ebe94fe4ebaf5553ebaa7b9feb259334eab3fa06ea5886fde9c683a6e8e04f49e88ca2bde863eceee846d159e7bbafd7e708c6e9e6d86e83e6c2841ce5ebb464e4875474e449d097e44770afe41bfcd8e3f4802be3f1df4ae3a489b5e2f1bcb1
  | 5, 13 => 0xffc9702fffc863e3ff63cf7eff358e57feeacaa2febb8b64fe606684fe2e1811fe0f6154fdcca20dfdbaba49fda54812fd789e9dfd561e2efd281a90fcf46204fcf03f17fc697985fa5788aafa4121fffa08a246f9ffd1ed
  | 6, 0 => 0x756736a07456c5a071ebcc6070b6e27070a30710700674a06fd30e406e534f106bebba606b1cb8606aa9b8306a5dad806a21a96069c6f1f068dc3d406533b14063e36ac062faedc061ec7a905ff187405f8343f05a60b080567fa51053c82980524aa2c04f6bba004e58fe204beab8f04ad5dac04a0b8aa0496165b0462e135045a043e0451cb6b044eb76a03fe10b503f54c9103ea3e74039a695e0332400803282882031706ff02d338cd02bef4f102a3026c02a211ff027b432e023e59480207ae4701ca8c8601b7dd26019467fd01766d81016a11250135cd9e0105986200fc1f0500e105970084b00c00339b29001492510012918d0010041b00073d34
  | 6, 1 => 0xf47b66e0f39231c0f2cce690edbc2c50eccb7400e3d32890e3592780dcf85ae0db0d3410da2053a0d8687440d8147990d5091710d0d23d50cdf040e0cce62560c908a7a0c8323800c76b2fc0c62a1b30c5be1980c4ef2760c01fb6c0bfc11e30bea57420bbbbeee0b9560380b8dbacc0b8b40500b81cb6d0b7ca9b60b6c15940b0faa1a0aa50bd80a8be7810a8238c00a5a9dcf0a3edfed0a25bb570a1d2b910a0d2c480a0aa76c0a077844099008e7097f4255095e84ee08eb11d108b23b5808a3f8f4088d9dd2086ddbd70838b244083137aa082a1dbb0816162108075f5807fe25ca07fbf46007f0940f07c9396c07c7e41907b6085807953560077e2f71
  | 6, 2 => 0x1a6ed4261a44db861a0db3c51a044d3519f7a8a219ecd0ff19df7be219af0e961996d3a01983ee2c1961bbde18fb427618e2799218a1f77718917f94183ce1d61838082217d0e5d917b900e1177db98c175f8857173fcca61703f31a16edbe1116e678fb167b58e81658ec5616541029163ccd4b1624949815bdd59815a18a03156ea404153cb6161504d43414d7f1d814d6810d14c746c7146dd678146a4426142bd22313e889c513b734db13b13c8e13a25fce12a8906c126c23b3126993981251d1ed123bc82911c9feb11182c6e911782c1411655afc10f5bbce10ee9665108dfb00106ec1c2106d9edf0fed50c30fdcc7e50fd3d8060fb57c4d0faf27d1
  | 6, 3 => 0x21e3007621d6d25821d15592217e35af212acd6b21259d17211dab0820e5fe2620c9dba120c3fe2c2090380e20605c01204765262039fdd7201ddecc2014b884200ed42c200dffac1fe279271fe205301fbbaa661fb8d5c31f99e3a81f859c011f8294af1f802ab71f6aeaa51f511eb71eef54901ed2190f1ea7e76f1e90bd9f1e8136e51de8e6291dda93fb1d84176f1d7550671d72a80c1d6630ef1d659c921d491a0a1d3ed48e1d21fe5f1ceeaed11cd227741ccb04851cb356241ca505a11ca4dabb1c9712d91c7283ac1c4478291bef46a61bdc203c1bbe39af1bb601c41b4318161b3bd5c31afacfb41af080381ae9b1bc1ae99dfd1ac720e31a81704b
  | 6, 4 => 0x2c3767092c05dd8b2bf307ed2bb3485a2baf016a2baecc1d2b8ffdba2b7d99b12b07c2802ab0804b2aaf29e82aa184d62a9b23e42a898a1f2a4d8afd2a3995712a34e6df29db6eef29c38aa829b4f4132974afef2967649129450b2729212f9c29149da62913cbee28d315f028cd60352858b903285367de281571372709954426f8336326a08713264570c02608ac4426057a5825adcbc42594aa8925762ca0254dc78325319398251e075824b9898324705666246ee106242252ba241a1c8a23a8da9423a42b1a238bc0c723402048232a0c212320607122fc9bdb22d113cb22cb4d0d2268d25a2265f7442242fc4d2224a06521f40ce021f0559321ebaf44
  | 6, 5 => 0x371fff3136f8b52a36a15ce23672ba243628707535fcc0e63582312935660ea435389f973535b72a3528b9b734c1f06a34bf9fe834b9efcf3461b8743459aef934173658340feda7340c055d33bde2333376f899336f124e3364fbc0336432ef3359022b333c7658332ee49d32fe3cc032c3ca6c32a284ca329818b03288e6e53221b039320d130432008a2931f98b4831be316231b62975315af5bb314ec6a0314335f231371e60305bb512302284993018f5cb300c4a223000b0312f92fc472f6d1de42f16dd022ead523d2ea6c05d2e2316352df9e3372ddb86602d7eac952d7c0c982d4f74e82d47d4242d2189c02cfd4cb22ceb23a22c9786042c564315
  | 6, 6 => 0x3fdade153fda45403fa021c53f9f34873f6ce9373f6a22b13ebf5c103eadeab63ea34f7a3e9090503e51fe3b3e471fb43deda7eb3d9ac6f13d6993383d17ac7d3d101bc63d067e8e3cf89f1f3cc603293cc574fe3cb8716e3c73d4ee3c5d338d3c3366fc3c2c038e3c199d173c0909523be010773bd5ac933bcc4b8e3bc2caa43bb597783b9858393b7a7d2d3b7296e23b3a508c3b2655373b1ea6523af5f4c13af0b2553abe3cd43a728eb63a62988739df606639b2de1239a6d15b39958c503963d61a394c3f4b394257ca393e053a38d4e1af384e102a381d549c3803efc037f14cc237ee6b1137e92e0f37c9a81037b7d27837a5ab2f37a0f2413783d6ac
  | 6, 7 => 0x49a5c57f496afadf494735504945a7994926b51048f3af8248e32193485dc4b94804324247c8c8b247b0d43a47a969a647706dcb4762397847610a6f472d973446de68bf46c830654658d626464aa4484641b11245fa17f045eb319d45d63c9845c5d11345c4616d45c2dbcc458fe82a45701e22455f39644555d85f45477192450622cc44fc23b344e31715448e9c83448677754479c384447199144421a80f43cfd02243bdc42543b78a8843aa2cb34387e7f643575f6f434532bf433fa33f42ed00d241c6c27541a6e16d419260b741814761417fea55417cee5f417c5d42417ae7e741794a50412f6686412a7f1240d19f57405380cd4033f2f340037424
  | 6, 8 => 0x5052d77b5051ca7b50320d794ff1bcb24fd68d314f99b7914f8953dd4f852c6d4f5a6fd74f23ef074f0675824f00f8654ed591294ecd1a174ea78cac4e90018f4e8eef6e4e7293aa4e6a9c174e64cd654e27cff54dfb25e54ded216a4de1bf624dbd9ea74d6b1d644d595cf34d4c66a74d2584044d168c354d09a7604d0203e74cfa5fe94cef9cfd4ced84db4ce69ba94cd1cab54ccd68b54cad02654c9323814c7d48184c651fe34c5dcf794c3100eb4c2d446a4bd0eb074b7565ca4b5882384b3334694b3060ba4b21f1cc4b1bed884afcadc34ad4adef4a7d57484a5305234a4de9fd4a48324d4a4557164a357f084a1b9b1e4a0493754a01e9b949bb56c1
  | 6, 9 => 0x5ac577ab5aa0c5925a85e4375a2cc3f45a1f1dbf59d2c6ff59cbf0e059a797bb599395ba59698dc759568274592a4abf58e4190158dbfe4c58d7e68458bcfd235884b1ee587a0b74580f57e757bdef4057b99de15759988c5753c18e57498f2857047cf9569d4e59566bc1995658a512562b742b560f320455a82584559b0952557784d65533c8b65511616d54f1096f54aaacd354aa2ac05455f56054453188540cc15553ddd8b053b9ba0953b79f145391b86c536dcafe535cc7d95336b8fd5329357d5319042752f608d952b7de0e526c16ac520d5c2451c1097a51a7fdc351a4824251901126513a610b51203e855113694450fcb6f250b72405507a999e
  | 6, 10 => 0x63e8e7d063e4ce2663a8aa906396f0266338bc93632c34926303200662ef45bf62d8cb5d62b513026296635e628e706a6280cd08626bd2a862563a99624689f4620d772161c65e3561add0f66130f73c6102749360ff446860e59c3060c081b760a45f32603da032602bb2d35ff6b9f65ff2ebbb5fcb2e015fae7b465f785daa5f71edf25f6301435f4a5e6d5f16df6a5f0122605e71f8f65e3fe0e55e34319f5e30bc3e5e29836f5dd275755dc250ec5db561c85d9e8de65d9c6f815d3492345d2096625d1b453d5d0437f15d03b9ec5cfc81f05cea777a5cbdcf425c8f78275c8e82ab5c84f91b5c592bda5bef18b95bbb23a85ba2be1f5b3f00bf5b0a17b2
  | 6, 11 => 0x6ba4adbc6b7905a66b74c2336b5b13d26b4e2d336b36d9466b13b9a16addd2ff6ad3b63c6aca05646a9c75116a4ef8b06a4a0e886a2dec036a2c09ed6a1eb4d069fdfe6a69c4a3f969978bad6921b28068eb7b9b68b455f568a7e3c6689eda7668949545684124c66821124f680a94f068000ea367fcb91567d940b2679cff22676ecbc26724a55567199dfb6715558766fae65966eb74dc66e4cb6d66e1e60e66c8678866860ec1667b89e2666b8f8366595b05662ac235661766a56602341965e88aa565c0ba5965acbc5f65a9b2fb65693599654da47864f83f6464ef0a7e64c88d9064a43ca36452eb0d6415575464150f426414f5fc641272976410c467
  | 6, 12 => 0x741052ac740df70c73dd7062736c3eab736157977319db9a731813ad72d87a3472c5350e72459b2a72317097720f138571fe05ed71e7969571ac0608718001a0715db15b715349d87146a6f5714547087109148f70fd72ea70dba58270863c857073b5c1706fc19e703bd372702c9cb970259ab4701f7d857008745e700393376ff442ca6ff14a9a6fcfbf9b6fcecbca6fc99c266fa458616f8adbd36f7f91ce6f57bb506f19fe846eeef9706ecd57326e7d846d6e7c52026e6a04f06e3992bb6dfec8b46df384186df28b036dcb66586db1e0fa6d89a1566d51290c6d3049b76cebbe236cd3af3b6c5e9d666c55d0e46c3a4d1c6c1c3b6c6c195fe56c1448fb
  | 6, 13 => 0x7c5e8f137c02cb977bc583277bbae3cc7bb4e2747bb3936c7b901b097b417c8e7b25db2c7b0d0d717b098e717ad078527acc2fde7ab3aac97a98c0657a43b17a7a2269da7a145c4e79eb1b2979e743ee79e2078079cd3ffc798d050b798ab2f4798360047976ef167951aed57942fcaf793f4342792e0904792de53278e6661678e4d4f978b9448078a8eb4a7891b1e4788ff4d6787f67e7787346327856e4037854aa25784a37a478101b4377cbd053779a8f9a777c2b72772d50a876e41f8576c3c046764d3db576230625760b20f275de48f075b1cd9b7576e04175346f6c75300ff775151b74750292777500298f74e4160d74cfc1b4744fee3074391d8f
  | 6, 14 => 0x8577d885855a78828519a7da8514af978501295884b99a1184b611ad849fcae68498e7e78490d644847b5ba08463ec6384224d3684075be383dd471b83db047683b6318783ae4b3c839ce2a78356cccd8308306482fee35e82fb39b982f9f12e82f3bceb82a99cc182771924823e560d8232a1da820143b281c41b6081c23d488199a814815e51258103242c80f8de4a80f5fc9980f382ad80e86ade80a578c880a2987a80a23af180861d00801cc96f7fefa5537fe201f97fae4f277f9e142e7f80b8e37f7faf457f5b88137ee2a92a7e6da2de7dd29a7c7dc97f4c7d9e80da7d75a7907d1311567cd889d67cc86c177cac07e37c8d51b07c7680b57c6b304c
  | 6, 15 => 0x8e6a85208e5638628e4e62f08e348ce58e26e5f78df2281e8d8c69998d7584e38d71ad8a8d34b1dc8d23a8f28cb996418cb1b5888c8b4a718c7115c78c0b847c8bd599ee8bc0dc318ba0673b8b866bf28b7197cc8b6e36028b3305c98b216dfb8b12908f8b047cde8afd75c28ae435ad8ad5b1988ac8737d8a9a11cc8a7a9db88a6a3cf38a41daa18a25b81c89d62cc389a3748f8962f7d088ea863b88b703e68887ca7488869c0b884bebd2883d2e4d87f329e787c0608a87997d8387928963873ab9ca87347efa86f221ac86eeafff86e99f1086e2d361868e67f0867ddada86709f75862eae4f8614f0478614974685e81be485d6dadd85a5078a85a4a126
  | 6, 16 => 0x995be1e19927d0ac98f5ebb898b5e8a7988d0a4b987df0ac985512b0984fbe28984f4fd897f411f197e1941497dfc53397942172974436e19700cf4396ec740396e949dc9639f1ef9635c4ff95d0f42095cbfc5595bdb7e295826379956a5a7b95455bba953836709522500394fb249d94e71d75948c5e8994749a5b944092cc942750119419aea4940cafbc93c45b1293b62eae9365297e93559811934f2dc4934c35989347c9399346376393226a3792f9ae4292cb97bc92bbc7dd92293cb09223dc85916748739129b391903f9c67902d5b0c8ffbb3a58fdbcb6e8fd743568f4be6f88f369f868f16b5ae8f1475508f037d7a8ed6120e8eca208e8e92a0de
  | 6, 17 => 0xa37f1985a303ad69a2dee76ea2c78c72a296fa28a28e7ac7a279be59a259a5f8a24b2a17a22d274ca1cf4a14a1549df8a1508fd2a14d293da14b3eada14343f0a11dae43a0c6eeada08d943c9fce969f9faba7f29f97a6339f9453929f7d46389f67cab99f6427a59f62f4729f5e08839f4031539ef3e74c9ee6922f9ea165819ea023f69df0f55e9de98fdf9dd91c739dccd3d09db907419d69c5889d5d639b9d533dd29d2cbdc99d1ecbc39cff4ebc9cc4bb989c8b5c7e9be0a61d9ba3fc9c9ba33b089b726d579b68ef7f9b624f859b57be799b52b2589b5181319b3da7be9b3c76da9b27dcd09b27740c9a77817f9a42f02f9a3c860299b6e7dd9975195b
  | 6, 18 => 0xac637b96ac4072a9ac3c988dac12c789ab94a992ab667b94ab253e7aab065264aaf860f8aab60831aaaeee81aa4ba25eaa328c26a93c0007a8fc3611a8f88700a8f4de42a8eabf1ea8cd39f2a8cc5a0fa8ca7341a8ba0a5aa89ef361a89118d0a879ffc0a874f64ba8681c0fa826a19ea7c38a13a7b0e629a780cacca76f9915a76b4f4da74f2cc8a72f7a3ba70aed3fa70555e6a6d4f2e5a677fb8ba6768364a655fa48a63ffba9a60b524da5da4240a5d0f1eea5cc4276a5c07e82a5ae5c2ea54674b0a51173f3a4cd1909a4bc745ba4a14780a471b618a46bee4da451d13ca41a194fa3f6d802a3b3a64da3ad03eca3a8571aa3a74f86a392fab3a386d01e
  | 6, 19 => 0xb5faab07b5a0c1abb58cdd66b563c7d6b4f26a23b4c0b2cfb4b45eb3b491d6f9b44ffd55b423fa9cb40eed2eb40a363cb409c199b3ed3d8fb3afc7dfb334208fb312af53b30d58ecb30ca089b2a00218b28e9da0b25b0c10b2454cc9b244fabcb23c5bdeb2295fe2b1e54ffab1d7cf0ab1c9a275b1aef003b13c9edfb12f34a4b0f242d4b0e39820b0b62913b07cd920b0787adfb04cf30cb02a2632b0167aacb0041179afedb434afecda51afa67aadaf675737af5aa227af5a155faf52b15caf3e8a8faf1d9a68aef48215aeec9bcaaeb1faadaeaff344ae7a07f8ae651889ae5de573adf72673add5ff5ead929f5ead8a9c80ad40cc1bad1c8784aca9c63a
  | 6, 20 => 0xbd9c56e8bd575833bd281d54bcf80b4bbce537febce4ffc7bcaf6157bc9fcb20bc4eba18bc2368c5bc2067d6bc182a71bbf07120bbe6ca6fbbb17c6fbb9554cdbb50a754bb3f33fabb37a523bb2c83cfba99951eba839583ba7f376aba426e1fba3fb5e4ba39020eb9dbaf1fb9ce2fa6b9c906b7b9bf3119b9b82daeb9aeb3f6b99e110bb9753605b9653685b960c546b95ca3e5b95247afb8e7ab40b8cdef7eb892642bb88b134eb8852f28b87e0ee6b876289bb8459233b83f4791b7ebde0ab7c1ce8db7beecdcb7b15b21b792a617b763de43b75e26bbb749d50ab72aadcab7211efcb6f1867ab6bae1f7b6953129b6754715b6616a07b61981dbb6187b80
  | 6, 21 => 0xc5855694c576664ec55c48f3c55adcc7c52d6e65c5207fdcc4fd7d28c4f23cc7c4c8c0cbc4a941b9c4a34fb4c49f9ecbc484c5f5c4361c27c426ed59c406c3f6c3f777cdc3ec9935c3e96d0ac3cecc72c3a85e1ec37b1572c360b222c34c616fc346522ec330613ac3248b03c2eec356c2d474bfc2a53d12c2a10f6bc29d9c4ec29cdb63c269577ec23ae89fc1960affc17b45e8c1438dfbc1369536c1157a5cc0d361dbc0aefa8cc083ac48c060a091c0591798c050b0ecc03f773cbff74d00bfc55321bfc27170bfb9dd08bfb4dfb5bfa11cd6bf9c676cbf5e8ac1bf3987e1bf0907cebebd2cbbbe769de9be414167be3bf042be1dd4cebdd9e1d9bdc2560e
  | 6, 22 => 0xcfd0749ccf6ae6fbcf16e621cef233afceeb547aceb22401ce6a62a9ce4a8116cdd3969acdb5173bcd7d885ecd56adafcd15e182cd029b64cd0101bcccd7abf8cccc8a9ecc334abecc03e04ccbf01dc9cbb00db8cb5b9707cb1a2b04cad7f953cab7206bcab55dc3ca20c209ca181554ca0d3919c9ea2d62c9d8fa86c9ccce99c9af9940c9746a0dc9519f0ac949a14ac9326c37c8e99381c8b74ff0c89415b1c889fe93c8897092c86b0e57c85246a6c8044f57c7e9128dc7e502ffc7d9c888c7cde28fc794af50c786c63dc7752a6bc7516275c74f6e12c7468b4cc7230208c6fa342cc6d99631c6d58938c628a376c6235251c614d73bc5f236b8c5c9a184
  | 6, 23 => 0xd8ec8c0ad8db6e49d8cca263d8beb561d8b073b6d8a988a8d875daffd874e14bd850905ed83c1955d83670c3d8198015d7fdf225d7bf8d9ad7a8fd70d78a46b3d72af889d6e094d3d6d828a2d6972773d67e68c5d63b1c39d5c59650d5c32709d5877c09d5729a07d51552b6d4b170fed4aba7edd481b9ced454066cd450e0c7d449e635d440ad3cd43a869fd436cf52d4080eb2d3dc1b95d3b3924cd37f4504d37781bcd307ba65d3039ce2d2f6b228d2b65212d29ba4c5d27d8efbd23889ebd222218ed1f49b28d1ddd35fd1a51e2fd1793065d15b7c90d0daef46d0973915d07e7903d0473762d03a4ab6d02ede41d000bef7cfe40e2ecfdf6416cfd29977
  | 6, 24 => 0xe1c1513be1b397a3e1977898e17ef874e164f719e112c699e0e97a9be0b0c46fe0823d48e05f7a46e054a0c7e03c95e6e017b384e0155b4be010e6c9dfd395e8dfc17743df9bd708df8e4de3df71a8c2df712cc2df6eb4acdf64b88bdebe41d1deb9fbbcde7de989de3eef08de3480bcde2a7d5ade14b5bfddfa236fddc41370dd73eacadd71a4dadd580b4fdd10cae8dcd003dedcc9e4eedcb04eb5dc91ce6bdc69f498dc6325acdc2a3976dc240b61dc21e8aedbfee986dbbb29aedb2c04c2db14ea86dac63fefdaa21f9fda9ddcc1da899927da71475dda64f10ada5beaf6da3781fdda146d3dd9d715f0d9bec9a9d9ae45bad95c2648d959101ad9150dec
  | 6, 25 => 0xe9c00022e9bd95f2e99a2c5ee9827d08e978a5eae95e0499e95479fde917dab4e8e3246ce8e04f49e863eceee83e85a5e83107c0e807bb1ee7fc7670e7c4fbd7e775aff2e71923f0e708c6e9e6cd5833e6a9b7c9e6527f1ce64c55b1e5fb4400e5f1eee5e5f1d8e0e5da4516e5ab757fe59b1a55e57ab028e579ce2be54da7b3e544b67fe542f83be4ec07f4e4db98e8e4b59193e479307ae47777d2e460b090e4119b85e3f1df4ae3e577c7e3e26edde3c9a789e3c6f487e3bc1014e3ad44d1e39e6809e37d981fe3168b9fe2e68f6fe2e2e84de2ba5319e288790ce2760829e274cbf1e268fe58e25f6f8ae247ad99e23609b5e219894fe1fbcf4ce1c8f40a
  | 6, 26 => 0xf3c7c120f3c4e9f2f378519af361f2c7f30425ecf2ab5983f267ed52f225748ef1abd6a0f16d2c8ef12bd3c4f0d41a31f0cccd2af0996f3df06ac93ef0089112efa703a7ef8bcdfbef6b2279ef6847e7ef502352ef12d323eef1cdc0eef028f8eec41fbbee50d3f0ee05fc0dedea3d61edc1a725edbcc59ced78178fed652011ed621237ed52f0aded41d198ed2a5a4aed14e65eed0724f0ec7fb3abec7cc0d2ec6f887bec5ed9e1ec55cda9ec2d5726ec2bbba2ebf28b29ebed4b1aebe8fc5bebb11d6beb813c55eb4c3ca3eb1a9bc8eaca4a5ceaa1b528ea91e1a8ea76f9e3ea5d6a38ea54bac5ea3b5d21ea1eeb02ea03d09eea00eb5ee9e1f97be9c4d5cf
  | 6, 27 => 0xfb49ed4bfb1db4a4fb15dce9fb10cafdfad792e2fad3ffe0facffe47facfb439fac0f34cfa84328afa5536affa1b5c1bfa0d9fa7f9f9ce6cf9a8b337f997bd61f9963cc4f9668c91f96609f5f914bcf6f8fa5e1ef8cc4074f8c979edf8c10352f8b42f39f886c02cf84dac8cf8421c57f7f56088f7f091e1f79c521ef78e65b6f760f6a9f74c5701f72aac78f705f1c8f6fa3532f6c5192ef6b78782f6b5bc52f6a701aef69a08d6f63f5363f61649e1f604e2f5f6045146f6027824f5ece40cf5dd3d9ff59f4fabf585ad9ef576d7ebf549d645f52b6a33f4fbad49f4e87bcaf4b66260f492dd97f4693521f459523df4468a17f441ed48f422fa3af3ea6d26
  | 6, 28 => 0xffe602bdffe175dfffb4c04dffb283c4ff9fd6b2ff99db15ff8f9f20ff52eed6ff4ea4d4ff2ee50eff0d80a2ff0316fafeff5658fec627fefeb23e9afea365bffe9d1e61fe6faf54fe6d91adfe4fb680fe365f61fe2f063afe05fcb8fdf90027fdc49faefdb307e0fdaefc54fda54812fda28674fd93ab53fd90beb6fd82807efd76da79fd73f9f7fd6000eefd5cace3fd5a24d1fd514df1fd139ba0fd03f230fccebbc2fcc24d83fcbb26fbfcae0856fca6220bfca1a5e7fc9291c7fc697111fc236be0fc02cecffbf1c7fdfba0428cfb964055fb7bd62e
  | 7, 0 => 0x11c9fc59108cbea210739a89106602d20f88aeee0f741bf20ed96cbf0ecd7e060eccb7400e62c7b30e5b66e90e56808d0de1f81f0db6ae630db3a33c0d359d660d31a8270d16e72c0cc3448b0c56f7340c11c00d0b8bbf6b0b5d6d290a6e47250a5133e10a4a180909d73f8709d69a7109c8d28f08b23b580879d88b0820a7830801277907ee9f4307852a5a07540f0806fed3e006c8af81069c6f1f06533b140626d89105b24c6805a34198058c8cb80544cdf605152b6504b0d4b10499b2c1046cf47e0451cc9a0402104d03490f6b0346c6ec02fbbdeb02f5fddb02b75e6a021cff930218385101dd076b01c0cf2f0122554d00f26ece00339b29002f4827
  | 7, 1 => 0x24c4815c24bad1af241a19e723f27fc723ea46f423bebf2123a42b1a22f2b39022ce1c6622ccb64422af2a83225227cd2232fccd21f40ce021d8aa18216845b4212bd53220c3fe2c20bd10b42039fdd71f97a2cb1ed943511eb9c8591eb180c41d26fbc01d0c61251c91f0b51c4478291c1160c61c0b1db81c02e4e51b9b06e31afacfb41ae554351ac982de1a28899f19e4b47719c2d80519b15e681983ef5b19728323196939d2196926bf194d07b418bc18ae18b98c2017c2485d17941e3716ed244d16b4e015169ad4dc1658ec56159b56a615303b8814c25be7144456111435991e14352eb4141f8fdd140ddc3213ec0a3313b478a21373217a122bc8a9
  | 7, 2 => 0x37a0f241376a4f6936aa66223661bf25360a5d8635e35c6635db2393358f846f35895b04352ef43834bd92e333ac4949333f5809333c7658333adb57332ee49d33227d1a32ba0bc33284d74d31dfadd331c32ec331b30d7c315f0dca3138d49f313507a630d47deb30a941483092a0e2301873802ff00c9c2f1086872eb1aa0b2eaeae152dc35a212db401b12d6782ad2cfda1512ceb381e2cd93b1d2cc710002cbbaac62c9d909e2c4612372b5379482b3beed92ad2a9b42aa950482a9b23e429db6eef2974afef29517290292e66d928f2496d28a5bcb42818739c27ed790926e602c326c74c0626b609292698e2d3261b7d862563fe1925029ba324f1d90e
  | 7, 3 => 0x48a30f48487c5601485c142b47f7376147e5621747c0936847b0d43a479295b9477294e6472d973446f3f1d646e757da46d9577146cd9c504691d9b84667b1cb45d1eda14541e848452de031452bb7f644efaef644aae862448b58424488eff64433319843cfd0224328304542ea7fa942a809fe419260b7417604ab40fe68b240fd5c8940c92568409f8ab4408d4406407b06a43fd89f2f3f6a22b13f1911403eca17bc3e51fe3b3e22f7d83de6e0fa3d084ce73cc117773ca49d893c5cd0913c05e1c63bcc4b8e3ba453603b8c25f93a9cdd1a3a7a29c73a2919be399a6f8b391c69b53913ae5c38d4e1af3889bf72386dc67538495668381d549c37f14df1
  | 7, 4 => 0x5ed2ab605db7a25f5d45da195d017f515cfc81f05bcd8fcd5b3f00bf5b1760205a0f56b159bf3e1358bcfd23589696e458845ced57c46348574464ab56713ef9563d6c9d563a3637560409b255eed0d955e7a0d655d97472555e780a54bb1162545c920b539709915391b86c538ed0be5310cae852e2f8d752b23514526f455b52652dd551a482425164663951529dc4509f8ca3509cfade5062e44250429db54fb0e21d4f85907a4f2308104f1c75a54ef1c5a04eecb50d4e828a574e793bc74e31041e4e14e5134def43ed4d2f3c8a4cfebf194cf00d334cae6cf64c8d80f44c50a0f34c1021324b8b4c2a4b36c4a04b0d465449d837ae49c137dd494aa4fa
  | 7, 5 => 0x717e297e7128b497711403f870f1504670bc658b705ab05b6f7a8d556f4bd97f6f36b6b86f1f7e7a6f014b916ef5db166ee55b736e7107e06e0cb12c6d7b8cdc6ce00edd6cc11cc26cb455396c96dad26c322cc86bf88c416bee9c076bbf6b7e6afb3f026a801d696a75398c69da458569415288690b0d3968f8c50e68c0f37f68a7e3c6686021f667e36ec267d35725679e3ab8679b211f6722ad0067103ec5668b0c226689a5d1664a2e4d6640f86d6608c4136525ac4a644d15206414f72b63d8096f62df652162a89ff762125aeb6139bdd86107040460c081b760a45f32608a602b6013f4555fecffb25faaa4325f6301435f10dd595eec2d245eea3ac0
  | 7, 6 => 0x86b04c3f868acfaf8682d83b86229554861a5c8185b3ccb1857f377784fccbd184d8e40084d2c17584135e9583b31a7d8374ea7983490ab0831991368302b3d682e694cb824f20f681555e53813e6f728130b34b80cebde180b1852280803b458077f7197f2d59fd7db3707d7db0481d7d601b887c5e8f137c3a52057bd48b577b901b097b592f407b300d407ad078527ac3e1087a98c0657a6d1da77a5ac63379ff8fe979cd3ffc795af53879200ff078e4f5a278ba6f2e78101b4377cbd18277cbd05377b25d08776f5179773a3b4c770282c076abcfae764d3db575a3370774e4160d742cc55d7319db9a7278be2071e7969571e3fb2171cfa26f718001a0
  | 7, 7 => 0x99ba5c9b9972845b9941b9169914f27f98a6ec689839f57d97e410729794217297941ecf96bc0ec5967edfc8966e67f096019b379595db79956af0e4956a5a7b95546bd094ffe11f94ea215094e3c1b294dbd1b494acc9529492ddb29460030e9437159c938d511f9353153f92a935379244de839242763790dec3a290943691906c6bd9902d5b0c8f8b65ae8f70f8468f0950aa8ed4acb68ea9ee8a8e6a85208d8425078d2aad3e8cc0460f8cac4f718c8c40a78c6c5e0d8c5bef5b8c29f8e18c0b847c8bfac0a48b9a7c8c8b3625d88b3305c98b1d15ca8ae474e18ac1d3288a713de38a2db7a8895dd9a188c8f8608863d05b878389bf872e521587263362
  | 7, 8 => 0xaeec9bcaae3841bcae35ed45ae08364cadf62d26adf473f8adacd301ad7136f2acf2671bac840cc0ac719787ac584a90aba7945fab7128a0aad9bca3aabb0592aa793710aa7319c3aa6baa8baa6b1466a99d0106a9536d8da8fc3611a8aceb64a888922ba837e8f9a8211e54a77db8c7a690c6e1a64e8b36a6304a8da6183f77a5ef21d7a5cfa42ba5bb71b5a5937c4ea4d2166aa3ac4ce7a392fab3a32c9765a1f4e361a14d2a6ca0e18795a0c6aa12a0506e97a039bc45a022680c9e60f45a9deb9d439de491ff9dc0a26d9da1d2b89ce2885c9ca6bdbc9c9b34849c47651d9c31e4e49c0a3ca09bea8a5f9bca85189b4c7f429b0e75849a31aaa699d4553f
  | 7, 9 => 0xc0d361dbc0c29e03c0a94172c088584ac083ac48c060a091c026c9e4bff74d00bfb0bb14bf9c689bbf75efa6bebd2cbbbebc9721bea1bb17be769f18be620e8cbdf4d4f6bdb86e86bd90d5bfbb5f66ffbaea72b3bae239e0bab4727aba47a138ba2b822dba11faf3b9c4a930b96d0978b96af156b9653685b9534e08b90cbe98b8db3bf4b8b93da7b876289bb7f96484b7794bf6b749d50ab71cf227b6e02c80b63bc650b5e0fc76b4659c05b40748eeb351fb4fb2d3f579b275c1e6b1cb75bdb19e29acb1846315b1838f47b158ad0fb14a7c74b0e39820b0bd8805b0b62913b0b06ff8b03f79e6afe37ca7af99e6ccaf5a155faf359018af0a244eaef48215
  | 7, 10 => 0xd5f72ec6d53a39dcd533317ed4d37adcd4b5a9d7d43a869fd35f5289d358ca24d2c7c583d2b37aa2d2925225d271ba71d23be8b1d175aa0ed111535ad0bc3a17d0926277d0145ca1cff609b7cf931936ceeb547acdef810bcd52d7cdcd0d9aa2cbbcb7cecb78c448cad7f953cad34aefcaae28b9ca7e81e1ca62e07fca32ce43c9d81675c9b1feafc9ad816cc98e47ffc972257ac90dcec6c87c4895c86b0e57c8357a45c82a4e78c7abb727c708d5a6c6b0bde5c68acfd0c66c1ee5c629c73fc5ca4838c5a6a101c58557c3c5825014c4cca2acc40cc707c3d12e09c3753fb4c3101f35c2d474bfc2157f87c1959e42c18ac36bc182a07dc169a7a0c11b76cf
  | 7, 11 => 0xe9e3dfc4e9877a69e8f3ed30e8b21eaee7baf5ffe78c552be7311744e72b167be6527f1ce604fcffe5f93c5de5f2c308e5ab757fe576f742e4d4507ee45de151e4386609e3c8fa22e37d981fe3412cc1e2a22ed1e2a072a0e2760958e268fe58e25f6f8ae1f09bdde1edd638e1b397a3e183f5d5e0cb2df4e010dfbadf8e4de3df1b03fdde53bb01ddc41370dd88a1d8dd44ebefdccedae9dc851221dc5b1b28dc21e8aedc07acb5dc06615adbbb29aedb7c6105db4ac3addb2c04c2db27b5cbdae1e332dada05f9dabcacbbdab6ff36da5e734eda5beaf6da067d68d98ea32ed982c8fbd916e5cfd80e38fad7fdd228d7c3a15ed75bfcc7d6fd65ddd6363344
  | 7, 12 => 0xff123350ff0a3806fee73185fee14d72febb539efe971ab2fe777aaafdf4a2a0fdbbdf89fd76da79fd2dc956fd1304b1fcd4c3e5fc4e4806fbd7e007fbc9cfcffbadfa39fab21684fa4e329afa359d84f9a8b337f92dd199f9294428f8ec2452f8037aa5f79c521ef75ba0adf61649e1f611f838f5b500def5944dbbf542c7dcf46969daf43dcd05f3c7c120f303c3f4f2c3d571f1dccc71f08a2e90f071128bf05ab396f00c28baf0092431efb5a3deef7c4fd9ef2e9b0feee8ad45eeca28f2ee9b0dd6ee12c54dedacebaced652011ece046c1ec58a0dbec4ae460ec01c0ebebed4b1aeb7c0bb4eae0405beac36ef1eab44034ea5d6b67ea5d0618ea2a9a5c
  | 7, 13 => 0xff9fd6b2ff1a6c23
  | 8, 0 => 0xfe971ab2f92dd199f61649e1ee12c54deab44034e5f2c308dc21e8aed43a869fc708d5a6c68acfd0c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb160e5e2b158ad0fb03b1c5fa4234630a0e187959437159c9311a7b38f8b65ae8302b3d677cbd1827319db9a69904ec962a89ff75d017f5155d974724e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f29b5cb38242a74e0196926bf
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000fa00fa00f0000000a0a0a0a000000000f000f000f0000000aaa0aaa000000000f0a0f0a0f0000000ccccccccccccccccaa00aa0000000000
  | 0, 1 => 0xff00ff00ff0000003f3f3f3f3f3f3f3ffafafafaf0f00000ffffffffffff0000fa00fa00f000f000ff00ff00ff00ff00fcccfcccfcccccccf0f0f0f0f0f00000
  | 0, 2 => 0xa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f055555555ffffffff3333333333333333ff00ff0000000000f0f0f0f0c0000000aaaaaaaaaaaaaaaaf0f0c0c0f0f00000
  | 0, 3 => 0xeeeeeeeecccccccc8888888800000000f3f3f3f3f3f300000f0f0f0f0f0ffffff0f0f0c0f0f00000aa88aa8800000000ffffffff00000000fa00fa00fa000000
  | 0, 4 => 0xff00ff00ffffffff00ff00ff003300f0a0f0a0f0a00000ff00ff00f0000000ff00ff00cc000000f0f0f0f0c0c00000f0f0f0f0f000000000ff00ff00ff00ff
  | 0, 5 => 0xfff0fff000000000c0c0c0c0c0c0c0c0f0a0f0a0f0a0f0a00f0f0f0f0ffffffff0c0c0c0f0000000fff0fff0fff0ff00ff00ff00ff000f000f0f0f0f0f0f0f0f
  | 0, 6 => 0xff00fa00ff000000f0f0f0f0f0f000f0fffffff0ffff0000f000f000f000f0000c0c0c0c0c0cccccffccffccffccffcccc00cc00cc00cc00f0f0f0f0f0f03030
  | 0, 7 => 0xc0c0c0c0c0c00000f0f0f0f0c0c0c0c0ececececccccccccf0f0c0c0f0f0c0c0ff00ff00c0000000c0c0c0c000000000ee00ee00cc00cc00f0f0f0f000000000
  | 0, 8 => 0xff00ff0ffffffff3f3f3f3f3f33333ff00ff00fc000000f0f0f0f0f0a00000fafafafaf0f0f0f03f3f3f3f3f3ffffffff0fff0fff0f0f0fa00fa00fa00fa00
  | 0, 9 => 0xfff0fff0fff00000f0a0f0a0f000f000f0c0f0c0f0c0f0c0ff00ff00cc00cc00ee00ee00ee00ee00aaaaaaaaaa000000ff00ff00ff00fffff0f0f0f0e0e00000
  | 0, 10 => 0xeecceecccccccccc0f0f3f3f0f0fffffaaa0aaa0aaa0aa00fcfcfcfcfcfcfcfcff00ff00ee000000c0c0c0c0c0000000ff00ee00ff00000000ff00ffffffffff
  | 0, 11 => 0xf3f3f3f3f3f3f3f3e0e0e0e0c0c00000f0f0f0f0f0f0a0a0ff00ff00f000f000ffaaffaaff00ff0000ff00ff33fffffffaf0faf0f0f0f0f0f0f0e0e0f0f00000
  | 0, 12 => 0xf0a0f0a0f0a0a0a0ee00ee00ee000000ffccffccffcccccccc00cc00cc000000fcfcfcfcfcfcccccf0f0f0f0f0c000000c0c0c0c0c0c0c0cf0c0f0c0f0c0c0c0
  | 0, 13 => 0xff00ff00ff0000fa00fa00fa00aa00a0a0a0a0a0a00000f0f0f0f0f0f0c0c0fff0fff0fff0fff0e0e0e0e0c0c0c0c0aaa0aaa0aaa0aaa0e0e0e0e0e0e0e0e0
  | 0, 14 => 0xff00ff00ff00f000ff00ff00ff00aa00aa00aa00aa000000ff00ff00ff00cc00ee00ee00cc000000f0f0f0f0f0f0ffff0f0f0f0f0f0f00005555555555555555
  | 0, 15 => 0xf0f0f0f0f000f000faf0faf0f0f000000f0f0f0ffffffffff0f0f0f0f0f0f000aa00aa00aa00aa00aaa0aaa0aaa0a0a0f0c0f0c0f0c00000ffaaffaaff000000
  | 1, 0 => 0xffffffffffcc000000000000ffffffffaaaaaaaaffffffffff00ff00fa000000aaaaaaaaa0a00000e0e0e0e0e0e00000f0f0f0a0f0f000000f0f0f0f3f3fffff
  | 1, 1 => 0xffffffffc0c00000cccc0000cccc0000ffffffffff00ff00fcfcccccf0f00000ffff0000ffff00000f0f0f0ff0f0f0f0ffff0000ff000000ffffccccffffcccc
  | 1, 2 => 0x8888888888888888fffffffff0f00000fafafafa00000000fafa0000fafa000055555555aaaaaaaacccccccccccc0000fffff000ffff0000faf0faf000000000
  | 1, 3 => 0x5f5f5f5f5f5f5f5fffaa0000ff000000555555555555ffffc3c3c3c3c3c3c3c3ffaaffaa00000000ffffffffcccc0000eeeeeeeeeeeeeeeef0f00000f0f00000
  | 1, 4 => 0xfffffffffffff0f0ffffcccc00000000fff0f0f0ff00000055555555ffff0000ffffffffff0000005555555555550000fffff0f0fffff0f00000000000ffffff
  | 1, 5 => 0x33330000ffffaaaaaaaaaaaa0000aaaaaaaaaaaaaa005a5a5a5a5a5a5a5a5555555500000000aaaaaaaaaaaa8888ff000000ff0000000000ffff0000ffff
  | 1, 6 => 0xf0f0f0f0c000c000ffffffff55555555fffffffffcfc0000aaaaaaaa0000ffffffffffffccccccccaaaaaaaaaaaafffffff00000fff00000ea00ea00ea00ea00
  | 1, 7 => 0xff00ff00aa00aa00eeeeeeee00000000f3f33333f3f33333000f000fffffffff00000f0f0000ffffffffffffffff0f0ffffff0f0ffff0000fffffafaffff0000
  | 1, 8 => 0xaaaaaaaaa0a0a0a0ffffffffffffaaaaffccff00cccc0000ffaaffaaffaa0000ffffffffffff3333aa88aa88aa88aa88ffffaaaa00000000333333333333ffff
  | 1, 9 => 0xc080c080c080c080fffffffff0f0f0f0f300f300f300f300a2a2a2a2a2a2a2a2ffffccccffff0000ffc0ffc000000000aaa0aaa0a0a0a0a0cccccccc00000000
  | 1, 10 => 0xf3f3f3f300000000eeeeeeeeeeee0000cccccccccc000000c0c0c0c0c000c000ffff5555ffff000033333333cccccccccc33cc33cc33cc33ffffff00ffff0000
  | 1, 11 => 0xffffffffcc000000fcfcfcfcfcfc0000ffaa0000ffaa0000c000c000c000c000000000000000fffff0f0f0f00f0f0f0fffffffffffffcccc00ff00ff0fff0fff
  | 1, 12 => 0xaaaaaaaaf3333333f3333333fcfcf0f0cccc0000aa88aa88aa888888aaaaaaaaaa00aa00c0c00000c0c0000000ff00ffff00ff00aaaaaaaa88888888
  | 1, 13 => 0xff0000ffffffaaffaaffaaffaaa5a5a5a5a5a5a5a5fffffffff0000000ffccccccff000000ffffffffffaa0000f0000000f0000000fafafafafafafafa
  | 1, 14 => 0xffffaaaaffffaaaa000000000000f0f0fa000000fa0000000fff0fff0fff0fffaaaaaaaaaaaaa0a0ffffff00ffffff00ffccffcc00000000ffffaaaaffff0000
  | 1, 15 => 0xf0fffffffffffffffff00ffaaaaaaaaffff0000f0a00000f0a00000ffff0000f0f000000f5f0f5f0f5f0f5fffffc0c0ffff00008080808080808080
  | 2, 0 => 0xf0f0f0f0a0a0a0a0ffffffffffffff00cccc0c0ccccc0c0cf3f30000f3f30000fafaaaaaf0f00000ffffffffaaaaaaaafffffffffafa00000ff00ff00ff00ff0
  | 2, 1 => 0xffffffccffff000033cc33cc33cc33ccccccc0c0cccc0000ffccffccffcc0000aaaaaaaa55555555f080f080f080f080f0f0f000f0f00000000000003333ffff
  | 2, 2 => 0xff00aa00ff000000f00ff00ff00ff00f000000000000ff00aaaaaaaa88880000f0f0a0a0f0f00000ff333333ff333333fffffffffff00000ffffff0000000000
  | 2, 3 => 0xaa80aa80aa80aa80ff00ff0000ff00ffffffeeeeffff0000fafa0000f0f0000055aa55aa55aa55aaffaaffaaffaaaaaa9999999999999999ffa0ffa000000000
  | 2, 4 => 0xaa55aa55aa55aa55fff0ff00f0f00000ffffffffeeee00003c3c3c3c3c3c3c3c55ff55ff55ff55fffffffcfcffff0000fafafafafafa0000eeeeeeeecccc0000
  | 2, 5 => 0xfffff0f0000000006666666666666666f0c0f0c0f000f000f0f00000f0000000ffaaaaaaff000000555f555f555f555fffffcc00ffff0000ff00ff00c000c000
  | 2, 6 => 0xcc000000cc000000ff00cc00ff000000aaa0aaa0aa00aa00ff00f000ff000000fafafafafafaaaaacccccccc33333333ccccccccc0c000000f0f0f0f0fff0fff
  | 2, 7 => 0xffffffffa0a0a0a0ffff3333ffff333305ff05ff05ff05ffffffffaaffff0000cccccc00cccc0000e0a0e0a0e0a0e0a0ff000000f0000000000000000000cccc
  | 2, 8 => 0xffff0000cccc0000ffcc0000ffccffffffff0f0f0f0faaaaaaaaffaaffaaeeee0000eeee0000ffff0000cccc0000ffffffcc00000000ffff0f0fffff0f0f
  | 2, 9 => 0xffff0f0fffff0000ffff00ccffff00ccffcc0000ffcc000000000000cccccccceeaaeeaa00000000ffff00ffffff00ffffff3030ffff3030aaa8aaa8aaa8aaa8
  | 2, 10 => 0xffff2222ffff2222aaaaaaaaeeeeeeeeff00ff00ffffffff00000000ff00ff0000ff00ff00f000f000000000ffff0000f0f0f0f0f0c0f0c0ffff000fffff000f
  | 2, 11 => 0xf000f000f000f0ffffffff88888888f000f00000000000aaaaaaaaafafafaff0f0f0a0f0f0f0a0ffff3300ffff3300ffff0033ffff003333ff33ff33ff33ff
  | 2, 12 => 0xf0f0f0f01f1f1f1f1f1f1f1f55550000ffff00000000f0f00000f0f0ff0f0f0fff0f0f0fcfcfcfcfcfcfcfcf0000cccc0000ccccf0fff0fff0fff0ff
  | 2, 13 => 0xfcfc0000fcfc0000ff00ff00ee00ee00ffff33ffffff33fff0ff00fff0ff00ff0000ff000000ff00ffff00ffffff0000ffff3f3fffff3f3f00000000ffccffcc
  | 2, 14 => 0xffffffffc0c0c0c00000cc000000cc00cfcf0f0fcfcf0f0fffc0ffc0ffc0ffc0aaaaaaaafafafafa00000000fafafafaff00ee00ff00ee00ffccffcccccccccc
  | 2, 15 => 0xffffaa00ffff000000ff00ff00000000ff0cff0cff0cff0cffffffff11111111cccc8888cccc0000ff000f00ff000f00ff00fa00ff00fa0000550055ffffffff
  | 3, 0 => 0x5555555577777777fe00fe00fe00fe00f0f0f0f0f0a0f0a0f0f000f0f0f000f00000c0c00000c0c0ccff00ffccff00ffee000000ee000000aaaaaaaa0a0a0a0a
  | 3, 1 => 0x555555555f5f5f5f00000000ff000000f0f00000ffff0000ffffffff00550055ffc00000ffc00000ffff0c0cffff0c0c55555555550055000000ffaa0000ffaa
  | 3, 2 => 0xfffffffff000f000eeeeaaaacccc0000aaffaaffaaffaaff00aa00aa00aa00aa0055005500550055ff0fff0fff0fff0f0f000f000f000f00ffffffff00ff00ff
  | 3, 3 => 0xffff00f0ffff00f00000eeee0000eeeef0f0f0f0fffffffff5f5f5f5f5f5f5f55050505050505050fcfcfcfc00000000fffffff000000000f0f0f0f0f0fff0ff
  | 3, 4 => 0xfff0fff0f0f0f0f0f0f5f0f5f0f5f0f50f0f3f3f0f0f3f3f00000000f0f000005544554455445544aabbaabbaabbaabbffff0f00ffff0f00ff000000ffff0000
  | 3, 5 => 0xf0f0f0f0f3f3f3f3ffffffffaa00aa00aaaaaaaa22222222eaea0000eaea0000faf0faf0faf0faf0f0e0f0e0f0e0f0e0dddd0000dddd0000f5f50000f5f50000
  | 3, 6 => 0x303030303030303eaeaeaea00000000aeaeaeaeaeaeaeaeececececececececffffffff0000ff00eecceecceecceeccffff0a0affff0a0a0f0f0f0f3f3f3f3f
  | 3, 7 => 0xfcccfcccfcccfccccccc00cccccc00ccffffffff333333330000000000ff00ffaaaaaaaa00aa00aaaa88aa8888888888aaaa0000ffff00000000fafa0000fafa
  | 3, 8 => 0xcc00cc00cc00cceeee0000cccc0000aaaaaaaa80808080c0f0c0f0c0f0c0f0ffffffff0c0c0c0cffff1111ffff1111ff88ff880000000011111111ffffffff
  | 3, 9 => 0xffff0303ffff0303000000000f0f0f0fffff0000ffffffffffffffffcc00cc00fffafffa00000000f0f0f0c0f0f0f0c0f0f0f3f3f0f0f3f3ccffccffccffccff
  | 3, 10 => 0xeecceecc00000000f0f03030f0f03030f0c00000f0c00000ffffffaa00000000f0f0f0f0e0e0e0e0cfcf0000cfcf0000ffffffff00330033c0000000c0000000
  | 3, 11 => 0x5555555544444444ff550000ff550000eaeaeaeaeaeaeaeaf0f00000c0c00000aaaaaaaaa8a8a8a8ff11ff11ff11ff110f3f0f3f0f3f0f3fc0c0c0c0f0f0f0f0
  | 3, 12 => 0xcccccccccc00cc00ffffffff000f000f00000000cccc0000d0d0d0d0d0d0d0d0faaafaaafaaafaaa0000fff00000fff0ffff00aaffff00aa5555555550505050
  | 3, 13 => 0xf000f000f000fffff0fffffff0fff0f0f0f0f0c0c0c0c000055550000ffffe0e00000e0e00000ffffa0a0ffff0000ff05ff05ff05ff05aaafaaafaaafaaaf
  | 3, 14 => 0xf2f2f2f2f2f2f2f2ffff3333ffff00000f0f0f0f00000000f3f0f3f0f3f0f3f0cccc0000ffff0000ffff0000ffff00ff0000fcfc0000fcfcffccffccff00ff00
  | 3, 15 => 0xffff0000ffff3333f3f3f3f3f0f0f0f0ff003300ff00330033333333ffffffff00fa00fa00fa00faff00ff00fa00fa00cc88cc88cc88cc880f0f0c0c0f0f0c0c
  | 4, 0 => 0xee00ee00ee00eeccccccccffffffffffff0000c0c00000f0f0e0e0f0f0e0e0ff000000cc0000000f0c0f0c0f0c0f0caaaaaaaaaaffaaffaa88aa88aa00aa00
  | 4, 1 => 0xeeaaeeaaeeaaeeaaff88ff88ff88ff88ffa0ffa0ffa0ffa0ff33ff33ff33ff33330033003300330011ff11ff11ff11ffcccccccc88888888ff00ff00ff33ff33
  | 4, 2 => 0xffff0055ffff0055ff55ff55ff55ff555500550055005500aaaaaaaaaaa0aaa0cc00cc0000000000aaaaaaaabbbbbbbb00000000555555550000ffff0000ff00
  | 4, 3 => 0xffffffff05050505afafafafafafafaf0a0a0a0a0a0a0a0afcccfcccccccccccffff0000ffff0f0ffafafafaaaaaaaaa00ff00ff33ff33fffffcfffc00000000
  | 4, 4 => 0xffffffff0000ccccffff0505ffff05050000f0000000f0000000ffff0000f0f0aaaaaa88aaaaaa88ccff0000ccff0000faaafaaa00000000fff0fff0ff00ff00
  | 4, 5 => 0x5555555555ff55fffcfcfcfcccccccccf0ff0000f0ff0000aaaaaaaaa000a000dddddddddddddddd4444444444444444bbbbbbbbbbbbbbbb2222222222222222
  | 4, 6 => 0xff00ff00cc00cc55505550555055503030303030303030ff00ff00ff0fff0faaaaaaaa880088000f0f0f0f0f000f000033003300330033fefefefe00000000
  | 4, 7 => 0x5050505ffffffffe0c0e0c0e0c0e0c0ff00ff00fc00fc00ffaaffaaaaaaaaaaffffeeee00000000ffff8888ffff0000aaaaaaaaaa88aa88ff330000ff330000
  | 4, 8 => 0x5577557755775577ffeeffee00000000ffffffff0000f0f0ff0f0000ff0f0000f1f1f1f1f1f1f1f10f0a0f0a0f0a0f0afffffafa00000000f0f3f0f3f0f3f0f3
  | 4, 9 => 0x5050505050505050000000033333333aaaaaaa0aaaaaaa01111111111111111333333330000000000000000ffaaffaa777777777777777700000000fff0fff0
  | 4, 10 => 0xfffff000fffff000ff00f000ff00f000aaaaaa00aaaaaa00eeeeeeeeaaaaaaaa0e0e0e0e0e0e0e0e00000000eeeeeeee00330033fffffffff0c0f0c0c0c0c0c0
  | 4, 11 => 0xffff8888ffff8888ffffc0c0ffffc0c0fffffafafffffafac8c8c8c8c8c8c8c8fefefefefefefefeccccccccc0c0c0c0fffffffffafafafacccccc00cccccc00
  | 4, 12 => 0xffffffaaffffffaaffeeffeeffeeffeeffffa0a0ffffa0a0f8f8f8f8f8f8f8f8ffff5555ffff555500000f0f00000f0fffffaa00ffffaa00ccc0ccc0ccc0ccc0
  | 4, 13 => 0xffffcc00ffffcc00aaaaa0a0aaaaa0a0f0f0a0a0f0f0a0a00000333300003333fcfcfcfcf0f0f0f0ffffffffeeeeeeeefffafffafffafffaf0f0f000f0f0f000
  | 4, 14 => 0xfffffffffcfcfcfcffffffffffaaffaaa000a000a000a000fffcfffcfffcfffcff00cc00ff00cc00cccc8888cccc8888fffffffffff0fff0fcf0fcf0fcf0fcf0
  | 4, 15 => 0xa8a8a8a8a8a8a8a8aaaa8888aaaa8888000000ff000000ffffffffffffccffccfffffcfcfffffcfcffffeeeeffffeeeeccccc0c0ccccc0c0fffffff0fffffff0
  | 5, 0 => 0x555500005555ff00aa00ff00aa008800880088008800fc00fc00fc00fc00ffffffccffffffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x60040530100100cc02004003
  | 4, 0, 0 => 0x840101c2040280807c1e40281d004074028070501c40281b0041a40641800417403c160541440280801c14404c12004114028100040740180800407403c0101c0e4028080040340280d0040540300b00405402809020074
  | 4, 0, 1 => 0x4c2100407403c0105428403c020040740042e01c27403c2d00407404c010442c404c210041140282b0040740a8040040740a416004074004070a02740981601c144028250040740901601c14408c2200407402821004154
  | 4, 0, 2 => 0x58010542740ec010e8114020390040740903804414403c0101c1c40900101c28403c080040740dc160040740283600407403c160040740d4340040340280101c33403c010b81540c8080c4074028300040740bc04004114
  | 4, 0, 3 => 0x90160041540280101c4240281001c14410404004074028010541c40281b00407400407070204028080041540200101c20410008004074028010fc07403c3e004074028080f407403c3c0040740ec16004074090010b8074
  | 4, 0, 4 => 0x130080040740204b0040740281200407404c210044a404c210441441240800407408c16004074028480040740580101c47402846004074028220040740ec38004114114160040740284400407403c430040540281d01c144
  | 4, 0, 5 => 0x282100407403c540b807414c1600407403c1607c1e403c0801c14404c011481141441600407403c1601c14408401044504028080041a40283001c14413c3400407403c1600403403c090580740304e00400403c4d004074
  | 4, 0, 6 => 0x20070502041700800407416c08004004028100041540580101c5a40400101c2040283f01c14403c59004074028580040740280815c0740280101c5640e00104447406404004554030340040340280101c2c40a40101c284
  | 4, 0, 7 => 0x580101c27403c670040740282201c144028020040740586600407419416190074028630fc0740286200407403c0101c61403c6000407403c010b807403c5f0040740285e00407403c0101c28403c5d00407402808054144
  | 4, 0, 8 => 0x2c080040740d80101c20403c1600415403c010fc07403c6c004074028080040741ac0400407403c6a00407408c1601c14404c2b004114064040046940200101c2740284601c14403c160f407403c680040740ec010b8074
  | 4, 0, 9 => 0x900800407406467004754028010fc1540043f01c2040981600407403c4e0040741d0080040740587300407403c720040740901600407403c0101c714090380047040200101c6f403c080041540646e0046d40280101c1c4
  | 4, 0, 10 => 0x903800411403c7c004074064250047b403c07050284064040047a402879004074028011480741e01600400408c010b80741dc080040741b80800407408c0101c284020010542040282101c144060160040741d808004074
  | 4, 0, 11 => 0x210160040740903800483402882004074028810040740280101c80403c7f00407408c160041540903800407404c210047040287e004074090010447d403c2e01c14403c160041a403c5f01c144028220041540880101c204
  | 4, 0, 12 => 0x3c1615c0740181600407403c2100407405807050274
  | 5, 0, 0 => 0x64400048e05d48d028080040750000a0400101d00a23016004075064080041109d48b028010448a5224130580101d48803c160040750640a11811051487028160040750305c0e00104540a0200101c205030160040709d40f0580104486503c16004070a141903c16004855
  | 5, 0, 1 => 0x646b010010454960580101c205064160040709d4000280801c144028952500105d48b02816004935028012482e01d40c02816004075064230581105140c028010b815503c080041121948b03c010b80752440a0580101d48b24034004115030010b80708148f028010b8075
  | 5, 0, 2 => 0x300a0200101d419028010441c503c16004072194190d801044205028082640101d4190b4012387b502898004071f541903c010fc1150640f1b001045419028080041150280d0580101d40c02c1600407503c160042e01d4960281600415503c160041101d40f0580101c975
  | 5, 0, 3 => 0x6408004111bd4780281600407504c160041128141922c400049f50300a0040707140a0340800407503c080041101d49e04c1600407503c160049201d40c0580101c6f503c16004071d540c03c160041550640a0200127541922c0a27011526c0f0580104549a02822004075
  | 5, 0, 4 => 0x22c5c0e00104541903c0104471522c160040709d4190280101c1c5028010fc112194a603c160041152940a0580101d4a304c160044a50640f0580105540c02816004a4528c1305811051419028080040750640f0580128940a02001214865028080043101d4a102808004075
  | 5, 0, 5 => 0x2001044202194191d0080041150640a0580129141903c720041150300a0f80101d42f2a434004115064240580104548b170010447d5030740580101d42f0d001044a85028130200101d41902808004835268230580101d40a020340040750300a0f00101d4a702808004075
  | 5, 0, 6 => 0x1308401045019090080041150648b2c00105d40a0580101caf5064980d0011a54190043f044205030760580101d40a0042e0fc0750281607c9201d40a0043f0440750640a020ae05141902808004ad50648b028012b1419098160041150640a020012ad41902808004aa5
  | 5, 0, 7 => 0x2816004b401d4190601600411502816004920554a30580104450506440004172a14080041101c205028012483f01d4160049201c2052cc0f0580101d48b03c16004155030160041508141902808004b2522c5c0e00101d4191d80800411522c2f0d0110514192c434004695
  | 5, 0, 8 => 0x2e80a004070a14b91703800411506423004110a14b8028160040750640a084011294192a440004175028160200101d48b0bc3400403522c0a0040707141902821044145064240580101d48b04cb700411502808004110554b603c160041150640f0589925d4b502816004075
  | 5, 0, 9 => 0x640a2f42e0454b90281600407522c34004112f141922c4005c145064a90b4011ed4190281000470506477020010454190b4011eca85064240580120d40f0580101c145030770580101d4191b808004115028230580101d40a0580101c1c5028902600104540a0580101cbb5
  | 5, 0, 10 => 0x3c160046401d4a302816004075064c4058011ed41908c010b81150280800407055419028081c014530c0a0580101d4960e0010442050640a0200130942a0280800407502808004070714c10280800411502816004073014bf2a41600407503c162f80104540a0200101c005
  | 5, 0, 11 => 0x300a10c0101540a05801054a4532c0a058070514190285d004ae522c760580101d48b328340041150648b0d0013254b30280832011528c13004110a141903c16004c753180f0580101d4b9028080040750648b0b47b05140a254080041150000f0580101d0c502816004075
  | 5, 0, 12 => 0x28c130042e04542f028080041153400a0580705141903c160046950648b004cf1ed40a03c1601c1453380a0200101d45b03c16004075028952600105d41903c110502850648b334cc0514cb028100040750640a1e40104540a088010448650640a0045204540003c08004074
  | 5, 0, 13 => 0x8c16004112194131fc980041150640f0b81105140a058d60040750640f17c1105140a058013540751ac0f0580101d4190880104420502810004c801d48b04c013501150c80a0200101d40a088010440750640f1f0010454d30281600415522c0a0581134941922c16344115
  | 5, 0, 14 => 0x640a0041120141903c7f004115000080040708108b328013701150281601c1436d48b028da00411508c160041101d419090380041153640f0580101d48b0e001044d850640f058012b9400028010fc07422cd73341105148b02c38004115170380048e04544f02816004075
  | 5, 0, 15 => 0x22c160041138541903c16004e05064160441409d4df02816004075340131fc0104540a15008004075030190d0011a54190288200411522c0b0e00101d40a3781600407503c160100101d4193742d0047b50640a2040104541903c08004ae503c16004071ed40002808004154
  | 5, 1, 0 => 0x4ca90580138d41903c160047050640a3981604541902809020115028e50580101d48b04c4e0041150640f0580139148904c16004e350300a0580100d4cb0280101c28503c160441421940a02038004075028010e8e201d40c1ac340040750640f0840104540c0284d004075
  | 5, 1, 1 => 0x3c160440705140a0e0e90040750640a0043f2b942405838004115028382600705140c0281601c1453400a004070a140f3a0160040750640a0400104540a03c0101c285028080041139d40a020012b88650648b02c0105d41903c010440e504ca90580705148b04c7f004705
  | 5, 1, 2 => 0x6408004ae08141922c0a004ed522c131380101d40c0280801c14502808004ae01d4ec04c160041153ac0a0580101d4c40281600407502821004112194190281d0041150640a0441407140f0580101c1750640f020011c14cb028010b80750640a020110514ea02816004075
  | 5, 1, 3 => 0x3c1607c0101d40a084010440750640a0200705140f10c160040750000a0880101d01902808004e3522c40004172194193b8080047b50300a1502e01d45c2a4380041150300a0581f079419028100040750648b0d0011a545c0e001044a853400a0042e01d40a03c010b8075
  | 5, 1, 4 => 0x640a09401045419090160441453c00a0200101d419028010fc70522c2d0047b21940f05801320075064230880104540a0580101cef522c5c0e01105140a004070a0db50d42f0d00104540a020011c08653400f0580101d4a90580101c5052680a0580101d41908401044205
  | 5, 1, 5 => 0x64343a4011a540a0042e01cdb50642a0100104548b0281000407506408004700814190a416004115028160040709d40008c1600407402808004071c140c04c7f004115064010442809d40c02859004075064260581105141903c160047a53c80f0580101d4f103c16004115
  | 5, 1, 6 => 0x640f058013cd4cb0580101c205064010b81109d48b26c2d0047b5028160200705141903c2d00411504ca9004070a140c0285d0040750648b02c0101548b0280801c145028160400101d40a0200101c1e5064941000105d40a35c9800411503c01044282194190282b004115
  | 5, 1, 7 => 0x280f058010554d00580101c2050648b2c0013e140f0580101c2053dc0a0200101d40f0580101c05503c010b81121940a0580101cf65064403d40105d40f0041101c2850648b004693d14960283800470502838004e201d40c0280101c28532c0a0580105540f0580101cdb5
  | 5, 1, 8 => 0x28c0a058070514fb02838004c750300a0042e01d40c0285f0040750640a0c0010454c30281601c145030320583101d451058be0041152340f0580101d4132a4010b80752e40a0580705141904c210041150648b0047b3e94d00281600415502816004072814f902816004075
  | 5, 1, 9 => 0x300a0040718540f058990040750640a0d80104541922c0104500522c131fc0104541903c160041150640a004110cd40a0580101cff52580a0580101d4fe0580101c2050000f0580705100f0042e04407502816004fd2194190c8080c41150642d3f0011ed4b302810320115
  | 5, 1, 10 => 0x3c160043101d41903c010441c52840f0580101d4190282200470506424004110a14b60280800470522c0a1740101d4160041109c8653c40a06c0104541903c0800411502816004b436d496028080040750640f058012754190dc160041154040a0580101d40c03c16004075
  | 5, 1, 11 => 0x28582f80104547803c16004075030160e40101d40a35d0400411504c160840104548b04c7f004075064340048e1a540a40c380041150640f0580101d502028080040750300f0200101d40002821004074028160041536d40f058012148650580101c2036d40a09016004075
  | 5, 1, 12 => 0x640f0f00104540c028160f40753b80a0200101d46503c160040750640f0200101d419090010b811503c130580101d48b0bc340046954180a0200101d40f058340040750648b138011ed419029050b8115058010440709d41903ce800417529c0f0580101d40c02868004075
  | 5, 1, 13 => 0x258240580101d419028010fc115028010441c21940a40c380040750300a058012d140a41c980040750640f058ae051488028080040750640f058012b541903c3e0041150640f058012ad41903c16004aa506423058011c140a0200104486502808004070a141902808004855
  | 5, 1, 14 => 0x2e40a004070a141903c16004b250300a0043f01d4382600101c205030160040708140a059090040750300a1b00101d4191000800411523c0a0580101d42f2c43400411504ca90580105548f028010e8115028160040742140c0286a004075030400580101d42f26034004115
  | 5, 1, 15 => 0x2801044070714190280800455502808004072194a30280101c28528c130840104541902816004b4503c160041105541902001044205028080042e01d40a02001044075028720040736d40a0200101c975028160049201d41922d0a0047b5028382600105540c02816004155
  | 5, 2, 0 => 0x2808004071b550c02816004075064402600105d48b028160050b5028080049201d419028010fc07528c13058011c1419104040041150300a0200105548b03c0800407526c0a0200104540c0200101c2050640a06c0104540003c0101c284064010441c08142305801320115
  | 5, 2, 1 => 0x300a004071c540f0580101c1550640f058700514190200101c2053ec5c0e0010454a3028010b8075028160050d01d40a0e001044ff50640a0200128941903c16004c253040f058010454240580104486503c160040700148d04c080041152e40a0042e01d40f05808004075
  | 5, 2, 2 => 0x300a1380101d41902801044425065120285f0455110281600407506434004692a140c028720040752cc0f058c80455100280800411503c950580104550f028160041a50640a04011051496028010447d5064980b4011ed40003c010b80740640a0200105541922c160450e5
  | 5, 2, 3 => 0x3380f0580101d41902821004705124160040736d4960283800407522c0a0043f01d40a090380041150640a074110514131fc012381150640a0880145148b0bc340047050dc95058010454a303c1600407502816004072914192a4340046950283844c0101d42405801044075
  | 5, 2, 4 => 0x640a0209925d48b4603400411504d170580101d4b30280800407522c0a020010554a504c1600411522c080040708141903c012b82852580a0e00120d435028160040750648b458010454d3028160040750bc0f0580104541922c341a4145028160040745540a058010fc075
  | 5, 2, 5 => 0x130382600104541922c0a0591950640f0042e2b940a05801190075258240e00104540a0200101c145028382600131d41908c16005145028160200105540a020010fc075058080040708149a0281601c1450640a088010454000580101c2740c80f0580101d4b602808004115
  | 5, 2, 6 => 0x28c0a0580105541912408004115064230580104551d0281600407528c1600407081419028220040750291c0e00101d40c124160040752e40a0580105541922c160051b523c0a0e00104540a020be0041154680f0580101d4b90580101c205064160041111d41902846004115
  | 5, 2, 7 => 0x304c0580101d40c0584b0040750302f0d00104540f15016004075029210580101d4000280101c1c40640f004700a140a059200040750640a0200131d41922c340051f53180a0200101d40003c1600415422d1e0580104540a35c980441450000a0200101d0ba02816004075
  | 5, 2, 8 => 0x4c7f004112a140c0287c004075224131fc01045419058012b82750640a020011a541908c1600407503c160e00101d41903c4d00411516c0a0200101d4ec028160040750644c020010454190204b0041150648b0b40148d40c028070502854880a0580101d48802816248075
  | 5, 2, 9 => 0x28160880101d41922c0a04524522c5c0e00131d46b028080040750300a0b80705140c028160041a5030191000105d40c0285f01c1450640a0c01105140f05801044e7503c16004ae21941913c3400411526ca9058011ed4132a47f0041150640f0241604541903c010b8705
  | 5, 2, 10 => 0x1040f0580101d40a0e098004e05030190b4011ed4ce03c3800411522d280043a04549a0280101c2850648b0580149d4191441600411504c163a40101d41903c160044a522c131fc1105141903c160441454980a0580101d52502816004075000240580101d0960281601c145
  | 5, 2, 11 => 0x640f0580138d419058011c02750648b004dc47d48b0bc340041153640a0200101d40c0287f0040750640a004ae0714fb028380040750640f0201105152902816004075028160100101d4a304c160040750640a020012b940a18c080040750300f0580705140f058012b8075
  | 5, 2, 12 => 0x26c0a20401045419028010442c503c160047021941946816004755170382600104540a35d0404414504c16004d50454190a4010442850640a0840104541922c340052a5028080100101d41903c1601c1452680a0042e01d41903c540b811522c131fc0138d40a0200101c7b5
  | 5, 2, 13 => 0x300a004070394b30281624807522c134b40104541902858004115028080441421941922c4000417522c2f0d00101d48b1fc010445050640a0041115940a04c210041150300a0585701d4f003c1600407504c7f4b00104541902808004e054ac130580104540a04001044865
  | 5, 2, 14 => 0x641600411169419028011c01c5064100041108140a3a00800407522c13004114c142f0d0e90041154bc0f0580104540a040010440750305c0580101d40c16c1600400506476058012b9419028210040750640a0fc11051419028080047050648b028164b940f0580101c705
  | 5, 2, 15 => 0x3c160040709d40a260010e8075028080440705148b028164c8115028162480705140c028160541454ac130580101d48b03c1601c14522c340046921940c0580705020543c0a0580101d41917008004115028160053101d40f0580101c1e50648b0b4011ed41922c4e004005
  | 5, 3, 0 => 0x29340580101d40a03c160040753e40a0042e01d4f703c160040750640f004110a141922ccd004cc522c2f004113d14960280101c2850640a4cc011b549b374160047b50640f1740104540a0200101c17537c13058010454cb028160040753b00a0e00104541902011050205
  | 5, 3, 1 => 0x171390e00104549a0580101c2050640a414110394190901600470502816004074e140a0201f0040754980a0e00104540a10c0800407504c160053701d400090380041142580a0e01105140a4d8160040750648b0d0014d540c03c0101c28522c5c0e0011c14d002816004075
  | 5, 3, 2 => 0x300f0042e01d4eb04c1600411522cd73340104540a020013200750640f1800104541903c0101c28522d280e00104541922d3a0047b50640f0042e04541903c5f0041153f80a0580101d49a0281600415504c383a40104540a058210040752580a0042e01d40a03c08004075
  | 5, 3, 3 => 0x648b004174f550203c160040750640a18c3f04541903c010b8075028160040736d53c02816004075028160053b01d4b603c160047050640a058013f541903c0104461508c160e00104541922c340040350d40a0580100d4f2028080040753c40a0200104541902921004175
  | 5, 3, 4 => 0x300a004150a150603c1600407522c0f004070a140c004070a02050643b0042e045419058010442750640f19c0104540a0200101cdb5029330200101d41902808004f3528c0a0840101d419028220441450641619801045419194161901150300a0b40101d42f0d001238115
  | 5, 3, 5 => 0x3640a0589201d40a0200101c05522c951000105d4ee03c1600407502801248070a141903c68004115
  | 6, 0, 0 => 0x648b028010447160640a020010441460645c0589800411606542028160040765048b0281600411606540058010442063380a2a4380041164fc8b0281600407622c0a254010b81160000f058010448650648b3a0400041760648b028160041560653e0281105028622c0a0f8010448663380a0e001044a860640a004e2044286
  | 6, 0, 1 => 0x132a41600407522c130580101c2060640a17d040441460640a0580104546606416260110502062e40a058010440760640a0053704428622c9b028160040765148b0280101c2860648b028160054460648b3a00105c2062cc8b028c80b81160640a058011901160300a058be0041160640a0589950c97622c2f02801044286
  | 6, 0, 2 => 0x648902816004e36064f00281601c1460648b02872004116065490281604414603019124160041160648b0f001044206064ee058011eca860640a17c012381160648b028160054860640a2501600407622c0a04c16004156064163a401044206064320588e0c41160651a03c16004116064b9058010442060640a05801045476
  | 6, 0, 3 => 0x648b058012ac2060640a0048e01c2863388b028380441460640a1502e044a8628c0a058010440762348b04c1600407622c0a0580101d4c60648b0284e0041162580a058380041160000a0e09800407522c0a0580101cab622c0a0594b0041160640a0580138ca860000c02816004075064ee2a4160047b60654a05801044206
  | 6, 0, 4 => 0x640a2a41601c1460301902816004c762e819028160041160000f058010440750640a2a4540b81160640a3a0940041760648b0f8010442063180c028160040760648b0287f0047060653e0282e044146064cb028160047060651d028160041160640a2a416004e3628c19058010442060653e0285f0441460640a05807050a86
  | 6, 0, 5 => 0x19028010441c5028a9058011c086606432058314dc1162988b028160040760648b02951004116065500281600411622c2f028010b811631819028080041160654f02801044286065420283e004116028162f9430041160648b02816004cc602816004702a08660654e058010442065340a058010448660001902808004115
  | 6, 0, 6 => 0x4408b02816004076030190584b0041160648b3b8161ec1460640a03c1600470622d55058010455460640a058012b8db60000c028080040750640f150160041160640a0048e0446160648b0285f0b8116064d302816004ab60648b058010455360640a484160041160640a005370b81160648b0d0011ec1760281600470219526
  | 6, 0, 7 => 0x648b028160055c60648b0295b0041160640a0048e0b80760305b028160040760648b0281626497603019028110502860655a0281600411606522028160041160648b0281638c14606559028160041160648b0c816045586064880281624811606557028160041160301913016004116064d00281600470622c0a05801558866
  | 6, 0, 8 => 0x30190287c004116000190280800407502816260013200760641600470080a860640a0042e3880760640f058380041160648b0290a0041160654d0580104420622c0a058700508660648b0284e0040765788b0281600407603019028160046960654a0580101c2064080a0580123807622c0a0580130886622c0a0595d004076
  | 6, 0, 9 => 0x640a1a0012381160640a058011c16460008b170380041150306b02816004076065630281600411622c0a35c160041160648b029620446160640a058110516160648b028011c00e60641650c4b0041163c40a058980041160648b580010455f622c13058010c4076064a9058011c02060648b058010453d60648b0282e044616
  | 6, 0, 10 => 0x25819028160441460648b028340046960648b058013082060640a0582200411622c0a05801320e0622c0a0580104568622c0a0580101d6760646b028080041160640a058012388560648b0280104566622c0a058be0041160648b1701600470622c0a058be004976030190282e044146030190285f0441460640a05801055656
  | 6, 0, 11 => 0x6413058e90041160645c4e41600411643cf10281600411622c0a0e00101c2860656a058010442064f80a0581105086602816004e20448660648b12416004116064f00280104428622c130583400407606569028010440e6065260281600411602898004110a086622c95100160041160648b058700502060001909016004115
  | 6, 0, 12 => 0x301903c160441460640f05801044ae60653e028160047060648b02816004c760640a058011c0db60648b5b8160041163188b028160040760644103c1600411632c0a058013200760656d028160041160301902816004ae622c950580104420626819028010442860640a5b0160041160640a058110516b60648902801044286
  | 6, 0, 13 => 0x648b0281600573622c0a058010457260640a058040041163640c028160040760648b5c416004116028160053704486628c1904c1600411622cf1028160041a606440058012381160648b5c0160c41160640a2602d0041160640a5bc160441460640a004110a15260640a18c080041162cc8b058c80442060648b4a016004116
  | 6, 0, 14 => 0x300a0580101c7b60640a5e80104428622c0a058be0040760648b5e41600411622c0a058010457860008b028080040753641902808004116030190287f0041165dc8b028380041160640a058010457660640a5d401044286064fb028380041160648b5d034004116064dd028160441462cd42028163201160652902816004116
  | 6, 0, 15 => 0x6416004e20442060643205831044a860648b17ccd004116064f0028010b81165f08b028160041160640a058015ec116028160048e01c86606498004110a0206028980042e0448660648b130160041160648b0c84d0c41160301902808004ae602895250160041160648b0584b0041160648b0584b0049762d88b02816004ab6
  | 6, 1, 0 => 0x648b028540440e60648b028160046960640a2a45f0041160640a0200400411626c0a05801238116064f00280101c286064322a4160c411626819028010b81160648b5f41600411606489028010b81160640a17c01044a860000a058080040750640a020010447b60648b028110502860653e0581105020622c0a0e0010b8076
  | 6, 1, 1 => 0x23413058012381160640a0042e045836064ee374160047b60648b0287c0041160640a1516f0b811606416608010442060640a2a40101c28606416005370442060641612d810041160648b028160058060301902816004e060640a0042e0455260657f028160041160640a004070a0a86064a9058010457e622c2f05801044206
  | 6, 1, 2 => 0x640a059840041160648b0282e0441460648b0584b0040760640a058012381560648b0285f0441460648b3b8011ec2860648b0bc34004116064160048e01c2060d42f028160041160640a00411184a86000b902816004075064980042e044206064132a41600470622cf1028160047060300a058110508660648b058010c4c26
  | 6, 1, 3 => 0x640f058010447060648b61816004116000a30281600407503019028010440e60648b02985004116408f0028160040762cc19028162481160648b02807050286064f0028010b80760640a0e0980047060640a058015ec0760648b0280138c286030190281600470606512028160441460648b130160040760640a2a401044616
  | 6, 1, 4 => 0x300a0581101c1460640a058010458860640a3a0080041160648b028160058764080a2a4160040760657f02816004076030191701600411622c0a004700a08660640a2a4010b80760640a0050504428606540028110502860000003c160040744080a0580101ca860648b05834004c260300a3a0160040760640a0042e01ca86
  | 6, 1, 5 => 0x4ca90580132011602816260012148660640a059430047060640f058010442760648b0282d0047060640a260010e81160640a004110a16160648b3b8010b87b60300a0580101c1760640a058920441460648b03c160441460648b0281105061603019058110502060650f0281600411603019028080047060640a058014c4116
  | 6, 1, 6 => 0x648b02808004ae60640a05801214a864088b0281601c1460640a2a46800411622c0a134010448663c00a058010448660648b0282e01c1460648b028160041a60640a020010441760648b0287f004116064cb028160041160648b0285f01c1460648b1303e0041160648b028160058960640a1a001044a860648b028010b8e36
  | 6, 1, 7 => 0x22c0a05801214e76064f703c160041160640a05808004ae60640a3a0980041760648b058b00041160640a058012155260648b004700a020622c0a0042e1c086622c6b0d0010448660640a2a41600485625819028010442862680a058010448660648b5d0013701160658a02816004116064b1028160040762240a05801044866
  | 6, 1, 8 => 0x658b028010b811622c2f058340041160640a0042e0456160300a10c160040760648b02816004e060640a05899238976064d00281600411622c9b028160047b6028130589800407622c0a04c7f00411622c0a059070040760640a4d0160041160640a004110a16b60648b0d0010446960640a03c16004116064f9028010b8116
  | 6, 1, 9 => 0x640a0f898004116064a9100160041160648b13401044206064f0058010442066308b0281600411606413058014dc1160648b028162141460640a05898004ab60300a03c1600407605898004110808660644005801044a860640a4d8160041160640a5bc010442860300a0581f0040760648b028680441460301903c01044286
  | 6, 1, 10 => 0x25819028010b81160640a03c080041163c00a0580101c8660648b0287f0040762681905801044206064cb0281600407622c0a05838004156064890580104420622c130e0340041160640a058010453862680a05801044076028166340104486622c160e00101c2060648b0281615c11622c0a05811050866064dd02801044286
  | 6, 1, 11 => 0x30f102816004116028162f8012381160648b648010459160640a0042e0456b6028a90580101c8660648b028010440e66408b058010457e606416004110815260648b028160058f602816004112198e60648b0281600470602816004072a08660300a058013200763f819028160041160648b0042e1c02060640a05821004116
  | 6, 1, 12 => 0x338fb028380041160640a5bc010b8116064d0028160040760648b170160041160648b100160441460001903c16004ae50301903c010b81160648b058016559460648b058011ed93626c0a2a416004116030f2028160040760640a03c16004076064fb0281604414626c0a05801044a8602816004072195260640a02001320116
  | 6, 1, 13 => 0x300a004110a0866064f00580101c20622c0a1502e0448660648b0299800411665c8b0283800411622c0a0580138c8660640a059960041162341305801044a860648b058110502062348904c160041160648b02808004706064dd028010b811606569028160041160648b10016004176064f20280800411622cee058011ec866
  | 6, 1, 14 => 0x640a05801054a860653c028160041163400a04c160040760641600407080a860640a058080047060640a058014ec1163388b0e0010442060648b0c8310442860640a05801238c76065420281604414622c0a66816004076064f0028160041566648b028160041160648b0281615c07622c0a05807050866234132a416004116
  | 6, 1, 15 => 0x6540028160047060659f058010442060640a058010459e6030190282d0041160640a250160441460648b0280101c0e60648b0582d0047b64081903c160041160640a2a4160041560299d260010448660653e028160041160648b0299c0059b6064a90580101c20622c9b028160441462cc8b130163201160640a05801044db6
  | 6, 2, 0 => 0x2816004115848662348b04c160441460281600411219a460648b170160040760648b16c160040060648b0283e004e060300a0580101cdb60648b02816005a360648b02816005a26065a1028160041160644c0580123811632c8b028160040760301902816004f360640a0580101d646029a0058010448660641612c01238116
  | 6, 2, 1 => 0x640a058e90047060300a0580101c0560300a0042e0448660648b1502e044206064b90281600470622da7028380041160648b029a60041160640a02001044db60648b0580138c2060640a4cc080041160300a0041101c2860640a058981c014628c19028210041160648b02801045a560640a238110502860640a05898004c26
  | 6, 2, 2 => 0x654a02816004706064ee03c160041160640a059a90047060300a0580101c2060640a004920442860640a059960040760648b028160541460648b0283c0047060648b0c8310b81164181903c160041160648b058070502060648b03c010442860640a05801238696554a90580104486603019004110a02060640a6a016004706
  | 6, 2, 3 => 0x2cc0a058983201160648b0283e004706030190580104427628c19028160047060640f058010442860648b02816005ad60640a6b0010b81160648b6ac3400411622c16004700808663408b0281600407636419028162481162580a0580104486622cee26c160047b60648b029aa00411622c0a03c160040760289505898004116
  | 6, 2, 4 => 0x234190280800411600019028100041150640a17c8e0441466b88b028160040760640a230160041160648904c160041160648803c1600411622c2f0281600469622c0a0580132007602816004115ac8660653e028160040760001903c160047050308d028160040764088b0280101c2860640a0580101cdb60640a02001044206
  | 6, 2, 5 => 0x640a0589925ca860648b03c010b81160649102816004116030190042e0442060648b02801045b0623c19028010b81160000c0281601c1450300a0042e0440760654a058110502062348b04c16004e360648b029af0041160296f0580104486622cf1028160041160300f058010448660640a2382e0441460641600411081616
  | 6, 2, 6 => 0x22c0a05838004c760640a260010447d60648b028012142860640f058010b81160bc0a058980041160640f058010449760300a058990040760648b0281633014625819058010442060640a2a41626497600019028080441452580a05801044076065b1028010442860640a004920b81160640a0b8e20441463740a05801044866
  | 6, 2, 7 => 0x300f05801044076028130e0980041160648b029b40b81162348b058010445060640a45c1600411603019028160049d62cccb028163201160640f0580104486606416004110816b60640a020990041166cc19028160041160654d028160047064088b028010b80760bcb1028160041160648b059b20c411622c0a004110a0866
  | 6, 2, 8 => 0x64132a41600407622cf10281600407622c4c05838004116028162f801044a860648b0282d0041160648b02816005b560640a1fc012381160640f058012481160001922c3400469503019058010446f60640f058010447560655a028160441460656f05801044206268190282200411603019028080041160655702816044146
  | 6, 2, 9 => 0x2cc8b02816320e060301902816004076064a1028080041160648b0282e045b7622c0a6d8010b81160648b100010442860640a058012c8db622c0a0580101cdb60300a05801214866028a9058be0041160648b02816004f36064fb028010442860300a058010c4076064dd0580104420603019028010441c6030a102816004076
  | 6, 2, 10 => 0x6408b0580101c2060648b02816005ba60640a2f41600411626cdd028160041160009a028160040750640f0580104407602816004856e48660648b004110a020622c0a0042e04486622c0a17c010448660640a05801045b860648b028010b885622d70028163201160640a020010c411622c32058310448660640a0e098004076
  | 6, 2, 11 => 0x648b058010442760640a058016f81160640a45c160040760300a058340040766f48b0281600407622c0a25416004706064a5028160041160640a0580131ca8622c1305801045bc6065420280104428603019028e800417629c0c0281600407622c0a35c160441460648b02816005bb60640a05801238e0622c0a004070a0866
  | 6, 2, 12 => 0x22c0a058be0041762681908c160041160640a02034004116064fb028010b8116030190283c004116028162381105086622c0a05801045c062cc8b02816320706030190280800407629c190280800411622c9b028010442860648b029bf0b81160640a2a416004c760300a04c1600407622c0a058be0441465000a004110a0866
  | 6, 2, 13 => 0x644c05801044a8622c0f058010448660301902816004ab60301902816004aa670c8b0281600411622c0a004111848660641612c01044a8603016004110808660640a059430040760648b0282d004076065c202816004116030191d0160041160648b100010b81160640a04c080041160640a2500104428622dc102816004116
  | 6, 2, 14 => 0x648b0281631c1460640a2a41105028622cca028010b81160640a260011c02860640a0048e0440e603019028162b81460648b0042e0442060640a044140a0a860644c2a4160041160648b17c010442062348b04c01044286064a90584b00411602816004920448660301902816004ad6030190283e0041160648b02801710116
  | 6, 2, 15 => 0x30191d8160041160648b02c160041160640a2a4160046960640a0042e0fc1160640a059c60040760640a004e20440e60645c058012381160648b028010542860648b028010b9c560648b1ac3400469606542028010b81160640a058011a4a860648b004070a020622c0a0042e01c8660653e028161c01460640a05801388706
  | 6, 3, 0 => 0x640a250010b81160648b0584b0441460640a6ac980041160648b170380041160640a058014dc7060648b028160049d606416238110502060648b029c90041160301902816004b260648b0293a0041160648b059c8045c7622c2f0281600470622c9b028010b81160640a05801044af63388b02838004c7606540004110a0206
  | 6, 3, 1 => 0x22dcb028160041160648b029ca0041162cc1903c160041160648b05801044d860648b0584b00417622c0a10c380041160648b17ccd044146028160e09800407602816004920440760640a2604d0041160648b004111842060300a058010441560648b1301604414622c0f058010440763c54d02816004116030160041101c206
  | 6, 3, 2 => 0x648b028161a41460648b028010441c60000c0280101c2850640a2a45f0441460640a260010b87060654a004110a02060646b260340041160640a0b811050a867348b0281600407622c0a1a0010448660648b058010446f60640a004920fc1167308b04c160041160640a17c11050a862348b04c010b81160641600492044206
  | 6, 3, 3 => 0x640a08c16004116064f002816004ae60640a058010441c64088b028160041560640a05801044bb60648b028160040762e819028010442864088b0580101c2060648b028010b81560308b028080040760648b0042e01c206064b8028160041160646b2c43400411622c0a058012148660640a2a42e0441460640a05808004116
  | 6, 3, 4 => 0x30c1028160041160648b028e80041760300a0580101c0067448b028160041160640a0042e7401160648b028110386160640f0580104414622cf102816004c26065cf0281600411622c0a05838004e060648b02c16004076030191dc1600411606540028160041160300a0580800407622d180281600411622c0a0e001045ce6
  | 6, 3, 5 => 0x654a0042e0442067508b028160041160640a05801044c06064b102816044146064bf2a4160041160648b028080040760648b1a0010442060300a0580101c15603019028161c014622c4005801044866064b90281600411622c0a04c160040763ec0a058010448660301902816004c260648b029d30041160640a74801044286
  | 6, 3, 6 => 0x648b1d01600411630c19028160041160648b058012142060640a1fc01044a8622c0a059d70041160654a028160041160640a059d60041163380a0e098004116064890287f0041160648b0289925c2860642a028080041160640a020010441c622c0a058012140760000c028010b807522c0a10c380040760640a135d5004116
  | 6, 3, 7 => 0x1903c16004115064c5028160041160648b02801045d960648b0285f004cc60640f058011901160648b02816004ad60648b0283e004116000960281600407502816004c82380760640a2a47f0041160640a058080040760648b02816004ab60648b02816004aa60300a2541600411622c16004110808660648b02801760116
  | 6, 3, 8 => 0x6563028010442860640a05801380a860648b1d816004116064ee058980047b6065400281600407622c5c058380041163181903c160041160648b02816005db6064b9028080041163c40a058012381160654e028160041160648b768160041160008b04c7f0041155080a05801044866030b3028163201160648b028162b8146
  | 6, 3, 9 => 0x64b9028160040760648b028990b897622c0a2f8010442860640a0589801c1460648b0287f0441460648b029dd004176064cb028160441460640a2a416004e060648b02816004b260640a0f9dc0041160640a150980b81160640a05898004e36028940580104486628c0a04c160041160000c03c16004075064fb05801044206
  | 6, 3, 10 => 0x648b0284d004706064f002816004706028a9058110508660654a02816004076064f702816004ae6030ce02816004076064cb0281000411602816260011c08660648b028430041760648b0283c00407602816044142a086602801238110a0866065de028160047060648b028160051f60001903c080041150640a058e9004076
  | 6, 3, 11 => 0x648b1ac340047060640a03c160441460648b0283e0040763381902808004116268190281600470628c190281600407622c0a058010548660640a05801045e2606489028160047060654205801044206065e105801044206028160441421952622c16004070808660648b02816005e060302f028160041160648b02816005df6
  | 6, 3, 12 => 0x640a2a4010440e67988b0281600411622c0a17cd70041160648b0280131c2860640a058011c15260281600411219e560648b028163801460640a0b4012381160648b029e400470622c9b058010442060640a00411038a860648b78c160047b60001903c16004075064d00281604414603019028012b82860649410016004116
  | 6, 3, 13 => 0x640a0400132011606401238110a0206028012382e04486606432028080041160648b0287f004e360645c2a41600411622c0a2f8010b81160648b1dc160041160640a0580101d65622c0a058080040760648b028160055660645c05801044a860649405801044206030320281600407622c0a0580151086622c130580179c116
  | 6, 3, 14 => 0x640a058d600411622c2f02834004116064a9058110502060640a1a1eb004116065ea028160041160648b130010442860648b02816004c2622c0a058010e80760640a058013541160648b7a41600411606416260011c02060648b12c0104428652816004110808660648b02816005e860646b03c160041160641604414080a86
  | 6, 3, 15 => 0x22c0a254160041160652b028160041160648b028011a42860640a058110516463388b028380047060654d0281600407603019028010b8ae60648b5f4010442860656a028160041160000a020010448650648b028110381460648b058010542060644f02816004116064403d416004116028010b8e20448660648b028161c0146
  | 6, 4, 0 => 0x640a410160441463388b170380041160648b028991a0976065ee028160041162cc8b0281632011600019028010fc1150648b0280160028604ca9058380041160648b170160441460648b4a0010b81162e48b028160040760648b02801045ed60640a05801045ec60648b028010b8c762680a058013201160640a1fd2c004116
  | 6, 4, 1 => 0x2816005f3044866065f2028160041160301903c16004ae622c0a05801054ab60000c028160041550008b03c160040750648b130010b811622c0a0589925c8660640a05801045f1622df004c160041163641903c160041160000c0580101c2050648b0d001045ef60648b12c010b81160648b0292d004116064012382e044206
  | 6, 4, 2 => 0x2e00a254160041160300a150160040760648b028010b86960640f058010447b60648b028400041760648b02801045306064b1028010442860653e0281604414603019028011c028600019020010442050648b028540b8706065ea028160040760640a05811050db60000a02001044075064010b8e20442060000a05801248075
  | 6, 4, 3 => 0x648b028012b82860640a0598200411622cf10284d00411622c0a2f8680041160640a0580101dec65148b028160040760640a26001045f560640a1500800411602816004c801ca8622c0a254160040760648b029f40041160652b0281600407622c2f028160041160640a378160041163c00a058013200760640f05804004116
  | 6, 4, 4 => 0x300a058380040760640a058011c1616028160048e2148663c40a2a4160041160648b0282d0047b60648b0589925c20606432058980c4116030190284d0041160648b028160052a60648b02801045f8622c0a3a0950041760648b029f7004116065f6028160041163c40a05801044a862cc8b02816320076028a905801320076
  | 6, 4, 5 => 0x648b0284300405600096028380041150640a2600101c286064cb028010442860648b3b8160052360640a02038004116064b1028010b81160640a0043a3881160648b028166b414603019028010b87060648b7e816004116030191ac3400411622c0a2fc160040760648b058017e47b60640a17c980041160648b5f401044616
  | 6, 4, 6 => 0x22c2f0281600407622c0a0580131c866028a9004110a08660640a3a00123817622c0a0580101dfc60640a394160041160300a05801044e760300a058012b886602801044282a08660658a028010442860654f0281600411622c0a058c801c14625819028160047060653e0281601c1460640a058013880760648b05801045fb6
  | 6, 4, 7 => 0x648b0280138028622c0a058015cc86622c162f801044206064d0028010442860648b12c680041160640a260010446160640a058014dc0760640f3a0160041160640a03c010442862cc8b0283e3201160640a058011c16b60280104428219526064132a416044146028130580123807622cf1028160441460648b028010b8ae6
  | 6, 4, 8 => 0x22c4c058010448660640a0f8012381160640a2a42d00411622c1612c01044866065ff028160041160640a0e0e90041160648b029fe0041160640a05801238ab605801238110808660640a5bc160047060640a7f4160041160301903c160047060640a0e0980441460640a0b401044a86030190281604414622c0a0e034004076
  | 6, 4, 9 => 0x640104428080a86028010b8112a0866268190281600514622c0a674010456760640f058010441760300a058012b80764080a0589800407622c0a044140a08660648b028160060160648b028160060060654d02816004c26064dd028160047060640a260010b8076064fb02816004c76064cb028010b8116030ce02838004116
  | 6, 4, 10 => 0x6605028010b81160640a02001044ae6064eb028160041160648b02a040041160648b0580131c2060648b2c0010b81160640a05801248ae6064a9004110a02060644c80c16004116028a90042e044866064c40281600411622c0a058011a48660648b03c16004ae60648b0280104602603019058012b82060656c05801044206
  | 6, 4, 11 => 0x648b058010460760301902816004e360648b170010442860640a2606800411622c0a05a060454c60648b028010b8e060640a004110a1646030193b8160047b60640a059430441460648b0282d044146064d0028010b81160648b028e80049f60640a03c010b8116028010b8112195260648b028011c02860301902808044146
  | 6, 4, 12 => 0x6542130160041160300a058011c08660648b0284d004116064f0028160041160648b830160460b600019028220041150648b044140a02060648b058010460a622c0a0b81105086622c0a17c1105086622c0a058018240760658a028010446160640a058980048560648b82016004116030190281601c14603019028540b8116
  | 6, 4, 13 => 0x6f48b0281601c1460648b028010b87060648b1ac340041160648b0285f004706064a90042e044206064a9058010445060648b058011a42060648b05a0f0047b60648b838160047b60648b0c8160c47060648b834340041160648b334160041160640a2f4160441462c40a0580104486622c0a05838004076064010b811080a86
  | 6, 4, 14 => 0x648b028160061260648b0280133c1160640a0042e04564622c0a0580101e1160640a40c160041160653e028010442860648b69c340041160640a05801044ef6030f0028160040760648b3b82d0047b622c0a0580101c7d60640a004110a0db60648b028160053560648b029e40041160640a05801046106064d003c16004116
  | 6, 4, 15 => 0x648b17c110502060648b100010441760640a0588e1c01460640a5e816004116065a1028010442860640a059750041160640a05801238c264740a058be00411606540028011c02860648b170010b81160640a058010458360648b0281600614622c0a0580184c07606440058980041160640f0580132011622c0a058012b8866
  | 6, 5, 0 => 0x28162600101c86622c0a1fc0104486632c0a0580104486606617028160041160648b03c16004706064b1058010442060648b028160441460648b028011c061603019058011c0206064f203c1600411606416610010442060640a17d040041160300a0580101c7060648b0b81105020606569028010b81160648b85816006156
  | 6, 5, 1 => 0x300a0580101c1e600000028080040743388b0283800411606489028160040760648b0281000411622e18028160041160640a058010442760001908c1600411502816004852a08660640a020010447060312f028160041160648b0284d004076064f00281600407606549028160041160640a058012487060289505801238116
  | 6, 5, 2 => 0x648b0281600403622c5b04c160041160648b058012b82060648b0b4010447b60308b0281601c14665c8b04c1600411602816004852195260653e028010b81160648b1ac340040760648b058010461960653e0285f00411626c0a0589800411626819028160040760640a0042e044db6028a9058012148662cc0a058c8238116
  | 6, 5, 3 => 0x234130589800411622c0a058013808663c00a04c160040760640a3a00105ca860648b028166c89760659f028160041160648b028080441463400a0580104486622c0a004c801c2860280f0580104486622c0a868160040760640a40c160040763388b028010447d60640a058100041160640a0580101d52622c0a058992f8976
  | 6, 5, 4 => 0x64162600101c2060648b1fc010442060661b02816004116064cb0580104420622c0a05885050866028132a4160040760646b0d0e90041160640a0580804414632c0a058010440760648b3b8160047b6028130580101ca86064132a40104428622cf1028010442860640a2a4e80041762e40a05838004076030190285d004116
  | 6, 5, 5 => 0x640a05801044f662a416004110808660640a0f801044a860640a0e0013881160640a058012aca8605801044202a0866030f7028160040760bc0a058012381160648b0281601c1460648b0286800470603019028010442860648b028540b81160640a058980041560648b02a1c0581160640f05801044db60648b02816004e36
  | 6, 5, 6 => 0x3400a0580104407622c0a004110388660649e028160040760648b8803400411687c8b028160041160280f058010440760640a2a43e004116064f7028080041160640a6749800411605801044202195260648b0280187a1d63388b0283800407622c0a058011c08660640a058014141160640a2a416004ab60654002816044146
  | 6, 5, 7 => 0x22c0a04c1601c1460648b0589912c9760648b058340046960648b0580138020622c323c4160c41160640a05801044a060281600411590866064f90281600411622c5b04c1600407622c0a04c16004e36064d005801044206000a304c16004115064dd0282d00411622c0a004c80b80760640f058010442060648b028e805c146
  | 6, 5, 8 => 0x30c19028160441460648b028016d42860654a02816044146030190c8160c41160640a059130041160654202816004e060640a059d60441462348b04c7f0041160648b1ac01044f460648b0283c0441462341903c16004116064132a4010b811622cf1028010b811622c5c058010448660640a058e9044146064b902816044146
  | 6, 5, 9 => 0x28c19028160044a60648b0285f33014606416888010442060648b0283e0441460648b0281607c1e628c190281604414622c0a88416004116065552a4160041160648b028162ac1460648b1001600470603019028010b811622c1604414080866030190285f0041160640a50c01044286338b902838004116064fb02816004706
  | 6, 5, 10 => 0x6542028160047064f80a05801044866234d004c160041160648b004110382060281600411218db60648b02816006236064fb170160041160648b058011c02060648b028590041160640a05801044ff63f819058010442060001903c16044145030190280101c2860648b028540b80763181902816004ae60654d0284d004116
  | 6, 5, 11 => 0x640a50c010b81160648b028168a6286064d3028160047060640a058982649760301903c16004116030190280104461622c9b0281600470689c19028160041160001902808004ae506626028160041160640a058010462560640a058010462460640f0589900411622c162f84b004116064160041108164622c0a24016004116
  | 6, 5, 12 => 0x654d0281604414603019028010b80760640a05801308a8670c8b028010442860648b0285d0041160648b028160062c60640a059130040760648b0284d004c260008b0bc3400411522c0a170380041160640a0580101d6160640a250160047060648b028168ae2a62581902808004116030b60281600470622c0a0581f320116
  | 6, 5, 13 => 0x19028210041150648b028590040760648b028010442860653e0580104420625819028160040760640a2a4161c01460641600411080db60640a090160041160640f058010c4116028160041101cdb60640a2a416004c26064a103c160041160640a05870050a8603102028160040760640a0048e1c02862348b04c16004706
  | 6, 5, 14 => 0x662d058010442064f09b028160041162cc0a058c8044a860640a0580101d6b602816260be004116028a9254160041164bc8b028160040760648b028016d46166408b028160040760648b04c7f0041160289505801044a86408190280800411622c0a17cd704414622c0a0580101c50622e2004c160041160301903c08004116
  | 6, 5, 15 => 0x648b02816308146028160e0012380760648b028160062f60640a5bc16004076030ee0281600407625819028160048360640a134012381160301903c1600407629c1903c160041160648b028b7004116030190286800411604ca9058010448662cc0a2a4163201160648b02a2e0b81164180c028160040760308b0280101c286
  | 6, 6, 0 => 0x654a058011c0206064ee02808004116064dd028160040760646503c160041160001922c4000417502838260010448660640a0048e0b87060300a058010448660646b0d0012381160300a0580101c2860640f04c160041164181902808004116030190281600485622c0a0581f3200760640f058340041160648b029dd004f86
  | 6, 6, 1 => 0x19028080047050648b028010463260648b0583104631602816004116e4866065120281600411622c0a8c0160041160640a0042e38870622c0a004850a08660640a05898004c760640a05801215b960640a0200104428622c0a254160441460648b028010b811603088028160040760648b0285f0041160648b0c8160c4116
  | 6, 6, 2 => 0x300a020010448660640a50c6800411606540028010442860308b028010b807604ca90580104407625819090160041160bc0a2a41600411622c0a0580132015622c6b0bc340041160640a41c980041160bc0a05801044a862cc8b02816045fc622c16004c801c206064880280800411622c0a254160041760648b0280101c286
  | 6, 6, 3 => 0x281650c010448660300a058010440760300a0580101c97622c0a0b4010448660648b058010463760648b028160063660644c058980041160648b0285f0463560640a05801045086064162604b0041160648b8d0160041160648b0281600633622cf1058010442060001922c2d0047b5030191001600411670c8b02801044616
  | 6, 6, 4 => 0x640a470160040760640a058012481160640a058e20441463380a0e0012381160640a3a401044286064b90280104428603019028010fc11622c0a04c0101c28606438260010442060648b0280104461603019058010442060640a05909004116030190286c0041160640a260110502860300a058010b80760283826001044076
  | 6, 6, 5 => 0x648b0285f00407622c0104428080866064b1028160046968ec8b028160041160648b0c8160c407622c0a0042e2148660654a028010442860663a028160041160640a020010b8116000cb028160040750300a0580101c8660648b028160063960640a0589800469606638028160441460640a1c801044db60640a02001044976
  | 6, 6, 6 => 0x6540028010b81160300a020010440760001903c010442850300a058012480760640a059370441464088b0281600407622e3c028160040760640a020010448660308b03c160040760309b0281600411628c19028010442860648b028010b80760648b029f40441460648b028012ac28622c130587f00411622c2f02816044146
  | 6, 6, 7 => 0x308d04c160041160648b029e30041760640a17c980441460648b0b4010442060640a05801238e360648b8f41600411622c2f02816004036065400280101c2860640a02001248116000d0028160040750000a03c16004075064ee058012387b60648b029f70441460648b03c08004116065f6028160441460301902001044206
  | 6, 6, 8 => 0x22c0a058010463f6065b1028160041160301902816004a2622c0a058be0047060640a3a4010b8116064b9028010b81160640f058080041160648b02a3e00411622c0a04c010b80760640a0588e01c1460648b058390041160640a020010446d60650c028160041160640a2602e0441460640a1508e0b81160641650c01044206
  | 6, 6, 9 => 0x648b028010b8ab60640a02001044076030a60281600411622c010b81108086622c9b0282d0041160640a058012480762680a05838004116030190281600415622c0a059b60041160654a028010b8116028160048e1c08660640a1502e3881160648b03c160040760648b0280101c6160648b02868004116030190580101c206
  | 6, 6, 10 => 0x640a004700a0a869048b0281600411622c0a05801044bc622cf1058010c411603110028160041160654d028010442860648b058016ec2060001903c010b81150648b028160f411603019028010447160648b02a400041160663a0281600407628c19028010b811606540028010446160640a058014341160648b02816004856
  | 6, 6, 11 => 0x648b100160041160648b0583900407622c0a020010448660640a1fc980041160648b02801044fa60648b02a4300411603019028720041160648b029fe0441460648b028013501160640a7f4160441460648b0281607c9760648b028010464260640a2a4011c02862cc0a0e09800411606416005be0442060648b13016004e06
  | 6, 6, 12 => 0x648b028013082860640a13401044a860648b130160047060648b0286800407622cf10583400411691419028160041160648b0584b0047060648b16c160047b63c00a058380040760648b028010b91f60664402801044286064160048e1c02060648b17016004c7628c1903c160041160648b005c40442060648b0286a004116
  | 6, 6, 13 => 0x646b0d001044a860644905801044db6028a90583800407622cca028160041160654d028010b81160640a2a44d00411625819028380041160648b028700502860640a0b4fc0041160648b02816004c960648b028010fc1160648b05801044206028160e00101ca8606432534160c411602816020010448660648b0286c004116
  | 6, 6, 14 => 0x22e46028160041165000a058010448660308b0580101c20622c0a254010442860640a05898004e060640a058010451560640a058010fc1163381903c160041160640a2a4010b87060646b2a4340041160648b028160f40760648b02816005c56065e1028160041160000a0580101cdb522c0a0580101c8660640a0042e1c0a86
  | 6, 6, 15 => 0x5dc8b028010e8116030b602816004116030190281626497606435028160041162cc8b028c80442860648b0281626649622c0a0200104407622c0a3a00105c86622c0a0580104648622c0a05801248076064d3028160041160648b834160047b6030b3028160040760308b0281600415622c9b028160041160648b02816006476
  | 6, 7, 0 => 0x22c0a0583801c14622c0a058c80464e60648b0c8160c4c260640a03c16004ae6028163a4010448660648b0284d044146064f002816044146064fb028160040762e40a058010448660648b028160064d62cc19028080041160648b0281625e4c602816260110508666f48b028160464b622c0a058010464a60648b02001044206
  | 6, 7, 1 => 0x64160200104420626819028160441460648b028010b8c2622c0a0042e0e80760648b0280105e4f6000190580104427522c0a0f0010448665148b02801045f5606489028160441460643203c160041162348b04c160041160648b0286a0040760648b334160441460648b029ab00417602816020010440760648b10016004076
  | 6, 7, 2 => 0x640a260010440e622c0a058012ac86622c4c058013201160648b0280104653622c0a058010465260648b02816004a2622c0a0580104651622c0a005d804486622c0a0580101d5460648b02a500041160648b0282e1c01460648b1ac3404414622c16004850808665280a058010448660648b0285f1c01460640a020010fc116
  | 6, 7, 3 => 0x22c0a05a540040760640a058110515260300a0580101c14628c0a058010448660648b0580101c206064b102816004706
  | 7, 0, 0 => 0x665722c0a05801045c1922c6b058010442070648b02a5605801045c8b02813058380041170648b0281600613045c1922c0a78c160041170648b0281600411955c1922c0a150160040770648b028e80042e045c19028a9058990041170648b0281600411845c8d0648b028160441470648b02816004111f5c190281626401044a870001922c0a058010559bd0648b02816044147
  | 7, 0, 1 => 0x648b0281626411051c000640a0042e38811622c0a058010447b219c190281600431044a870640a0589800411219c1922c0a0042e044177000000300a0580101d4000654a058010442060648b0281600658045c0c0640a0580104470700019028012382e0458190c94d028160041170648b8580a05801045c1902816260010b81170640a058980041125dc1922c0a058110524b7
  | 7, 0, 2 => 0x648b028160065a045c192e40a058380041170648b029dd0042e045c1922c3202816004c270648b028160041139dc1922c0a004c80442870648b02a1a05801045c8d0648b02816004e374081922c0a058011c1e590648b028160041170648b028162640105dc0c0648b028160441470648b02816004112b9c0000019028080041150640a2a41600431045c1922c0a05838004077
  | 7, 0, 3 => 0x648b02816004700a1c1922c0a8b816004117030193dc0a05801045c1922cee028160047070648b058010447b081cce0640a058012381170640a04ca905801045c193c88b028010442870001922c0a0589925d81922c0a058310441470640a2a4160d001045c190281626001044077064a122c0a05811051c1922c1600411081c770640a04c16004112a1c19028160d001044a87
  | 7, 0, 4 => 0x648b028160041193dc193c88b028010b81170648b029ab05801045c0022c0a058be0041160648b02816004118a9c193c08b028160041170648b0281305811051c1922c0a0583404414706432028160048e045cb30648b130160041170648b02a5b05801045c8b028e8058010448670648b0281600411381c192208b028160047070648b028013202e045cce0648b02838004117
  | 7, 0, 5 => 0xc0640a058012b98000640a004110a0a860648b028010b811039c1922c0a058018781170648b02816004118d5c1922ce8100160041170648b028160042e1c1c1922c6b058340041170648b02816005f9045c1922c0a05801045bc70648b02816004111c1c1922c0a0580125c7070648b028160065c045c8b028160041105c8670648b0281613401045c00028160048e044866
  | 7, 0, 6 => 0x648b028160041182dc000648b130160041160648b0580104417081c000648b0584b00411600019058012381108181922c16004310447b7064f022c0a0580101dc8d0648b028010442872cc190281626001045c199748b028160041170648b0281600411079c000648b02816004c760648b3a01600411081c000640a2a4010442860648b0280104428081c1922c0a058011c0867
  | 7, 0, 7 => 0x6401922c0a05801045c1922c160d0010447b70648b05801044205f9c000640a2a4010b81160648b028010b811081c1922c0a058010445070001922c0a058011a581922c0a0580101c7070640a0589800411051c000640a0042e044a860640a150160048e045c199788b028160041173388b028160e001045c000648b02811050286031020640a05801045c19028e825016004117
  | 7, 0, 8 => 0x1922c0a0b8110518000648b0285f0441460301902816004110a1c1922c0a150160b81170648b02816004118a1cf222c0a058010448670640a058380048e045c0c064ee028160041174180c0640a05801045c0c0648b028010442877301922c0a05801045c8d0648b028010b81170648b0281600407079c8b02816004c80448670652f22c0a05801045c1922c0a26401044287
  | 7, 0, 9 => 0x301922c0a0042e045cce0640a2a416004117064f722c0a0580101dc1922c16004c80442070648b0281683c01045c1922e0e028160041170648b028990042e045c1922d700281600411722c0a058013201101dcce0640a05801044a872cc1922c0a05801381c1922c0a00431044287030192200a05801045c192848b028010442870648b02816004702adc000301902816004706
  | 7, 0, 10 => 0x30190281600411219c192848b028010b811706432028a905801045c1922c6b028160046972cc1922c0a058011c1c1922c0a04c010442870643202816004112a1c0c0640a058010b81170648b02834004110a1c0c0640a05801044977064f222c1600411081c1922c0a058010464970648b0c80a13401045c1997c8b028160041170648b3b80a0b401045c000648b02816004ae6
  | 7, 0, 11 => 0x190280f0580104581922c0a058011c01470000a058010448654981922c0a05801980117030190281600492045c00028a90580104486622c0a0580104420219d020648b028160041170648b8f00a05801045c0c0648b03c160041170000a05801044a82198ce0648b0281604414700019028162600101d8000648b0287f0041160648b028010c42e045c00064cb02816004116
  | 7, 0, 12 => 0x648b5540a05801045c0022c0a058110508660648b3b80a05801045cb322c0a058013201174181922c0a05801045c0c0640a058010440770648b0281600411989c1922c0a04c010b81170648b028340042e045c191acb1028160041170001922c0a0580138188d22c0a058010448670648b0c80a05811051c199848b02816004117000193400a058010458191ac0a05898004117
  | 7, 0, 13 => 0x648b02816004117d5c194f80a058010441470308b0281600411219c8d0648b058010442070001902816004115918190285405801044a870001922c0a004110399020648b0281600407722c0a0589900411219c000648b028160047060648b02816005e7045c00064a9058010442060648b02816004110a1c000641600411080a860648b028991a001045cb60648b02816004707
  | 7, 0, 14 => 0x654022c0a004110a1c19028160e001044a870648b3b80a0580101dc8b02816004310448670648b028160042e045ca122c0a058010448670648b028160041125dc1922c0a17c160041177348b0281600411219c000648b058110502060640a05898004111edc19028160048e0447070648b0280104428645c000648b170160041160666322c0a058011c1c19028a915016004117
  | 7, 0, 15 => 0x301922c1600411081c192208b028160040770654002816004110a1c0c22c0a058010440770648b059c800411081c199948b02816004117000194f80a0580104588b02816818010448670648b02a6405801045c000640a05801044db60648b0281658801045c1922c0a150160441470648b0281600411219c1922c16264010442070648b02816004070a1c19028a905838004117
  | 7, 1, 0 => 0x648b028160041101dc1922c0a0580101c9770648b0281600411551c1922c160043104420722c0a0580121411219c1922c0a0042e0e8117064a122c1600411081c1922c6b028160047070648b028160e011051d770648b0281600411722c0a04c1600411219c1922c0a0580104461722c0a0583400411219c1922df0028160041170648b0281600492045c0c2cc1902816004117
  | 7, 1, 1 => 0x5141922c0a004110a1c0022c0a058013200760648b028e80041105dc1922d60058010442070648b9980a05801045cce0648b028010442870648b0281600407219d3f0648b028160041170640a3a01626001045c1922c0a670160047070648b0281695001045c1922c0a058011c19b7030190281600411051c1922c0a0042e3701170648822c0a0f001045c1922c0a058010b8077
  | 7, 1, 2 => 0x2341922c1305801045c1922c0a058010454c70648b028169a001045c000640a0e0980041160648b02816004112adc0003019028160041160648b0c80a004110a1c1922c0a058680041170640a058980041105dc00064132a4160041160008b3c40a0580104581922c13058010442070648b0583400411081c8b02813058010440770666722c0a05801045c1922c9b02816004117
  | 7, 1, 3 => 0x640a1516f05801045c1922e0c028160041170648b0c80a0042e045cb30648b028160041170001922c0a0b4010458194408b028160041170000c0640a0200104581922e69028160041170648b02816004117bdc192988b028160041170008b028010442821981922d74028010b81173381922c0a0042e045c1922c0a058011ec7073180c0640a05801045c1922c0a058010461d7
  | 7, 1, 4 => 0x648b02854004110a1c1922c13058010c41170648b0281600411051c1922c0a058010452370640a2a416004111c1c1902816260013201170001922c010442808180022c0a0042e0448669a81922c0a05801045c1902816004111c0a870648b6480a004110a1d5e0648b028160041170000c0640a0580101d9020640a058012381170648b0281657401045c1922c0a0042e044f87
  | 7, 1, 5 => 0x1922c010b81108181922c0a059b20041170648b0281600411651c000640a058012387060648b02816044148d5cb60648b028160041170648b0281604470051c8b02816264be0041172cc1922c0a0580101dc19028160048e0442870648b0281600411309c1922c0a058010456770648b0580165411081c193b80a058012381170648b028e8058011c1c0c0646b02816004117
  | 7, 1, 6 => 0xc22c0a0580101d8d903019028160041170666322c0a05801045c195288b058010442070648b0281600407051c1922c6b028340041170648b0299d05801045c1922c0a150010b81173181922c0a05801045c1932c0a058013201173388b0281600411219c1922c0a9ac160041170648b02838004110a1c1922c16004110815f70648b02816004171c1c1922c1305834004117
  | 7, 1, 7 => 0x640a0589800411081c1922c0a0e0010b811765c1922c0a05801045c1922c162644b0041170640a058010b8e2045c19028160048e044867338193ec0a05801045c0c0640a058010447b722c320281600411219c1922c0a058be0041172cc1922c0a0f801045c000648b028080041160648b028160441482dc19028160048e0b81170640a058012381125dc1922c0a058010466c7
  | 7, 1, 8 => 0x8b028130580101d819028160048e04407700019028162601105181922c32058010442070648b8340a05801045c1922c0a058110522870001922c0a3a00105d81922c0a05801320707000195000a0580104588d0640a058980041170001922c0a0580101d8ce0648b058010442070008b02816004852198193dc8b028160441470648b16c0a05801045c000640a05808004116
  | 7, 1, 9 => 0x1922c0a0f80104581922c5b02816004077000a30640a058010458000648b02816004ab60648b0299c05801045c0022c16004110808660640a0589826401045c1922c0a058010459b70648b3b80a058011edc000654a028160041160648b69c0a05801045c000648b0283c004116064f222c0a058011c1c1922c0a05a6d004117000192e40a0580104581922c6b02816004117
  | 7, 1, 10 => 0x648b028160047b25dc193b80a05801044a870648b1ac0a0580101dc0c0648b02816004ae70648b028160041171dc1902816260010c41170648b02816004119b9c0c0640a058010441773641922c0a05801045c1922c0a05a2b0047072341922c0a1fc01045c8b028540580104486740819028a905801045c000001903c160041154081902816004112a1c0c0640a3a016004117
  | 7, 1, 11 => 0x640a058980d001045c1922c32058010c41172cc19028160048e045c000640a2a4160047060648b0281600470081c1922c54058010442070648b0281600470855c000640a058011c0a860640a2a416004110a1c1922c0a0061e0442870648b02801044700a1c1902816004110a0a87064ee028a905801045d020648b0281604414722c0a0583800411219c1922c0a058010447b7
  | 7, 1, 12 => 0x1922c0a0587005181922c0a0042e0447070640a058010b8112a1c19028160041125ca870001922c0a0580130981922c160e0010442070648b8800a05801045c1922c0a0581105028722c0a058380041101dc0c0640a03c160041170648b3b80a05811051c8d0648b028160047070648b028340041105dc199bc8b028160041170640a04c1626001045c1922c0a05907004117
  | 7, 1, 13 => 0x30193c80a05801045c002cc8b028163201160648b028e805801045c1902816004112195270648b02816264011c1c193dc8b028010442870640a2a41600411219c0022c0a254160041160640a05801044a8219c0c0640a058013201170640a2a4160042e045c192208b028160441470648b02816004071edc1922c32058340041170640a2a4160041125dc19028160048e044147
  | 7, 1, 14 => 0x9c41922c0a05801045c1922c0a66816004117064a122c0a058011c1c199788b028010b81170640a05801044072a1c1922c0a9c0160041170648b0281604414219c000640a260010442860648b028160041105dc193c00a058010440770648b028166d001045c1922c0a0582e0441470648b0281604497051c1922c0a17c160441470301922c0a058011c1c8b0281600411218e77
  | 7, 1, 15 => 0x3019028160041136dc1932c8b028160041172cc8b028160e001045c1922c0a3a0160040773381922c0a0580131dc1922c0a058019c81170648b02816004116ddc0022c2f028160041160648b02816004115f9c193dc8b028010b81170648b0281600629045c1922c32028160c41170640a2a4160041101dc193400a04c160041170648b02816004311c1c000653e02816044146
  | 7, 2, 0 => 0x22c0a0580104470219c1922c0a03c160041170648b028160040705dc0c0640a058010442070648b029bf05801045c1922c0a0581f00411700019028160048e01d8000640a260010b81160648b0284305801045c1922c0a0587f0041170648b0281604407051c1922c0a04c160047070648b028160d0011c1c1922c0a05801044e370648b0281677401045c1922cee058010447b7
  | 7, 2, 1 => 0x648b0580104470081c8b1ac2f028160041170648b028430580101dc8b02813058013201172cc19028a905801045cb30640a05801044a870000c0640a058110518193b8dd028160041176b81922c0a05801045c191ac0a058012381170648b02816004c8045c1922c0a05801045ce70308d0640a05801045d020648b028010442870648b02a7305801045c193408b02816004117
  | 7, 2, 2 => 0x640a2a41600411051c1922c0a058010467570648b028168ac01045c1922c0a058013200770648822c0a004110a1c190281600411050a870001922c0a004700a18f722c0a058010448670648b9d00a05801045c1922c0a058010440e74081922c0a0042e045c1922c0a058010464c7030190281626401045c1922cee028010442870648b0281607c0101dcce0640a05898004117
  | 7, 2, 3 => 0x193c00a0580104580002816260010448660648b3b80a0042e045e760648b028160041170640a0589950c01045c194f88b02816004117064f222c0a0580101dc1922c0a05801044db7030190281600431045c19028160048e0447b7030192840a05801045c1922cf1028160041170648b02801044287d5c1922e0c02816044147064320281626001045cb30648b02816044147
  | 7, 2, 4 => 0x648b02962004110a1c192208b028010b81170648b0280104428219c1922c0a058010442076401922c1600411081c000648b028010b87060648b0281600411855c000648b1ac34004116064f722c1600411081c0026819028160041160648b0281600411015c1922c0a0042e0442870008b028160e00101d81922c0a0041125c2870648b0284005801045c000648b0284d004116
  | 7, 2, 5 => 0x648b02801044070a1c8d22c0a04c16004117000193c00a0580101d8199e08b028160041179dc1922c0a05801045c000648b028160441460648b028010b81125dc1922c0a058010464b700019058980041108181922c0a004110a061722c0a3a09505801045c8d0648b02816004117030190281305801045c0c0640a058340041176f41922c0a05801045ca70301902816004117
  | 7, 2, 6 => 0x3381922c5c05801045c19028160048e0441772341922c0a0580101dc1922c0a059c800411700019028a90580101d81922c0a0580101c2073381922c0a058011c1c1922c0a058990041170648b028162640125dd0222c0a058010448670001902816004072a181922c0a0580101c0570648b028010b811219c003388b028380041160640a1501626001045c19028e805801238117
  | 7, 2, 7 => 0x1922c0a0580705181922c0a0042e0440770648b0281600431045c8b5540a058010448670000c0640a004110a18000648b028540b811622cee0281600411219c000648b02816004e36065cd22c0a05801045c191ac0a2a4160041170648b0c80a058011c1c000648b3b8160047b60640a0583826001045d770648b028010b81170646b02816004112a1c1922c0a05801045937
  | 7, 2, 8 => 0x648b028160b401045c0c0648b028160040770648b1ac0a05811051ca70648b028160041170648b0296005801045c0c0640a058080041170648b028162640101dc8822c0a058010448670648b0281681801045c0022c0a058011c08664081922c1600411081c195280a0580104420722c0a0580104428219c0c0648b028080041174088b028160041101dc1922c0a004110a21d7
  | 7, 2, 9 => 0x648b0281600411939c192848b028160040770640a058010447b2a1c1922c16004110a020722c0a058010b811219c8b028160041125c8670648b0281600485045c0003019028010b81160648b028160041127dc1922cee058010442072cc1922c0a004110a1c1922c0a04c1600411700019028160041158581922c0a058340041170667a22c0a05801045c1922c0a058019e4117
  | 7, 2, 10 => 0x648b028130580101dc1922c0a058340040770667b22c0a05801045cb30648b028010b81170000c0640f0580104581922c0a150160047070648b02801044140a1c000640a058010456b622cee26c0a05801045c192208b058010442070001922c1600470081819028a9058010447b70648b0281600485219c0025819028160041160640a058013208e045c1922c0a058010c4077
  | 7, 2, 11 => 0x648b02816004119f5c1922c0a0042e0441470640a058343a401045c1922c0a17c0104414722c323c40a05801045c000648b028010442860648b0580104420219c1922c0a058380047079f01922c0a05801045c8b028160041101c8670648b028160047b05dc8b0281600411219547030ce0640a05801045c1922c160042e0442070648b0580104497081c1922c0a058111ec147
  | 7, 2, 12 => 0x640a05801044172a1c19028160048e04420722c0a0580104486531c1922c160041101c2070648b028160043a045c000300a058010448660648b8580a058011c1c1902816260010447070648b0281600595045c1922c0a058010440070648b02816004119f9c1922c0a058010459170648b0281602001045c19028a93a016004117030190c80a05801045c19028e805801044a87
  | 7, 2, 13 => 0x648b028e80580105dc192e48b028160041170001922c0a004070a188d0640a058012381170648b028e805811051c1922c0a05801044f470648b028160041157dc1922c0a058013701170001922c0a0042e045819028a9058010441770648b0284c05801045c000648b0285f0041160648b0281612c01045c1922c0a058010441570001922c32058310458195008b02816004117
  | 7, 2, 14 => 0x648b028168a411051c1902816264012381170001902816004920458193048b028160041170001922c0f0580104581922c0a0580101c0070648b1ac0a004110a1c000648b028010446160000c064160041108181922c0a0581105c1470648b028160f001045c000300a058010440762cc8b0281600411219c000640a0588e0441460654a22c0a05801045c000654002801044286
  | 7, 2, 15 => 0x648b028162641125dcb30648b058010442072cc1922c0a058c8045c19028a9058013201175141922c0a05801045c1902816004c8044a870648b0289505801045c8b02816004110508670010222c0a0580101d81922d74028160041170648b02816004119fdcce0648b028160041170001922c0a0042e01d80c0640a150160041170648b0281600407055c1922c0a0583e004117
  | 7, 3, 0 => 0x648b0281632011051c0022c0a058010448660648b028010447b0a1c000648b028160048560648b02816004118c5c1922c0a05801044f870668022c0a05801045c1922c0a2fc160041170001922c0a1a0010458b3065420281600411703019028160e001045c8b02816004112196770648b0c80a05801045c1922c6b028010b81170648b02816004708a9c19028160048e0c4117
  | 7, 3, 1 => 0x648b0580104420651c1922c32028160040770001922c400580104581922c0a058010455870648b028380d001045c193c88b028160441470640a04c160048e045c8b0299d058010448670648b0bc0a05801045c19028160d0012381170640a058010c537045c1922c0a058010468273381922c0a0580101dc1922c16004110502070648b02816004117f1c1922c0aa0416004117
  | 7, 3, 2 => 0x653e22c0a05811051c8d0640a05801044a87234192240a05801045c1922c0a3a0010442870008b26c0a0580104581922c0a150160041170640a2a41600411081c193dc8b028160047070640a05801044202a1c0022c0a0580101c8660648b028160041131dc000648b058010442060301902816004112b9d020640a058980041170648b028010b8111edc1922d9202816004117
  | 7, 3, 3 => 0x648b0281604414081c1922c0a058010468470648b02a8305801045c1922c0a0041105c2870648b02816004111a5c1922c0a058380041170001902816260011c18000640a05811050a860001902801238110a18002348b04c160041160640a05898004110a1c1922c0a058018241170648b0285c05801045c8b1ac0a0580104486723419028a905801045c193b80a05898004117
  | 7, 3, 4 => 0x1922c16004070818000640a2a416044146
  | 8, 0, 0 => 0x1922c0a0580104581922c0a058010441472cc1922c0a05801045c0003019028160041160648b028160041101dc1922c0a058010448670648b028160042e045c1922c0a058010449770648822c0a05801045c000648b028160047060648b02816004110a1c1922cee028160041174081922c0a05801045c000640a05898004116064f722c0a05801045c1922c0a05801044707
  | 8, 0, 1 => 0x64a122c0a05801045c0c0648b028160041170648b0281626401045c000648b028160441462341922c0a05801045c000640a2a4160041160648b0281600411081c000640a05801044a86064f222c0a05801045c1922c0a058013201170648b028160041105dc000640a058012381160648b028e805801045c1922c0a058010447b70648b1ac0a05801045c000648b02816004076
  | 8, 0, 2 => 0x1922c0a058380041170648b0285405801045c000648b058010442060008b028160041121981922c32028160041173381922c0a05801045c000648b028010b81160001922c0a004110a181922c0a04c160041170648b028160d001045c1922c0a058010c4117
  | 9, 0, 0 => 0x648b02816004116
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xccbb32ec800480cc93324c800480c483120c000400c483120c000400cc93324c800480c483120c000400b76eddbb7ffb7fcc93324c800480
  | 0, 1 => 0xfc93f24fe0048078bde2f7e0c4e3cffb3fec9f0480ffffffffffc480cc93324c803f80fc93f24fe03fe0f7efdfbf7fff7fc7c31f0c1f0400
  | 0, 2 => 0xc483120c1a2618c7c31f0c1f3f1c3344cd137ffb7f48912244800480fc93f24c800480c7c31f0c000400ccbb32eedaa6dac7c21d0c1f0000
  | 0, 3 => 0xffffffffffffff842a10a8000000cfd33f4c9f0480383ce0f3e0fbffc7c31f0c1f0400ccbb32ec800480fffffffc800480cc93324ec00480
  | 0, 4 => 0x36c0db01ffb7ffc93f24fe00480c483120c1a0400fc93f24c800480fc93f24fe00480c7c31f0c1f0400c7c31f0c000400036c0db01fc01f
  | 0, 5 => 0xffd3ff4c80048087421d081f3b1cc483120c1a3f18383ce0f3fffbffc7c21d0c000000ffd3ff4fff3fe0fc93f24fe004e0383ce0f3e0c0e3
  | 0, 6 => 0xfc93324fe00480c7c31f0c1f041cffffff4fffc480c483120c003f00302cc0b360fb7fffffffffffffffb402d00b603b60c7c31f0c1f0400
  | 0, 7 => 0x87421d081f0000c7c31f0c1f3f1cf7efdfbf7fff7fc7c21d0c1f3b1cfc93f24c80048087421d08000000fc93f24fe03fe0c7c31f0c000400
  | 0, 8 => 0x36c0db37ffb7fcfd33f4c9f0480fc93f24fe00480c7c31f0c1a0400cffb3fec9f3f9c78bde2f7e0ffffffd3ff4fff3f9ccc93324ec03fc0
  | 0, 9 => 0xffd3ff4fff0480c483120c003f00c7c31f0c1f3f1cfc93f24fe03fe0fc93f24fe03fe0ccbb32eec00480fc93f24fe03fffc7c31f0c1f0400
  | 0, 10 => 0xffffffffffffff383de2f3e0ffffcc93324eda26c0f7efdfbf7fff7ffc93f24fe0048087421d08000000fc93f24fe00480036c0db37ffb7f
  | 0, 11 => 0xcfd33f4c9f3f9cc7c31f0c1f0400c7c31f0c1f2618fc93f24c803f80fcbbf2efe03fe0036c0db01ffb7fcfd33f4c9f3f9cc7c31f0c1f0400
  | 0, 12 => 0xc483120c1a2618fc93f24fe00480ffffffffffffffb402d00b600000f7efdfbf7fff7fc7c31f0c1f0400302cc0b360c063c7c31f0c1f3f1c
  | 0, 13 => 0x36c0db01fc000cc93324ec026c0c483120c1a0400c7c31f0c1f3f1cffd3ff4fff3ffcc7c31f0c1f3f1ccc93324eda26d8c7c31f0c1f3f1c
  | 0, 14 => 0xfc93f24fe03f80fc93f24fe026c0cc93324ec00480fc93f24fe03fe0fc93f24fe00480c7c31f0c1f3f7f383ce0f3e0c0803344cd11255925
  | 0, 15 => 0xc7c31f0c003f00cfd33f4c9f0480383ce0f3fffbffc7c31f0c1f3f00cc93324ec026c0cc93324eda2698c7c31f0c1f0400fcbbf2efe00480
  | 1, 0 => 0xffffffffffc480000000037ffb7fccbb32effffffffc93f24ec00480ccbb32ec9a0480c7c31f0c1f0400c7c3120c1f0400383ce0f3e0fbff
  | 1, 1 => 0xfffffffc9f0480b76c000b7fc000ffffffffe03fe0f7eeddbc1f0000fffc000fffc000383ce0f09f3b9cfffc000fe00000fffeddbffffb7f
  | 1, 2 => 0x842a10aa5aa25afffffffc9f0480cffb3fec800480cff8000edf80003344cd125aa25ab76eddbb7fc000ffff120fffc400cfd33f4c800480
  | 1, 3 => 0x3b7cedf3e5d9e7fcb8000fe000003344cd11257b7f8f523d489f3b9cfcbbf2ec800480ffffffffffc480ffffffffffffffc7c0000c1f0000
  | 1, 4 => 0xffffffffffff9cfffeddbc800000ffd31f0fe004003344cd137fc000ffffffffe004803344cd11254000ffff1f0fffff1c000000001ffb7f
  | 1, 5 => 0x12240003fffccbb32eeda8480ccbb32eedaa6c00b782de2c599c63344cd10000000ccbb32eedaa6dafc90000fe000000003fff0003fff
  | 1, 6 => 0xc7c31f0c003f00fffffffda55da5ffffffffffc480ccbb32ec803fffffffffffffffffccbb32eedabfffffd0000fff0000cc93324ec03fc0
  | 1, 7 => 0xfc93f24ec026c0fffffffc800480cfd1224c9f0480002c00b37ffb7f0000e0f0003bffffffffffffc4e3ffff1f0fffc400ffff3fefffc480
  | 1, 8 => 0xccbb32ec9a2698ffffffffffe6dafffff24fffc480fcbbf2effa8480ffffffffffc480ccbb32eedaa6daffff32ec80048048912244803fff
  | 1, 9 => 0x840210081a3b18fffffffc9f3f9ccc93324c803f80cc93324c9a2698fffeddbfffc000ffd3ff4c800480cc93324c9a2698b76eddb8000000
  | 1, 10 => 0xcfd33f4c800480ffffffffffc480b76eddbb60000087421d08003b00fffccd1fffc00048912247ffffffb402d00b603b60fffff24fffc480
  | 1, 11 => 0xffffffffe00480f7efdfbf7fc400fcb8000ffa800084021008003b0000000000003b7fc7c31f0f60c463ffffffffffffff036c0db37fc07f
  | 1, 12 => 0x25aa25acc91224c800480f7ef1f0f7fc400ccbb32eedaa6daccbb32eec026c0874000081f0000036c0db3603b60ccbb32eedaa6da
  | 1, 13 => 0xdb0003b7ffcbbf2effabffaf487d21d3a6639fffffffc800480fffeddbfe00000fffffffffa8480c480000c000000cffb3feedfbfde
  | 1, 14 => 0xffff32efffe6da00000000003b1ccc90000ec000003b7cedf3ffc0ffccbb32eedaa698fffff24fffffe0fffffffc800480ffff32efffc480
  | 1, 15 => 0x360fb7fffffffffffc49fccbb32efffc480c480000c1a0000fffc000c9f00003b7cedf3e5c0e7fffe1d0fffc000840210081a2218
  | 2, 0 => 0xc7c31f0c1a2618ffffffffffffe0b76cc0bb7fc063cfd0000c9f0000cffb32ec9f0480fffffffedaa6dafffffffedf84803b50ed43ff00fc
  | 2, 1 => 0xffffffffffc4804bfd2ff49fc49fb76e1d0b7fc000ffffffffffc480ccbb32eda55da5c483120c1a3f18c7c3120c1f040000000000003b7f
  | 2, 2 => 0xfc93324fe00480c4af12bc00ff0300000000003b60ccbb32eeda8480c7c3120c1f0400fc91224fe00480ffffffffff0480fffff24c800480
  | 2, 3 => 0xcc93324eda26d8fc93f24c9fc49fffffffffffc480cff8000c9f00003028c0a13a993afcbbf2effaa6da842a10aa5aa25afc93f24c800480
  | 2, 4 => 0xcfd73f5ec566c5ffd3f24c9f0480ffffffffffc48070adc2b760c463336ccdb13fd93fffffdfbfffc400cffb3feedf8480ffffffffffc480
  | 2, 5 => 0xffff1f0c8004007bd5ef55a55da5c7c31f0c003f00c7c0000c000000fcbb32efe00480336ccdb125d927fffed00fffc000fc93f24c803f80
  | 2, 6 => 0xb400000b600000fc92d00fe00000cc93324ec026c0fc93120fe00400cffb3feedfa6dab76eddb8000000b76eddb81f0000383ce0f3ffc0ff
  | 2, 7 => 0xfffffffc9a2698fffd224fffc480336ccdb13fc03ffffff2efffc480b76ed00b7fc000c483120c1a3f18fc90000c80000000000000003b7f
  | 2, 8 => 0x3fff0003fff0003fff0003fffffffffffe0c4e3ccbb32effabffafffc000fffc000fffc000fffc000fffffffc800480fffce0ffffc0e3
  | 2, 9 => 0xfffce0ffffc080fffc0dbfffc01ffffc000fffc000000000037ffb7ffcbbf2ec800480fffc0dbfffc01ffffd020fffc400ccbb32eedaa6da
  | 2, 10 => 0xfffd224fffc480ccbb32effffffffc93f24fffffff00000003603b60036c0db01f001c000000037fc000c7c31f0c1f3f1cfffc00bfffc003
  | 2, 11 => 0x3400d001f001cfffffffedaa6dac483120c000400ccbb32effae6fbc7c3120c1f3f18fffd224fffc480fffc000fffc0004bfd2ff49fc49f
  | 2, 12 => 0x1f3b1c383ce0f3e0c0e3334400037fc00000031f00003f1cfcbce0ffe0c0e3bf7efdfbfffbff0002ddb0003b7fc7ef1fbc1fff1f
  | 2, 13 => 0xf7ec000f7fc000fc93f24fe03fe0fffd2fffffc49fc7ec0dbc1fc01f0003f240003fe0fffc0dbfffc000fffde2ffffc4e3000000037ffb7f
  | 2, 14 => 0xfffffffc9f3f9c0002d000003b60bf7ce0fbffc0e3ffd3ff4fff3ffcccbb32eedfbfde000000025fbb5efc93f24fe03fe0ffffffffffffff
  | 2, 15 => 0xffff324fffc480036c0db0000000fcbff2ffe0ffe3fffffffc800480b76e10ab7fc000fc90e04fe000e0fc93324fe03fc003440d137ffb7f
  | 3, 0 => 0x3344cd11255925fc93f24fe03fe0c7c31f0c1a3f18c7c00d0c1f001c00021d00003b1cb76c0dbb7fc01ffc90000fe00000ccbb32eec084c2
  | 3, 1 => 0x3344cd1365d96700000003600000c7c0000f7fc000fffffffc854485ffd0000fff0000fffcc0bfffc0633344cd112019200003f2e0003ffa
  | 3, 2 => 0xfffffffc803f80ffff32efffc480cfff3ffedfe6df002800a01a801a03440d10054005fcbff2ffe0ffe33810e043e000e0fffffffc9fc49f
  | 3, 3 => 0xfffc0d0fffc01c0003fff0003fffc7c31f0f7fff7ff7c7df1d3f7f3d03400d00051904f7efdfbc000400ffffff4c800480c7c31f0c1fff1f
  | 3, 4 => 0xffd3ff4c9f3f9cc7c71f1c1f7f1d383de2f3e0c4e3000000001f00003344cd11255925ccbb32eedaa6dafffce04fffc0e0fc90000fffc000
  | 3, 5 => 0xc7c31f0c1f3f1cfffffffec026c0ccbb32ec800480cff8000edf8000cfd33f4edf3fdcc7c31f0c1f3f1cb76c000b7fc000f7c4000d3f4000
  | 3, 6 => 0x8102040800080cffb3fec800480fcbff2fffae6fbf7efdfbf7fff7ffffffffc803fe0fffffffffffffffffc20efffc0c2383ce0f3e0c0e3
  | 3, 7 => 0xf7efdfbf7fff7fb76c0dbb7fc01ffffffffc800480000000001fc01fccbb32ec9a849accbb32eedaa6daccb8000fffc00000033fe0003fde
  | 3, 8 => 0x36c0db01fc01ffffc000fffc000ccbb32ec9a269887421d081f3b1cffffffffe0c4e3fffc000fffc000fcbbf2ec800480000000037ffb7f
  | 3, 9 => 0xfffc204fffc0800000000360c063fffc000ffffb7fffffffffe03fe0fffbffec800480c7c31f0c1f3f1cc7c33f4c1f3f9cb76eddbb7ffb7f
  | 3, 10 => 0xfffffffc800480c7c1020c1f0400c7c0000c1f0000fffff2ec800480c7c31f0c1f3f1cbf7c000bffc000fffffffc80048084000008000000
  | 3, 11 => 0x3344cd11255925ffd4000fe54000cffb3feedfbfdec7c0000c1f0000ccbb32eedaa6dafc93f24fe03fe0383ce0f3e0c0e387421d081f3b1c
  | 3, 12 => 0xb76eddbb603b60fffffffc80c483000000037fc00087421d081f3b1cccbb32eedabfda0003ff40003ffcfffc00afffc01a3344cd10051904
  | 3, 13 => 0x2c00b000c003fffcedffffc0ff383ce0f3e0c0e30000cd10003b7fc7c0000c1f0000ffff120fffc400fc97f25fe07fe1ccbf32fedae6db
  | 3, 14 => 0xcfd33f4c9f3f9cfffd224fffc480383ce0f0800080cfd33f4c9f3f9cb76c000b7fc000fffc000fffc01f0003dfb0003f7fffffffffe03fe0
  | 3, 15 => 0xfffc000fffc000cfd33f4c9f3f9cfc91224fe0048048912247ffffff03680da01f801efc93f24ec03fc0b42ad0ab7abb7a383cc0b3e0c063
  | 4, 0 => 0x36c0db01fc01fb76eddbb7ffb7ffffc000c9f0000c7c31f0c1f3f1cfc90000fe00000383ce0f3e0c0e3ccbb32eedfe6dfccbb32eec026c0
  | 4, 1 => 0xfcbbf2effabffafcbbf2effabffafc93f24ffa3ff8fc93f24fe03fe048912244800480036c0db01fc01fb76eddba5aa25afc93f24fe03fe0
  | 4, 2 => 0xfffc0d1fffc005ffd7ff5fe57fe53000c001201920ccbb32eeda26d8b402d008000000ccbb32eedaa6da000000012559250003fff0003fe0
  | 4, 3 => 0xfffffffda044a1fcbff2fffae6fb083820e2c080c2f7efdfbf7fff7ffffc000fffc063cffb3feedaa6da036c0db01fc01ffffffffc800480
  | 4, 4 => 0xfffffffc803ffffffcc01fffc02100031200003f000003fff0003f9cccbb32eedaa6dab76c000b7fc000ccbb32ec800480ffd3ff4fe03fe0
  | 4, 5 => 0x3344cd113fd93ff7efdfbf7fff7fc7ec000c1fc000ccbb32ec802680b76eddbb7ffb7f3344cd11255925ccbb32eedaa6da48912244800480
  | 4, 6 => 0x36c0db01fc01f3340cd0125192440810204000400fc93f24fe0ffe3ccbb32eec026c0383ce0f3e000e000000000000000fffffffc800480
  | 4, 7 => 0x3004c0137ffb7fc7c31f0c1f3f1cfc93f24fe03fe0fcbbf2eedaa6dafffffffc800480fffe10afffc000ccbb32eedaa6dafc90000fe00000
  | 4, 8 => 0x3344cd11255925fffffffc800480fffffffc803f9cfcbc000fe0c000c7c31f0c1f3f1c3838e0e3e080e2ffff3fec800480c7c31f0c1f3f1c
  | 4, 9 => 0x3004c01120402100000000000000ccbb324edaa6d80000000000000048912244800480000000037abb7a7bd5ef55a55da5000000037f3b7c
  | 4, 10 => 0xffff120fffff00fc93120fe03f00ccbb324edaa6c0fffffffedaa6da383ce0f3e0c0e3000000037ffb7f000000037ffb7fc7c31f0c1f3f1c
  | 4, 11 => 0xfffe10afffe25afffe1d0ffffb1cffff3fefffffde876a1daa5fbb5effffffffffffffb76eddb81f3b1cfffffffedfbfdeb76ed00b7ffb60
  | 4, 12 => 0xfffff2effffffaffffffffffffffffff120fffe618c7eb1fae5fbf5efffccd1fffd9250000e0f00000e3ffff324fffe6c0b742dd0b7f3b7c
  | 4, 13 => 0xfffed00ffffb60ccbb120edaa618c7c3120c1f261800012240000480f7efdfbc1f3f1cfffffffffffffffffbffefffbffec7c3120c1f3f00
  | 4, 14 => 0xfffffffffffffffffffffffabffac483120c002600fffffffffffffffc92d00fe03b60b76e10ab7fe25affffffffff3ffcf7c3df0f7f3f7c
  | 4, 15 => 0xc4ab12ae5aa65accba10aedaa25a00000db000001fffffffffffffffffffdfbfffff7fffffffffffffffb76e1d0b7ffb1cffffff4ffffffc
  | 5, 0 => 0xcd10001925fc93324fe026c08402100a402240f483d20f603f60ffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5b816e0100010e203880f0c380005a01680100010e203880f0c380005a01680100010e7a39e8f1c3810a7229c8b1c381000000000000000
  | 0, 1 => 0xfa03e80fec380058dd6374e3c7efe7fb9fef1f3810fffffffffff810e203880f0c3f00fa03e80fec3fe0e7239c8f1c3810e7e39f8f1f3810
  | 0, 2 => 0x5a0168e1a2618e7e39f8f1f3f1cfa47e91fefffef58dd6374e3c7effa03e800001000e7e39f8b1c381005b816eedaa6dae7e29c8f1f3810
  | 0, 3 => 0xa7ba9eeb1c381005201480100010fffffffffff810181c6070e0c7efe7e39c8f1f381005201480100010fffffff0101010e203880fcc3800
  | 0, 4 => 0x5fc17f013c7fffa03e80fec3fe0e7a39e8f1e3810fa03e80f0c3800fa03e80b0c3800e7e39f8b1c3810e7e39f8f1c381005fc17f013c01f
  | 0, 5 => 0xffe3ff80101010a7229c8b1c3810e7a39e8f1e3f18181c6070e3c7efe7229c8f1c3810ffe3ff8fff3ff0fa03e80fec38e0181c6070e0c0e3
  | 0, 6 => 0xfa03880fec3800e7e39f8f1f381cffffff8ffff810e203880f0c3f0000000000000000ff23fc8ffc3ff0a202880b0c3800e7e39f8f1f3f1c
  | 0, 7 => 0xa7229c8b1c3810e7e39f8b1c3810a7a29e8b1c3810e7e29c8f1f3810fa03e80b0c3800a7229c80101010a202880b0c3800e7e39f80101010
  | 0, 8 => 0x5fc17f0f3c7fffffffffffffffffa03e80f0c3800e7e39f8f1e3810e7fb9fef1f3f1c58dd6374e3c7efffe3ff8fff3f1ce203880fcc3fc0
  | 0, 9 => 0xffe3ff8fff3810e7a39e8f1c3f10e7239c8f1c3f10fa03e80b0c3800a202880fcc3ec005b816eed82010fa03e80fec3fefe7e39f8f1e3810
  | 0, 10 => 0xa7229c8b1c3810181d6370e0c7ef05a0168eda26d0e7e39f8f1f3f1cfa03e80fcc3800a7229c8b1c3810fa02880fec380005fc17ffffefff
  | 0, 11 => 0xffffffffffffffa7a29e8b1c3810e7e39f8f1f3e18fa03e80f0c3f00ffbbfeeffc3ff005fc17f4f3c7ffe7e39f8f1f3f1ce7e29e8f1f3810
  | 0, 12 => 0xe7a39e8f1e3e18a202880fcc3800ff23fc8ffc3810a202880b0c3800e7e39f8f1f3810e7e39f8f1c381000000000000000e7239c8f1c3810
  | 0, 13 => 0x5fc17f013c010e203880fcc3ec005a0168e1a2010e7e39f8f1f3810ffe3ff8fff3ffca7a29e8b1c381005a0168eda26d8a7a29e8f1e3e18
  | 0, 14 => 0xfa03e80fec3f00fa03e80fec3ec00000000ec82000fa03e80fec3800a202880b0c3800e7e39f8f1f3fff181c6070e0c000fa47e911255925
  | 0, 15 => 0xe7e39f8f1c3f10e7e39f8f1f3810181c607fefefefe7e39f8f1f3f100000000ec826c005a0168eda2618e7239c8f1c3810ffbbfeeffc3810
  | 1, 0 => 0xfffffffffc38100000000fefefef05b816efffeffffa03e80fcc380005b816ee1a2010a7a29e8f1e3810e7e39e8f1f3810181c6074e3c7ef
  | 1, 1 => 0xfffffffb1c3810a720000b1c2800fffffffffc3ff0e7e29c8f1f3810fffc000fffe800181c607f0f2f0cfffc000ffc2800fffe9c8ffff810
  | 1, 2 => 0x520148a182010ffffffff1f3810e7fb9fe0101010e7f8000fdfa800fa47e91ecab6caa7229c8b1c3810ffff880ffff800e7e39f80101010
  | 1, 3 => 0xfa5fe971e5d9e7ffb8000ffc2800fa47e911255fefbf3efcfbfcf8f3ffbbfee0101010fffffffb1c3810a7ba9eefdebedae7e0000f1f2800
  | 1, 4 => 0xffffffffffff1cfffe9c80101010ffe39f8ffc3810fa47e91feff800fffffffffc3810fa47e911255800ffff9f8fffff1c0000000003c7ef
  | 1, 5 => 0x163700007ef05b816eedaa01005b816eedaa6d0e25b8961c599c6fa47e91000100005b816eedaa010fa00000fec28000003fff00017ff
  | 1, 6 => 0xe7e39f8b1c3810fffffff1355935ffffffff1f381005b816e01007fffffffffb1c381005b816eedaa7ffffe0000fff2800a202880fcc3ec0
  | 1, 7 => 0xfa03e80ec836c0a7ba9ee0101010fffd637fffefef001c007fefefef000060700007effffffffffff8f3ffff9f8ffff810ffff9feffff810
  | 1, 8 => 0x5b816ee1a2618fffffffffffedaff23e80b1c3800ffbbfeeffeb810ffffffffffffff0520148ed826d0fffc16e010001058dd6374e3c7ef
  | 1, 9 => 0xa7229c8b1c3810ffffffff1f3f1cfa03e80fec3fe005b816eedaa6dafffe9c8ffff810ff23fc8010101005a0168e1a2618a7229c80101010
  | 1, 10 => 0xfffffff0101010a7ba9eefdeb810a7229c8b1c3810a7229c8b1c3810ffffe91ffff80058dd637b0c2800a2de8b7b0ff80fffffe80ffff800
  | 1, 11 => 0xfffffffb1c3810e7e39f8f1f3810ffb8000ffea800a202880b0c3800000000000007efe7e39f80f0d0f3fffffffffff81005fc17f0f3c0ff
  | 1, 12 => 0xecaa6cafadd637fefefefe7e39f8b1c38100520148ed8201005b816eed826d0a720000b1c280005fc17fffc2ff005b816ea182010
  | 1, 13 => 0x17f00007ffffbbfeeffebffa1da4769e3a6639ffffffff1c3810ff229c8ffc3810fffffffffeb810e200000f0c2800e7fb9fefdfbfde
  | 1, 14 => 0xfffc16efffeeda0000000000070ce200000fcc28001dfc77f0f3c0ff05b816eedaa618ffffe80fffffe0ff23fc80101010fffc16efffe810
  | 1, 15 => 0xe0c7effffffffffff81f05b816efffe810e7a0000f1e2800fffc000f1f2800185c6170e1c0e7fffe9c8ffff8100520148a182010
  | 2, 0 => 0xe7e39f8e1a3618fffffffffffff0a720000b1c2800fffc000fffe800e7f816ef1f2810fffffffedab6daffffffffdfb8101de07780f300fc
  | 2, 1 => 0xfffffc8ffff8105d217484f007f0a7229c8b1c3810ff23fc8ffc381005b816e1354935e7239c8f1c3f10e7e3880f1f380000000004e3c7ef
  | 2, 2 => 0xfa00000fec2800e21f887f0cff03000000000007e005b816ea182010e7e0168f1f2810fadd637fefefefffffffffff3810ffffe800101000
  | 2, 3 => 0x520148ed826d0fa03e80003d00ffffe9eeffff810e7f8000f1f2800ffbbfee136993affbbfeeffebeda5d65759a396135ffa3fe80101010
  | 2, 4 => 0x44011ec966c5ffe3e80f1f3800ffffffffdeb81040c1030403070cfffffff137d93fffff9f8ffff810e7fb9fefdfb810a7ba9eeb1c3810
  | 2, 5 => 0xffff9f80101010a29a8a65c69ecae7239c8f1c3f10e7e0000f1c2800ffb816effc2810fa5fe97125d927fffe880ffff800fa03e80b0c3800
  | 2, 6 => 0xa200000b0c2800fa02880fec380005a0168ed826d0fa03880fec3800e7fb9fefdfbedaa7229c84f3d7ffa7229c8b1c3810181c6070e3c0ef
  | 2, 7 => 0xfffffffe1a3618fffd637fffefef1dfc77f033c03ffffffeeffff810a722880b1c3800a7a29e8f1e3e18fa00000f0c280000000000000000
  | 2, 8 => 0x3fff00010100003fc800017f0fffffff0f0d0f305b816effeaffaa7b8000fdea800fffc000b1c2800fffffc80101010fffc607fffe8e3
  | 2, 9 => 0xfffc607fffe800fffc148fffe810ff20000ffc28000000000b0c2800a7ba9ee0101010fffc17ffffe81ffffd030fffef0c05a0168eda26d8
  | 2, 10 => 0xfffc026fffeeca05b816efdeaedafa03e80fefffef0000000fec2fe005fc17f013001c0000000fefe800e7e39f8f1c3f10fffc007fffe803
  | 2, 11 => 0x5e0178013001cfffffffa183010e203880000100005b816eefae6fbe7e39e8f1f3f18fffd600fffefe0fffc037fffe80f5dfd77f4f3c7ff
  | 2, 12 => 0xf0f2f0c585d6170e1c1e7fa44000fefe80000039f8000171cfa1c607fece8e3bf3efcfbfcf8f300029c80001010e7ff9fff1fff1f
  | 2, 13 => 0xe7e0000f1f2800fa03e80fcc3ec0fffd77ffffefffe7fc17ff1fe81f0003e8000017e0fffc17ffffe810fffd637fffefef0000000fec2fe0
  | 2, 14 => 0xfffffffb1c381000028800001000bf3c607bfce8e3ff23fc8ffc3ff005b816efdfafde0000000fcfafcefa02880fec3ec0ff23fc8b1c3810
  | 2, 15 => 0xfffc000fffe80005fc17f0100010fa03e80fec3fe0fffffff0315135a720148b1c2810fa00600fec28e0fa03880fec3fc00044011fefefef
  | 3, 0 => 0xfa47e915e7dfefe203880fcc3fc0e7e39f8f1e3f18e7e0178f1f281c00029c80001010a7fc17fb1fe81fa200000fcc280005b816e0d080d2
  | 3, 1 => 0xfa47e911e5d9e70000000fec2800e7e0000fffe800fffffff0115015ff20000ffc2800fffc000fffe800fa47e9112419200003fee00017fa
  | 3, 2 => 0xffffffff1c3f10a7b816eb1c281005fc17fedbe6df05b816e012801a00440110014005fa1fe87fecffe318006000e000e0fffffff013d01f
  | 3, 3 => 0xfffc178fffe81c00029ee00016dae7e39f8fffffffffe7ff9f3f7f3de2438901051904e7e39f80101010ffffff80101010e7e39f8f1fff1f
  | 3, 4 => 0xffe3ff8f1f3f1ce7e79f9f1f7f1d181d6370e0c7ef0000000f0f2800fa03e80124192005fc17fedbe6dffffc600fffe8e0fa00000fefe800
  | 3, 5 => 0xe7e39f8ffffffffffffffed836d005b816e4d286daa7b8000fdea800e7e39f8fdf3fdce7a39e8f1e3f18ff64000b3d6800ffe4000f3f6800
  | 3, 6 => 0x181c6070e0c0e3a7ba9ee010101005b816eedaa6daa7a29e8f1e3e18fffffff01017f0a7229c8fdc3ed0fffc006fffe8c2181c6074e3c7ef
  | 3, 7 => 0xe7239c8f1c3f10a720148b1c2810fffffff4f3d7ff0000000003c00f05b816e012801a0520148a18201005b8000fffe80000039fe00017de
  | 3, 8 => 0x5201480100010a7b8000b1c280005b816ea182010a7e29f8b1f381cfffffff0101010fffd611fffe925ff23fc801010105845611fefefef
  | 3, 9 => 0xfffc607fffe8e300000000e0c0e3fffc000fffefeffffffffb1c3810fffbffe0101010e7e39c8f1f3f10e7e3ffff1f3fffa7fe9ffb1ff81f
  | 3, 10 => 0xa7229c80101010e7e1030f1f2f0ce720000f1c2800fffffee0101010e7e39f8f1e3e18bf3c000bfce800fffffff013d01fa200000b0c2800
  | 3, 11 => 0xfa47e911041800fa44000fed6800a7ba9eefdebedae7e0000b1c280005b816ee1a2618fa47e91fed7fe518dc6370e3c0efa7229c8f1f3f1c
  | 3, 12 => 0xa7229c8b1c3810fffffff010d0130000000b0c2800e7639d8b1d3914e7bb9eefdebfda0003ff800017fcfffc16efffe81afa47e911051904
  | 3, 13 => 0x1c007000c003fffc77ffffe8ff181c60700000000003e9100017efa7a0000f1e2800fffc168fffe810fa07e81fec7fe105bc16fedae6db
  | 3, 14 => 0xe7fb9fefdfbfdefffd637fffe800181c6070000000ffe3ff8fff3ffca720000fffe800fffc000fffe80f00039f8000171cff23fc8ffc3ff0
  | 3, 15 => 0xfffc000fffefefffffffff1f3f1cfa01600fec2fe058dd637fefefef05f817e013801efa03e80fcc3fc0a7229c8b1c3810181c0000e0c000
  | 4, 0 => 0x5b816e012801aa7229c8ffffffffffc000b1c2800e7e29e8f1f3e18fa00000b0c280018006000e000e005b816eedbe6df0520148ed826d0
  | 4, 1 => 0xa7ba9eefdebedaff23fc8ffc3ff0ffa3fe8ffe3ff8fadfeb7fefffef58016004e007e05dfd77f033c13fa7229c8a183010fa03e80fefffef
  | 4, 2 => 0xfffc011fffe805fa47e91fed7fe5fa03e80124192005b816eeda26d8a202880000100005b816eefbe7ff000000012549250003fff00017f0
  | 4, 3 => 0xfffffff03050311dbc76fefae6fb00180060c080c2e7239c8b1c3810fffc000fffe8e3e7fb9feedab6da05fc17f4f3c7ffffe3ff80101010
  | 4, 4 => 0xfffffff0101010fffc601fffe821000388000017000003fff000171c05b8148edaa6d0a7fc000b1fe800e7bb9ee0101010ffe3ff8ffc3ff0
  | 4, 5 => 0xfa47e91127d92fe7e39f8b1c3810e7fc000f1fe80005b816ee182610ff67fd9b3d7935a20288010418005dfd77fefbe7ff00980264c286ca
  | 4, 6 => 0x5fc17f0100010fa43e90125192440c1030403070cfa03e80fecffe305b816ea182010181c6070e000e000dc037003c00fe7fb9fe0101010
  | 4, 7 => 0x1804601fefefefa7229c8f1c3e10fa03e80f0c3f00ffbbfeeedab6dafffe9ee0101010fffc148fffe81005b816eed826d0fadc000fefe800
  | 4, 8 => 0xfadfeb7127d92fffbbfee0101010fffffff010171cfa1c000fece800ffe7ff9f3f7f3d18186060e080e2ffff9fe0101010e7ff9fff1fff1f
  | 4, 9 => 0x1804601020402100000004e3c7ef05b8168edaa6d85845611021412558dd63700000000000000feeafeafadfeb75e7dfef0000000fef2fec
  | 4, 10 => 0xffff880fffff00fa03880fec3f0005b8000edaa6c0a7ba9eeedab6da00180060c080c20000000fceaeca00dc037fefefefe7239c8b1c3810
  | 4, 11 => 0xfffc148fffe810fffe9c8ffff810ffff9fefffffdea7229c8b1c3810e7fb9fefdfbfdea7229c8b1c3810ffffffffdfbfdea722880b1c3800
  | 4, 12 => 0xfffffeeffffffaffbbfeeffebffafffc168fffee18e7e39f8f1f3f1cffffe91ffff925000060700000e3fffc000fffeec0a7229c8b1c3810
  | 4, 13 => 0xfffe880ffff80005b8168edaa618e7e0168f1f2e18000163700007efe7e39f8f1f3f1cffffffffdebedafffbffefffbffee7e3880f1f3f00
  | 4, 14 => 0xffffffff1f3f1cfffffffffebffa0000000e082600ffe3ff8fff3ffcfa02880fec3800a720148b1c2810ffffffffff3ffce7e39f8f1f3f1c
  | 4, 15 => 0x5a0168e1a261805b8148edaa010000017f000001ffffffffffc3ff0ffff9f8fffff1cfffe9eeffffedaa7229c8b1c3810ffffff8ffffffc
  | 5, 0 => 0x3e910001125fa00000fec2ec00000000a082000e203880f0c3f00fffffc8ffffff0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 645 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 645 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 645 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 645 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 29
  | 6 => 268
  | 7 => 179
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe66e6bd5dfde5232dce84308dbb222f2db35c097da0ff714d8c44284c49f9ecbbce682689df0f55e991ebe65988011799365297e87ccfb5c841c1d697e3c1b5c693bef4d67896cdc6663a359538aa5ed493a2ead2e62dee62d1d4c7724d3bdbe1fb8d5c31420a7a1106fc9ae06b1cb86045a043e
  | 6, 0 => 0x3a3b06ec395f96ae39458c5f36aa66223663445d35e35c6635ab712834cc89d134bd92e3338232ca333f5809327f6bf22fa6f1122f1b57852eb1aa0b2e80e4e22e2836472d058b4c2cd85ddb2c25485b2c1701f52b42fd002aef28452ad82ba32ad006ef2a72c5ea29b5cb38294cfc6727bf8f032640d43826288e0a25eb7b9e23f27fc722ccb6442109b4d61f97a2cb1f6b357b1d817d661c0b1db81ae55435185ae16017941e371783d36c169321890fa4d98d0e96301c0d0994b80ce919930c39e7af0c2387bb095022a309296fa1088b9c3707ee9f4306c0c02a06b6b95905a341980573298d0385bd25034caf0b033ace8702605cdd0253d81a0004ac72
  | 6, 1 => 0x7e6b005c7d9fe4397c5a51ca7b300d4079a9ddf479a8eca579200ff078fc83417854385f784054757838b077776f51797763250376824124755c77a172b3d5a271faf6d871c71b6c6ef5db166ea418756ea26eb16cf56b446ce00edd6c9f13a56c8dca396a9da3fc69904ec9684ea6b86817ae0e67d357256539ae4664a6682a635dacf4628562b161c4a0626147e0bb5d9702c85d3edab75af06b69588e5464583302f555eed0d955d9747254b718e2540d75f753970991527c93565166de984f3de38d4aa4fd71499b5245482f8177481c977a47b5b69547989971446a56444242c9984197cdb1407b06a4401912e63de6e0fa3d3209773ccba3f23cc11777
  | 6, 2 => 0xb574c2ceb533f09fb4b0a5f6b38adc73b23f27e3b227ef9eb160e5e2b03f79e6b03b1c5fb00cb81fafd73875afc57384af81c9c5af58ea2fae3841bcad81abe0ad70f268abee22e1a99125dda8255610a406231da3431400a2c7ab40a2a168daa1aa98bb9f2064d99e2dbe589dd496e59c9b34849c47651d9c029e899b5bb1f198f0318898773400966167c7960d6e4695ed34d69570bdb9955d055e9460030e9311a7b391d7069f9180cfe590584bd4903715b28ce6acb38b34a47b8a26d99689befd4b8990c85b88f21cc9884d5cb786822b6c8622955484fccbd184689b4d8341e6cc8330f52a8327622b819b4b08807da9b38038e4a07efe3da37e7ea6d8
  | 6, 3 => 0xf41d1fb3f3c26397f34bcd0cf3181916f26433dbf146505df0c76d3beed7267aee12c54dec41d777eb9e1ad9e85bc3b8e551181ae5168659e319d0ffe2a22ed1e0cb2df4deea4cc4ddecd9b0dcf7b9f8da14db38da073ec4d78489b0d70a00afd69b579cd5e9551cd480d08bd11892cecf352890cebddfc6cd7920afcd15e7facd0d9aa2cca51854cb7a0fdfca7e81e1ca011952c89d7b8fc802f5cdc6d23c35c6b0bde5c69f7b48c69ee3fec57f7335c5202933c4e6794fc45a118bc3f8787dc1fd94bec0f0a709bfcadd86bc11166ebb969c62baea72b3ba5fe039ba0e19ccb9c4a930b878f4a0b7c8f818b78692ceb6c6722fb6632867b63bc650b5a0a8ac
  | 6, 4 => 0xff1a6c23fe777aaafdf4a2a0fdbbdf89fd545cb4fb6d2ecffa9321d7f9fc3054f80adb2cf7602adcf75143c9f617e1c3
  | 7, 0 => 0x5ab5abb15a910ab55a24f22f595bb8d458871ddb55fdc57d5166de9850c1bb7d4ef3597f4dabcdca4b5b950a48be36e9470ecdb24704685f4004728e3ef2c9303d7b1e3a3b9517d9375c328c36cd5a4a3578c84e31740dfc30b17a1b2ee5f83b2b42fd002ad82ba329b5cb382944441728b52a30264ce74e2521fe06242a74e02358f6eb22e094e2212e1271200848ee1dbf2e791d4bffee1c7f660e1c1d526b1bb0c3a11adb28201a1b5c1a19570811189246be186b8f5c17a485a017802805167ebc1d161ad833147be17a147387c8131d3b54126595bb11f546a60d4e01930cf9739807f908f706d33f7405a02dba03edab4902ded44202c7e1c6028b04db
  | 7, 1 => 0xb03b1c5fb0316723afd73875acd99b96a7de7870a6ea9da8a5dd0329a42a80b8a4234630a3dc3944a3bebdf8a304b7359ea1cca49dd97e959cee05e09c26fc249b500dff9b0132a19982f7c798fd6fd798f0318896f519d9955d055e9311a7b391ffdd07911bcb618ff96af68be8a1f68a361f858910560286c3604985db428985cf5b4385a3bc0f859d96c684689b4d84013fe7824ebd768128f3f3804dee4d7dd7bdf57dc3c7c37c42909f7b7c8fb079fc07f67838b07777cffac5739f2b396e323f016bfb0bf96be6e1566ad5427669904ec96874221a67108e52655e0be164bb1a686448c29f6438425e6430b85d63ff7f4761b0ce8d5e4e7aea5d3edab7
  | 7, 2 => 0xff33d146ff18459ffbba9448fba0a51cfb6d2ecffaa3a2ccf9fc3054f9554771f80adb2cf3181916f29bf981f0e79e0eee18b783ed6973f8ec663512ebf3dd49ebacd05deb406b8feace13c6eaac3b0bea15c0d4e9a9cac8e59e6d1ae50d18f3e44ff14fdf47c1a2de7c5035ddb2f137d95733d7d11892cecf352890cedaf033ce16f6e3cdc54d36cda49f1aca94fea2ca146f43c43bc065c3827a75c09467eac08ae272c02871debd15572dbc327097bc1d1430bbc6218bbb969c62b9daa94fb227ef9eb160e5e2b084e60e
  | 8, 0 => 0xf9554771c43bc0658ff96af61957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x240800000e100000242000001840000050800008410000200200000000000001080431082000021820000420402108010043100200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x11000043020000001110111111110
  | 6, 0 => 0x887c88995b97666663a6687985766665
  | 6, 1 => 0x7c8b6b27b67982778763a63673639953
  | 6, 2 => 0x2c6776767266636666c6ca566b6bc66c
  | 6, 3 => 0xa226868a666a67737626617c806665a9
  | 6, 4 => 0x6276966965956aa66668c5566665666b
  | 6, 5 => 0x6b772666686bb6bc6669c83d7ab878b9
  | 6, 6 => 0x6d66c66666767628bdd9676672c627c2
  | 6, 7 => 0xb6666677b5a38b63a6c667636b866536
  | 6, 8 => 0xa5a966a66666
  | 7, 0 => 0x677766c66666666666b666a666666768
  | 7, 1 => 0x6566666c666ba6666668666966666666
  | 7, 2 => 0x66669996b6666666868666aa56a69666
  | 7, 3 => 0x6666a6cc666c6bbb6b7566666668886c
  | 7, 4 => 0x6666c666a66695766766666626663666
  | 7, 5 => 0x6666696666665656656
  | 8, 0 => 0x666666
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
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
private theorem z4_192 : ∀ i, 192 ≤ i → i < 196 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 192 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 196 → Z 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80))) (range_split (range_split z4_96 (range_split z4_112 z4_128)) (range_split (range_split z4_144 z4_160) (range_split z4_176 z4_192))))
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
private theorem z5_848 : ∀ i, 848 ≤ i → i < 854 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 848 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 854 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304))) (range_split (range_split z5_320 (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 z5_416))))) (range_split (range_split (range_split (range_split z5_432 (range_split z5_448 z5_464)) (range_split z5_480 (range_split z5_496 z5_512))) (range_split (range_split z5_528 (range_split z5_544 z5_560)) (range_split (range_split z5_576 z5_592) (range_split z5_608 z5_624)))) (range_split (range_split (range_split z5_640 (range_split z5_656 z5_672)) (range_split (range_split z5_688 z5_704) (range_split z5_720 z5_736))) (range_split (range_split z5_752 (range_split z5_768 z5_784)) (range_split (range_split z5_800 z5_816) (range_split z5_832 z5_848))))))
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
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1840 : ∀ i, 1840 ≤ i → i < 1846 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 1840 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1846 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)) (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448))))) (range_split (range_split (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split (range_split z6_624 z6_640) (range_split z6_656 z6_672)))) (range_split (range_split (range_split z6_688 (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784))) (range_split (range_split (range_split z6_800 z6_816) (range_split z6_832 z6_848)) (range_split (range_split z6_864 z6_880) (range_split z6_896 z6_912)))))) (range_split (range_split (range_split (range_split (range_split z6_928 (range_split z6_944 z6_960)) (range_split (range_split z6_976 z6_992) (range_split z6_1008 z6_1024))) (range_split (range_split z6_1040 (range_split z6_1056 z6_1072)) (range_split (range_split z6_1088 z6_1104) (range_split z6_1120 z6_1136)))) (range_split (range_split (range_split z6_1152 (range_split z6_1168 z6_1184)) (range_split (range_split z6_1200 z6_1216) (range_split z6_1232 z6_1248))) (range_split (range_split (range_split z6_1264 z6_1280) (range_split z6_1296 z6_1312)) (range_split (range_split z6_1328 z6_1344) (range_split z6_1360 z6_1376))))) (range_split (range_split (range_split (range_split z6_1392 (range_split z6_1408 z6_1424)) (range_split (range_split z6_1440 z6_1456) (range_split z6_1472 z6_1488))) (range_split (range_split z6_1504 (range_split z6_1520 z6_1536)) (range_split (range_split z6_1552 z6_1568) (range_split z6_1584 z6_1600)))) (range_split (range_split (range_split z6_1616 (range_split z6_1632 z6_1648)) (range_split (range_split z6_1664 z6_1680) (range_split z6_1696 z6_1712))) (range_split (range_split (range_split z6_1728 z6_1744) (range_split z6_1760 z6_1776)) (range_split (range_split z6_1792 z6_1808) (range_split z6_1824 z6_1840)))))))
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
private theorem z7_832 : ∀ i, 832 ≤ i → i < 834 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 832 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 834 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720))) (range_split (range_split z7_736 (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 43 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 43 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (5887138971224585011 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [7]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [9, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_125995__k10_aux

theorem PEqualNP.Outside.V_meta_125995__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5887138971224585011 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5887138971224585011 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125995__k10_aux.upper, PEqualNP.Outside.V_meta_125995__k10_aux.lower⟩
