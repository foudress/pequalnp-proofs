import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101007__k11_aux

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

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfff0f0f0f0000000ff00000000000000fff0f0f0f0000000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffccaa00cccc0000ff00000000000000ffccaa00cccc0000ff00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfff0faf0f0000000ff00000000000000fff0faf0f0000000ff00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcf0f0fccc0000ff00000000000000fffcf0f0fccc0000ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffcfaf0fccc0000ff00000000000000fffcfaf0fccc0000ff00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_124
def pairsG : List (Nat × Nat) := [(24, 56), (28, 60), (28, 92), (36, 100), (40, 56), (44, 60), (44, 108), (48, 56), (52, 60), (52, 116), (68, 100), (76, 92), (76, 108), (84, 92), (84, 116), (88, 92), (88, 120), (96, 100), (104, 108), (104, 120), (112, 116), (112, 120)]
def r1sG : List Nat := [24, 28, 28, 36, 40, 44, 44, 48, 52, 52, 68, 76, 76, 84, 84, 88, 88, 96, 104, 104, 112, 112]
def r2sG : List Nat := [56, 60, 92, 100, 56, 60, 108, 56, 60, 116, 100, 92, 108, 92, 116, 92, 120, 100, 108, 120, 116, 120]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [48500051829816, 57296279069752]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x384596b7
  | 4, 0 => 0x216fec94
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x404040404040404040404040404040422222222222222220000000000000001111000011110000111100001111000088008800880088008800880088008804444444400000000444444440000000220000002200000022000000220000010101010101010100000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | 5, 0, 0 => 0x28f55
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7f6efff0031e3873661dfe03f806001c07c00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x16ff6efff9339ebb7b6e7dff57fba6a6dd6fe4c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (24, 56), (25, 57), (26, 58), (26, 90), (27, 59), (27, 91), (40, 56), (41, 57), (41, 105), (42, 58), (43, 59), (43, 107), (48, 56), (49, 57), (50, 58), (50, 114), (51, 59), (51, 115), (66, 82), (67, 83), (73, 105), (74, 90), (75, 91), (75, 107), (80, 82), (81, 83), (88, 90), (88, 120), (89, 91), (89, 121), (97, 105), (98, 114), (99, 107), (99, 115), (104, 105), (104, 120), (106, 107), (106, 122), (112, 114), (112, 120), (113, 115), (113, 121)]
def r1sG : List Nat := [18, 19, 24, 25, 26, 26, 27, 27, 40, 41, 41, 42, 43, 43, 48, 49, 50, 50, 51, 51, 66, 67, 73, 74, 75, 75, 80, 81, 88, 88, 89, 89, 97, 98, 99, 99, 104, 104, 106, 106, 112, 112, 113, 113]
def r2sG : List Nat := [82, 83, 56, 57, 58, 90, 59, 91, 56, 57, 105, 58, 59, 107, 56, 57, 58, 114, 59, 115, 82, 83, 105, 90, 91, 107, 82, 83, 90, 120, 91, 121, 105, 114, 107, 115, 105, 120, 107, 122, 114, 120, 115, 121]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [47396229304888, 82580064516178, 82648514050153]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xbb2698a6
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f00000000f000f000f000f000f000f000f000f00f0f00000f0f00000f0f00000f0f0000f000f00000000000f000f0000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x34a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff000fff000f0f3c03ffcf00fc0fc0ff0f000003f000ce03bf38f3c0dcb6cb6caffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffa24fff5caf5f3c5fffcfaafdbfdbffaf5a245ff5c5ce5fbf38f3c5dcb6cb6caffffffa24a3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 7 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(24, 56), (25, 57), (28, 60), (28, 92), (29, 61), (29, 93), (36, 100), (37, 101), (40, 56), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 56), (49, 57), (52, 60), (52, 116), (53, 61), (53, 117), (68, 100), (69, 101), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (84, 92), (84, 116), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (96, 100), (97, 101), (97, 105), (104, 105), (104, 108), (104, 120), (112, 116), (112, 120), (113, 117), (113, 121)]
def r1sG : List Nat := [24, 25, 28, 28, 29, 29, 36, 37, 40, 41, 41, 44, 44, 45, 45, 48, 49, 52, 52, 53, 53, 68, 69, 73, 76, 76, 77, 77, 84, 84, 85, 85, 88, 88, 89, 89, 96, 97, 97, 104, 104, 104, 112, 112, 113, 113]
def r2sG : List Nat := [56, 57, 60, 92, 61, 93, 100, 101, 56, 57, 105, 60, 108, 61, 109, 56, 57, 60, 116, 61, 117, 100, 101, 105, 92, 108, 93, 109, 92, 116, 93, 117, 92, 120, 93, 121, 100, 101, 105, 105, 108, 120, 116, 120, 117, 121]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [49603875202104, 98223509485660, 84787710933084, 84856161450084, 124577026497636, 57296295912760, 98188998752348, 98050300983401, 124438983227497, 48500068672824, 49603876052024, 31015256811832]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 31
  | 6 => 89
  | 7 => 27
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4ce08c36
  | 4, 0 => 0xcaa76cb19224536e09aed671
  | 5, 0 => 0xebcfd10dd2d67269c05c4119bc125da79c341835998c3a8e85a812dc8434a97281e3472a7b38e7be74f11e636cf79c6662bf36f661b9163559c610fe5851d2e657394eda556775f14a71794d427e2c674168131d3197f8e92df8d4d7231dc18e187913ff15c5e9b9129044fa1195968c0bc63bec0a8bb39700057cd6
  | 6, 0 => 0x7151dd386fd08d8f6f40ec786ea831c6668cf68365b553b56377741262fb93fc62bf36f65eb15bd05b719aa555c45e0c530e53734faa9a7c45881f9e44bcb20b4491700c445cfd9b4406d36a43459c034081c8533fe498da3cc3300e3c4285ed3c3790273b42634e38f7cefc34ca3c1f345f24ad34311f753178ef1d2efe4ddc2ed027302c07dfb32bfbe48729605de027d1060b252af566251607302501f3f023d79c1322abcf352286f0542253daa81fd7840e1b4021d01a3d0cf518c897a5159f1e9e101876130e3ddf2e0c33af110afaffdf0a89ffb009a8cf5e069306bb062260c704fbbe0f04b6b3e704958a0f040579be03c590ed03ba8b1f00cc62f9
  | 6, 1 => 0xfbe9fb57e9b9e368d3aa1b22ce189fc0b90aa342b786a194b1d9f837b0dc558fa426f42ba38004c09ff5a5989d7dc868959baac09596530e916acc138b6345508a952b1385f13fbb7df7bdbe7d9df27d7d33b5df765548d273bf584e731587a772b00a0c
  | 7, 0 => 0xf36265a2ce189fc0c3e03a50bcf88b7eaed23dd2a916c3b2a3933c6a90b8d5e98b6345508b1f34327f48a6dc73bf584e7225d74b66f7d17c62c57de85d899d495c54911350560ced459f7b62328aca9e3012a4f72b929a811a9e14f319fc30e9159f1e9e13fcf838040579be
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x880088008800880000000000000000033332222333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc033330000333300003333000033330000cc008800cc008800cc000000cc0000033333333000000003333333300000000cc008800cc000000cc000000cc0000030303030303030300000000000000000
  | 0, 1 => 0xcc00cc0000000000cc00cc000000000303030303000300030303030300030008888888888888888888888888888888b3333333333333330000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00003333000033330000333300003333c8c8c8c8c8c8c8c800000000000000033000000330000003300000033000000
  | 0, 2 => 0x888888888888888880808080808080832303230323032300000000000000000888888888888888800000000000000001010101010101013333333333333333ccccc8c800000000ccccc8c8000000032323232323232323030303030303030cccc000000000000cccc0000000000033333333333300000000000000000000
  | 0, 3 => 0xcc00cc00cc00cc0000000000000000033333333000000003333000000000000cccc0000cccc0000000000000000000330032003300320033003200330032000000000000000000cccccccccccccccf3002200330022003300220033002200c8c8c8c8c0c0c0c000000000000000033332222333322220000000000000000
  | 0, 4 => 0x888888880000000000000000000000033003300330033003300330000000000cccccccc0000000000000000000000000000000333333330000000033333333880088008800880088008800880088003030303030303030303030303030303ccc0ccc0ccc0ccc000000000000000033333333000000003300330000000000
  | 0, 5 => 0xc0c0c0c000000000c0c0c0c000000003333003333330033333300333333003300cc00cc00cc00cc00cc00cc00cc00cd1111111000000001111111100000000cccc0000cccc0000cccc0000000000000333333003333330033333300333333888888888888888888880000888800033332222333322223333000033330000
  | 0, 6 => 0xc8c8c8c8c8c8c8c8888888888888888b33322223333000033332222333300008888888888888888cccccccccccccccc303030303030303000000000000000088888888cccccccc88888888cccccccf2323232323232323232323232323232c0c0c0c0c0c00000c0c0c0c0c0c000033333333303030303333333330303030
  | 0, 7 => 0xcccccccccccccccccccccccc000000022332233223322332233223322332233ccccccccccccccccc0c0c0c0c0c0c0c33003300300030003300330030003000cccccccccccccccccc00cc00cc00cc033333333303030300000000000000000444444444444444444444444444444473332222333322223333222233332222
  | 0, 8 => 0x440044004400440044004400440044022222222000000002222222200000000cc00cc00cc00cc00cc000000cc0000033333030333330303333303033333030c0c00000c0c00000c0c00000c0c000033333333330033000000000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc30003000300030003000300030003000
  | 0, 9 => 0xc0c0c0c0c0c0c0c0c0c00000c0c000033333232333332323333323233333232c0c0c0c0c0c0c0c0c000c000c000c00333300003300000033330000330000000808080808080808080808080808080b3332222333322222222222222222222040404040404040404040404040404072322222323222223232222232322222
  | 0, 10 => 0x33333333333333332222222222222222cccccccc88888888cccccccc8888888b3333333330033003333333333003300cc880000cc880000cc880000cc8800033332222000000003333222200000000c800c800c800c800c800c800c800c8032323232222222223232323222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80803
  | 4, 0, 0 => 0x42000740418280404101804
  | 5, 0, 0 => 0x88058d3ea7828b1a754104382c629b0410d0b5041028b32a08205300141040a5c02820a205895041028b2ca0828800554a0208145a93081458c5041029200a4428b1a41420f1c3462820a2c5095
  | 5, 0, 1 => 0x10f051a01410b46a862821034f805102d1a418a0820552014d82102d1a825010280504102804ea1130b1a9541040a240282342c50c508685a418a0821a1631410846886282102c6a15
  | 6, 0, 0 => 0x9c040a2c6300041028b6e318005102c6a418c001040a8861560009b040a2c63006a0820516318002501028b18c001040a346346001028b66906300041190b5a318002081588d18c018040abc68c600082881634630004b858d5a31800208145ac18c0012b0a2c68c6
  | 6, 0, 1 => 0x8788163463007e1028b1a958002082df2d18c00205402c68c60009c05162863003608205642d80020815e8d00c00105163550c6000820b5a30ab000411e0b1a31800208145802ac00104762c69f600e020516906300041028b1ae9801b041028b72c001041ab46006
  | 6, 0, 2 => 0x8205642c4b00042058d187d801b041028b2ac001040a2e38c60008205463003000410d0b1a3180040a2dca418c0012e0a2c68c600082058c30030004106a25a31801b041028d00c001048a2c68c6000a20586346300041028b1b098002090600d18c0820516352807
  | 6, 0, 3 => 0xa60516346300087828b1a318002081514b18c001040a2e50c6001028b4830ab00050440b1a3180020a3450c00c001040a8d10c60000104342c628004102c64431801b041028d44c001380a2058c6000820517246300041590b14318002081640b18c0010516e450c6
  | 6, 0, 4 => 0x8205a02c630004102cf1a3180020815b8c00c0020b1ab520c60008205242c6300041440d18018002082c6ad18c0014e081458c6000828d4428630008146a2483180020a2190b18c001040b3468c6000820b8cb46300041028d4431801b041058d5ac00105102dc8c6
  | 6, 0, 5 => 0x1040a2d98c600082051800ab00054c28b1a3180040a2c6a418c00205171920c6000a9040a2c6300000840b46314002081688b18c001040a6858c6
  | 7, 0, 0 => 0x82051a886330041028b1a31c104821458d18e08205163450c7041028b5e346380041028b1855aa82081458d18e08205163461f7000820516e46302081478b1a31c1040a2e18d18e08205642c68c7041028b8034638004e02051631aa02081458d18e00105102c68c6
  | 7, 0, 1 => 0x208ec28b1a31c0040a2c6a418c001040a2c68c6360820516346380041028b8c3181040af458d18e0a2040a2c68c7041028816346380041058d5a3181040a2c6a418e08205175868c7
  | 8, 0, 0 => 0x1040a2c68c6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3032000003c6ff01f803f0e3c3e01fcffc0ff01f803f003c320000ffff0001fffc0003c000000fc000ff600000
  | 0, 1 => 0xe000001fc000000f1e78fcc1b333659acbfffffe000000003fdf9e3f03f00fe07fc0c1b3ff80000000f0000003f
  | 0, 2 => 0xc1b3336182c000cffe00000c1b333000000f93001ffffff180007ffb0306cfffe78fcf000007e0003ffff0000000
  | 0, 3 => 0xe3c3e000003ff0001f8000f03fc000000000f0f807e3f0000007ffffc00f0c80663fc183fd800003c6ffcc00000
  | 0, 4 => 0xc1800000000038f0f807f00ffc00000000000fffe0003f0030320198cbfff008187030e3fff800003ff000007f00
  | 0, 5 => 0x79e303c7ff07f80fff1c3c1fe0300f9000069940f03fc07e0003ff0ffffffc0c1b3336400cbc6ffcdf803f
  | 0, 6 => 0xc1b3ffe59acbc6ff01fe6bfc1b3337ffffffff00800000c1bfffe59aff06cffff7efe0003c079e3f3ff0ff7ffffc
  | 0, 7 => 0xffffffffff03c7cfcffe6f2fffffff9e3f03800f007f3cffffff81fcffff0ff6000003e4ccc9a6537c6ffcdfe6bf
  | 0, 8 => 0xe0c0c006437060001966800e3c3e0000ffc0fff7ff8ff0003c07800f3fff0f8000000e3ffff9fffc0000f00783c
  | 0, 9 => 0x3fdf800f3c6ffffffeff0003fd81e0f3c0f001f803fc1b00204180bc6ffcd966b23e4c0002040706cfcdf66be
  | 0, 10 => 0x3ffffff966b2fff3337fffcbfff0f9fffffc03f006400ffc60001fe68000303e01f8fb06cccdf7ef2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x833132011083eeffddfefbfaf3d7e2ffcffe0ff51fab3fab3d762fbcffffaaaffffd7ab3d762fbcfd535ff7450e8
  | 0, 1 => 0xaf282a2ffc5d535ff7e78fcc3b333659acbffffff454e854d7fdf9e3f01f00ae054c0d7f7ffd153a2a0f550bab3f
  | 0, 2 => 0xc3b3336192c35fdfff454e8c3b333411280a02000bab17ffeaabffff5f5fdfffe7cfcf82a807eac5fffffff454e8
  | 0, 3 => 0xaf3d7e0150a3ffaaaffffd7f83fd45000a2bcf5f8bff3f0000002eac5eacf5d8bef3fd7f7ffd153a3eeffdd444a8
  | 0, 4 => 0xc3a223411202bcf5f8bff3fffeaabd15300005550000288331322598caaca00818703ffffffd153a3ffaaaffffd7
  | 0, 5 => 0x54c2a9f9e353e3ff57fabff50c281d00300f1222269945f83fd47eacfd5f0aaf454c0c3b333659acbeeffddfefbf
  | 0, 6 => 0xd7f7fff5dbebeeffddfefbfc3b3336fbedeaca00800400c3b777659aeb5fdffff7efe54d7fdf9e3f3fffffffffff
  | 0, 7 => 0xffffffffffff4fcecfd66f2fffffff9f3f2bcf5f8bff3fffffffffffffffffff454e83c4ccc9a6537eeffddfefbf
  | 0, 8 => 0x2c0c4c0a64370e888d96692af3d7e2ffcfff3fff7ffbff5017d478a0f3ffffff454e8fffffffffffc1055f0a783c
  | 0, 9 => 0x54d7fdf9e3f3fffffffffff54d7fdf9e3f3e0ff51fab3f83200204180beeffddd66ba2808000204074edfddf6ebe
  | 0, 10 => 0x3ffffffd76fafffbbbffffdffffffffffffe83f546eacffeeaa8dfef9787357e2df8fb5fceeff7ef6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 87 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 87 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 87 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 87 then wireAt i else 0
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
  | 5, 0 => 0xb1d9f83773ae656867792ec14ea829330fd93f42
  | 6, 0 => 0xc3e03a50bf61ce7ab598b56baed23dd29e5154bd96a7afdc8eff5a1b7e417bfd746d3b225c5491134feaa6fa46e10234328aca9e2034d4b71c61309212a98a23111bbd09083565f40656eec8
  | 7, 0 => 0x8bf79fb687b8ef6b3979f2f70fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8410010100101008410084100
  | 6, 0 => 0x84100000000000000000000000000000000000000000000000000000000000000
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 9 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(18, 82), (22, 86), (24, 56), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (36, 100), (38, 102), (40, 56), (42, 58), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (66, 82), (68, 100), (70, 86), (70, 102), (74, 90), (76, 92), (76, 108), (78, 94), (78, 110), (80, 82), (84, 86), (84, 92), (84, 116), (88, 90), (88, 92), (88, 120), (96, 100), (98, 102), (98, 114), (104, 108), (104, 120), (106, 110), (106, 122), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [18, 22, 24, 26, 26, 28, 28, 30, 30, 36, 38, 40, 42, 44, 44, 46, 46, 48, 50, 50, 52, 52, 54, 54, 66, 68, 70, 70, 74, 76, 76, 78, 78, 80, 84, 84, 84, 88, 88, 88, 96, 98, 98, 104, 104, 106, 106, 112, 112, 112]
def r2sG : List Nat := [82, 86, 56, 58, 90, 60, 92, 62, 94, 100, 102, 56, 58, 60, 108, 62, 110, 56, 58, 114, 60, 116, 62, 118, 82, 100, 86, 102, 90, 92, 108, 94, 110, 82, 86, 92, 116, 90, 92, 120, 100, 102, 114, 108, 120, 110, 122, 114, 116, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [50707699620408, 59503892259896, 92488737110108, 48500086035000, 29043883140152, 96955906937400, 85959984167012, 85891534305362]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc9dcc0d177c76deb4900c2cb47cb6308
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab41414141414141414141414141414142aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0111111111111111111111111111111112aaaaaaaaaaaaaaa800000000000000050505050505050500000000000000000
  | 0, 1 => 0x282828282828282828282828282828280000000555555550000000055555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5432916436281675436265432106
  | 7, 0, 0 => 0x5436216
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fffffc001deef1e7e2ffc0003fff80380fe00fe01ff1e387c007e7f066019dcd959bffffffc000000001dee000000
  | 0, 1 => 0xfff884438607400ffff0001ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x15ae2b12b5deef1e7e2ffe452bfffab3d4feb5feb9ff9e3a7c15fe7f0e6279dcd959bffffffea51d4d2b5deea14742
  | 0, 1 => 0xb528844386074006eb5000153
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 5 => 1
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x3ff12003
  | 6, 0 => 0xd37497c93134806914e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x48100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (22, 86), (23, 87), (24, 56), (25, 57), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 100), (37, 101), (38, 102), (39, 103), (40, 56), (41, 57), (41, 105), (42, 58), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (49, 57), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (66, 82), (67, 83), (68, 100), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (73, 105), (74, 90), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 82), (81, 83), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 100), (97, 101), (97, 105), (98, 102), (98, 114), (99, 103), (99, 107), (99, 115), (104, 105), (104, 108), (104, 120), (106, 107), (106, 110), (106, 122), (112, 114), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121)]
def r1sG : List Nat := [18, 19, 22, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 36, 37, 38, 39, 40, 41, 41, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 66, 67, 68, 69, 70, 70, 71, 71, 73, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 84, 84, 84, 85, 85, 85, 88, 88, 88, 89, 89, 89, 96, 97, 97, 98, 98, 99, 99, 99, 104, 104, 104, 106, 106, 106, 112, 112, 112, 113, 113, 113]
def r2sG : List Nat := [82, 83, 86, 87, 56, 57, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 100, 101, 102, 103, 56, 57, 105, 58, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 57, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 82, 83, 100, 101, 86, 102, 87, 103, 105, 90, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 82, 83, 86, 92, 116, 87, 93, 117, 90, 92, 120, 91, 93, 121, 100, 101, 105, 102, 114, 103, 107, 115, 105, 108, 120, 107, 110, 122, 114, 116, 120, 115, 117, 121]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [60607717203000, 98197504807516, 86995357809234, 116884739287396, 109054442748009, 124701748318776, 87063807539305, 93592560482396, 109218222585956, 29043899983160, 86995357677660, 124577026497636, 59572864242488, 98223274943580, 86995358005330, 109054443927657, 109088669448306, 98223392045148, 87063807539300, 58469057778232, 98197622241372, 51811522534456, 109054040094825, 85891551148370, 97991346377308, 98058923817065, 93592426264668, 116682171627610]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 17
  | 6 => 325
  | 7 => 1460
  | 8 => 736
  | 9 => 42
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfa7bd7f1f18bf5adea4bee72d16528aec58aadefc578e85fc3d6fe67a0022d539abd42e29616588786fe97e98059e9fe39761b312de2a9dd23da777d0fa28e300a3f0419
  | 6, 0 => 0x32ae2ad83110a18f2f75b3682f1885a12db29caf2cf30c832b55833a2b3e53cc2a206e8829b05f14296bc30b2675fb562578852e2555105124d2b392232f8d6f227f91d721327d2520fbb69c20b37383205d20be1fe52b991fb82d731f8dc9211ea5a68d1cdcd0971a7343021a00754d191bcf3417f6bf5a16ca8a2f1353bfba12f62ab6119b943111614ffe10fbf6ca0db6a65d0db140450c9a5cf30c4eb0900ba2292c0b2b52fe0addc3d50a2f024c09a901a909925fae075a15f80635a8b1061a405d05be82180453b61d04426fbe041d93c00341064c0227baa101e21a6a01c6b55201c349c601b1e652017ab33200d77a5b00959c110072688c003fdc58
  | 6, 1 => 0x678f37bd6650654665da4689652543f164719ffb628b6c5f6139beac60e9b7235f20eae75ec0473e5ea3d55e5d3febd55c4f2d535c0c814d5be667b0594311d4591270ca58236f0f57d69f4757c4d9b7569f2e1c56594c9c565162f856460370554f4574551a4a41549143af546f6d425344fa6c52554c4d522f3092515f7ecf507c2b11500c01514ffb02534fc1f5864e6c99324e3083404bd02dec4b06844d4abc29ab4aa01b664a722e714a219f00490631db486fb81c48401b454838d2a94831960846d9b8fa46435e3c45d140b441c463bd3f1d5d3d3ef79b673b0931a2393cb7cb38d8359637e2bb073752948a3701c371353a5d4834d3a3f6347aa6c6
  | 6, 2 => 0xa035da689eb02ad39d46a6729c683bcd9b21124d9a07e67999ef805f999ef50c98168c4e975667099709c9fd95adbfdb94aa3d2d946fd7ab9377359991ce773f90c7cc7c8ffef7698cfac10a8cf978fa8cdb9e198c9852738bb421a58b7658a98aebf8368ac8df448a44f35b89759fe08956d8cc890e09fe86a76f5b855f4ae18481f63d830c9d9482e46cf482c7ed7c80a051e9805a86237efa5e287d1c3d3c7b7b31b87abdd54479b69a90790f6f5a7845aabd76d4c30675761273756cf263730342a77009635a6fe5bf1f6f1c74b16ef49c936d3ac3366aef9a996ae009636aa0d4ae6a01ee9269ab5da468e03a3d685ab2396807925567d056d067b790ed
  | 6, 3 => 0xd12d4ba0d11127bdd019cb6dcf063c7fcde99b74cd2b03f5cbdbb585cbc1d730cafdb21dca9643f2c9439cb4c7edb194c773ea9ac671f56ac65d2a2bc5cf0c20c18e893ec14d4ac5c11ed75ac02136febf8d8499bf5f408abf446e33bf191d62bd76bc60bcf39a71bc926b5bbbdce0baba2f803eba1a5619b9f8ae9fb9d26644b96108cfb8b1aab5b798594bb6f4ad39b6ef4b12b5769492b4b3c42eb3f00214b37d4853b3149fb2b2536edab22017beb21a17efb16d3ae7b047b826adf114dcade04cb2ad2a618eabcf0593a9f73a74a9a98c75a8926eb7a7fb5c54a76f4339a66346d3a5b0f672a52337c5a3e31daca351d6e1a2993d11a258c2e9a225edf4
  | 6, 4 => 0xfd74eb31fc8ff7dbfc533bfafc1fae5cfbc45c8efb2d7e1bfb15d026f8ce2a07f74b0d6af5d78a13f4e517c9f490ecd5f2c731c9f2affc07f2560dc0f003f4a1eed28331ee63ddfeedde7b83edc5f6a7ed064c9fecf4ddb2ec40f23aec1ae263eb24e835ea85c2f9e9f56945e8dffbfae857dffce7e56e0ee7ac0757e768ec66e74f12ace704dad0e526c5b9e37cfa86e34217c4e2c07df0e207d4a9e1adce11e10e99b1e0530d16dfcae0e0df9518d8df4548b4deff8509de82bd38dda1e803dbd7c590db38a892daa2069fda99e5c6da942eefda3e5987d962c0d7d867de77d8295da9d639e2cad4bb9b4cd4993ca6d3a4b9c9d3361101d2cede52d1ed06bf
  | 6, 5 => 0xff9a644fff2d3c8efefe2cf3fe58dc70fe1ea688
  | 7, 0 => 0xa91bd830a5779500a503fce0a4c4fb20a3338700a16031a0a15f3e70a106d0709e8b8d709a901a909928d3a092ba00008ff05a508aec669089a90f10891d3ec08809e490827c1c507f0224907dca6b807c812d807b3f6a5076ca8b5072b8fbc0704105306f3af7a06efe27e06eb86ba06e6a5af06d3820c06cb4f9006a5887306931115067fba650585680905566afd054191a1052e909a051def1404f161ca04c274a204952179046b9328045ad5920393a405036ac18803652a72031c44c00308337902f1115b02e3c52702d6b59702c3a51a02af43b602884e5102862a770230888001c0a2e701065a0200bd337000a6187500a4a32e0026efe0002483ea
  | 7, 1 => 0x157da31b153bfe361524509814e9bf2214c0bcb214a27132148bcc92147ae8ee146ac20b13fbf5b413db80c413cca60e13870ab21385109f137d159a13525e1412e3be4f12b0971f129659da126d9114122f385d11d9037211ae482d11a7f5891184775f11614ffe1129b4bb111ba5e11100ace410c2f5051092fa6510820ec2106f59aa0f63c4990f51ff090f4dab8f0f2336670f00ef090f00e9b30efaac110e9ae28d0e7231730e6bf76b0e46261f0e18e35e0e150fb00d3d0a420d1c85c60cd582ae0c703de10c18f2de0c05f0c70be626c50bda75390bb538790b802fe30b7defd80b37ca880b35b8ad0b1c73410b0786ce0aef37990aec1de60ab1d04f
  | 7, 2 => 0x1ec773911e78be8a1e502afe1e21ba521e1458bc1df8bd821df2033f1de6f7991de50b0d1dcbd4a91d79596f1d63285b1ced1ce61ce40faa1caf01861c71e4881c1b4f211c03fc361bf5e1041bd8fca61bce40da1baa94c31b71347e1b6db82a1b072cbb1ad7126d1abfa9ea1aa030a61a8d657a1a8af6b41a7a907b1a42a17d1a1c587a19f6988819a027c119574436191fe1571910df2a190d62d619011df918c30b6f188ddd571874ded01823ad111815c0da17f82e601784a5ec17650aec175f864b171e1a7d17115e6916aed34e16940d8a166030cc1651f184163d2d17162a77ff1626f008162398e115eccee515e7beba15e1007b15c9631715c215b0
  | 7, 3 => 0x28c747de28b6c2d8289e16f428727a44284d8d952829122c2814a993280700db2800a8b127f0a73527af3d692799272d278b7ca5274327e327240e7a268b5817267858ab26668a4326653d7e265d765726566d84263cde682634f4c4261946f325d0e70c25c8bcd825b8ea7e2578852e25592b36251ff9a0250799662490f636246cacb82457c97323e7ab3f23daaaca239e6b4b239b7b15238c1e28233bb58923283cb8231151c222cbbd5722c9928a21b8a3e121af3d442174f91121377e6e2116864820d7c66920cf6a4720cd21e820917237208cfc25207ba2a3205b4efb20525893204dcd23202c29fd2014f6c6200418631ffdbfd21f60509a1ef8e065
  | 7, 4 => 0x3352c396331534613312508032bdc41632b0d2f1328181fc327dfa053269850132385ea9322ea59131fa49f9318250eb311d507830cdbf4d30c1874830bb446530b1fb2c306c4876300855542ffdb8462fc5c9d62fc193e92fa1bc442f75b3682f4f3ae72f3496002f1cdf502edc79862ec3067e2e62bb862e30869a2e2e78a52e2d98992e0e63d32dfeff862dcef4e22dcb3a042d9ef2452d8fa4172d4a41062d4018832cd3970b2cc663a72c6000622c46766c2bf013192bba257a2bb31bf82b92157d2b895bc02b6ded562b57f9062b33cd122b067f2b2ae9ebb22ae907422adb17f52a5c92ff29e3487529b8cb432931c029290193c529018c1128fb3b44
  | 7, 5 => 0x3e0c274e3e02b9c43df1af803dbcd7213d96ae563d8a41553d6d90453d6696e63d0b30453cf239d73c766e513c763adf3c7613233c6ac7813c58ab683bdd40a63bbfd1513bb7bdcc3b95541f3b8dcaae3b7d12d03b4a39333b3596cf3b1ec6503af7f12a3ad32c653a15bdcf39f0b0df398eef7039886664395d73d2393cb7cb3927368d39042787390150a338d819b038b4604b38b37c9b386169bc37e5da1437c99f1b376dbe9a3768ce1f3735b41236c2c61036ae235836a54b32365c1b033652973f364a85543633f71235d2ac5935bd0c7535a094a83582d5673580e82b357a787a352a871634f5a8ff34dbcbf634d99d89347ab70e33aaa62733a2557d
  | 7, 6 => 0x4afd9c0d4af7ca634ae0b0634ab535fe4ab3b23d4aa167104a4c44124a35a3c049dd75b749a8dea7498c6bec494aa0a148a08456485b9b8f485aadf048471d1647bfe513478b049c4776b23b47555d4e474f6aeb472c79c246b854d246a7880d45c9e80e4598f8e745791cda4575c7ca45553f8844f1bd3d4483c76c4482dbe7445e0ad8442e6dcc442856a04405252043ff596443ed5e4243d6d2d5438d9ffd434e2aa4428bfec1427d6d00427afdc54249f5eb41dca50e41c1df4a417fc094412de94d40fe280f407c8821406c7ca2406732c9404f3bbe403f44623fd7371e3fbaa9753f7e665d3f67d1eb3f66c3a93f61959f3f4384b93f0ca2f23ed82e5f
  | 7, 7 => 0x57105f875705487256fee7b256b3893556832d6156522feb55eca32755e5f96d5542dcad5510b39e54ff352254ff0d6654d6a6b05497707f5476faa3543b8d5a54323c225422d80d53fe502253b74a9a5397152b536a91e25302960f52e892b352bede43529eb812525c07005230629b51f84f4f51d1fa4751a7b9e05143c95d510e3f3a50c727dd50a7bdf15025c54b4fce385c4f8217a04f5f5cd54f30de944eddeff44ec9c2a14e47505d4e04f6154deb8f024dd0041a4daf738d4d9827f34d745a754d5c95d24cdeec904cd089404ca055284c83a5fa4c5d378e4c37c6724c30b8a94bea8d404be803844bb054c54b64531b4b5bdbda4b49022a4b0b215c
  | 7, 8 => 0x62e9a1cf62d1bbfe62c373396236c44d62369c9161eaee6b61e7721761b2090b615284dd6105ed1760d4b518604f6bc2603d677f6039df8860171ebd5fe289355fe1b2e85fd6dc105fd6473d5f80e1005f57bf115e84028c5e7a70745e21f32a5e087dba5e0501665dfe5fd95dfd2e695ddd122b5dd98a345dca229c5d448e255d3864b65c9683485c8a03075c8581a55c13b8715be9bf4c5bbae5095b2f385c5a91c5055a82492a5a3f1ea55a1bef285a1bbdbb5a0cd13059e6eac659cac03a59b96e7759b0721d59a76ea1595a8fb5595931ac593f69f9593190ac5913de89585f81d55843081a5821f3d6581dde9757896fd0575a398057542c31572a3662
  | 7, 9 => 0x7199e6aa713c407e70f0696570e76e86709b34bc705220947047e444703d20ac702172806fe36aab6fe18a426fc74e8e6fb99b076f307cc56f0d31046ed9ebf36ea2cc196e93a4626e730c246e6c0d696e3170506e2ca7766e295eb96e1219f96de78ef06d06753f6cf2dada6cf2899a6c8a5b1b6c0ef7276b956cd36b7f01cc6b47c2456b34f9f16b2975c86b12ba756b04a4196ac05b686a5d6d8d6a58b33e69f7c3e869cebe9e69c0783c6983752668f7627768c9207468c831296884795d68631a7e6810f87c67dfa94067ba188f673ef01566e9484066cc1280661560ef6602d4796602c52a65f834e6659cd13d653b971b64e4a61b64df1eeb64271bc1
  | 7, 10 => 0x7dd0fff87d7f39fa7d78da657d4424c07d2177ed7cfc958b7cf068a87caee35a7c8e66227bf5e21c7bf2df207be6b32d7bd4fcb57b303ff87b286e4b7b2246947a9af9cf7a33575079e874f879cd9e2c79945916798c0a6d796f10ab794318fc7929a61478cfeaa478c7fc7178c5d11c78a679a978975718787d85aa787a557c786ac26e769cb79f768628ac7679e2cb7664c19b7646d89f7603029975b65fd375a999bc758df98c7567283f74ffc07c74ae44da746f70fc746eb0957415c86473ec8ea573c3faf373c3aba073a2ad45737288607318b35072cc7d5d72bf3727725c1e6272562a0c724ed3ca72226be5721be5d97219f05b720bcf6a71ee1d66
  | 7, 11 => 0x864f6fe98647bd1d8645f2558611d76785eba8d185caad4c85ad787d857a9b808515652084e61be584c886688492fcc7848f91948481f63d847892e4844e2534844e15b283bdb7d783a36f5383a1def08395fa12836a57f883420aeb833ce7a08317595483089a658303c5de82f8317e82efcd1082e46cf482cc105982a48f0e82a18ab28285c6918266625e82649a2082184463816145a28142ead88141899c8130b352812d36fe809451948074b99b802b49f27ffa9d427fee75a57f6653577f15e1c67f0d5c5f7ef0b9af7eeebb767ee2fe1b7ebd748f7e93545f7e92f75d7e8f65687e8830077e5bbcb07e3cba347e1f40d17e1af66f7e0913087dd76e34
  | 7, 12 => 0x9110daea91109a7f90fc68cc90faa97290cb4452901e67d39004c8ca8ffcd42a8f71a4c18f7116658f212ce38f156fc48eef412e8ebddac68e7641ac8e6aeefe8e51afca8de891008dde53a18dc931fe8db185918d5a4e2c8d4c72af8d44168d8d391bff8d3346fe8d1a424e8d0962348c8f94688c4661908c3f7de58c0fcc978b34b7658b2c5d868b26a4c38b05909f8adf24788ac96ee18a960dca8a55d2268a344baf89fc154189f3052f89d827e989b5f81088f805f588eb1ddf88dc4f8288856b3a884a06e7880cee8687ef607b87bd0df2875bae1686e9adc286d4761386d2dcde86cc72ee86a76f5b8698f625868b433b868ac88b8687d5498676cf71
  | 7, 13 => 0x9dec55739d6834e89d1992669d12b76f9d0b531e9cfce74e9cf785229cbc98229ca0039b9c8b4a339c8253ef9bab27c59b78c7539b0d9c679b0985389ae143e99a79d5be9a61f4169a5d01ff9a552cae9a3e723999d39a8b9997dd099969f8b99964da9a991a769d98f0df7498d1cf549886f9ef9878f881981f8bc4979656a297577c669749932f972ba97397248a29970011f096ec295d96908a20966c1a7095aa988195738f3a94b4569094b35c5a93e5cbe9939971f69390c7cb937bc7e49309bfda9303171f92cbdb9a92ad7b99929de29c9254013c9248a43491d10b0191c827d091bbdcff91aa172b919a97cf915194519144f39b913fc5b29110fd65
  | 7, 14 => 0xa8d2b317a84b7043a82e5aaba7f0e008a7dcc229a7c9973aa7a959eca76d6ab2a7501816a736751fa6f4aca9a6d67604a6b7216ca6b712faa6a8f0bfa699e0a7a638dc61a62bfb76a626a7f1a616e4bfa5f12649a53e5d47a500c3e0a4d55030a4cde5cda450281ba3f43a8ba3c6529da39b1c5ea36c212ca3120dc9a2ff69a9a2feb719a2ed63c6a2d4b0bba2d128c4a23c6f93a23591f7a2349ef6a1d567b1a1cecdb8a1bba7cca11e80c9a113d58ea10bcbd8a0fc0317a0f4b989a0801229a07a6f98a03607f49f8d98769f62832c9f473ef19f28fb8b9ef1634f9ea443139e9fc99c9e9a6f8f9e6d2d9b9e6b8d929e522e459e4b06549e1e2fe69e0b91d7
  | 7, 15 => 0xb5422f97b5179399b50cda0bb4f05d68b4b86120b4b13997b4acccbbb48a66c7b4098ec8b335e757b32dd002b2ff64dbb2df2d80b2d0ee38b2b73e45b25f9167b24ac5edb2115aa0b1aaa775b1a32fb5b170af62b151df95b123c7cdb013b2c7b0040d53afcdf249afbaf55fafae72acaf7c2f46af5c0aa0af2f93d3af2541fbaef18a41aee7dbfaaeb1f0d4ade04cb2adc0bf04ad97e07ead5428b2ad49e388ac9d4b7eac80bdd1ac65e7a8ac5bd2c7ac1afb15abf45c4dabe4202babc4f88bab8d39dcab4a57d0ab40e85fab392a54ab2b35feab1e6490aafa63baaaf7b587aa85986baa660666aa0b4670a9f73a74a9bea70da964a337a93de178a92d13a9
  | 7, 16 => 0xc1609695c15d3254c13f4979c1384c06c10ff2eac0c99b53c0979772c05b6139c059c81fc041c7fec029304abfd91259bf96f89dbf6c937fbf5f408abf3fd4d6bf127549bf071140bed35d5dbe3316a8bdf972cbbdc78934bdb67b22bd860946bd67066dbd4bc386bd26e0acbcb499b3bc8cd5b6bc7cbc86bc53f60abc42ac35bbc40b66bbc3745abba7e2a8bb3418a8bace1b3bbabe8c3aba1a5619ba0ae387b9d3c315b94cd0e8b9375b9fb9012b50b8f1c043b8a17599b89a4bd5b893aa48b84bc6d0b7abe818b78e6097b7709ca2b72bcdb7b720f2d4b710088cb6d0dfbbb6c19e31b6a0808bb690892eb5f03dbbb5b165e7b5a4d64fb599ab0eb54488ca
  | 7, 17 => 0xcb82671bcb5fd5d2cb48f4f9cb308965cb176c72caf61bb6ca4e20e1ca3e3972ca3cff01c945605bc90df1b9c8c84686c8bc9a67c873b82fc863d337c861f688c825cba5c813aa97c7f61b65c7dde41ec7d6f5bac7adb006c79bbfaec77d6521c694e9fcc639282cc5fce653c5f95e5cc5d810bac5c6048cc59b4121c5809079c56e3f4bc5687563c55a2346c5464492c537b917c537b708c53154c8c506b13dc4a55fa2c4a27a40c47e3942c47709d4c4497720c42598aac403ad38c3ede37cc3418c63c2aac395c2a30e25c2938dd3c25696b2c24e5a2fc24a7d5dc244f79fc1ef4465c1e0a159c1b77b09c1a9f9e5c1977e3bc18604b2c17e92afc17a63dd
  | 7, 18 => 0xd6076318d6037abbd600ba5dd5fe0f03d5dd21aed58d2b10d515bb5fd4fca1f7d4ac1b9bd43ee6d4d42dbc0fd3e51f19d3c8e790d3bef083d39c51fed3984e2ad3628d8ed3628168d2bf91f9d275bea4d256b5f8d240b5b8d1c2410ad1b12bfdd1ad1defd16d7dc2d168923cd15e44fed15ac8aad140a754d10f2d3ad0f9b3c2d0e8f49cd0e5cc5ed0d19668d0af28cfd0aad1dcd045cd86d01ebc8fcff30c36cfcc2646cfb41cb4cf8088dccf64d7cccf03fb04cf007eb0cefcf6b9ceb75b5dce85770ace2a00c4ce229952ce21b9b5ce08cc85cdfef3fbcdd53e1bcd846b84cd71b66ccd2dcdf1cceb452accb0237dcc88d239cc493475cc446739cc057ca9
  | 7, 19 => 0xe0f8803fe0efbecce0e9f8b1e0dd078ce0a04c60e08672f7e02fe6a6dfdd4bbcdfc005fcdf8a22f0df358e02df12aa53dea3d358de50faa1de1622acddf1c139dde397fcdd99ddf7dd5f9754dd455094dd191330dcd3cf97dc9f5b07dc9b34e1dc21e681dc185a64dbc2816ddbbbd8b2dba99926db8b9fa6db8828b0db57c61adb354156db2e107ddb2656a1dacbd15adaa84752da706628da222d67da17b84ada010b13d9ec8cf9d9c529f5d98405e5d969bdaed9616ea0d8c49050d889e4bdd8233b4ed7d96f2fd7b762f6d7a28d68d786c149d74b9fccd744fe3fd73a597fd739dc77d72631afd723b091d6cee20ad670a0d3d66a4724d63f6913d6193a7d
  | 7, 20 => 0xec1a5c24eba62559eb8a2c20eb795483eb477ce2eb1cbbc8eb07a909eae07d5beab89a10eaa59ab9ea5ac554ea4dbb54e9f35729e9e5db19e9c8c069e9615dc4e95de944e8ff6100e8eb90d0e8d3dd55e8bdf12de8a753b5e87fa702e87e4c4ee83190e8e7e1bd1ee7ce666ee776c717e6e9c486e6d0fdd1e69c1567e668c321e64d13a5e603d098e6036a68e5eb0704e5e5d6b4e5d3c32de5abbc3ae58bbf71e574d706e5661d35e52a800ee4fa7372e4f43369e4ae3a4ae48cc53ee485ba91e3ce679fe3b02d3ce3ae8bf7e38db4d9e3375186e31ab5a9e2a5312be293de15e28e07fae22c6feae2269ec9e2225662e1e899f6e17f25fde172a024e13de105
  | 7, 21 => 0xf68ac326f684706df665e77af6598d22f5ffd47cf51b9b1bf4dc82a0f4d3bca8f4c4b163f4b52652f48dc47df4216b0bf3ff4328f3e928d1f3d57e77f3c522d2f3c3f0e4f3ba0ee0f3a93316f3667e36f3288bb9f2d5091bf2affc07f2967310f295e96df28a515ff27cd53cf270447af264f621f26323a3f25e5fc3f234ecb7f1ee5b8bf1e57f38f0ca90eaf0b138d6f0a4b23ff0980234f0934123f040f900f008d9a9effe0a6fefd50b66efc08131efc020d8ef62260bef2bee39ef189e53eeaa9cb3ee9f484bee893859ee5ea42fee5c41c7ee587d50edb54efbedb1d2a7ed10be9eed0991efecf4ddb2ecc82698eca061deec8630b2ec63bf3bec48cf8f
  | 7, 22 => 0xff8e5b83ff8e117aff3a73d5fefe2cf3feb05e48feae41b9fe8e9fb3fe8323fafd9c6aa0fd934e0dfd31deb4fd1e2335fd0886c5fcbd0637fc792c06fc699d43fc5978d2fbaa49f4fb9fd784fb914d86fb3400ebfb0291e7faebec65fa7c244efa73d564fa6d2ca9f9f3480af9dc8960f9c1622cf9a1a99ef992519bf9573119f906bdb1f8d54773f85763bff853e3f6f8534844f7fd7f57f7c7322ff7ba4c32f7aedcd5f7ae3510f7a09d8df76bee8ef766e720f7610cd8f7481018f72f5007f71e18f8f6e9d742f6be1b59f6ba9977
  | 8, 0 => 0x17d0b1b817beeb92179e9253168f19c1166078f415ecdf7b14e4c6381472a59a143b447a13e03d4013d5d67113b9b29913a622901398ef50136e7e0313525e1413172ba7127e08431212504610fb98ac10cf47f70ff72b020f4b63b70e5087eb0d1f0d050ce9471e0cd5cba30ca67d530c96cc030c8c6ab90c3965cf0bb540450b0609310adca4e30abeb7b10ab35a530a7b81a90a6e173a0a6775ad0a4627ff0a2c15650a1fa6d60958a75709362f25090539cd08ff991c06f8520306eb5efe068504fc05133d1404f0cf2c04c06354048b09aa0455b239040b5797039fa6b50335e21d030b9f2e02b2e7c001dbcf08012c952501203cb50028e6e600274461
  | 8, 1 => 0x2c6d94d32c6412602c54b4db2b7606152b6edaf12b61d0852b57d14a2adb030f2a68cb132a23fcd82a134ad92a03bd0c29ad3a94299e18fb29488055292cd5a028f77bf628e43b1e286ba29d283e128926e82b01263c19f42629e4ba2603f20d25b8ea7e2592bbe8252c39f924582c84242898c823c8f7f123511c7e22e2f89f22cbe4a521973671211ed87820d7c66920d53b2f20d44a1520413c611fdcceb81f6c42e51f598dcd1f233dd11f1de2f31d6cc1251d29cf891d12c60c1ceb37d71cb620801bfa5e071b5611741b2c93f61ab270b81a8a871e1a69146e1a19358c19cec22119adf713198c7073196f8b13194af0fa191da05118d249fc18841622
  | 8, 2 => 0x41bedf3841579f7d4129e34b40cb005240bb73744005044c3fb6052e3f96d4a93f6bf1183f3c68383f22939f3ea9d6383e8e344a3e70b6583ceb48163c82caf53c1a0eb13bef7fd43b6409d33acd677c3ac0c3fa3a909cad39a40a0839a231d33958a0f3394fb8b4392c4c5d38fa1ff638b598033878e26b38066d9637db8c59379bce5137839df33758d8c136703f89360b263135fd664935a63ddb357b3705351f28e73517af4534f2412834ee810e340a2dc333fa8a6f3380ffa732c6f13132b0d2f1326090e2322fe9df321af59831e4c1ee31b11721315b8c3831579351313616a930f8a7682efb36e42ee480802e1d54c32de250752d964cd22d8fa417
  | 8, 3 => 0x58d9d41758afec95583fe4dd57b36da457273c375709eed656e4d51856bc14ea55802c59555817c955432b305497707f5459f5dc53af9a6d5398c6f2536d36bc53203740530624a652f4ce405259d3f6520cb61851b693ab4fd860234fd261444fb656414f3dc68f4f23b3f54ef8d9b44ea4dd984d654bd94d6518eb4d625a1e4c976bcf4beff0934bb054c54b8cf7014b7de2204a46c81349d14abc4982a83a497468f248c49ed048812873485d335648262bfc4824f9f147aa86504747e7a846a7880d465611ed462e36a1460f732745d30e8d45c4a49d454ab35b451c491b44cc33124483c76c4464ac9d443d19be431145a44273a13c41f729fd41dca50e
  | 8, 4 => 0x6c7230226c21c35c6be59fe46bdfc9916ba5f3e66ba28d866b6945db6ad2bbe86ab65cf369a020e9698745fb6905f1de68cac9576810f87c67fe436467c38335679d2e7c672269526718f76466a00faf6633c4bb661c891c65a3f96a65a07173659bd6d46589e6d0657e3cb1655ad617648b31c7642c250c63c0dad36256236e61cbcfb8619d587e61437d3a612176f46119ebcc5ffebdc45fe8db155faa0f485ed814615ec4e5225e7a70745e46c38d5e10b92b5dfdfb1f5d5a6afc5d220a4f5d16d8ca5cd9d4965ccd19515c99a7b05c240b335be9bf4c5b104e755b0a368f5b03cc9f5aec5f875abc8ed05ab1743c5aa50f235a659f515a5db14f59ae2624
  | 8, 5 => 0x7ee8f9c37e5546467e29b6107e29734e7dc3de7e7dbe67387caee35a7be224367be06ce07ba151157b71e4607b6994847b4f81ea7b0410d47a72d5957a32246e79eed83c79eac4a479dacc40796de2c778684b4e781bbe8877f911f877d546257780824677666fac7761408c775fe21d77039448768084537656ba3b7610422375ae762f75a338447506df3b7433b9e77432ac4a74202eff73f2d57473effae773d6544573c806ee737eae2a72de8bd972ddcc4d7265fc27724be98d71d18b37712eded371246430709007b36ffb47d66fed42076f18262b6efb5b9c6ecbe70b6e9f6f316def1a866ddf391b6dc9ac696d7021b16ce1db266caaddd26c9dac1a
  | 8, 6 => 0x9749932f973ed5bb973e1753971b78fa971b0b0c9631d63d95f617029575775e93ef512a92271bc392251e7692239134916cbbed913ca0a89117501e90f3b9b090bb5efa9016997d90063eec8fd5b8278fb8059a8f7e85b78f50254b8f07ff298e9eb3de8e51afca8d0962348cf5db518ca08ee28c11d1b58bfe1f158bd5dd3d8b313f378aebb8cd8addefd28abc432d8a80765f8a59084f8a4cadd08a31c075891d8b73890870db887fc317887d9a7e878f7c008754b390873abcfc873a781287229b2985d3cf8785618e77848e733984554d618379858d8335bccb8319792382d244e08245fc6c81a96b4a80bf2f298096d1e3802bb5fe7f4e6f717f4caa8d
  | 8, 7 => 0xb12b8a76b0ba412eafe6373aafdf0f0dafb0dd90adeac070ade478c5adb40031acfa78fdac65906aabb93d63aba938e9aba72f48ab8d39dcab8343f3aa913bfaaa8f5ebaa9167427a8d2b317a86d7689a7b6a8d1a7451c10a7325707a729c84aa6c36e48a69ea38aa641cd3da6132c8fa570bcdca53e5d47a51d260fa4df6420a4c972f6a4bc5e18a34944c9a2dc573ea2bcd0bba2b5914ca2856c09a23a47c4a22ad984a1227608a0580e3aa02f27bea01ea3699fdffdca9f7083209e7fde839e57715f9d9b0b2d9d7dd3be9d74f3089d5b548d9c702a6a9c35912b9b2729919af4a6149ac5a49b9a24df759a1ae87b99563c299953801d98a02c33980b9786
  | 8, 8 => 0xc3edbbc0c397ce49c30c1d85c2938dd3c2797b39c25b793ec24a4dcbc2054b3fc1c7c6d9c1c2c016c1905420c18d666cc1162fb5c0b1d38bc01f313fbf45b7d7be9151c1be3cff8dbd919daabd29a123bcfa3e40bceb6dddbcd86f7ebcb47917bca76cc7bc61b383bbec2fc5bb73ec4ebb6cf243bb314856bb004d94baf6b536bac7e909ba7e2584ba6412eaba193071b917cd8fb91526ddb8a6039ab816bc4ab7f3667ab77b7096b7709ca2b7304f88b6e81122b6b87180b6ad522db5c96880b54ee1f2b3e7ae38b3a73663b38bd90ab36f1e86b359fd8cb3491b5db3294770b2fefee4b2eae545b270e6dfb21132e4b1c7f7b8b1b9b89cb1aaa775b1835a13
  | 8, 9 => 0xdbfc84aadb9cc1d4db6181a4db194a79dacbd15ada67937eda3bba91d96314cbd92f797bd909a4cbd8bf007fd8a058a1d8233b4ed7575791d702bf77d64c5e49d621e117d4f48d21d4289873d4029aa7d33a43c5d3261dd9d303e22ad2ffd68cd2ef3c3dd2e7ae7fd220727dd2093797d1c2410ad1bae1c4d170931fd157a9bfd134612bd0a58c92d0198869cfe6e6c3cfe6bf07cfa4cb5dcf7e006ace88a557cdfdc547cd8669b3cd75390ecb56f0a8cb0bf4d2caada87dcaa8a944ca5fb61aca4e20e1ca30b375ca247a61c9eba3e0c95ae30ec93813c2c87dfbd2c8056c20c7d6cdfec78ef939c74fc98cc749d4ecc5c05a0ac5abd254c57678aac4c3a943
  | 8, 10 => 0xf2301733f16dda4df1585dc2f0fd7c3cf09d6ea6f06e3af4f02010b5ef83ac5cef56e089eee682d4ee9ef714ee5c5056ee43f5cfedc89cd9ed235708ec4d3744ec49cb77ec02065ceb96dffceb6e52dfea5ac554e9f35729e9ece1f0e9c11186e98d012ee955a311e90c618ae8d3dd55e7b46f4be7ab06f8e7a23e5ee7489cb8e6c9add1e6b6c017e646e807e60659a2e5b3348ae56d3d5be548998ee5439b84e4fa4eb6e4ee52bee48b24f7e3db6be9e25122e0e1b418c1e15a8946e144e1cae1424fc0e02ff8c6dff6d8e6dfdc66f4df7e4a35df632782df3590d5df333469deea97d0ded08536de635fcdde2301cdde1a2cf5dd836026dcdb46dbdc400327
  | 8, 11 => 0xffdc5800ff6babe3ff27f417fea82cddfe1aa226fe120a71fe02d276fd7c02acfc1715cdfbdf11d5fbb7c077fba678c4fb8c9ad2faea3f8cfa551912f88aecd1f8213c27f7e43a7df7c4f1aef7705476f6ba45b7f65a6128f5fca222f5d284e5f5b7f4c5f589f083f4eb2b32f4a87c20f43ab31cf412b20ef2d80fa1f2806609
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6d54d50f2d292fa8ecd3d5fe9cbc2a3a1c9544dabc439c78cc2f82f95b777c4cfac905a35aa83b7faa4f402a5a11191f4904481bd7be7163e6aa615616992b6f75e7a48b85c4f4d0e5c19f3644d8b8bdc475dbbe83dd5d1c13d421e4436c21e2331caa44b30be63352eaf12402a92cbe4227957f719d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa00fa00f000f000fa00fa00f000f000ff00ff0000000000ff00ff0000000000faf0faf0f000f000faf0faf0f000f000ffff0000ffff0000ffff0000ffff0000ff00ff00f000f000ff00ff00f000f000faf0faf000000000faf0faf000000000ccccccccccccccccccccccccccccccccffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffff000000000000000000000000ff00aa00ff00aa00ff000000ff000000ffff0000ffff00000000000000000000ffffffff00000000ffffffff00000000ff000000ff000000ff000000ff000000ffffaa00ffffaa000000000000000000f0f0f0f0f0f0f0f00000000000000000fff0fff000000000fff0fff000000000
  | 0, 2 => 0xff00aa00f000a000ff00aa00f000a000f0f0f0f000000000f0f0f0f000000000ffff000000000000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00fffffafaffff00000000000000000000ffff0000ffff0000ffff000000000000ff00aa00ff00aa00ff00aa00aa00aa00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 3 => 0xffcc0000fccc0000ffcc0000fccc0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf000a000f000a000f000a000f000a000fff0faf000000000fff0faf000000000f000f000f000f000f000f000f000f000fffffafa00000000ffff000000000000ffffffff00000000ffff000000000000ff00aa00ff00aa00ff00aa00ff00aa00
  | 0, 4 => 0xfafafafaf0f0f0f0fafafafaf0f0f0f0ffcceeccccccccccffcceeccccccccccfafafafafafafafafafafafafafafafa00000000ffffffffffffffffffffffffff00aa0000000000ff00aa0000000000f0f0f0f0f000a000f0f0f0f0f000a000ff00fa00f000f000ff00fa00f000f000ffffffffffff00000000000000000000
  | 0, 5 => 0xccccffffccccffff0000000000000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaaaaaaaaaa0000000000000000ff00ff00ff00ff00ff00ff0000000000f0f0f0f0f000f000f0f0f0f0f000f0000000ffff0000ffff0000ffff0000ffffff00ff00ff000000ff00ff00ff0000000f0f0f0f0f0f0f0f0000000000000000
  | 0, 6 => 0xff55ff00ff55ff00ff55ff00ff55ff00000000ffffffff00000000fffffffffcccfcccfcccfcccfcccfcccfcccfcccfaf0faf0faf0faf0faf0faf0faf0faf0ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000aa00aa00aa00aa00aa00aa00aa00aa00ffffaaaaffffaaaaffffaaaaffffaaaa
  | 0, 7 => 0x505ffffffff00000505fffffffff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffaaaaffffaaaa000000000000000000000000ffffffff0000ffffffffffff0000000000000000ffffffffffffffffff00aa00ff00aa00ff00ff00ff00ff00aaaaaaaa0000000000000000000000000f0f0f0f0f0f0f0fffffffffffffffff
  | 0, 8 => 0xf0f0f0f0f000f000f000f000f000f000ffffffffffff0000ffffffffffff0000fafafafafa00fa00fafafafafa00fa00ff00aa00ff00ff00ff00aa00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ffff00fa00fa00fa00ff00fa00fa00fa00ffffaaaa00000000ffffaaaa00000000ffffffffffffaaaa0000000000000000
  | 0, 9 => 0xffffffff00000000ff00ff0000000000fffffa00fffffa00fffffa00fffffa000000555500005555ffffffffffffffffffffaaaaffffaaaaffff0000ffff0000fffffafa00000000fffffafa0000000000ff00ffffffffff00ff00ffffffffffccccffffccccffffccccffffccccffffff00ff0000ff00ffff00ff0000ff00ff
  | 0, 10 => 0xffffffffffffffffff00aa00ff00aa00ff00aa00ff00aa000000000000000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00fcfcfcfcccccccccfcfcfcfcccccccccfffffafafffffafa0000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f0fafafafa00000000fafafafa00000000aaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 0, 11 => 0xffff0000ffff00000000ffff0000fffff0f0f0f0f0f0f0f0fffffffffffffffffafafafafafafafa00000000000000000000050500000505ffffffffffffffffff00fa00ff00fa00ff00fa00ff00fa00ff00aa00ff000000ff00aa00ff0000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffccaa88cccc8888ffccaa88cccc8888
  | 0, 12 => 0xfaf0faf0f0f0f0f0faf0faf0f0f0f0f055555555555555555555555555555555ccccccccccccccccffffffffffffffffffff0000ffff0000ff000000ff000000ffccffcccccccccc000000000000000000ffffff00ffffff00ffffff00ffffffffffaa00ffffaa00ffffaa00ffffaa000f0f0f0f0fff0fff0f0f0f0f0fff0fff
  | 0, 13 => 0xfffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f0000000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fff00ff00ff00ff000000000000000000ff00fa00ff00f000ff00fa00ff00f000f0f0f0f0f0f0f0f0f000f000f000f000ffffffffff00ff00ffffffffff00ff00
  | 0, 14 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f000f0000000000000000000ffffaa00ffffaa00aa00aa00aa00aa00aa00aa0000000000aa00aa0000000000ffff0000ffff0000ff00000000000000fcccecccfcccecccfcccecccfcccecccfffffffff0f0f0f0fffffffff0f0f0f0ffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 0, 15 => 0xffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffff00ffffff000000000000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ffff0faf0fff0faf0fff0faf0fff0faf000ff55ff00ff55ff00ffffff00ffffffffffffff00000000ffffaaaa00000000
  | 1, 0 => 0xfffafffa00000000fffafffa00000000fa00fa00fa00fa00fa00fa00fa00fa00fffffafafffffafaf0f0f0f0f0f0f0f0ccccaaaaccccaaaaccccaaaaccccaaaaff00fa00ff00fa00ff00aa00ff00aa00aa00aa00a000a000aa00aa00a000a000fffffafaffff0000fffffafaffff0000fffffafa00000000ffffaaaa00000000
  | 1, 1 => 0xf0f0f0f0f0f000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000fffffafaf0f0f0f0fffffafaf0f0f0f0fff0faf0f0f0f0f0fff0faf0f0f0f0f0ff00fa00ff00fa00ff00f000ff00f000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ff00ff00fa00fa00ff00ff00fa00fa000000ffffffff00000000ffffffff0000
  | 1, 2 => 0xccccddddccccddddccccddddccccddddfff0fff0fff0fff0fff0fff0fff0fff0f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaa00000000000000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffccffccccccccccffccffccccccccccf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0
  | 1, 3 => 0xfffcfffcccccccccfffcfffcccccccccffffaaaaffffaaaaaaaaaaaaaaaaaaaaff00fa00ff00aa00ff00fa00ff00aa00fafafafafaaafaaafafafafafaaafaaaf0f0f0f0f000f000f0f0f0f000000000ff00fa00ff000000ff00fa00ff000000f0f0f0f0f0000000f0f0f0f0f0000000fffffffffffffffff0f0f0f0f0f0f0f0
  | 1, 4 => 0xffffffffffffffffffffffff000000000000ffff0000ffffffffffffffffffffffff0000ffff0000aaaa0000aaaa0000ff00aa00fa00aa00ff00aa00fa00aa00fffffaf000000000fffffaf000000000fffffafafffffafaffff0000ffff000000ff05ff00ff05ff00ff05ff00ff05fff0f0f0f0f0f0f0f0f000a000f000a000
  | 1, 5 => 0xffffffff00000000ff00000000000000aaaaaaaa00000000aaaa000000000000ffffffffffffffffffff0000ffff00000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffff00ff00ff0fff0fff00ff00ff0fff0fff000000000000ffffffffffffffffffffff00ff00ff00ff0000ff00ff00ff00ff
  | 1, 6 => 0xffffaaaaffffaaaaffffaaaaaaaaaaaafffffafa00000000fffff0f000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f00ff55ff00ffffff00ff55ff00ffffffff00aa00ff00aa00ff00aa000000000000ffff0000ffff0000ffff0000ffff00000f000fffffffff000f000fffffffffffcc0000cccc0000ffcc0000cccc0000
  | 1, 7 => 0xffffaaaaffffaaaaffffaaaa00000000000055ff000055ff000055ff000055ffffffffff0000000000000000fffffffffffffafafffff0f00000000000000000ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0fffffaf0fffffaf00000000000000000ffffaaaaffff00000000000000000000ffffffff00000000ff00aa0000000000
  | 1, 8 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaaaaaaaaaaaaa0000aaaa000000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000fffcfcfcfcfcccfcccfcfcfcfcfcccfcccaaaaaaaaaaaa0000aaaaaaaaaaaa0000ff00fa00ff00fa00ff000000ff000000ffffffffff00aa00ffffffffff00aa00
  | 1, 9 => 0xf0f0f0f0f0f0f0f0fff0fff0fff0fff00000aaaa0000aaaa0000aaaa0000aaaaffccffccfcccfcccffccffccfcccfcccfffafafa00000000fffafafa00000000aaa0aaa000000000aaa0aaa000000000ff000a00ff000a00ff000a00ff000a000000ffff0000ffffffff0000ffff0000fffffafaffffaaaa0000000000000000
  | 1, 10 => 0x55005500550055000000000000000000ffffffffffffffffff00ff00ff00ff00fafafafafafafafaaaaaaaaaaaaaaaaaaa00aa00aa000000aa00aa00aa000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff000005050505050505050505050505050505fafffafffafffafffafffafffafffaff
  | 1, 11 => 0xfffffafafffffafafffffafafffffafafafa0000fafa0000fafa0000fafa0000fafaaaaafafaaaaafafaaaaafafaaaaafffffafafffffafaaaaaaaaaaaaaaaaafafafafaaaaaaaaa0000000000000000fffffffffafafafafffffffffafafafa0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0afaf0faf0aa00aa00faf0faf0aa00aa00
  | 1, 12 => 0xffff5555ffff0000ffff5555ffff0000aa00aa00ffffffffaa00aa00fffffffffffffafaaaaaaaaafffffafaaaaaaaaaccccffccccccffccccccffccccccffccaa00aa00aa00aa00ffffffffffffffffa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaafaaafaaaf000f000faaafaaaf000f000ffffffff00000000ffffffff0000ffff
  | 1, 13 => 0xffffff00ffffff00ffffff00ffffff00fff0fff0ff00ff00fff0fff0ff00ff00ffffaaaa00000000aaaaaaaa00000000aaffaaff00000000aaffaaff00000000ccccccccccccccccffffffffccccccccfffafafafffafafafffafafafffafafaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaafafafafaaaaaaaaafafafaf
  | 1, 14 => 0xfa00fa00fa00fa00aa00aa00aa00aa00fafafafafafafafafafafafa00000000ffffffaaffffffaaffffffaaffffffaa5550555055505550555055505550555005ff05ff05ff05ff05ff05ff05ff05ffff00ff00ff000000ff000000ff000000ffffffffffffffffffffaaaaffffaaaaccccccccccccccccccccccccffffffff
  | 1, 15 => 0xf000f000f000f000f000f000f000f0fa00fa00fa00fa000000000000000000faaafaaafaaafaaafaaafaaafaaafaaacccc0000cccc0000ffff0000ffff0000ffffffffffffffff000000000000ffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaffffffffaaaaaaaafffffffffffffafafffff0f0fffffafafffff0f0
  | 2, 0 => 0xfafafafafafa0000fafafafafafa0000fafafafaaaaaaaaafafafafaaaaaaaaaccccffffccccffffffffffffffffffffffaaaaaaffaaaaaaffaaaaaaffaaaaaa00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000fafaaaaafafaaaaa0000000000000000f0fff0fff0fff0fff0fff0fff0fff0ff
  | 2, 1 => 0xaaffaaffaaffaaffaaaaaaaaaaaaaaaaffffaa00ffff0000ffffaa00ffff0000fffffffffffff0f00000000000000000fffff0f0fffff0f00000000000000000fa00aa00fa00aa00fa00aa00fa00aa0005050505050505050000000000000000fafafafaf0f0f0f0aaaaaaaa00000000ffffffffffffffffffff000000000000
  | 2, 2 => 0xffffffffaaaaaaaaffffffffaaaaaaaafcfcfcfccccccccc000000000000000005050505ffffffff05050505ffffffffff00ff00ff00ff00ff00aa00ff00aa00ffffaaaaffffaaaaffaaaaaaffaaaaaafafafafa00000000aaaaaaaa000000000505050505050505ffffffffffffffffff00ff55ff00ff55ff00ff55ff00ff55
  | 2, 3 => 0xffffaaaaaaaaaaaa0000000000000000aaffaaff00ff00ffaaffaaff00ff00ffffffaaaaffffaaaafafaaaaafafaaaaaf0f0f0f0f0f0f0f0fffff0f0fffff0f000ff00aa00ff00aa00ff00aa00ff00aaffffffff00000000ffffff0000000000ffff5500ffff5500ffff5500ffff5500aaffaaffaaffaaff00ff00ff00ff00ff
  | 2, 4 => 0xfffff0f000000000fffff0f000000000aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaa0333033303330333033303330333033300005555000055550000555500005555aa00aa00aa00aa000000000000000000f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0
  | 2, 5 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaaaa00aa00aa00aa00ffaaaaaaff000000ffaaaaaaff0000000000fafa0000fafa0000fafa0000fafa050505050f0f0f0f050505050f0f0f0faaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaaaaffffffffffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0
  | 2, 6 => 0xff00ff00ffffff00ff00ff00ffffff05050505555555550505050555555555aaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff000000ffffaaaaffff0000ffffaaaaffff0000aa00aa00aa00aa00aaaaaaaaaaaaaaaa
  | 2, 7 => 0xccccccccccccccccffffccccffffcccc8888aaaa8888aaaa8888aaaa8888aaaa000000000000000000ff00ff00ff00fffafafafafafafafaffffffffffffffffffffaaaaff00aa00ffffaaaaff00aa00ffffaaaaffffffffffffaaaaffffffff55555555505050505555555550505050faaafaaafaaafaaa0000000000000000
  | 2, 8 => 0xf0f0fafaf0f0fafaf0f0fafaf0f0fafa55555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500faaafaaafaaafaaaf000f000f000f000aaffaaaaaaffaaaaaaffaaaaaaffaaaafafaaaaafafaaaaaf0f00000f0f0000055005500550055005500550055005500
  | 2, 9 => 0xfccc0000fccc0000fccc0000fccc000000005555000055555555555555555555faf0aa00faf0aa00faf0aa00faf0aa00ccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfcaaaaaaaaaaaaaaaa0000aaaa0000aaaaffffffffffffffffaaaaaaaaaaaaaaaaffaafaaaffaafaaaffaafaaaffaafaaa
  | 2, 10 => 0xffffaaaaffffaaaafffffffffffffffffafafafafafafafafafa0000fafa00005500550000000000550055000000000000000000ffffffff00000000ffff0000fafaaaaaf0f00000fafaaaaaf0f00000ffffffffffffaaaaffffffffffffaaaaff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f00000f0f0f0f0f0f0000
  | 2, 11 => 0xffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaa00000000ffffffffffffffff05050505050505050f0f0f0f0f0f0f0fccccccccccccccccffccffccffccffccaaffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaffffccffcccccccccccccccccccccccccc
  | 2, 12 => 0xffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000aaffaaffaaffaaff0000000000000000ffff0000ffff0000ffff0000aaaa0000aaffaaffaaffaaffffffffffffffffff55555555000000000000000000000000cccccfcfcccccfcfcccccfcfcccccfcfffff0505ffff0505ffff0505ffff0505
  | 2, 13 => 0xfa00fa00aa00aa00fa00fa00aa00aa00ff00ff00f000f000ff00ff0000000000ccccffffccccffffccccccccccccccccfffffff000000000fffffff000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaa050f050f050f050f050f050f050f050fffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaaa00000000aa00aa0000000000
  | 2, 14 => 0x55555555000000005555555500000000aaa0aaa0aaa0aaa0aa00aa00aa00aa00ccccffffccccccccccccffffccccccccfffffaf0fffffaf0fffffaf0fffffaf000555555005555550055555500555555fafafafafffffffffafafafaffffffffffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000
  | 2, 15 => 0xfafafafafafafafafa00fa00fa00fa00ffff0000aaaa0000ffff0000aaaa0000ffffffff000f000fffffffff000f000faaaaaaaaaaaaaaaaffffaaaaffffaaaa05000500050005000500050005000500ccccfcfcccccfcfcccccfcfcccccfcfcffffffffffff0000ffffffff00000000ffffaa0000000000ffffaa0000000000
  | 3, 0 => 0xff000000ff000000ff000000ff00fffffafafffffafaffffaaaaffffaaaaf0f0f0f0f0f0f0f0fffffffff0f0f0f0aaaaaaaa0000aaaaaaaaaaaa0000aaaaffffaaaa000000000000000000000000aa00aa00aa00aa00ff00ff00ff00ff00fafafafafafafafaf0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 3, 1 => 0xaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff000000000000000000000000ffffffff00000000fff0fff000000000fff0fff0aaaaaaaaaaaaaaaa00aa00aa00aa00aaffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff
  | 3, 2 => 0xf0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff00000aaaa0000aaaa0000000000000000ffffaaaaaaaaaaaaffff000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f0f0f0f0f0f0f000f000f000f00aa00aa00aa00aa00aa00aa00000000000000ffff0000ffff0000ff000000ff00
  | 3, 3 => 0xfff0f0f0f0f0f0f0fff0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0fa00fa0000000000fa00fa0000000000ffffffffff000000ffffffffff0000005555555555550000555555555555000000ff00ff00ff00ff00ff00ffffffffffaa00aa00aa00aa00aa000000aa000000fffffafafffffafafafafafafafafafa
  | 3, 4 => 0xff00ff00ff00aa00ff00ff00ff00aa00faf0faf0faf0faf0aa00aa00aa00aa00ffffffffffffffffff00ff00000000005555555555555555000000000000000000005500000055000000550000005500faf0faf0faf0faf00000000000000000f0f0f0f0f0fff0fff0f0f0f0f0fff0ff00330033333333330033003333333333
  | 3, 5 => 0xaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaffaaffffffffffaaffaaffffffffffffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffaaaafafaaaaaffffaaaafafaaaaaffffff00ffff0000ffffff00ffff0000ff00aa00aa00aa00ff00aa00aa00aa00000055550000ffff000055550000ffff
  | 3, 6 => 0xf0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa00ff00ff00ff00ffffffffffffffffffffffffffffff0000ffff0000ffff0000ff00ff00ff00ff00ff00000000000000ffaaaaaa00000000ffaaaaaa000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0affffaaffffffaaffffffaaffffffaaff
  | 3, 7 => 0xaaaaaaaaaaaaaaaafafafafafafafafaffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00ffff5555ffff5555ffff0000ffff0000fafafafaf0f0f0f00000000000000000fffaaaaafffaaaaafffaaaaafffaaaaaffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaf
  | 3, 8 => 0xf0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff0505050505050505555555555555555500005555000055550000000000000000fff0fff000000000ff00ff000000000005050505000000000505050500000000000000000f0f0f0f000000000f0f0f0ffff0aaa0fff0aaa0fff0aaa0fff0aaa0
  | 3, 9 => 0xff00ff00f000f000ff00ff00f000f0fffffafaffffaaaafffffafaffffaaaaffffaaaaffff0000aaaaaaaa00000000aaaaaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffffff00000000ff00ff00fafafafa00000000f0f0f0f000000000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffaaaaffffaaaaff00aa00ff00aa00
  | 3, 10 => 0x505000005050000050500000505ffffaaaaffaaaaaaffffaaaaffaaaaaaffffaa00aa00aa00ffffaa00aa00aa00ff00ff00ff000000ff00ff0000000000ffffff00ffffff00ff00ff00ff00ff00aaaafafaaaaafafaaaaafafaaaaafafaffffffff00000000fffff0f0000000000a0a0a0a0a0a0a0a0000000000000000
  | 3, 11 => 0xff00ff00ff00ff0000000000000000ccccccccccccccccdddddddddddddddd55555555555555555050505050505050aaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffffffffff00ff000000000000000000
  | 3, 12 => 0xff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff
  | 3, 13 => 0xff00ff00ff00ff00ff00ff00ffffffffaa00aa00ff00ff00aa00aa00ff00ff00ffffaaaa00000000ffff000000000000ffffffff00000000ffaaffaa00000000ffaaaaaaffaaaaaaff000000ff000000aaaaaaaaffffffff0000000000000000f0f0f0f0f0f0f0f000000000f0f0f0f0ffff0a0affff0a0affff0a0affff0a0a
  | 3, 14 => 0x5555555555550000555555555555aaaaaaaaffffffff00000000ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa05550555055505550555055505550555ffffffffff00ff00ffffffff00000000000f000f000f000f000f000f000f000ff5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0aa88aa8888888888aa88aa8888888888
  | 3, 15 => 0xfafafa00fafafa00fafafa00fafafa0005055555050555550505555505055555fcccfcccfcccfccc0000000000000000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaa0a0a0a0aaaaaaaa00000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccccccccccccccffcccccccccccccc
  | 4, 0 => 0xffffffffffffff000000000000000000ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccfffffafaaaaa00000000fafaaaaa00000000ff00f000ff00f000ff00f000ff00f000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000
  | 4, 1 => 0xffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00aa00aa00ffffff00ffffff00ffff0000ffff0000f0f0f0f0f0f0f0f000f000f000f000f000005555000055550000ffff0000ffff
  | 4, 2 => 0xffff0000ffff00ffffff00fffffffffffafafffffafafffff0f0fffff0f0f0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffffaa00aaaaaa00aaaaaa00aaaaaa00aaaafcfc0000cccc0000fcfc0000cccc0000
  | 4, 3 => 0xfffafffafffafffafffafffafffafffa0303030333333333030303033333333300000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafff00ff00f0000000ff00ff00f0000000fffffffff000f000fffffffff000f000ff00aa00ff00aa00aa00aa00aa00aa000000000000ff00ff0000000000ff00ff
  | 4, 4 => 0xff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaaffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000aa00aa00aaaaaaaaaa00aa00aaaaaaaa0000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000f0f0f0f0f0f0f0f00000f0f00000f0f0
  | 4, 5 => 0xf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ff00ff00ff0fff0fff00ff00ff0fff0f00000000ffffffff00ff00ffffffffff00005555ffffffff00005555ffffffff0000000000000000ffffffffffff0000fa00fa00fa00fa00f000f000f000f000fffffafafafafafafffffafafafafafaffaaaaaaffaaaaaa0000000000000000
  | 4, 6 => 0xaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaaff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00fafafafa000000000000000000000000faaafaaa00000000faaafaaa00000000fafafafaaaaaaaaaf0f0f0f000000000fffffaaafffffaaafffffaaafffffaaa
  | 4, 7 => 0xffffffff00000000000000000000ffff000000000000ffff555555555555555555550000555500000000555500000000000055550000000055555500555555005555550055555500fffffffffffffffffafafafafafafafaffffffffffffffffff00000000000000aafaaafaaafaaafaaafaaafaaafaaafa
  | 4, 8 => 0x5555555555555555ffffffffaaaaaaaa0000000000000000aaaaffffaaaaffffaaaaffffaaaaffffffaa0000ffaa0000ffaa0000ffaa0000f5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff
  | 4, 9 => 0xffff0000ff000000ffff0000ff0000000f000f000f000f000f000f000f000f00ff00ff00ff00ff00aa00aa00aa00aa00ff000000ff0000000000000000000000fffff000fffff000fffff000fffff0000f0f0f0f000000000f0f0f0f00000000ffaaffaaffaaffaa000000000000000000000000555555550000000055555555
  | 4, 10 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000f0f00000f0f00000fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00
  | 4, 11 => 0xffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa000f0f00000f0f00000f0f00000f0f0000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffff0f0ffff0000fffff0f0ffff0000ffffffff00000000f0f0f0f000000000fffff0f0fffff0f0ffff0000ffff0000fffffffff0f0f0f0ffffffff00000000
  | 4, 12 => 0xfff0fff0fff0fff00000000000000000fffffffff0f00000fffffffff0f00000ffffffffffffff00ffffffffffffff00fff00000fff00000fff00000fff00000ffffffffffffffffffffffffaaaaaaaafffffffffffffffff0f00000f0f0000000550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaa
  | 4, 13 => 0xffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffff0000000000000000000000000000fffffff0fffffff0fffffff0fffffff0
  | 4, 14 => 0xffffffff00000000aaaaaaaa00000000fffffffffffffffff000f000f000f000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffff0000f0f00000ffff0000f0f00000ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000fffffffff0f0f0f00000000000000000
  | 4, 15 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000fff0ff00fff0ff00fff0ff00fff0ff00fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ff00ff00000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1021058010014150601000420507c030581e0014040701d0040050101c06c0100141a050100040d50641804001035412060100040f5010170580100141505010004135048110400103d40c038010340950300b0040a02540402007004005010060140100140400c02004005
  | 5, 0, 1 => 0x408c22004005
  | 6, 0, 0 => 0x4040010dc3600180003004050350d00060000c0cc320041e03580005414040010c420600030010060ac01001800030040501e0242f60000400c160042e00180005414040010802d6000120b0100041e03d8000182b0041e0a8006000150a4100041e0818000300406001000286000040201409c01001800030040981804000600019050250400103580009012050100041e6
  | 6, 0, 1 => 0x190400107843035800118150601000400600004060100043600180001006114100040060000c0104404001001800048100041e10c0f60000c0104204001001800104040501000440600004050100043f0018000ec0400c160041e60000c010140043e0f5800050100041e0f00d600015050100041e0818000ec0c0103a04001600012050100040f0e58000e00c01018004006
  | 6, 0, 2 => 0x413c18040010018000304e02c100040060004d03004050010258000101c050100040060000c01018088010018000304c0500103409600019050100042e035800048140041e03c0960004b01018040010018000102b0041e12800600012050100042e03d8000300405c100040060000c060101242a001800010480400107800600004018470041e0018000ec0c01018004096
  | 6, 0, 3 => 0xc16c100042a0018000305a040010a80060000c010140043d02580012c04050011640060005c03004050100058000300416c011640060000c0105a0045900180003004160140400060000c01011040010018000300415c10004566000040182b0045500180003004060540400060000c010140400114d800010520505100400600019050010780d02580004814040011400f6
  | 6, 0, 4 => 0x40201b0043100180005414040011982060000c010180c8010018000100806c010002d6000650ec0c0101804180003018190100040060000c01014078630258000300400c340040060000c010100043700180003061040011880060000c1840b00459001800010060041e1800060000c050100041e17d80003004060100042060004b050100042a0018001780c010140045d6
  | 6, 0, 5 => 0x406414040010f5800030040607204000600003058010782a0018000105a040010d8006000710101805801001800010060ac010c4006000040182b004000b58001c015050100042060001505025040010818000306f0506e0045360000c0106d04001079800010141b0010780060000c190010786b025800030041a8100040060000c010181a4010018001a00401867004006
  | 6, 0, 6 => 0xc0107b0041e001800030180042a0000960000c0107a07401001800030041e81b0040060000c01010004790018001e004060100040060003b030040600116580010404050770040060000c07c030401e001800010060041e0007660000c04811040010018000300b040011d4006000040182b004740018000c00400c16004006000141cc100041e03d8000105b040010d8006
  | 6, 0, 7 => 0x400c16004820018000300406010004406000040201419c0100180020415050100040060000c0100e00400025800048140041e1640f60005e030040600100180020004050100040060000c010141fc010258000300b0041e1f80960004b0105b04001001800054100041e10c2060006102c10004360018000ec0c060100042a6000040201b0047d0018001f004050100041e6
  | 6, 0, 8 => 0x42245104001001800050100041e220006000300641404001035800054140041e0800960000c048180400100180001087218100040060000c0101804049001800030040508500409600030048140400103d80005414040010b82060000c1bc181b80100180003014040840a80060003b0300403810005800030330041e0340960001905001078590358000300420c10004006
  | 6, 0, 9 => 0xc0105b0400100180003004004430f40960000c0105a04001001800030042441419c006000410101424001001800054140041e0808f60000c010182380100180023404050160040060000c0108c060010018000ec04060100043660000c0108b04001001800030040400110c5360000c01014228010f580001018004360000960000c0102104001001800054141dc01078206
  | 6, 0, 10 => 0x40182b00466001800030040601025c0060000c0109601c01001800030142540107800600094050100041e00180005414040010809360003803004050010f58000300b040010000a60000c01014004530258000100806c011980060003b030040506700580001008060100040060000c010142480114d80006433040010780d60004b010140400100180003004060010f8006
  | 6, 0, 11 => 0xc0103a0400100180003004004370000960000c0109d0400100180001003058010c40060000c060011642a00180001003058010002d6000040189c0ac010018000100626c010780060000c010522180100180003004268100040060000c0381000400035800010062640107800600004018250ac0100180c0102302c100040070000c07c140401e0018000300406098004096
  | 6, 0, 12 => 0x3b03004060100058000300e040010a80060004b1bc141b80100180003004060010000960000c1bc5b1b801001800030042901000400600004020860400100180003004038011640060000c010910601000180028c04050100040060000c288140400103580003004040012840060000c01018280010018000ec0c010100043760000427c0806c1e00180006414040012780d6
  | 6, 0, 13 => 0xc010100041e2a18000101c0601000400600019050100040d0b58000ec040201b0041e6000a7010180400103d800010910182b07800600012050100043103d800010060ac010b8006000a60641404001079800030180400129400600012050100040f0b58000100314410004006000150500107859081800030140782a0242f60000c010181dc010018000100806c010b8006
  | 6, 0, 14 => 0x4f190100041e1ad80006414040012b80d600019050320041e035800030ad060100040d600018040010a83600180006414040010780d60001404001078ac03d800050100041e2ac2060000c010180400114d8000ec040182b0041e60000405801078aa0018002a415050100041e600030054140400108180004814040010780f600019050100043103580001018004590d8006
  | 6, 0, 15 => 0xc010140041e2d580003004060350400060000c01010004b4001800030042cc100040060000c010140045914d8000300420c0100009600004038100043600180003004050320043d60000406418040010018001783b030040600160000c04001078b20018000101b0041e2c40060000c010180043d02580c2c00602c10078007000800101400400025800050af040010780d6
  | 6, 1, 0 => 0x7801014040010f580010404050100042060000c01018240010018002ec040501600400600004110100043600180012c040400110c0060000c01014040012e98001940c010180400060000c01014004b90258001c404050020040060000c010140045d0a1800010182e0100040060000c050100042a14d8002dc12050100040f6000b601014040010018000300405010004136
  | 6, 1, 1 => 0xc190690041e1ad800030c40400107800600004018c30ac1e00180003004230140040060001505010004c20818000300400c670040060000c010c10400100180003004004590dc006000c001023040010018002fc04050100040f60000c010180ac010018000300b040012f800600004050100041e2f580001003058011980060000c01014040012f1800030140042a0f4096
  | 6, 1, 2 => 0x406814040010018000300405010004c860003b0300416c100058000101419c010d80060000400c16004c700180003004060011640060003b030041681000580012c0405001000096030040180b19c01001c0012c04050920040060000c0105b0040002580006414040013180d60000c0105a0040002580003004050010280960000404001078c500180003010004370a8006
  | 6, 1, 3 => 0xc0105b0400114d80006414040011980d600004050010d83d0258000100806c0132c0060000806c010782a00180004814094100040f60000c010ca004590018000ec0c1840b04001600012050100046603d800030c9050100041e60000c1840b0040002580004814238010780f60000c010182280100180003018040010a800600004050100043614d8000ec4b01014040016
  | 6, 1, 4 => 0x12c040501000453600004334030581e00180003004038100040060000433014040010018000c0040201b004006
  | 7, 0, 0 => 0xc01014360100040070000c01091050101980070000c0101404001000d770000c010d60041e1646b70000c050100041e0a82070000c01010004c710c0070004610404050100040070000c050013542a0000970000c01029040013500070000c34c100041e3480070000c2340405010004007000a704814040010780f70003b0300405010004d170000c01014340100040070000c010cf050010780070000c050011642a338007
  | 7, 0, 1 => 0x405010004550d800700004050dd040010d80070000c010140400137000700014040490782a0d80070000c104040400110c0070000c0101404001000db70000c0c004050100042070000c0101401c100040070000c010980041e10c0970000c0101409c011640070000c01006218100040070000c010290041e1640070000c0101808c10004007000da01014144100040070000c010140041e3640070000c010180406e004007
  | 7, 0, 2 => 0xc39c04050100040070000405010004e60d80070000c39404050100040070000c050103901e0a8007000e30ec0c010140400170003b030040508e0041e70000c01014238011400070000c05010004e20a80070007103004050340040070000c0101438410004007000c003004060100040070000c050640041e164007000e001014040010780070000c0109105025040007000a903004050100041e70000c37c1437810004007
  | 7, 0, 3 => 0x4605414040013080070000405010004c20d80070000c05027040010a80070000c0101416c100040070000c01014040013b0007000eb03004050100780070000c0a4100041e0a80070000c010ea050100040070000405010004e90d8007000000541404001078206000650ec0c010140785970000402014040010b80070000c2b414040013180d70000c01014168100040070000c01014040013a00070000c358100041e0a86b7
  | 7, 0, 4 => 0xc010141dc011980070000c0c0040a4100040070000c3d404060100040070000c010060d4100780070000c0102c040010b80070000c01014040013d00070000c01014040013cc0070000c010f2040010780070000c3c404060100040070000c01014040f00780070000c3bc0406010004007000043b806040010780070000c010510400110c0070000c01014040013b40070000c0c004358100046b70000c1c00405001000097
  | 7, 0, 5 => 0xc0c0040045910c0070000c010180401d0040070000c010180401b004007000650ec0c050100782a70000c1bc04050100045370000c0c014190100040070000c050100782a0002f70000c01014004ce0000970003b03070010140400170000c01014040011d40070000c3e0040501000400700004020140041e0000970003b03004050010783e70000c0041e164430a80070000c01014004f70000970000c010143d810004007
  | 7, 0, 6 => 0x3b0300405010004ce700004050540401e0d80070000c010fc050100780070000c01018040010006b70003b01008050100041e70000c0c004060010000970000c0100b21810004007000650ec0c0c0040501070000c01014260010b80970000001018040010d80060000c0101404001078fb70000c01096218100040070000c0102c0041e000097000a701014238010780f7000653e83b030040501070000c01014004f9164007
  | 7, 0, 7 => 0xc01014040010010170000c1841402c100040070000c0100110c000242d70003b030040b0100041e70000c0100806c010780070000c0102c040011400070000c01014004c70000970005e1940c010140780070000c011000041e3fc0070000c0101404001000fe70000406414040013180070000c050320041e0a80070000c050fd040010a800700004050100049e0d8007000a701014040011980f7000fa0300405010004007
  | 7, 0, 8 => 0xa701014094100040f70000c10404050010000970000c0109606c010b80070000405106040010d80070000c01014004000243970000405001198590d80070006101014040010d80070000c05010004f90a80070000c0c010004430a80070000c0c00405032004007001050300405010078007030044100602c100040080000c010100041e40c0070000c010140041e4080070000c050690041e0a80070003b0303001018040017
  | 7, 0, 9 => 0xc0101442c100040070000c3bc100041e1880070000c01014040010010a70000c010910401e10c0070000c01014040014240070000c01014004000b42870003b030040400110c2d70000c3bc0b0041e1640070000c010140041e1f80970000441014040010d80070003b0300405010004c770000c0c004050690040070000c42014040010780d70000c0101441c100040070000c010010c443000097000680300406010004007
  | 7, 0, 10 => 0x14040011982a0d80070000c010140051200009700071050160041e0a80070011103004050100040070000c0c004440100040070000c010100050f10c0070000c01014004310002870003b03004040010c44370003b03041010140400170000c050010b8590a80070000c010060ac010780070000c010140047d1640070310e01014018100040080000c01014040010790d70000c01014040014302d70000405025004590d8007
  | 7, 0, 11 => 0xc010100051810c007001170300406010004007000710c004050160040070000c010140401e0011670000c0101404001454007000a70102c040010780f70000c01003040010002d70000c01014094100045370000c010180400110c0070003803004050010002d70000c0c004450100040070000c44c14190100040070100602c100041e0000f80000c01014144010000970000c2b414040011980d70002429c04050100041e7
  | 7, 0, 12 => 0xc3bc3002c100040070000c010140041e0002870000c01014474100040070003b03004050510400170000c2b414094100040d70000c010100045010c0070000c47004050010780070000c050100047d0a80070000c01003040010c40070000c0c0040400146c0070003803004050010c40070003b030042581b0041e70011a010140400107800700014094100042a0d80070000c02c10004310000d70000c4640405010004007
  | 7, 0, 13 => 0x12603004050100040070000c01014005251640070000c010140401e4900070003b030140041e1642a70000c010140409748c0070000c0101400400025227000a7010140400103c3970000c010770041e10c00700004050100041e2c40070000c051210041e4800070000c01014040010011f70000c01113050100040070000c010100051e10c00700046054140400107820700004050100041e0d8207000040500135436000097
  | 7, 0, 14 => 0x68010060ac010780070000c05073040010780070012903004050100040070005e03004051280041e7030040180b040010002d8000301e004050100040070003b03030010140045970000c01091050100b80070012701014040010b80070000c01033040010002d70000c01003040010780070000003004050100045360000c37c040400110c007000fa0ec0c010140045970000c01018040010003d700014040010a8ce0d8007
  | 7, 0, 15 => 0x40a4100041e0d8007030040180b040010c40080000c050100052f0a80070000c010140052e1640070000c0112d050100040070000c01033040010c40070000c050100042a4b00070000c0c0140042a0000970000c01018040160040070000c01014040014ac0070000c010890941000400700004050030580107800700004064140400119800700004358100041e0d86b70005e0ec0c010140046670000c010140052a164007
  | 7, 1, 0 => 0x4605414040010c40070000c010140041e4d000700004064140941000400700014190100041e0d80070000c010910501e0000970005e0ec0c010140940170003b03004050010242d70000c4cc1404001078007000fa0ec0c050100042a70000c05132040010780d7000a7010100041e10c0f70000c4c4040400110c0070004605414040010002d70000405027040010d80070004605429040010780070003b0300405010005307
  | 7, 1, 1 => 0xc050100052e0a80070000c4e80405010004007000650ec04050100783670000c01014040014e4007030040180b040011d00080000c010140d4101980070000c01033040010780070003b03004050010c40970000c01014040010013870000c010100041e4dc007000040041e164430d80070000c01014040014d80070000c050100052a0a80070003b03030050100042a70000c010100044348c0070003b0313501014040017
  | 7, 1, 2 => 0xc050101242a0002d70000405010004740d80070005e3e80c010140040070000c010141dc010b80070000c0100b004311640070000c01014060010000970007101003058010780070000003004050010f40960000c010330c8010780070013c0ec0c010140400170003b03004244140401e70000c4ec04050100040070005e030140041e0a80070000c01010004430005d70000c01014040013082070000c1bc0406010004007
  | 7, 1, 3 => 0xc01014040015080070000c2b4100041e10c0d70000c05010124310a80070000c010141241e1640070003b0300405001078097000100041e10c2a0d800700004050320041e0d80070000c010140045000009700004050fd040010d80070000c01014041410040070000c010100054010c0070003b0313f010140401e70005e03030010140040070000c050101253e0a80070000c010100041e4f46b70000c0101000431188007
  | 7, 1, 4 => 0x3b03004050100045070000c01014040015100070000c0c004050100044070000c01014004c61640070000c0101404001000b970000c37c04050920040070000c01029040013080070000c02c10004310a80070000c01014004590003d700004050100041e0f00070006503004050101980070003001010004430d80070000c010140414300400700004050690041e0d80070003b030040501804001700068010060041e164007
  | 7, 1, 5 => 0xc050100042a5280070000c130040400110c0070003b03004050770041e70006503004050250400070000c01014040015243d70000c0114805010004007000043584f040010786b70000c13004038100040070000c010140d06e0040070000c05147040010a80070000c010140052f0002870000c37c04050010000970000c048140041e1640070000c0101404001518007000a701014040010b80f70000c0101404001514007
  | 7, 1, 6 => 0xa7010140041e03c097000680c004018100040070000c4c404050010000970000c05010004c60a80070000c01014534100040070000c01014040013980070000c050100042a0003d70003b030df010140400170000c010140414c0780070000c0c00405010124007000040504f040010002d70003b030040514b0401e70000c1bc300506e00400700004050010b8590d800700068018100041e0a80070000003004040010dc006
  | 7, 1, 7 => 0xc01014150100002d70004b010140400107800700004064100041e10c0070000c010140041e5400070000c01014005230000970005e0ec0c01001078437000ef02c100041e0d80070000c0101453c100780070000c01014040013a40070000c01018094100040070000c01014040015380070001413c6404001078007000040504f040010c40070000c010860400110c0070000c010140ac011980070000c0105b04001078007
  | 7, 1, 8 => 0xc01014558100040070000c01014040015540070000c010100041e2a80070000c01014150100c400700004050100041e5500070000c0101454c100040070000c01014004001740970000c2b414040010b80d70000c01014004593440070003b03131010140400170015203004060100040070000c0115104001078007000a701014040011400f700014040010b82a0d800700004050100047d0d80070000c0c01205010004007
  | 7, 1, 9 => 0x140041e0a8360000970000c01014040015700070003b03004050100045d70000c010350401e10c0070000c010140d01b0040070000c0115b050100780070000c01014005400000970000c010140055a0000970000c01014040015640070003b010140041e1643670000c01010004d510c0070000c01014041580780070000c0100b0d010004007000040504f040010780070015703004050100040070003b0300405010005237
  | 7, 1, 10 => 0x3b03004050100054070016303004050100040070003b03004050100055a70000c010140400100162700004050100052f0d80070000c01014041610780070003001014004360000970000c01014040012780070000c5800405010004007000040504f1a4010780070000c01014040010000a70000c05010004d10a80070015f050100041e5780070000c2b4140041e0340970000003004060100040060015d0ec0c01014040017
  | 7, 1, 11 => 0xc0107a0601000400700004050100052a0d80070000c13004050010000970000c37c04050100045370000406414040010b80070003b0c004050100043670005e0ec0c010140042e70000c010180400100009700167050100041e5980070000c1040406010004007000fa0ec04050100043670000c0c014378100040070000c01018040920040070000c01010004430016570000c59014040010780070003b050100041e0a8367
  | 7, 1, 12 => 0x5e010140041e0d80070000c010145bc1000400700004050100052e0d80070000c01014040010802d70000c01029040010782070000c0508e0041e0a80070000c0116e0041e0000970000c050105b41e0a80070016c01014040010780070013c1783b030040500170000c0116b050100040070000c01104050100040070000c01014040015a800700065030040401e10c0070000c0116906010004007000040504f040015a0007
  | 7, 1, 13 => 0xc01014041750780070000c010140d4100b80070000c5d004050100040070000c01014040015cc00700004064140041e0000970000405172040010d80070000405414144100040070000c01014040010c42070000c0c0040508e0040070003b0304c010140400170000c01014218010000970000c5c414040010780070000c01170040010780070000c12c04050100040070000c1c00405001164007000000100806c01078006
  | 7, 1, 14 => 0x402c10004310d80070000c01029040010002d70000c0102c0041e1640070003b01019050100041e700000010060ac010780060000c1c014040010a80070000c010100057710c0070000c050010783e0a80070000c0102b0041e10c0070000c010d6040011ac2d70000c4c415050100040070003b03004050860400170000c01014004593380070000c01018040010005670000c010140057600009700004020140041e164007
  | 7, 1, 15 => 0xc01033040013180070000c01018040010dc00700008050100041e0a80070000c05064040010002d70000c01029040010c40070000c050105e81e0a80070017901014040010780f70006f0506e0041e0d80070000c0c004050010f80070000c5e004050100040070000c35864040010786b70000c010d6040010c46b70000c0c004060011640070000c010140400107820700068010100041e1280070000c010d00400110c007
  | 7, 2, 0 => 0xc0b0100041e0a80070000c01014040e40780070000c0c17e05010004007000650ec0c010140402d70003001008050100040070017d01014040010780070003b0317c010140400170000c05064040010c40070000c3bd0402c100040070003b0300405010004d570000c01001164430002d70006503004050100b80070000c01014004c716400700004020140400132c0070000c01014040015ec00700004050101241e0d8007
  | 7, 2, 1 => 0x65030040501e0000970000c011810400110c0070004603004060100040070000c01014260016000970000c0c0040b0100040070000c0102904001078007000650ec0c0101404031700012050100041e0d80070000c0c018040010a80070000c010010c45910c0070000405010004c60d80070000c01001198430000970000c10404050011640070000c010145fc100040070000405010004360003d70003b03004050350401e7
  | 7, 2, 2 => 0xc01014144011640070000c10414040010a80070000c010141a4010002d70000c010140ac010b80070000c050980041e0a80970000c2ec04050100040070000c05064040010780070000c010d61a4010786b70000c01014004660002870003b03004040011984370000c0102500443000097000040504f040014b80070000c0400110c2a0002d70000c010140c8010002d70000c01010004ec10c0070000c05010004c70a8007
  | 7, 2, 3 => 0xc01003040011980070000c010100058010c0070003803004050011980070000c050641a4010780070000c010141a4010c40070000c01014094010002870003b03004094100044370000c0c004050980040970000c010180041e0000970006801006040011540070000c010140401e0002f7030410101402c100040080000c040010c4430a80070000c010140c8010c40070003b03004051820400170000c0c0040501025c007
  | 7, 2, 4 => 0x7101014058010c40070000c01014040013e40070003b6140c010140041e70000c05010005840a80070000c0c0042581b004007000fa030040400110c0070000c0100309410004007030040500b144100040080000c01014040010018370007101014058010002d7000ad06414040010780d70000c05051040010a80070003b03004060100041e70000c2581b0041e0a80070000c01014005770000970000405010004d10d8007
  | 7, 2, 5 => 0xc0111004001078007000040508e0041e0d80070000c3bc0b040010c40070000c01014041890780070000c0c014004590a80070000c01033040011980070000c620100041e61c0070000c61804050100040070000c01096050270040070000c01169218100040070000c37c04060100040070003b0300433c140041e70000c01003058010780070000c3bc0b040010002d70003b03004050100057770003b030040502b0041e7
  | 7, 2, 6 => 0xc01033094100040070000c010140400163c0070000c01014604010000970000c010140418e0780070000c010910501e1640070000c1bc0416c100040070004605414040011980070000421c14040010780070003b03004050011642d70000c010340400110c0070000c011140400107800700004050100041e6340f700004050100041e6300070000c010100044362c0070000c0101408c100040070000c6281404001078007
  | 7, 2, 7 => 0x4050010783e0d80070000c010140400164c0070000c010030400131c0070003b03004060100040070000c2b404050100043d70004b1bc04050100040070003b03004050010c45970000c010140041e6480070000c010180400148c0070000c0102c040016440070003b03004050011980970000c010100041e46c0070000c050010a8000242d7030040180b094100040080000c050100041e6400070000442014040010780f7
  | 7, 2, 8 => 0xc244140401e0a80070003b03004050250040970000c01014660100040070003b03014040010a82d70003b3ac0c010140401e70000c0506e0041e65c0070000c658100041e0a80070000c01014060011640070003b0300405181040017000461c015050100040070000c1840402c100040070000c050100042a0019570007001014040010d80070000c050010c42a0000970004605414094100040070000c0119405010004007
  | 7, 2, 9 => 0x40b0100041e0d80070000c01014674100040070000c010d6040014b86b70000c010011652f10c0070000405010004ce0d80070000c0c004244140400070003b03014040010c42a70007801014040010780070000c05010124660a80070019c01006040010780070000c01014004501640070000c010140400166c0070000c01014005800000970000c010100041e6680070000c01001078430002870000c0103304001664007
  | 7, 2, 10 => 0xc05064040014b80070000c37c04050011640070000c01014040014b00070000c0101404001001a270000c01014684010780070000c05025040490a80070000c010140040d0242d70003001018040010d800700038030040041e10c0070005e03004050010002d70000c010140401e680007000fa03004050010000970000c0119f050010780070003b03004050100058070000c01014678100040070000c05018040010a8007
  | 7, 2, 11 => 0xc050770041e0a800700004051a5040010780f70000c13014040010000d70000c010010b84300009700012050100041e0000f70000c2dc04050100040070000c0105b09410004007000fa0ec0c01014040017000040400110c360002d70000405010004c70d80070003b030043f0140401e70000c01014040014940070000c0101000443001a470005e03004050010c40070000c010140400168c0070000c05010004500a8007
  | 7, 2, 12 => 0x4b0101409410004007000040504f040011980070000c01014040016a000700004040010c4430d80070000c010140d001000097000a7010140041e1640f70000c01014005090000970000c4c404050011640070004d03004050100040070004101014040010d80070000c0c00469c100040070000c01014040016980070000c050101242a33800700071010141441000400700004050980041e0d80970005e1943b030040501e7
  | 7, 2, 13 => 0xc01014040494f80070000c01014040490002d700019050100041e0000d7001ad031ac050100041e70000c6ac04050100040070000c6a80b040010780070000c04814040010780f70000c1bc141b8010002d70000c010140042e0002870003b03004040010b84370000c010140045948c007030042c014018100780080000c0c004050770040070000c010140400103c3d70000c37c14040010a80070000c010146a410004007
  | 7, 2, 14 => 0xc4c414040010a80070000c010141a4014b80070000c6c004050100040070000c1bc141b8010c4007000042581b0041e0d80070006801006040010002d70000c01010005af10c0070000c01014004590005d70000c010cd00c100780070000c01014040016b80070000c01014150101980070000c0c01404001294007000040504f094100040070000003004168100040060003b03004050340400170000c010145c810004007
  | 7, 2, 15 => 0xc050100042a48c0070003b030040041e10c097001b405414040010780070000c01003040010b80070003803004050010b80070006801006040010c40070000c01014040010784070000c011b304001078007030046c81402c100040080000c01014040490c40070000c01014038100040070000c01014004596c400700046054100041e10c007000000300416c10004006000a7050100041e0a80f70000405051040010d8007
  | 7, 3, 0 => 0x4040013e4430d80070000c01014040016e00070000c010146dc010780070000c2b4140041e1640d70000c01014040016d8007000140041e1642a0d80070000c010100054210c0070000c0101400540164007000a70c004050100040f700015050100041e03c0d70000012c0405010004006001b503004358100041e70000c010140055a1640070000c04814040010002d70000c06414040010780d70000c01014040015245d7
  | 7, 3, 1 => 0xc6f004050100040070000c010030041e000097000a703004060100040070000405010004360012270006801006040011d00070000c3bc0b040014a80070000c0101404001001bb70000c011ba050100040070003b03004050010782870000413c100041e0006b70000c010100054510c0070003b0311c010140041e70003001014004590d80070000c050100042a0005d70000c04814040010c40070000c6e41404001078007
  | 7, 3, 2 => 0xc04814040010780070000c01033040010b80070000c13004050011640070003b4980c010140400170000c0101400400025a470000c0c004050100045370000c010100045510c0070000c6f814040010780070000c010dd0400110c0070000c01018040011640070000c010140041e6f40070000c01014040010003d70000c05010005400a80070000c050100055a0a80070003b03004050011652f70000c04049078430a8007
  | 7, 3, 3 => 0xc01010004c210c0070000c01014040017080070000c3c404050100043d700004050160041e70400700004050010c4360000970000c011c0050100040070000c0c0ad050100040d7030042440602c10078008000000306102c1000400600030050100042a0d80070000c010140c8013180070003b0300400c100041e7000380ec0c010140041e70003b03004051bf040017030040180b040010b800800004050010d8000242d7
  | 7, 3, 4 => 0x3b03004050010b80970000c010330041e00009700004064140041e1640070000c01014040010345d700004244140401e0d80070003b01014040010d82d70000c0101471c010780070000c71814040010780070000c01014040011982070000c01014040017140070000405006144100040070003b0300405010005a470004605414040010b80070000c01014218011640070000c0101404001001c4700004051c304001078007
  | 7, 3, 5 => 0xc0c004050010f40970000c01014040013440070000405018040010d80070000c01001568430000970000c05086040010a80070003b030040cc100041e70000c01014238010002d700046054140041e0000970000c01014094100042070000413c100041e10c0070003b01014040010c43670000c01014724010780070000c01014720100040070000c13014040010a8007030040180b0041e0000980000c050100041e2b0007
  | 7, 3, 6 => 0x5e0ec0c0c00405001700004050013e436000097000040b0100041e0000f70003b11815050100041e70000c010100049e10c0070000405010004500d80070000c01014040012f80070000c010540401e10c0070005e3e83b030040500170000c01029040011980070000c01014238010c40070000c050101242e0a800700019050100041e0a80070000c01014041ca0040070005e0ec0c050010782a70000c010d6040011986b7
  | 7, 3, 7 => 0xc050490782a0000970000c011060400110c0070000c010011985910c0070000c05010004d50a80070000c184040400110c0070000c01029094100040070000404814040010780f700046054141dc0107800700004050100041e72c0070000c010140401e00063700004050770041e0d80070000c05064040011980070000c010d6094100046b70003b03004040015684370000c0100b040011f4007000300101905010004007
  | 7, 3, 8 => 0x4101014040010000f700065030040501e1640070000c05064094100040070000c0101409c160040070000c011040400110c0070000c01014004550000970000c73804050100040070000c0101404001734007000df01014040010d80070000c050350401e0a80070000c62010004310a8007000e30300405010004007000650ec0c010140406670003b01014040013e43670000405010005cc0d80070000c010140416d078007
  | 7, 3, 9 => 0x3b03004050dd0400170000c01014004c20000970000c04001198430a80070000c010140c8011980070000406414040010780d7000040504f040010b8007000650ec0c010140941070003b03014040490782a7000000100305801078006001d101014040010780070000c0c004040010dc0070000c0101400459001d070000402014040010002d70000c010250045910c0070000c0c004050350400070000c010100041e73c007
  | 7, 3, 10 => 0xc6d014040010780d70000c01014150100b80070000c0102c040010c40070000c011d40400107800700065030140401e0a80070000c1c004050100040070000405010005230d80070000c74c0b040010780070000c010141a4011980070000c010180041e1640070000c05010005d20a80070000c0102c040010002d70000c01015060100040070000402014040010c40070003b03004050100045570013101014040010d8007
  | 7, 3, 11 => 0x402014040010780070006503030010140400070000c010100041e10c2070000c01001354430000970000c01014005771640070000c01014040013dc0070000405010004360005d70000c2dc1205010004007000040504f0041e000097000653e80c010140400070000c0100b040014a80070003b0300405010004c270000c09410004430a80070000c75804050100040070000c75404050100040070000c190100041e0006b7
  | 7, 3, 12 => 0xc0102c040010780070000c0400110c2a3380070000405010005400d80070003b0101413c100041e700004018100041e001d87001570ec0c0101404001700071010140580119800700004050100055a0d80070000c0c004050900040070000c010140400175c0070000c060100041e0a80070000003004060010000960000c37c0416c100040070000c01014260010242d70000c010141dc013080070000c2b433040010780d7
  | 7, 3, 13 => 0xc0109606c010002d70000c18404050010000970000405010005dc0d8007000000ec0c010180400160000c3bc0b040011980070000c05010005770a80070000c0502b0041e0a80070003b0300456c140401e70000c02c100041e76c0070000c4c4041681000400700004050100041e769d97000ad050100041e0d80d70000c010140049e00009701014018100041e03c0d8000df12c04050100040070000c01014260010c4097
  | 7, 3, 14 => 0x4c01014040010d80070000c190100041e10c0070000c10404050100040070000c3bc0b094100040070000c01014604011640070000c0109606c010c40070000c01104050010000970000c20404050100040070003b03004050100049e70000c01014008100040070000c010270400110c0070000c0c0040502b0040070000c01014040017740070000c01014040970780070003b03004050540401e70000421c1409410004007
  | 7, 3, 15 => 0x414814058010780070000c050010c4590a80070003b03004410140400170000c01014040010b8207000650ec0c010100784370000c050011982a0000970000c010d6040011ad2270000c2fc04050100040070000406433040010780070000c01018040015240070003b03004051060400170000c0107a050100040070003b03004050011985970003b03061010140400170000c050011642a0002d70000c01014041de078007
  | 7, 4, 0 => 0x1e401014040010780070000c01014005801640070000c011e3040010780070000c01014144100040070000c05181040010a80070000402014040011f40070000c0101404001079e270005e0ec04050010783670003b03004050250045970000c01014041e10780070000c01014040014480070000c010d6060100040070000405086040010d80070000c010100041e781df70000c01014004000a1d070003b030045ac14040017
  | 7, 4, 1 => 0x405010004d50d8007000fa03004050011640070000c01010004f910c0070000c010690041e10c007001e703004798100041e70000c010d6040010b86b70000004814040010780f60000c010140041e0800970000c01014040010005670000c011e5040010780070000c010320041e10c00700071010140580131c0070000c010fd0400110c0070000c0109f050100780070003b03014040011982a70000c050250042a000097
  | 7, 4, 2 => 0x40501000436001ea70000c01014040010dc0070000c05064040010b80070000405001078367a40070000c01091050100002d70005e03004050011980070003b03004050013540970000c7a004050011640070000c05010005800a800700004050350401e0d80070000c050010a8ce0000970000c010140407f0040070000c01014114100040070003b03014094100042a70000c02c100041e0007e70000c01029040010b8007
  | 7, 4, 3 => 0x71010160041e10c0070000c010290041e0000970000c010cd050100780070000c01091050107c00070003b03014040010a8ce70000c011ef040010780070000405010005ee0d80070000c010141dc010782070000c01091050100c40070000c010010b85910c0070000c011ed050100040070000c010d60041e1ac097000047b014040010780070000c01018040010000d70000006414040010780d60000c010147ac10004007
  | 7, 4, 4 => 0x5e03004050010780970000c0c0040508a0040070000c01014260100045d70000c0c014040010a80070000c4d40405010004007001f301006040010780070000c01014018670040070000c2b414040012780d70000c0101b0041e7c80070000c010140d0011640070000c010147c4100040070005e03004050250040070000c0101409c010000970000404001198430d8007000fa03014040010a8007000650ec0c010140402e7
  | 7, 4, 5 => 0xc01091050101d00070000409410004430d8007000047f014040010780070003b030040a4100041e70000c01014040017ec0070000c01014005fa0000970000c01014040017e40070000c0109606c011f40070000c011f80501007800700065010140401e0d80070000c01014040017dc0070011710404050100040070000405010005f60d80070000405010005f50d80070000c01014040017d00070000c050640041e000097
  | 7, 4, 6 => 0xc4fc04050100780070000c010140400143c0070000c010141a4010b80070000c010141dc010002d70003b03014190100041e70000c010291dc010780070000c05034040010a80070000c0101404049198007000650ec0c010140780970000c1bc141b8011980070000c040010b8430a80070000c010140c8010b80070013c03004050100040070000c010100047d10c0070000c0cc100041e0000d70003b0300405027040017
  | 7, 4, 7 => 0xc04814040011980070000c01014094101240070000c010140041e0808f70000c01014040014600070000c0041e10c2a0000970000c010147fc100040070000c01014060100040070000c010141dc010c40070011701014144100040070003b030040041e1644370000c01014040017f80070000c048142380107800700004060100041e0d80070000c01014214100040070000c010140401e001fd7000680100604001198007
  | 7, 4, 8 => 0xa7010140400103c2d70000c010030041e1640070007101014058010b80070000c01014040014780070000c010100052f10c0070004101014040160040070000c011a7040010780070000c01014004f90000970000c0c004004430000970000c01014804010780070003b030040501000474700015050100041e0002070000c01014040018000070000405010005770d8007000680100609410004007000040502b0041e0d8007
  | 7, 4, 9 => 0xc3bc0b040010b8007000a701014040010c40f70000c05414040010782070000c0101400459001a470000c0101480c10004007000fa0ec0c010100044370000c28804050100040070000c01014040493380070000c61804050010000970000c01014040010f40970000c01202040010c40070000c04814094100040070000c050010782a0002870003b030100041e10c2a70003b03004050320041e70003b03004050fd040017
  | 7, 4, 10 => 0x40500119836000097000040201406c010780070000c01206050100040070000c010100041e8140070007103004060100040070000c01014042040780070000c37c04050100040070000c010100052a10c007000040200b040010780070003b0300405010004f970000405001164360002d70000c0c004050010002870003b03030010100044370000c01014040017300070000c050011652f0a80070003b03004050690041e7
  | 7, 4, 11 => 0x3b03004050010b85970000c3bc0b0041e0000970000c010330041e1640070000c0482c040010780070000405181040010d80070000c01018040010a80070000c01001078438240070000c010140ac011540070000c01014040018200070000c010140400107a0770005e030040041e10c0070000c00c100041e0a800700004050010c4590d800700038030140041e0a8007000a6030ad050100041e70000c010100052e10c007
  | 7, 4, 12 => 0xc010140400148c0070000c050010b82a0000970000c2b414040010342d70000c010140047d0000970000c01014040010809370003b01014040011983670000405025004360000970000c6c0040400110c0070000c8280b040010780070003b1c404050160041e700014040010a8360002d70000c011a5040010786b70000c011b2050100040070000c050100042a001a470000c0c00400c10004007000380303001014004007
  | 7, 4, 13 => 0xc13804050100040070003b01014094100043670015d03004050100040070000c01014040010005d70000c010100041e8340070000c01132040010786b70000c010015685910c0070000c2b414040010c40d70000c01052050250040070003b030ef02c100041e70000c010140041e83009700014040010c42a0d800700046054140041e16400700004050060ac010780070000c0120b040010780070000c01018040010d8007
  | 7, 4, 14 => 0xc010101241e10c0070000c010100043134800700004050013e4590d80070000c01014848010780070000c05010006110a80070000c01014040010785370000c1bc6e0041e10c0070000c01014840100780070000c01014040016c40070000405010005800d80070003b03014040010b82a70000c0cc100041e0a80070000483c06040010780070003b03004050100047d70000c01014238011980070000c0120e04001078007
  | 7, 4, 15 => 0xc01010004c610c0070005e03004050010b80070000c05049078590a80070003b030140041e0a80970000c01010004430003d70000c8580405010004007000fa01014040010d80070000c04001568430a800700004052150041e8500070000c011100400148c0070017905414040010780070000c010b005010078007030300100602c100040080000c010140400184c0070000c0c0040cc100040070000c0105206c01078007
  | 7, 5, 0 => 0x3b03004050100052f70000c01014005a60000970000c01104060100040070000c010140052a0000970003b030300101400409700014040013e42a0d80070000c050100041e85c0070000406414040010002d70013c1780c010140040070005e0ec0c010140042d70000c0101400455164007000fa0ec0c010140040970000c048100041e10c007000460c015050100040070000c18404060100040070000c2b4140c8010780d7
  | 7, 5, 1 => 0x405034040010d80070000c0102c238010780070000402014040011980070000c01014004c21640070000c01006060100040070000c050100041e8740d70000c01014040018700070000c0121b040010780070000c010140052e0000970015210404050100040070021a01006040010780070000c01014040018640070000406414040010c400700004040010b8430d80070005e0ec0c0101400431700004018100041e860007
  | 7, 5, 2 => 0x3b03004050100052e70000c0c014040490a80070000c050010782a8800070000c01014218100040070000c0102c040011980070000c010140d4100002d70000c01014040010005370000c0121f218100040070000c010140401e8780070000c05010004550a80070000c050dd040010a80070003b03004050100052a70000c0116e040010780070000c010140041e0f40970000c010890400107800700046050100041e2ac007
  | 7, 5, 3 => 0x4064140c8010780070000c05010004c20a80070006801006040010b80070000c01003040012080070000c050100041e8880070000c2b404060100040070000c010140d4100c40070000c01010004d110c0070000c010100041e8840070000c01014040490b8007000040641404001078007000040504f0041e1640070005e0ec0c010140041e7000040201409410004007000040041e10c360000970000c1bc141b8010b8007
  | 7, 5, 4 => 0xc04814040010b80070000c01227040010780070004b0c004050100040070000405010004368980070000c010142600119809700225010100041e8900070000405001078360002870003b010100041e10c3670006801091018100780070000405010006230d80070000003004060011640060000c0100b004310000970000c0102c094100040070000405414040010782070000c0c00416c100040070000406414040012b8007
  | 7, 5, 5 => 0xc0108e0041e10c0070000c184040500116400700004050af040010780070003b0300402c1000431700068010060041e0000970000c010100041e0dc0070000c8a404050100040070000c01188040010c40070001413c100041e0a80070006503004050100002d70000c5f0040501000400700004050011652f0d80070000c010141241e0000970000c01018260100040070000c01014040010022870000c010140049e164007
  | 7, 5, 6 => 0xc01014040018b00070000c01014040017b80070003b03004050101241e70022b03004050100041e70000c0101802c100040070000c01014004c60000970000003018040010a80060000400c100041e0d80070000c01096060100040070000c010140422a0040070000c01014004000f409700038010140041e0d80070003b0306f0506e0041e7000300101413c100040070006503004050100c40070000c0101404001001ea7
  | 7, 5, 7 => 0x4050010b83600009700004051c30041e0000970003b03004050100043d70000c0c004050540400070000c010148bc10004007000040501000436001a470000c0122e040010780070000c050100049e0a80070000c010140400100165700004050100041e8b40070003b1a004018100041e70000c01104050011640070000c050540401e0a80070000c0109606c0119800700004018100ac010780070000c048140041e000097
  | 7, 5, 8 => 0xc010010783e10c0070000c05106040010a80070000c010148c8100040070000c01014042310040070000c05001198590a80070003b03012050100041e70000c18414040010a80070000c01014040017d80070000c04814040011400070000c010140ac010002d70000c01014040017d40070000c01014005c50000970000c8c004050100040070000c37c6f0506e0040070003b0300405010004c670000c0101460810004007
  | 7, 5, 9 => 0xc01014040018f00070000c01014040018ec0070013a01014040010d80070000c01018040010000f70003b01014040010b8367000040cc100041e0d80070000c010148e8100045d70000c41014040010a80070000c010140ac010c40070000c010148e4100041e70000c010100063810c0070000c01014040018dc0070003b03004050100063670000c1c0040400110c007000048d4100041e8d00070000c0101404001002337
  | 7, 5, 10 => 0xc01014238010b80070000c0101490c100040070000404001568430d80070018503004050010780070000c050100041e90a4170000427c08050100780070000c01057060100040070000c01010004433380070000c010140041e1642070000c01014004d1000097002408fc04050100041e700004020100041e10c00700015050100041e8f8007000042580806c010780070000c01014040018f40070000c05025004590a8007
  | 7, 5, 11 => 0x3b010140041e0d80970000c0c244050100040070000c050105d41e0a8007000000300403810004006
  | 8, 0, 0 => 0x30040500119800025c00030ad01014040010c40080000c01014018100047400200003004050250041e164008000000300405001164000b5c000307001015050100040080000c0101505025040010020001a004050100041e0d80080000c01014040010780091a0000300441014040010780080000c2b40405010004000b600003014040019141e0a80080000c01014418100041e00200003004050100041e7680080000c01015050100046600200003004040010785910c008
  | 8, 0, 1 => 0xc050100041e0a96600200029c0c01014040010b80080000c0101402c10004000b600045c04050100041e0d80080000c05025040010782a0020000003b030040501000466700000030040502500400025c000000c050100042a0002d70000c0109605010004000b60000101404001078430d80080000c01014260100043100200003004050100041e8900080000c0101413c100041e0020000000c01014604100040070000c0101426010004000b60000000c0101400431164007
  | 8, 0, 2 => 0xc0116905001078590020000300435814040011980080000c01014040010000f0b60001a00405006040010780080000c010140400107a1d00200029c0c010140041e000098001520303001014040010020000003b03004050250400170000c0101402c100043100200003004050100042e1640080000c0c00405025040010020000000c05010004310a8007000680300405010004550020000300425814040010c40080000c2b404050320041e00200003004050013541e000098
  | 8, 0, 3 => 0x3004040010b843001c0003014040010782a0000980000c01014040010780008200003004054100041e10c0080000c010d605025040010020000ec0c01014040010785980000c0101404001079c10020000300405010004310000f8000040501005801078360020000eca703004050100041e80004601015050100041e00200003004050100041e91c0080000c01014094100054900200029c0c01014040011400080000c01014005490783e002000000fa0300405010004007
  | 8, 0, 4 => 0xc010143f4100041e0020000300405010004660000d80000c01014040490782a0020000303001169050100040080000c010140406e004000b600003004050100041e0024980006f0101404001078360020000303001014040010000980000c05121040010782a00200003004050100041e9200080000c0c04101014040010020000000c010140d0100040070000c01014400100041e00200003004050100041e9080080000c5a414040010782a002000030300101404092004008
  | 8, 0, 5 => 0xc3bc0405010004000b60000101401810058010780080019c03004050100041e0020000000c010140041e0002870005e03004050100041e0020000003b03004040010784370000c01096050100047d0020000300405025040010000d80000c01014040013e41e00200003030010100041e10c0080000c01014798100041e00200003004050100041e9280080000c010d604001078001ae00003004050100041e7c80080000c010140406e004310020000000c0100107843000097
  | 8, 0, 6 => 0x1014040010d8000b5c0003004358100041e10c0080000c0101505001078000260000000c0101404001001a470000c010140401b004000b60000324b01014040010780080000c0101000549078430020000ec0c8fc04050100041e8000000300400c100041e001c000003803004050010780070000c3bc0405010004310020001180c010140041e164008000650ec0c010140401e00200003004050100041e7800080000c01015050100042e0020000000c01014004594bc007
  | 8, 0, 7 => 0x460303001014040010020000300405010004310006b80003b03004054140400107a000030f501014040010780080000c0101404001078009320006b43b03004050100041e80000001014040010c436001c00030f101014040010780080000c0121f05025040010020005e40c01014040010780080004603014040010782a0020000300405010004001ac2d80000003004050010b800025c0003188050100041e0a80080000c010140401b0043100200001014094100041e0d8008
  | 8, 0, 8 => 0xec0c010140041e025c000300404001078430000d80000c0c00405018040010020000300405010004660a80080000c01244050100041e0020000000c010100055a10c00700068030040501000431002000030040502c040010780080000c0c0040500107800026000000460541404001078007000680300405010004000b60001c40c01014040011980080000c0100602c100041e0020009000c0101404001078008000000ec0c01014040010b9c000000c0103304001078007
  | 8, 0, 9 => 0xc01014040010799700200001169050100041e0d80080000c010140400107a0c0020000101404001078360000980003b03004050104a00107a0000300405025040010a80080000c010d6050100042e0020000300405010004430002d80003b03030010140400107a0000300405010004660d80080007103004050160041e0020000000405010004f90d8007000fa0ec0c010140400107a000030ad01014040013180080003b030046b0140400107a0001c40c0101409410004008
  | 8, 0, 10 => 0xc010140400107a4e0020000ec0c01014040015241e80000c6a804050100041e002000030042580b040010780080000c010d6050010780002600003004050100042a3380080000c37c3001014040010020000000c01014374100040070000c010140400107a4d0020000101404001078365780080000c01052050100041e0020000300405025040010d80080003b0300405001078590020000000c050101241e0a80070000c01014005490780002600003004050100043110c008
  | 8, 0, 11 => 0xc01014042520041e0020000300405064040010780080000c01014040010798d0020000ec0c0c004050100040080025103004050100041e00200003030010140400148c008000fa0ec0c01014040010020000300405010058010002d80000c01250050100041e0020000300493c14040010780080000c01014040010b8000360000ec0c010d6050100041e80000c01014040010780077e0000ec0c050100041e0a8008000710300405010004c7002000030042581406c01078008
  | 8, 0, 12 => 0x3004050100049e001c000300405006094100040080000c01254050100041e002000030040523a040010780080000003004050540401e001c000306f01014040010002d8000710300404001078430020000300405253040010780080000c3bc04050100052a0020000000003004060100040060000c0101404001078000f60000300405001078000340980000c01108050100041e0020000300405006040011980080000c010140401600431002000000040504f04001078007
  | 8, 0, 13 => 0xc050100041e0a92000200003004050980400119800800000030044101404001001c00030ad01014094100040080000c010100041e10c36002000030040181006c0107800800000030040510604001001c000000c010140046616400700000030610101404001001c0011804050100041e0d80080000c010100041e10c2a00200079c0c01014040010780080003b03004050100041e0360000306f01014040010c40080000c2b404050100046600200003004050100041e8f8008
  | 8, 0, 14 => 0x3014094100042a001c00030042581409410004008000a70300405001078590020001a00c01006040010780080007103004050100042e00200003004051a5040010780080025703004050100041e0020000300405025260100040080000c0101402c10004660020000000c05010004660a80070000c0109605010004660020009580c01014040010780080000c0101404001078d100200003004052550400107800800000030040502500459001c0003004018100041e0006b8
  | 8, 0, 15 => 0xc01006040010784300200029c0c050100041e0a80080000c01014040010b8360020000000c050100042a338007000710300405001078000260000300405010004660000f80000425808050100041e00200003004050100041e001d88000460300405010004c20020000300405132040010780080000c01014040010b82a0020000000c010140400107820700000030040500135400025c000300405010006450780080000c0101402c2504001002000030ef0100b04001078008
  | 8, 1, 0 => 0xc0c004050100045900200003004050100041e5980080000c010100041e10e2400200003070010140400107800800000030040502704001001c000000c01029040010780070003b1c40c010140400107a00029c0c0c004050100040080000c0541404001078000360000300405025040010000f80000c050100041e1642a0020000300405202040010780080000c0100b04001078001ae0000000c010d6040010786b70000c010140041e0a8000260009600c010140041e000098
  | 8, 1, 1 => 0xc0101404001000090b60000300405010968010780080003b03004050100041e0da000000650ec0c010140401e70000c9640405001078000260000900c010140400107800800000030040041e16443001c0003004050101b8011980080000c011d3050100041e0020005480c01014040010780080000003014190100041e001c000ec0c01014040010782a80000c2b40404001078430020006d40c01014040010780080000c010140041e0d8000260000ec04050100041e0d8008
  | 8, 1, 2 => 0x3004050690041e001c000300424414018100780080000c01014040010000f0e600003004050100041e76c00800004050100041e0d8007660000300402c100041e10c00800000030100041e10c2a001c000000c010140c8010780070000c01014018100042e00200003004258100041e10c0080000c34c04050100041e0020000000c010143f4100040070000c96c04050100041e0020000300405010004310000980000c0c004060100041e00200003004260100041e10c008
  | 8, 1, 3 => 0xc01014040010795e0020000300497014040010780080000c1bc040506e0041e002000030040501006c011980080000c3bc0405025040010020000300405121040010780080000c010150500107859002000030ad01014040010b80080000c01014018010780002600003014040010782a61c0080000c010140041e164000a20000304101014040010780080000c0101404001078d20020000000c01014040013e400700000030300101000443001c00030ef0101404001198008
  | 8, 1, 4 => 0xc01012050100041e00200003015050100041e0a800800000030ef02c100041e001c000300402014040010780080000c2b40405001078000260000300405098040010b80080000c0101404001198001ae0000300405051040010780080003b03004050060400107a0000000405010004660d8007001f303004050100041e0020000007101014058010780070000c010100041e10c0003e00003004400100041e10c0080000003004050010b859001c001180c0101404001078208
  | 8, 1, 5 => 0xec0c010140041e165c000300497c14040010780080000c01014978100041e00200003030010140041e1640080000c0101426001078000260001180c01014040010002d8000680300405010004660020001180c01029040010780080003b030ad010140400107a0000300405001078599740080000c0c0040541404001002000030040500b040010b80080000c0101409410004001ae0000000c050100042e0a80070000c01096050100042e0020000000405025040010d8007
  | 8, 1, 6 => 0xc0c014040010782a0020009800c010140400107800800000030300101400400025c000101404001078590d80080000c0101404001078ab0020000ec0c01014260100041e80000c0101402c01078000260001a00c010140941000400800000030140041e0a800025c0003004258140041e000098000a70101404001078360020000300404001079e010c008000da03004050100041e0020001180c01014040010c40080000c0101404001078001fa000030040406e0041e10c008
  | 8, 1, 7 => 0x11703004050250400100200003004050250400110c0080000c3bc040400107843002000030040501098801078008000000ec0c0c00405010005c0003004358140041e164008000003e83b0300405010005c000ec0c0101402c100041e80000c010140400107a6100200003004050de040010780080000c01188050100041e0020000003b03014040010782a70003b03004258140400107a00003004050015241e1640080000c01014040011984300200003004050100042e0000f8
  | 8, 1, 8 => 0xc010148e8250400100200003030010d6050100040080000c010100041e10c001ae00003004050100580119800800000010100041e10c36001c00030d6050100041e0a80080003b03004050100041e03e0000303001014040015240080000c010140406e0042e002000030040401b0041e10c0080000c01014060100041e00200003014040015241e0a8008000001780c010140041e001c0c01014018100041e0000d9000048d414040010783600200003004050010780003c098
  | 8, 1, 9 => 0x1a004018100041e001c00030ef01014040010b80080003b0300405010004310020000306f01014040011980080000c01264050100041e0020001a00c010100041e10c0080000003004050101241e001c001783b03004050100041e80000c37c04050100041e0020000000c1bc141b8010780070003b03004051e60400107a0000ec0c01014040010002d80026303004050100041e0020000000c0100b040010c40070000c010140041e164000360000300483c1404001078008
  | 8, 1, 10 => 0x21a03004050100041e00200003004050100041e8600080000c3bc04050010780002600001015050100041e0d80080000c0101409410004d100200003004050100041e48c0080000c0c0040501000400036000030040501006c010b80080000c1bc0405025040010020000000c0481404001078007000000300405010004000f5c0003014040010782a0000d80000c49c04050100041e0020000300405010004001ad2280000c0117e050100041e0020000ec0c010140406e0041e8
  | 8, 1, 11 => 0x300405010004d1001c009003b03004050100041e80000c010140041e0006b0260009940c01014040010780080006803004050100042e0020000000405001078360000970022503004050100041e00200003004050100055a0780080003b030ef010140400107a00003004050100041e0005d80000c010100041e10c0077e00003004050100042e0006b8001170300404001078430020000320a01014040010780080000001014040010b836001c002b4040641404001078008
  | 8, 1, 12 => 0x30040508e0041e001c0003004050100042e10c00800004050100041e0da1400200029c0c01014040010780f80000c010140041e1642a00200003014040010782a002418000680300405001078000260000ec0c01014040010786b80000c0101005801078430020009980c0101404001078008000710300405001078590020000003b01014040010783670000c01014040010780076600029c04050100041e0000f8000300101404001078360020000ec0c010140401b0041e8
  | 8, 1, 13 => 0xc0101404001164000b60000000c010140041e0f800700117030040500107800026000032680101404001078008000a70300405010004000b60000300405001078430000980000c2b41404001078000360001c40c0c00405010004008000043581404001078360020000306f010100041e10c0080000c010140041e164360020000300405086040010780080003b1a00c010140400107a0001c40c050100041e0a80080000405010005490783600200003004050100041e002678
  | 8, 1, 14 => 0xc0101404001078009a600059c0c050100041e0a80080000001008050100041e001c000303001014040010d80080000c01014040160042e00200001014854100041e0d80080003b45c0c010140400107a0000300405010004311640080000c0101404001198000260000ec0c01014040010784380000c01014040013541e00200003014040010782a0d80080000c0c004050100042a0020000000c1c00405010004007000a703004050100043100200003004940140041e000098
  | 8, 1, 15 => 0x3004050980041e025c000ec0c01014040160041e80000c01025040010784300200003004050251441000400800000030040400110c000b5c00030040526a040010780080000c1bc04050100042e00200003004050060041e1640080005e0ec0c010140041e0020000000c0c004060100040070000c01169050250400100200003004050100041e4f400800004050100041e0d8000360000000c0102c040010780070000c0101400c100041e0020000301402c100041e0000d8
  | 8, 2, 0 => 0xc0101404001078a500200c010140180b040010780090015f0101404001078360020001c40c01003040010780080000c05006040010782a002000030040503304001078008000043581413c100041e0020000326b01014040010780080000c1bc040500107800026000030ad010140041e1640080000c01235050100041e0020000000c010100043110c0070000405414040010780003e00079c3b03004050100041e800000030410101404001001c00030040641404001078008
  | 8, 2, 1 => 0xc010140426d0041e0020000000c05001078590a80070000c01096050010785900200003004050980400160000800046030040501000466002000030d3010100041e10c0080000c2b414040010782a0020003680c01014094100040080000c9b004050100041e00200003004050100055a10c00800000030040505104001001c0003004050980041e1640080003b0306f010140400107a0000000c0109606c010780070000c010ee050100041e002000030300101401810004008
  | 8, 2, 2 => 0x71010140400107836002000030045a4100041e10c0080000c0101505010004310020000300404001078430000980004603004050250400100200003014260100041e0a800800000030300101400459001c000300405025378100040080000c8fc04050100041e0020000300404001078433480080000c01014040010786200200003004050100041e61c0080000c37c6f01014040010020000300405414040010002d80000c0c0ad0101404001002000030040500b0041e164008
  | 8, 2, 3 => 0x3004050010c400025c000101404001078368d00080000c0c0040500b040010020000000c0c014040010a80070000c0c0042581404001002000030ad01014040010780d80000c010140041e1640003e0006b40c010140400107800800004050100041e0a83600200003004050250041e0000980000c0101404001278000360000000c01014004000242d70000c0101404001078000a20000301402c100041e0a80080000c25814040010782a002000030300101426010004008
  | 8, 2, 4 => 0x30040501804001001c00030df01014094100040080000c011ac050100041e00200003004050100042e0000980000c01014042710041e00200003004050100041e002708030040500b040010780003e40003014040010782a0000f8000000ec0c01014040010c5c000300405001078599280080000c9bc04050100041e002000030140400107a420a80080000003004244140401e001c000ec0c01014094100041e8000000ec0c01014040010b5c009b80c0101404001078008
  | 8, 2, 5 => 0xc6d004050100041e002000030140406e0041e0a80080000c011690500107800026000030d605064040010780080000c010d605010004310020000000c010141dc010780070004603004040010784300200003004050100041e12800800004050100041e768360020000300435814040010002d80003b03004050100046600200003004050100041e9740080000c01014040019cc1e0020003e80c01014040010780080000c01272050100041e0020000303001014040010000f8
  | 8, 2, 6 => 0x31310101404001001c0029c0c04814040010780080000c2b4040cc100041e0020000ec0c01169050100041e80000c0101409410004001760000300405010006750780080000c3bc04050010785900200003030010140406e0040080003b03004050100041e0260002980c0101404001078008000040500604001078360020001a00c010140ac0107800800000030df0101404001001c0003004050100041e03c0d80000c01274050100041e0020000ec0c0101409410004008
  | 8, 2, 7 => 0xc3d430010140400100200001014260100041e0d80080000c3c4300101404001002000030ef0c0040501000400800000030040501000400175c000300405215040010780080000c010140041e164001ae0000300405010004310000d800000010140041e16436001c0003004358141a4010780080000c3bc14040010782a0020000300404001078433fc00800000030040501000523001c002b404050100041e0d80080000c01014040010000d0b6000000a701014040010780f7
  | 8, 2, 8 => 0xc0101409486040010020000300435814040010786b80000c050100041e0a8001ae00003004050100041e00278800000030ad050100041e035c000101402c100041e0d80080000c0c0040501006c010020001a00c010140041e16400800000050100041e0a836001c0001096050100041e0d800800000030040501000540001c0003004050100041e9dc0080000003004050100055a001c0003004050109d8010780080000c0501006c010782a0020001180c01014040010b8008
  | 8, 2, 9 => 0xc57c04050100041e0020000101404001078360000f8001170300405001078590020000327901014040010780080000c010140041e164430020000000c13004050100040070000c0101404001078004320000ec4603004050100041e8000a7030040508e0041e0020001a00c050100041e0a80080000c010140041e1664e0020000ec0c010100041e10c0080000c0c00405010004001ae000030040502904001078008000460300405001078000260000003001014040010d8007
  | 8, 2, 10 => 0x405010004f90783600200045c0c050100041e0a8008000a70300405025040010020000301404001078430a80080000001019050100041e001c000005e0ec0c010140041e7000710300405010004000b6000030040501000466164008002250300404001078430020000300487c14040010780080000c010100055a078430020000000c0101421810004007000a70300405010004660020001180c010141dc010780080000c010149e8100041e0020001a00c0c00405010004008
  | 8, 2, 11 => 0xa7030040b0100041e0020000300435814040014b80080000c0127c050100041e00200003004050dd040010780080003b03004050100042e0020000000c010140d4100780070000c01014040010d8000b60000300405010004310a800800004050101b801078360020000000c01014040013540070000c0127b050100041e00200045c0c0c004050100040080000c01014040010780090600003030010140400110c0080000c01014040010a8000b60001c40c01014040010c4008
  | 8, 2, 12 => 0x4603015050100041e002000030300101404016004008000001940c010140401e001c003bc04050100041e0d80080000c010140400107a34002000030ef0500b040010780080000c1bc0405001078590020000327e01014040010780080003b03004050010780002600003014040160041e0a80080000c0c00405010004000f60000000c010100046610c0070025803004050100041e00200001014018100041e0000f80027d03004050100041e0020000300405010004310d8008
  | 8, 2, 13 => 0xc0101401810004310020000000c01014040015dc00700000030040502b0041e001c000101404001078360006b8000a70300404001078430020000306f0c004050100040080000c01014040012781e0020000300405006040010002d80000c01014040013e4360020000000c01018040010780070000c1bc14040010782a002000032590101404001078008000040501006c010783600200059c0c01014040010780080000c011040500b040010020000000c010250400110c007
  | 9, 0, 0 => 0x3004050100041e10c0081a00c010140400107800803004050100041e0006b800004050100041e0d8007030040501006c01078008030ef010140400107800803004050101b80107800803004050100041e0000f80000c0c00405010004007030040500b040010780080000c050100041e0a80070300425814040010780080300405098040010780080000c010140041e164007030ad0101404001078008030040500604001078008
  | 9, 0, 1 => 0x300405414040010780080000c010100041e10c00703004050100041e16400829c0c01014040010780080000c01014094100040070000c01014040011980070ec0c01014040010780081180c0101404001078008030045a4140400107800803004050100041e0000980000c01014040010c40070300405025040010780080000c01014040010002d70306f010140400107800803004050100580107800845c0c0101404001078008
  | 9, 0, 2 => 0x3004050100041e0d800803004050100041e0a80081c40c010140400107800803004050100041e0000d80300435814040010780080300405010005490780080003b03004050100041e70303001014040010780080000c010140041e0000970000c01014040010b8007
  | 10, 0, 0 => 0xc0101404001078007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fc000000ffd83fc0003f00000000000000fffc00000000000003fc003fc0ffdbffc00fc000fffc00003fff00003ffff03f000003fc000000fffc3fc0000000000000003fc0ffdbc0000038f80003c3bcfc3cf0e33c3cffffffffffffffc000000000000
  | 0, 1 => 0xfffff00000000000000000000000000fc033340000000003fff0fc000fffc00000000000000000fffff000000003fffffffc000000000fc000000000000003fff0fc000ffff334000000000000000000003f3fc3f000000000000003f00000000003fc0ffffc0000
  | 0, 2 => 0x330000000ccd83fc0000000000000003fc0ff03c0000fc000000000003fff00000000003f00fc03ffc00000fffc3fff0fc0e6fffc00000000000000000fc000fffc00003fff00000000000000fc0333400000ccd8333200000003f3fc3f3fc0ff03ffc0c
  | 0, 3 => 0x3c3c00003ffcfe00e6e38b3372b332ccdab332a00000000330000000cc003fc0000000000000003fc0ffdbc0000000000003fc000000ff003fc00fc0e6000000003fff000000000fffff000000003fff00000000000000fc0333400000ccd83fff0
  | 0, 4 => 0xe00e603f3fc3f3ff2ffdbffc0c038f80003c3bcfc3cfcfb3c3cfe00e6e3fbff7fbff2ffdbfff2e00000fffffffffffffffffffff00000000000000000ccd80000000000000330003fc0ff03ffc00000000003fc000000ffd83fc00ffffffffc00000000000000000
  | 0, 5 => 0x3fff0003ffffc000000000000e00e6000000003332ccda80000e00e6e38b3372800000000000003f00fc03ffc00000fffc00000000000003fc003fc0ff03ffc0003fff0003ffffc000ffffc000003f00fc0000000000fffc3fff0ffffffc0c03c0c000000000000
  | 0, 6 => 0xfffff03fcccbfffff3327c000f00000ffffffffc00000003ffff038f80003ffbcfc3cffe33ffcf00000e3f3ff7f3fc0ffdbfff2c03f00fc03ffc0000000003fff00000003f3fc3f3fc000003fc0c00000e00333400000ccd833320fc0e6ffff3372bfffccdabffff
  | 0, 7 => 0x3f19ffffffffc00000243ffff0000003f3fc3f3300cc02b3008fc0e6ffff3372800000000000000000ffffffffc000fffffffff00000000000003ffffffffffff00000fc0333400000fffc3fff0e00e6000000000000000000000ffffffc0c03c0fffffffffffff
  | 0, 8 => 0x3fc000000ff003fc00ffffffffc00003ffffffffffffe00e6e003ff403ff2ffdbfff2000000fc03ffc00000ccd83fff0fc0ff03fc003fffff0003c000f00000e003ff400000ffd83ff20fc0e6000000003fffccda80000fffffffff33728000000000000
  | 0, 9 => 0xfffff000000000000fffc00000fc000ffffff403fffffd83ffff03f190000cc8d7fffffffffffffc0e6ffff3372bfff00003fffffc0e6000000003fffffdbc0000fc0ffffffffffffff0003fffff03fff0003fffffc3cfffffc3cf03f0003fc003fc000fffc0000f
  | 0, 10 => 0xfffffffffffffc000ccd83fff000000fc0333400000000000000e00e6e00333403332ccdab3320038f80003c3bcfffcffe3fc3cffc0e6ffffff7f800000000000003f0003f3fc3f3fc0ffffffc0ce00e6000000003ff2ffdbc0000e00e6e38b3372b332ccda80000
  | 0, 11 => 0xfc000fffc00000000ffffc00000000003f3fc3f3ffffffffffffe00e6e3fbff7f800000000000003f19000000807ffffffffffff00000fc03ff400000ffd83fff000000fc0000000000ccd83fff0ffffffc0c03c0c03f00fc003f3000e000030330bc3cccda3c3cf
  | 0, 12 => 0x3f3fc3f3fc0ffdbffc0c1ff191c74cc8d4ccd33254ccd5038f80003c3bcffffffffffffffc000fffc0000000000003fff003ff80003c3bcc000000000000fffff03ffffffffffffffc000ffc000ffff33403fffccd83ffffffffffffc03ffc03f00fc003ff
  | 0, 13 => 0xfc000fffffc3f3fffff03fffff0000003f000003fc000003fc0cfc0ff03fc003fc000fffc3fff000000fc0c03c0ffc0ff03c03f303f00fc03ffc0000000000000000000fc03fc000000ffd83fff00000003f3fc3f0000ff003fc00ffffffc03ffc03fffffffffff0
  | 0, 14 => 0x3f000003fc0ff03ffc0c000000003fc000000000000000fc000ffff33400000ccd83332000000000000000000ccd800000fc000fffc00000000000000000038f80003f3bcfc3cfce33ffcffffff03f3fc3f3fffffffffc0cfc0e6e38b3372bfffccdab332a
  | 0, 15 => 0xfc0e6ffff3372bfc0cc02bfc0cfff00ffffffc0000000000000000000e38333723300ccdab332800000ffffffffffffffffc0000fc0ff000ffc00c03fff003fc0300000fff3ff7f3fc0ffdbffffcfffff03fcccbfffffffffc000ffffff000000003fffccda80000
  | 1, 0 => 0xe3fe6000000003ff2ffffc000000000e003ff400000ffd83ff20fc0e6ffffff7fbfc0ff03ffc0c000e600033372bc3cccdabc3cf00000fc03ff400000ccd83fff000000000330000000ccd833000fc0e6fffc00003fffffdbffffffc0e6000000003fffccda80000
  | 1, 1 => 0x3f0000000000000000000000003f3fc3f3fc0ff03c0000fc0e603f3fc3f3fffffdbffc0c0000003f3fc3f3fc0ffdbffc0c00000fc03ff400000ff003fff00000003f3fc3f3fc0cc02bfc0c03f00e003ff400000fffc3ff2003ffffffc00000000fffffffff
  | 1, 2 => 0x3ff90003cfbdfc3cf3e77c3cf03f00fff3ffff3fc0ffffffffc03fff03f003c0ffc000fc3fc0cfc0000003ffffffff000000000e00e6e388000000000000000000000003f330323fc0cc02bfc0c03ff80003c3bcfc3cffff3c3cf0000003f330323fc0ff03ffc0c
  | 1, 3 => 0x3ff80003c3bcfffcfffffc3cffc0e6ffff3372b332ccdab332a00000fc0333400000ffd83fff0e00e6e38bff72bff2ffdbfff2a000000003fc003fc0ff03c000000000fc0000000000ffd83fff000000000000003fc0ff03ffc00fffffffffffffffc0ff03ffc0c
  | 1, 4 => 0xfffffffffffffffffffffc000003fff0003ffffffffffffffffffc000fffc0000333200003332a00000e00333400000ccd83ff20fc000000000003fffffdbc0000fc0e6ffffff7fbfff00003fffffffff03fc00bfffff0027c000f0000003f3fc3f0000cc003fc00
  | 1, 5 => 0xfffff000000000000000000000e00e6000000003332000000000fffffffffffffffff00003ffff03fff0003ffffc000fffffffff03fffffffffffc000ffffffffffc0fffffc03ffffff0003c03ff000000003fffffffffffffffff03f00fc03ffc03fff0003c000f
  | 1, 6 => 0xfc0e6ffff3372bfffccdab332afc0e6000000003fffff03c00000000003f3fc3f003f00fc003f3fffff03ffffffffff3327c000f00000fc0333400000ccd800000fff0003ffffc03ffffffc0000ffc0ffffffffffc03f00003ffff00000000000003c3c00003c3cf
  | 1, 7 => 0xfc0e6ffff3372bfffccda8000003fff0000ccbfc0003327c0000fffff00000000000000003fffffc0e6fffffc3f0000000000000fc0e603f330323fffccdabfc0cfc000ffffff7f0000000000000fc0e6fffc00000000000000000fffff000000000000ccd800000
  | 1, 8 => 0xe00e6038330323332ccdab3008e00e6e38b3372b33200003332afc0fffc03ffc03fff0003ffff0000fffc00003fc0000003ffff0038f80003ffbcfffcffe3fffcfe00e6e38800003332ccdab332a00000fc03ff40000000003fff0ffffffc0333403fffffffffff0
  | 1, 9 => 0x3f3fc3f3fc0ffffffffc000e6000333728000ccda8000003ff80003ffbcfc3cffff3ffcfe00e6000000003ff2ffdbc000000000000000003300ccda8000000000fc000340000000d83fff003fff0003ffffffff00003fffffc0e6ffff33728000000000000
  | 1, 10 => 0x3f001c00cc800000000000000fffffffffffffc000fffc3fff0e00e6e3fbff7fb332ccdab332a00000e00000000000ccd833320fc0fffffc003fffff0003ffffffc00003fc00003fff00000000f1ff191c040080400d0024000d1fc0ffe3ffff7fffffffdbfff2f
  | 1, 11 => 0xfc0e6ffffff7fbfffffdbfffffe0000e3f800003ff200003ff2ee00e6e3fb3372bff2ccdabff2efc0e6ffffff7fb332ccdab332ae00e6e38b33728000000000000fffffe3fbff7fbffffffffff2effffffc0c03c0c03200d80032200000e00333403fc0ffdbf3320
  | 1, 12 => 0xfff19fffc00003fff33257ffff00000ffffffffc000ccd83fffffc0e6e38b3372bfffffdbf332a03ff80003fffcfc3cffff3c3cf00000e00333403ffffffffffff000e603833372b300ccdab3008e00e60003fc003332ffdabfc00fffff000000003fffffffc0000
  | 1, 13 => 0xfff00ffffffc03ffffffc3ffff03f00fc03ffc03fc0ffffffff0fc0e6000000003332ccda80000fc0ff000000003fffccdbc0000038f80003c3bcfffffffffc3cfe00e6fffbff7fbff2ffdbffffee00e6ff8bfff2b332ccdabfffae00e6ff8f33f2f332ccdab33fb
  | 1, 14 => 0xe003ff400000ccd833320e00e6e3fbff7fbff2ffdbc0000fffe6fffffff2bffffffebffff03f001c70cc8d0cc033254ccd4fffff1ffc00bfffff0027c00df03f00fc000000000000003fff0fffffffffffffffffccdabffff038f80003c3bcfc3cf0e33ffff
  | 1, 15 => 0x3f0003f3fc00003c000c00000e003ff400000000000000e00e6e38bff72b332ffdabff2a00000000000003fff00003fffffffffffffffffc000000000000e00e6e38b3372bffffffffffffe00e6fffffffff332ccdabfffffc0e6fffffc3f3fffffdbfffff
  | 2, 0 => 0xe00e6e3f800003ff2ffdbfff2ee00e6e38b3372bff2ffdbf332a03fff0003fffffffffffffffffe00e6ff8b3372b332ccdabfffafc0ff03fc003fffffffffc000fffffffc0c03c0c03f00fc00000e00e6e3fb33728000000000000fc0ff03fffc3fffffff03ffc0f
  | 2, 1 => 0xfc0ffe3ff337ff332ccdab332afc000fffc00003fffccd83ffffffffffffffc3f0000000000000fc000fffffc3f000000000000000000e00333400000ccd83ff201ff191c0400804000000000000e00e603f3fc3f3332ccda80000fffffffffffffffff000000000
  | 2, 2 => 0xfffffe38b3372bffffffff332a038f80003c3bcc0000000000001ff19ffffffffc00d00243ffff03f00fc03ffc00000ccd83fff0fc0e6ffff3372b332ccdabfffae00e6000000003332ccda800001ff191c0400807ffffffffffff03f19fc03ffcd4000fffd7fff0
  | 2, 3 => 0xfc0e6e38b33728000000000000fc0ff03fc003fffffccdbc000ffc0e6ffff3372bff2ccdabff2e0000003f3fc3f3fffff03ffffffc0e603fc0032bfff00028000ffffff000000003ffffffc00000fff00fffccc803fff33243fffffc0ffe3ff337fffff0003c000f
  | 2, 4 => 0xfc000000000003fffff03c0000e00e6e38b3372bffffffff332afc0e6ff8f3372b33fccdab33fbfc707fffc004303c3001cc003003f190000cc8d400033254000000000e0033340000000000000003fff03f3ffffffc0ffffffc0c000000003fc3f0000ff03c0000
  | 2, 5 => 0xe00e6e0080340803200d800322e00e6e38b33728000ccd833320e00e6fc0000003332ccdabfff0000e60003ff7f8000ffdbc00001ff19fc0c03c0c00d0024003f3e0000e38b33403332ccd83332ae00e6fffffffffffffffffffff00000000000003fc0ff03ffc0c
  | 2, 6 => 0xfc0ff03ffffffffff0003c000f1ff191c74cc8d400d00240ccd5e00e6000000003fffffffc0000ffffffc0c03c0c03f0000003f3fc000fffc00003fc000003fffcfffffffffffffc00000003fff0fc0e6fffc00003fffccdabffff00000e00333403332ccdab332a
  | 2, 7 => 0x38f80003c3bcfffff0e33ffff000e600033372b030ccdab030a00000000000003fff0003c000fe00e6e3fbff7fbfffffffffffffc0e6fc0333403fffccdabfff0fc0e6ffffffffffffccdabffff1ff190070cc0d0ccd33254cc04e00e6e38bff728000000000000
  | 2, 8 => 0xe603f3ff7fbfc0ffdbffc0c1ff191c74cc8d400033240ccd0fc0ffe38b3372bfffccdbf332a1ff191c00cc800ccd33254ccd0e00e6e38bff728000ff003fc00fc0e6e3ff3372bfffccdab332fe00e6e3fb3372bfc000003fc0c03f001c00cc80000033240ccd0
  | 2, 9 => 0x3c3c00003ffcf03f190000cc8d4ccd33254ccd500000e3f333403fc0ccd83ff2c038f80003c3bcfc3cfffffc3cf038f80003c3bcfffcffe3fffcfe00e6e38b33728000ccda80000ffffffffffffff332ccdab332ae00e6ff8bff72b332ffdabfffa
  | 2, 10 => 0xfc0e6ffff3372bffffffffffffe00e6e3fbff7fbff200003ff2e03f0000000000000033240000000000ffffffffc00000003ffffe00e603f000003ff2ccdabfc0cfffffffff3372bffffffffffff03f00fc03ffffc000fffc3fff0ffffffc0c0000003f00fc003f3
  | 2, 11 => 0xfc000ffffffffffff00003ffff00000fffc0000000000003ffffe00e6000000003ffffffffffff1ff191c040080403f00fc003f3038f80003c3bcfc3cffff3fffffc0ffe3ff337fffffccdbf332fe00e6e38b3372bfffccdbf332f03ff80003c3bcfc3cf0e33c3cf
  | 2, 12 => 0xfffff0003ffffffffffffc000003fff000000000000ffffc0000fc0ffe3ff337fc000000000000fc000fffc00003fff00003332afc0ffe3ff337ffffffffffffff1ff1900000000000000000000003fff0003c3fcfc3cf0ff3c3cffff19fffc00807fff00243ffff
  | 2, 13 => 0xe00333400000ffd83332003f000003fc000000fffc0000003fff0003fffffc3cf0e33c3cffff00000000003fffffffc0000e00e6e38b3372b332fffebfffafffff1c0c0080c03f0024000d3e3fe6ff8bfff2b332fffebfffae00e6000000000000ccd800000
  | 2, 14 => 0x1ff19000000000ccd33254000000000e38333720000ccd83332003fff0003c3bcfc3cfffffc3cffc000ffffff7f3fffffdbfffff1ff190074cc8d4ccd332540005e00e6fffffffffff2ffdbffffffc000fffc00003fff00003fc0c03f00fc03fc000000fffc3fff0
  | 2, 15 => 0xe00e6e3fbff7f8000ffd83ff20fc000e38800003fff00003332afffff000c0000ffffffffc0003e00e6e38b3372bfffccdabffff03f001c00008000000024000d0038f80003ffbffc3cffe3fc3cfffffffffc00003fffffffc0000fc000000000003fffccd800000
  | 3, 0 => 0x3f000003ffc00000fffc00000fc0e6ffffff7fbfffccdabffff0000003f3fc3f3fffffffffc0ce00e600033372b332ccda80000fc0e600000000000000000000000000e00333400000fffc3fff0e00e6e3fbff7fbfc0ff03ffc0ce00e6e38b3372b300cc02b3008
  | 3, 1 => 0xe00e6e38b3372b332fffff332a038ff0003c3bffc3cf0e3fc3cf0000000000000000000003ffff00000fff3ffff000000003fffce00e6e38b3372b33200028000afc000fffc00003fff00003fff0038f80003c3bcfffff0e3fc3cf03ffffc03ffffc000ffffffff0
  | 3, 2 => 0x3fff000003c0c00000fc0000003f00fc03ffff0000ffffffff0000e6000333728000000000000fc0e6e38b3372bfff000000000e00ffe38b337ff332ccdbf332affffffc0c03c0c00000fc003f000000e00333400000ccd80000003fff0003ffffc000fffc00000
  | 3, 3 => 0x3f3fc3f3fc0ff03ffc0c1ff191ff7fcbf7fc0ff03ffc0c00000000000000000ffd800000ffffffc0000003fffffffffff01ff191c7400000ccd33254ccd5fc0ff03fc003fffff0003fffff00000e00333400000000033320fc0e6ffffff7fbff2ffdbfff2e
  | 3, 4 => 0x3f00fc0333400000fffc3fff000000e3f3ff7f0000ccd833320fffffffffffffc000fffc000001ff191c74cc8d400000000000003f000000cc80000033240000000000e3f3ff7f00000000000000000003fffc3fffc0ff03ffc0ffc007fffc3c4303c30000c3c30
  | 3, 5 => 0xe00e603880032b332ccda8000afc0ffffffffffffffccdbffffffc000fffc00003ffffffffffff00000000000003fff00003fffffc0e6e3fb3372bfffccdabff2efff00fffc00003ffffffc3ffff00000e00333400000ccd83332003f190003ffffc000332540000
  | 3, 6 => 0x3f3fc3f3fffff03ffc0fe00e6ff8b3372b332ccdab332afc0ff03fc003ffffffffffffffffffffffc00003fff00003ffff03f00fc03ffc00000000000000e00e6000000003332ccda80000fc0e6fc0c0340803f00d8003f3fc0ffffff337fffffccdbfffff
  | 3, 7 => 0xe00e6e38b3372bff2ffdbfff2efc000fffc0000333200003fffaffffffc0003c0003f00fc003f0fff19fffccc8d7fff00003ffffe00e603f3fc3f0000000000000e00e6fffb3372bff2ccdabfffefc000fffc00003fff0003ffffffc0ffe38f3372f33fccdab332b
  | 3, 8 => 0x3f3ffffffc0ff03ffc0cfc000fffc00003fff00003ffff1ff191c0400804ccd33254ccd503f190000cc8d400000000000003f00000000000000fffc000001ff1900000000000d00240000000000fc0c03c0c0000000003f300000fff333723fc0ccdabfffc
  | 3, 9 => 0xfc0ff03f0003f3fff0003c000cfc0e6ffff3372bfffffdbffffffc0e6fffc00003332ccda80000e00e6ffff3372b332ccdabffff00000ffffffffc00000003fff0e00e6000000003fc0ff03c00000000003f3fc3f3fcdff27ffcddfc0e6ffff33728000ccd83fff0
  | 3, 10 => 0x3f19000000804000002400000fc0e6ff8b3372bfffccdabfffafc000e00333403fffccd83332003f00fc0000000000fffc00000fff00ffffffc00000fffc3fff0e00e6e38bff7fb332ffdbf332afffff000000003fffff03c0000e00e6e00803408000000000000
  | 3, 11 => 0xfc0ff03fc003fc000000000000038f80003c3bcfcfdf3e77cfdf1ff191c74cc8d4cc033014cc04e00e6e3fbff7fb332ccdabff2e000ff0000003fc0000003c0000fffffffffffffc00000003ffff00000ffffffffc000000000000ffffffc03ffc00000000000000
  | 3, 12 => 0x3f00fc03ffc03ffffffffffff00000000000000000fffc3fff003f00fc03ffc00000ffffffff0fffff000000003fffffffc000f03f00fc03ffc00000ff003fff0fff00ffffffff0000000000000038f80003c3bcfc3ff0ff3c3fffffffffffffffffff0003c000f
  | 3, 13 => 0x3f00fc03ffc00000fffc3ffff00000fc03ffc00000ccd83fff0fc0e6000000003fff000000000fffff000000003332fffe80000e00e6ff8b3372800000003fff0e00e6ffffffffc0000000000000000003f3fc3f000000003fc0cfc0e6fffc0340bfff00d83ffff
  | 3, 14 => 0x3f191c74cc8d400033254ccd5e00e6ffffffffc00000003ffffe00e6fffffffff332ccdab332a1ff191c74008d4ccd0025400d5ffffffc03ffc03fffffffc0000fc0ff000c0000c03f00000000303f001ff3fcbf3fc0ff27ffcdc000e000030330b030ccda3030a
  | 3, 15 => 0xe0000e3fbff403ff2ffd83ff2e1ff191c04cc8d400d3325400d1038f80003ffbcc000000000000fffff000000003fc0ffffc0000e00e6e38bfffff332ccdab332ae00e6038330323332ccda80000fc0e6e38b3372b332ccdab332a038f80003c3bcfc3cf0e33c3cf
  | 4, 0 => 0xfffffffffffc00000000000000e00e6e38b3372b332ccdab332afc0ff03fc003fffff00000000f038f80003fffffc3cf0e33c3cfe00e6000000003ff2ccda8000000000fc03fc000000ff003fff00000003f3fc3f3fc0ff03fffff1ff191c74cc8d4ccd332540000
  | 4, 1 => 0xffffffc03ffc00000fffc3fff003f00fc03ffc00000fffc3fff0fc0ff03fc00003fff0003c000f0000000000000003f00fc003f303f00fc03ffc00000fffc33320fff00ffffffc03fff00003ffff0000003f3fc3f3fc00003c000c03f190000cc8d4000ffffc0000
  | 4, 2 => 0x3fff0003ffffffffffffc000ffc0e6ffffff7fbfffff03fffff00000ffffffffffc0ff03fffff0000003f3fc3f000000003fc0ce00e6e38b3372b332ccdabffff0000003f3fc3f3fc0ffffffc0c000e6e00333728000ccdab332000000000000003ffc00003c3cf
  | 4, 3 => 0xe3fe6fffbffffbff2ffffffffefc707fffc3c430003001c03c3000000000000000000ffffc0000e00e6e38b3372b33fccfeb33fb03f00000000000000fffc3fc00fffff0003fc003fffffffffc0000000fc0333400000ccd8333200000003fc003fc00000000000f
  | 4, 4 => 0x3f00fc03ffc00000fffc3fc00e00e6e38b3372800000003332afffff03fc003fffffffffc000ffc0ff000000003fff0003c000000000e38b33728000ccd83332a03fff0003ffffc000ffffc0000fc0ff03fc003fffff0003c00000000003f3fc3f0000ff03c0000
  | 4, 5 => 0x3f1903f3fcbf7fc0ff27ffc0c03f00fc0fffc0c000fffc3fff300000ffffffffffff0003fffff03f19ffffffffc00033257ffff00000000000003ffffffffffff00000e003ff400000ff003fc00fc0e6e3fbff7fbfffffdbfff2ee00e6ff8b33728000000000000
  | 4, 6 => 0xe00e6e3ff337ff332ccdab332fe00e6000000003332ccdab332a03f00ffffffffc000fffc3ffff00000fc03ffc0000000003fff0e00e6000000000000000000000e00e6000000003332ffda80000e00e6e38b3372bfc0ff03c0000fc0e6ffffff72bfffffdabffff
  | 4, 7 => 0x3fffffffc0000000000003ffffc0000000000001ff191c74cc8d4ccd00000ccd503f190000000000003325400001ff001c74cc800ccd33240ccd5ffffffffffffffff2ffdbfff2efffffffffffffc000000000000e00e6e3fb337fbff2ccdbf332e
  | 4, 8 => 0xccd33254ccd5fffffe38b33728000000000000e3fffe38bfffff332fffff332ae0000ff880000333200003fffa1ff1903f3fc3f3fcdff27ffc0cfffffffffffffc000ffffc000003fff0003ffffc000000000000fffff000000003ffffffffffff
  | 4, 9 => 0xfc000fc0000003fff00003fff003f00fc0003c0000000fc003f003f00fc03ffc00000ccd83332000000fc0000000000000000000fc000fffffc003fffff003fffffffff00000000003f00fc00000e3fe6ff8bfff28000000000000000001c74cc8d400000000ccd5
  | 4, 10 => 0xfffffffffffffffffffffffc0cfffffffffffffffffffffffff00000000000000000000000000000000fff3fc3f3fc0ff03ffffcfffff03f3fc3f3fc0ff03ffc0cfc000fffc00003fc000003fc0cffffffff3ffff3fffffffffffc03f00fff3ffff0000fffc3fff0
  | 4, 11 => 0xffffffffffffff332fffebfffa03f00e00333400000fffc33320fc000fc0c0000003f0000003f3e3fe6e38b3372b332fffeb332afc000fffc00003fffff03ffffffffff000000003fc0ff03c0000fc000fffffc3f3fff00003fffffffff03f3fc3f3fffffffc0000
  | 4, 12 => 0x3f00fff3ffff0000000000000fffff03f000003fffffffffc0cfffffffffffc03ffffffffffff00000fff000003fc000003fffcffffffffffffffffffffff332afffffffffffffffc000003fc0c1c0190074000d4ccd000140005fffffff8bfff2bfffffffffffa
  | 4, 13 => 0xfff00000000003ffffffc00000ffffffffffffffffffffffffff03f00fc03ffc00000ff003fc00fffffffffffffffffff03ffffffff00fc03ffc03ffffffc3fff003f00fff3ffff3fc0ff03ffc0cfc000000000000000000000000fff00ffffffff3ffffffffffff
  | 4, 14 => 0xfffff000000003332ccda80000fffffffffffffc000ff003fc00e3fe6ff8bfff2b332ccdab332afc00003f000003fff00003fc0cfffffe38b3372b332ccdab332afffffffffffffffc0ffffffffcfffffffffffffffc0ff03c0000fffff03f3fc3f0000000000000
  | 4, 15 => 0xffffffffffffffffffffc3ffffffffffffffc3f3ffffffffffffe3fe6000000003332fffe8000003f00fff3ffc03fc0fffc3fffcfc000fffffc3f3fc0ff03ffc0cfc00003f3fc3f3fffff03ffc0c03f00000000000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x81b44c923fe401552ffd83fd2093f449002aa401557fffc15570c9b6fcb63fe6b3fd2ffdbffd20fe490fffd5594ffff556c3ffff93f44d923fe401557fffc3fd70c9b6f8242aa6b3fd2ffdbd5520278f8249fc3bcfc3cf0e33c3cffffffffffffffeaa8aa93eaa8f
  | 0, 1 => 0xfffff9242aa6b2aa8aa93c000092d44fd2377c01557ddfc3fff0fe490fffd5594eaa800002aa8ffffff9242aa6b3fffffffd557092400fd2155801557556c3fff0fedd4ffff77d4eaa888902aa8f4922b4bf3fc3f2a80aa03ea80cdbf6f9242aa6b3fd7ffffd5570
  | 0, 2 => 0x92d44d92376401557ddfc3fd704922b0242a82b3fc0ff03d5400fe490924000003fff556c1557093f44fd23ffc01557fffc3fff0fffffffffffffeaa8aa93eaa8ffe490fffd5594ffff556c3ffff92d44fd2377c01557ddfc3fff04922b4bf3fc3f3fc0ff03ffc0c
  | 0, 3 => 0xb6490fdbd5594fd7f556c3ffffe09e6e38b3372b332ccdab332a00000492374001540dd003fc00dbf6f9242aa6b3fd7ffffd5570012004923fc001540ff003fc00fffff9242aa6b3fffffffd5570fffff9242aa6b3fffffffd557092d44fd2377c01557ddfc3fff0
  | 0, 4 => 0xe9befcbf3fe7f3ff2ffdbffd2cb7dfcb49fe3fcfd7ffdff3d7ffe9befebfbff7fbff2ffdbfff2e000006dbd5594d557556c3ffff92d44900222401557ddfc155704922b4b63fc2b3fc0ff03ffc0093f44d923fe401557fffc3fd70fffffffffffffeaa8aa93eaa8f
  | 0, 5 => 0x27bff249febffe828aa93e828fe09e6820222623332ccda91120e09e6e38b3372a2208892a220a93f44fd23ffc01557fffc3fff04922b4b63fc2b3fc0ff03ffc0001b6f0002aa6b0000aa93c000093f44fd23ffc01557fffc3fff0b6dd4b40c03c0c028009000283
  | 0, 6 => 0x6d2bb02dc883feaa82203c000f000006dbd5594c00000002aa8f27af86dbfffbcfd7cffe33ffcfc9b6febf3ff7f3fd2ffdbfff2c93f44fd23ffc01557fffc3fff04922b4bf3fc3f3fc0ff03ffc0c80944e10333401112ccd833320fedf6ffff77f6ffffddfebffff
  | 0, 7 => 0x6dbd5594c00000002aa8f4922b4bf3fc3f3b80ee03fb80cfedf6ffff77f6eaa88892aaa8f000006dbd5594c00000002aa8f00000000000001557556c1557092d44fd2377c01557ddfc3fff0e09e6820222622220889280000b6dd4b40c03c0d57f55fc157f3
  | 0, 8 => 0x4922b4b63fc2b3fc0ff03ffc00ffffffffffffffffffffffffffe9befeb63ff6b3ff2ffdbfff2092d44fd2377c01557ddfc3fff06c0bb02dc003feaa80003c000f93f44f923ff401557fffc3ff70fedf6924222623fffddfe95570fffffffffffffeaa8aa93eaa8f
  | 0, 9 => 0xfffff9242aa6b3fffffffd5570fffd4ffffffd4fffffffc3ffff01209000088091557776d55570fedf6ffff77f6ffffddfebfffffffff9242aa6b3fffffffd55706c0bb6ffd55bfeaa80003eaa8f27bff249febfffc3cfaf3fc3cf93f44909eaa54d557fffc1557f
  | 0, 10 => 0xffffffffffffffffffffffffff92d44fd2377c0000088902aa80e09e6e30333623332ccdab33206fafb26dfebbffffcffe3fd7cffffffffffffffeaa8aa93eaa8fdbf6fdbf3fe7f3fd7ffffffd7ce9bef8242aa6b3ff2ffdbd5520e09e6e38b3372b332ccdab332a
  | 0, 11 => 0xfe490fffd5594eaa800002aa8f4922b4bf3fc3f3fd7ff6fffd7ce9befebfbff7faaa0aa93eaa0e00000000000001557556c1557093f44fd23ffc01557fffc3fff092d44fd2377c01557ddfc3fff0b6dd4b40c03c0c03f00fc003f3b6df4b49f63f4fd7fddfe3d7ff
  | 0, 12 => 0xc9b6fcbf3fe7f3fd2ffdbffd2c1f6191c74cc8d4ccd33254ccd5278f8249fc3bcfd7ff5ef3d7fffe490fffd5594ffff556c3ffffb7ffcb49febfce828aa932828f6dbff02deaa7feaa8aa93c000ffedd4ffff77d4ffffddfc3ffffb6dd4b49c03d4c03f00fc003ff
  | 0, 13 => 0xff6bbfffffdbfffffff6ffffff480004bf154143fc055003fc0c6c0bb02dc003fffff556fd557f4922b264ea9abffc0ff03d568393f44fd23ffc00000aa902aa8093f44fd23ffc01557fffc3fff04922b4bf3fc3f3fc0ff03ffc0cfffffff63ffeb3fffffffffff0
  | 0, 14 => 0x4922b4bf3fc3f3fc0ff03ffc0c4922b4b63fc2b2a80aa03ea800fedd4ffff77d4fbbaccd83bbaf80944800222401112ccd811120fe490fffd5594ffff556c3ffff278f86dbff7bcfd7cfde33ffcffffffdbf3fe7f3fffffffffd7cfedf6f3cb3372bfffddfeb777a
  | 0, 15 => 0xfedf6ffff77f6ffe8dd92bfe8ffffd4ffffffd4eaa8aa902aa8fc0966e38333723312ccdab3328000006dbd5594d557556c3ffff25290492ffc00d568ff003fc03dbf6ffff3ffff3fd7ffffffffc6d2bb02dc883feaa82203c000ffffff9242aa6b3fffffffd5570
  | 1, 0 => 0xfbfef9242aa6b3ff7ffffd557081b44e923ff401552ffd83ff20fffffffffffffffe8ff93ffe8f269f6249f63f6fc3cd8f2bc3cf93f44fd23ffc01557fffc3fff080944c10332401112ccd833120fffffffffffffffffffffffffffffff9242aa6b3fffffffd5570
  | 1, 1 => 0x4922b4bf3fc3f2a80aa03ea80c4922b4bf3fc3f3fc0ff03ffc0cfffffdbf3fe7f3fffffffffd7cdbf6fdbf3fe7f3fd7ffffffd7c93f44fd23ffc01557fffc3fff04922b4bf3fc3f3fc0ff03ffc0c93f44f923ff401557fffc3ff7001b6f6dbfffffc000aa93eaa8f
  | 1, 2 => 0x27af9249fcbbdfc3cf2e37c3cfdbf6ffff3ffff3fd7ffffffffc489444bf156543fc055903fc0cfe490924000003fff556c15570e09e6e38b3372a2208892a220a480224bf374363fc0dd02bfc0cb7ffcb49febfcfd7fffff3d7ff4922b4bf3fc3f3fc0ff03ffc0c
  | 1, 3 => 0xfffffb6dfebfffffffffffd7fffedf6ffff77f6fbbaccdabbbaf93f44fd23ffc01557fffc3fff0e9befebebff7bbff2ffdbfff2a4922b4b63fc2b3fc0ff03ffc0093f44fd23ffc01557fffc3fff04922b4b63fc2b3fc0ff03ffc00fffffffffffffffe8ff93ffe8f
  | 1, 4 => 0xffffffffffffffffffffffffff01b6f0002aa6b1557ffffd5570fe490fffd5594fbba44483bbaf92d44f92377401557ddfc3ff70fffff9242aa6b3fffffffd5570ffffffffffffffffffffffffff6c0bb02dc003feaa80003c000f4922b4bf3fc3f3fc0ff03ffc0c
  | 1, 5 => 0xfffff9242aa6b3fffffffd5570e09e6820222623332ccda91120ffffffffffffffffffffffffff01b6f0002aa6b0000aa93c000001b6f6dbfffffc000aa93eaa8f6c0bb26dc01bfeaa80003c028f00000000000001557556c1557093f44fd23ffc00000aa902aa80
  | 1, 6 => 0xfedf6ffff77f6ffffddfebfffffffff9242aa6b3fffffffd55704922b4bf3fc3f2a97aa6fea97c6d2bb02dc883feaa82203c000f92d44fd2377c01557ddfc3fff06dbd402deaa54eaa8aa900000f240906dbd5594c02800002aa8fb6490b49d4194fd7f556c3d7ff
  | 1, 7 => 0xfedf6ffff77f6ffffddfebffff0122b0000882b00002203c0000fffff9242aa6b2aa8aa93c0000fffffffffffffeaa8aa93eaa8ffedf6dbf376763fffddfebfd7cfffffffffffffeaa8aa93eaa8ffedf6ffff77f6eaa88892aaa8ffffff9242aa6b3fffffffd5570
  | 1, 8 => 0xe09e6c38332723332ccdab3128e09e6e38b3372b332ccdab332a6c0bb6f6155ab2aa80003eaa809242bfd2155ab1557556fffff06fafb6fffffbffffcffe3fffcfe09e6e38b3372b332ccdab332a93f44fd23ffc01557fffc3fff0fffffff63ffeb3fffffffffff0
  | 1, 9 => 0x4922b4bf3fc3f3fd7ff6fffd7c00966000222620000889280000b7ffcfdbffffcfd7fffff3fffffbfef9242aa6b3ff7ffffd5570c0966820222623312ccda9112092d44fd2157c0155755fc3fff001b6f0002aa6b1557ffffd5570fffffffffffffeaa8aa93eaa8f
  | 1, 10 => 0x136001c20cc800000220008880ffffffffffffffffffffffffffe9befebfbff7fbbb2eedbfbb2e80944e10333401112ccd833320fe4bbfffd55bfffff556ffffff6c09002dc0014eaa800000000f1641014040080400d0024000d1edbffebffff7ffffaffdbfff2f
  | 1, 11 => 0xffffffffffffffffffffffffffe8080ebf95514bff255483ff2ee89e6ebfb7776bff2dddabff2effffffffffffffbbaeedbfbbafe9befe3cbbb7baaa0aa93e220affffffbfbff7fbffffffffff7eb6dd4b40c03c0c03a00d8003a3c9b6fe343bb6b3fd2ffdbf7720
  | 1, 12 => 0xff699fffddd9dffff776d7ffff80944edbf77d4d112ccd83bbafffffff3cbbb7bbffffffff777a27bfc249febfcfc3cfaf33c3cf80944e10333401557ddfc3777040966438332723300cc92b3008e1be6cb23fe623772ffdabfd20fffff9242aa6b3fffffffd5570
  | 1, 13 => 0xfffd4ffffffd4fffffffc3ffffdbf6fff63ffeb3fd7ffffffff0fedf6924222623bbaccda91120ec9ff8242226b3bbaccdbd1120278f8249fc3bcfd7ff5ef3d7fffbfeffffbffffbff7ffffffffee09e6efab77f2b332ccdabbbaae09e6e78f33f2f332ccdab33ab
  | 1, 14 => 0x81b44e923ff401112eed83bb20e9befebfbff7fbff2ffdbfff2effff6fffffff6fffffffebffff1b6091c70cc8d0cc533254ccd47e4bb16dc00bfeaad0027c00df93f44fd23ffc01557fffc3fff0ffffffffffffffffffffffffff278f8249fc3bcfc3cf0e33c3cf
  | 1, 15 => 0x4802b02d0003f2a800003c000c81b44e923ff400000aa902aa00e1be6ebabff72b772ffdabff2a26090249d4194fd7f556c3d7fffffffffffffffeaa8aa93eaa8fe09e6e38b3372b777ddfeb777ae09e6efbf77f6f332ccdabbbafffffffffffffffffffffffffff
  | 2, 0 => 0xe9befebfbff7fbff2ffdbfff2ee9befe3cbbb7bbff2ffdbf772a27bff249febfffd7ffffffd7fff2de6ffab77f2b777ddfebfffa6c0bb02dc003feaa80003c000fb6dd4b40c03c0c03f00fc003f3e89e6ebfb7776aaa08892aaa0e6d2bb4bfffc3fffe8ff03ffc0f
  | 2, 1 => 0xec9ffe3df337ffbbaccdbf332ffedd4ffff77d4ffffddfc3fffffffffffffffffeaa8aa93eaa8fff6bbfffffdbfeaa8aa03eaa8f80944e92377401552ddd83ff2016410140400804008000000081e9befcbf3fe7f3bb2eedbfb92cffffffffffffffffffffffffff
  | 2, 2 => 0xffffff3cbbb7bbffffffff777a6fafb26dfebbfeaa8aa83e828f164107dbd5594c00d00242aadf93f44fd23ffc01557fffc3fff0fedf6ffff77f6ffffddfebffffe9bef8242aa6b3bb2eedbd11201641014040080555f556c155f193f4dfd23ffc91557fffd7fff0
  | 2, 3 => 0xfedf6f3cb3372aaa88892a220aec9ff82de227ffbbaccdbd112ffedf6ffff77f6fffadddabffaf4922b4bf3fc3f3fd7ff6fffd7c6c0b202dc0036eaa800028000ffffff9242aa6b3fffffffd5570ff690fffddd94ffff776c3ffffec9ffe3df337feaa88893e220f
  | 2, 4 => 0xff6bb9242a82b3fffff6fd5570e09e6e38b3372b777ddfeb777af6df6f78f33f2f33fccfeb33fbd8507924000430283001cc00300120900008809000022014000080944e1033340000088902220049b6f4bf3fe7f3fc0ff93ffc0c0122b0002a82b0000aa03c0000
  | 2, 5 => 0xa09c4a0080340803200d800322e09e6e38b3372b332ccdab332af2de6ff2377e23777ddfebfff001b6f0002aa6b0000aa93c000016410340c0180c00d0024002d3e09c4e38b3350b332ccd83332ae09e6efbf77f6f777ddfebffff00000000000001540550015400
  | 2, 6 => 0x6c0bb02dc003feaa80003c000f164101c344484400d0024088d5e09e6820222623777ddfe95570b6dd4b40c03c0c03f00fc003f3fe490fffd5594ffff556c3fffffffffffffffffffffffffffffffedf6ffff77f6ffffddfebffff80944e10333401112ccd833320
  | 2, 7 => 0x278f8249fc3bcfd7ff5ef3d7ff209e6208b2372b030c8d2b030a00000000000000000000000000e9befebfbff7fbff7fffffff7efedf6ff6377e23fffddfebfff0fedf6ffff77f6ffffddfebffff1f6191870cc0d0ccd33254cc54e1be6ebabff72a220aa92aaa0a
  | 2, 8 => 0x49b6f4bf3fe7f3fc0ff93ffc0c1f6191c74cc8d4ccd33254ccd5ec9ffe3cb337bbbbaccdbf332a1f6191c60cc890ccd33254ccd0e1be6ebabff72b760ff92bfe0aec9f6e3df3376fbbaccdab332fe89e6ebfb7776bfe0dd92bfe0e136001c20cc80044533240ccd0
  | 2, 9 => 0x260906dbd5594fd7c55603ffcf01209000088090445332544450c8944ebf377543fd2ddd83ff2c278f8249fc3bcfc3cf0e33c3cf278f8249fc3bcfd7cf5e33d7cfe09e6e38b3372a2208892a220affffffffffffffbbaeedbfbbaff3fe6ffabfff2b777fffebfffa
  | 2, 10 => 0xfedf6ffff77f6ffffddfebffffe9befebfbff7fbff2ffdbfff2e13600100088000445332404450000006dbd5594c00000002aa8fe89e6cbf376763ff2dddabfd2cffffffffffffffffffffffffff93f44fd23ffc01557fffc3fff0b6dd4b40c03c0c03f00fc003f3
  | 2, 11 => 0xfe490fffd5594ffff556c3ffff000006dbd5594c00000002aa8fe09e6820222623777ddfe955701641014040080401f006c001f1278f8249fc3bcfd7ff5ef3d7ffec9ffe3df337ffbbaccdbf332fe09e6e38b3372b332ccdab332ab7ffcb49febfcfc3cfaf33c3cf
  | 2, 12 => 0xfffff9242aa6b3fffffffd557001b6f0002aa6b0000aa93c0000ec9ffe3df337feaa88893e220ffe490fffd5594ffff556c3ffffec9ffe3df337fffffddfff777f1f619104088090888220140000279fc249fc3fcfc3cf0f33c3cffe490fffd5594ffff556c3ffff
  | 2, 13 => 0x81b44e103bb401552ffd83772093f44d923fe401557fffc3fd7027bff249febfffc3cfaf3fc3cffffff9242aa6b3fffffffd5570e09e6e38b3372b777ddfeb777a36490140c0080c02d0024000d3f3fe6ffabfff2b777fffebfffae09e6820222623332ccda91120
  | 2, 14 => 0x1f619104088090ccd332544450c0966e38333723312ccdab332827bff249febfffc3cfaf3fc3cfffffffffffffffffffffffffff0d2190054880d4888220140005e9befeffffffffff2ffdbfffaffe490fffd5594ffff556c3ffff93f44fd23ffc01557fffc3fff0
  | 2, 15 => 0xe9befebfbff7fbff2ffdbfff2efe490f3c91110bfff556c3777afffff924eaa6bffffffffd5573e09e6e38b3372b777ddfeb777a124001400008000050024000d027afb249febbffc3cfae3fc3cffffffffffffffffffffffffffffedd4924222403fffddfc15570
  | 3, 0 => 0x1b440002aa400000aa9000000ffffffffffffffffffffffffff4922b4bf3fc3f3fd7ff6fffd7ce09e6820222623332ccda91120fedf6924222622aa888928000080944e10333401557ddfc37770e9befebfbff7fbfe0ff93ffe0ee09e6e38b3372b320cc92b320a
  | 3, 1 => 0xe09e6e38b3372b332ccdab332a278fb249fc3bffc3cf0e3fc3cf00000000000000000000000000000006db15594000000002aa8ce09e6e38b3372a2208892a220afe490fffd5594ffff556c3ffff278f8249fc3bcfc3cf0e33c3cf93f6ffd23ffeb1557ffffffff0
  | 3, 2 => 0x94400000240000000900000093f6ffd23ffeb1557ffffffff000966000222620000889280000fedf6f3cb3372bfffddfeb777ae09efe38b337bb332ccdbf332ab6dd4b40c03c0c03f00fc003f380944e10333401112ccd83332001b6f0002aa6b0000aa93c0000
  | 3, 3 => 0xdb62bdbf3fc3f3fd7ff6fffd7c5f63b5ff7fcbf7fc8ff03ffc8d81b448002aa401552ffd815520fffffff63ffeb3fffffffffff01f6191c74cc8d4ccd33254ccd56c0bb02dc003feaa80003c000f80944e10333401112ccd833320ffffffffffffffffaffdbfffaf
  | 3, 4 => 0x93f44fd23ffc01557fffc3fff0c9b6febf3ff7f3b92eedbfbb2cffffffffffffffffffffffffff1f6191c74cc8d488822014888501200000088000000220000000c9b6febf3ff7f2a80aa93eaa0c4922b4bfffc3fffc0ff03ffc0f480034b60140302800000c2800
  | 3, 5 => 0xe09e6828a2272b332ccda9112aec9ffefff77fffbbaccdbfbbaffe490fffd5594ffff556c3ffff00000000000001557556c15570fedf6fbfb7776bfffddfebff7efffd4ffffffd4fffffffc3ffff92d44f10333401557ddfc3777001209000088090000220140000
  | 3, 6 => 0x4922b4bf3fc3f3fc0ff03ffc0cf2de6ffab77f2b332ccdabbbaa6c0bb02dc003fffff556fd557fffffffffffffffffffffffffff93f44fd23ffc01557fffc3fff0f2de6920222623777ddfe95570b6dd4b40c03c0c03f00fc003f3fedffffff77ffffffddfffffff
  | 3, 7 => 0xe09e6e38b3372b772dddab772afe490fffd5594ffff556c3ffffb6dd4b40003c0003f00fc003f0ff699fffddd9dffff776d7ffffe9befcbf3fe7f2aa0aa93ea80cfade6fffb77f6bff7ddfebfffefe490fffd5594ffff556c3ffffe49f6e38f3372f33accdab332b
  | 3, 8 => 0x4922b4bf3fc3f3fc0ff03ffc0cfe490fffd5594ffff556c3ffff1641014040080444d1124044d101209000088090000220140000dbf6f9242aa6b3fd7ffffd55701641010000000000d00240005000000240c0180c000000000283dad66fff377f63fd7ddfebfffc
  | 3, 9 => 0x6c0bb02d0003f2aa80003c000cfffffffffffffffffffffffffffedf6ffff77f6fbbaccdabbbafe09e6efbf77f6f332ccdabbbaf000006dbd5594c00000002aa8fe9bef8242aa6b3fe0ff93d54004922b4bf3fc3f3fc5ff27ffc5cfedf6ffff77f6ffffddfebffff
  | 3, 10 => 0xfedf6ffeb77f2bfffddfebfffafedd4f34333403fffddfc3777093f44fd23ffc01557fffc3fff0fffd4ffffffd4fffffffc3ffffe1befe38bbb7bb332eedbf332afffff9242aa6b3fffffffd5570a09c4a00803408020009000202
  | 3, 11 => 0x6c0bb02dc003feaa80003c000f278f8249fc3bcfc7df1e73c7df1f6191c74cc8d4cc833014cc85e09e6ebbb7776b332ccdabbb2e0002b0000002b00000003c0000fffffffffffffeaa8aa93eaa8f000006dbd5594c00000002aa8ffffffff63ffeb2aa8aa93eaa80
  | 3, 12 => 0x93f44fd23ffc01557fffc3fff000000000000001557556c1557093f44fd23ffc01557fffc3fff0fffff9242aa6b3fffffffd557093f44fd23ffc01557fffc3fff0fffffffffffffeaa8aa93eaa8f278f8249fc3bcfc3ff0ef3c3fffffffffffffffeaa8aa93eaa8f
  | 3, 13 => 0x93f44fd23ffc01557fffc3fff080944ed2377c01112ccd83bba0fedf6924222623fffddfe95570fffff9242aa6b3fffffffd5570f2de6ffab77f2b777ddfebfffae09e6efbf77f6e2208892aaa8f4922b4bf3fc3f2a80aa03ea80cfedd4fffd57d4ffff55fc3ffff
  | 3, 14 => 0x12090c34cc8d4000220148885e09e6efbf77f6e2208892aaa8fe09e6efbf77f6f332ccdabbbaf1e4191454008d488d0025400d5fffffff63ffeb3fffffffffff024090000c0000c0280000000035b62b5ff3fcbf3fc5ff27ffcdca09e4a08b2370b132ccda3132a
  | 3, 15 => 0xe9bc4ebfbff54bff2ffd83ff2e1761914048889400d2225400d127af86dbfffbce828aa832aa8ffffff9242aa6b3fffffffd5570e09e6e38b3372b332ccdab332ae09e6c38332723332ccdab3128fedf6f3cb3372bbbaccdab332ab7cf8b49fc3bcfd7ff5ef3d7ff
  | 4, 0 => 0xfffffffffffffeaa8aa93eaa8ff2de6f38b3372b777ddfeb777a6c0bb02dc003feaa80003c000f278f8249fc3bcfc3cf0e33c3cfe89e6824222623ff2ddda9552093600fd23fd801557ff6c3fff04922b4bf3fc3f3fc0ff03ffc0c1f6191c74cc8d4ccd33254ccd5
  | 4, 1 => 0xfffffff63ffeb3fffffffffff093f44fd23ffc01557fffc3fff06c0bb02dc003feaa80003c000f00000000000000017006c0017093f44fd23ffc01557fffc3fff0fffd4ffffffd4fffffffc3ffff4922b4bf3fc3f2a80aa03ea80c01209000088090000220140000
  | 4, 2 => 0x1b6f0002aa6b0000aa93c0000ffffffffffffffffffffffffff4922b6ffffdbfffc0ff03ffe8f0000049b15414000000002a80ce09e6e38b3372b332ccdab332a4922b4bf3fc3f3fc0ff03ffc0c80966e10333621112ccdab33206e09026dd4194fffc55603d7cf
  | 4, 3 => 0xfbfeffffbffffbff7ffffffffe90504d92014400003001c0283000000000000000000000000000e09e6e38b3372b337ccfeb337a93f44d923fe401557fffc3fd70fffffdb63fe6b3fffffffffd7092d44fd2377c01112ccd83bba000000009c0014c00000000000f
  | 4, 4 => 0x93f44fd23ffc01557fffc3fff0e09e6e38b3372a2208892a220afffff92deaa7fffffffffd557f6c0bb0240002b2aa80003c000080944e18b33509112ccd83332a01b6f0002aa6b0000aa93c00006c0bb02dc003feaa80003c000f4922b4bf3fc3f2a80aa03ea80c
  | 4, 5 => 0x4922b4bf3fc3f3fc0ff03ffc0c93f44fd2fffc0d557fffc3fff3000006dbd5594c00000002aa8f012096dbddd9dc00022016aa8f00000000000001557556c1557081b44e923ff401540ff903fe00ffffffbfbff7fbffffffffff7ef2de6ffab77f2a2208892aaa8a
  | 4, 6 => 0xe09e6e39f3376f332ccdab332fe09e6820222623332ccda9112093f44fdbfffd4d557fffc3ffff000006d215580000000002aa80e9bef8242aa6b2aa0aa93c0000e1be68202aa623772ffda95520e9befe3cbbb7bbfe0ff93f760affff6fffffff6fffffffebffff
  | 4, 7 => 0x1557556c15570000000000000000000000000001f6191c74cc8d4ccd33254ccd5012090000880900002201400001f6101c74cc844ccd33240ccd5ffffffffffffffffaffdbfffafffffffffffffffffffffffffffe89efe3db337fbbb2ccdbf332e
  | 4, 8 => 0x445112404450ffffff3cbbb7baaa8aa93e220ae1befe38bbb7bb332eedbf332af2480ffa95590b777556c3fffa5f63b5bf3fc3f3fcdff27ffc5cfffffffffffffeaa8aa93eaa8f01b6f0002aa6b0000aa93c0000fffff9242aa6b3fffffffd5570
  | 4, 9 => 0xfe490ff6155803fff556c3fff092d44b40003c0001700fc003f093f44fd23ffc01112eed83bba092400fd215580000000002aa80ff690fffffd94ffffff6c3ffffb6dd490000240003f00fc00170f3fe6ffabfff2a220aa92aaa8a000000c3444844000000008885
  | 4, 10 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffff92400900000001557556c15570db62bfff3fdbf3fd7ff6fffffcfffffdbf3fe7f3fe8ff93ffc0cfe490fffd5594ffe855003fe8fffffffff3ffff3fffffffffffcdbf6ffff3ffff3fd7ffffffffc
  | 4, 11 => 0xffffffffffffffffffffffffff93f44f103bb401557fffc37770b6490b40c0180c03f006c003f3f3fe6f38bbb72b777fffeb777aff6bbfffffdbfffffff6fffffffffff9242aa6b3fe8ff93d5400ff6bbfffffdbfffffff6fffffffffffdbf3fe7f3fffffffffd7c
  | 4, 12 => 0xdbf6ffff3ffff2a80aa93eaa8cfffffdbf3fe7f3fffffffffd7cffffffffffffffffffffffffffda400fff155943fd7556c3fffcfffffffffffffffffffffffffffffffffffffffffe8ff93ffe8f0c0190054000d4888000140005fffffffebfffbbfffffffffffa
  | 4, 13 => 0xfffd49242aa403ffffffc15570ffffffffffffffffffffffffff93f44fd23ffc01540ff903fe80fffffffffffffffffffffffffffffd4ff63ffc03ffffffc3fff0dbf6ffff3ffff3fc0ff93ffe8cfe490924000002aa8000000000ffffffffffffffffffffffffff
  | 4, 14 => 0xfffff9242aa6b3bbaeedbd1120fffffffffffffffe8ff93ffe8ff3fe6ffabfff2b332eedabbbaafe490dbf154143fff556c3fd7cffffff3cbbb7bbbbaeedbf332afffffffffffffffffffffffffffffffffffffffffe8ff93ffe8ffffffdbf3fe7f2aa8aa93ea80c
  | 4, 15 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffff3fe69202aa623777fffe95570dbf44fff3ffd43fd7fffc3fffcff6bbfffffdbfffe8ff03ffe8fff6bbdbf3fc3f3fffff6fffd7c93f449002aa400000aa9000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 639 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 639 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 639 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 639 then wireAt i else 0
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
  | 5 => 1
  | 6 => 171
  | 7 => 996
  | 8 => 612
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x633a3d98
  | 6, 0 => 0x61190ac95cd8e8ee5c3c88615b97ee1d5960bc7458423f085397152b523f5a27514164324f1223674eb5e7be4e96d5f94d9827f34a27dac549a94e0048772ecc4651b5ae454da5af44b42c654483c76c442f1a904267b6d2415d665b3fb9997d3f07e1ff3e2824f73dc53ec43d1231a93cac987d3a9adec636b1cc8836a1a54e366fd6a235d672412fe1b5352d2b59232bc501ec2aab85792675aa58261ab0d2226418b221fe232b21b7d72220e86e151f76d1001d633a601c9472461c1d82981b96c3df1aa19a4319bbb2ab1566d49c155cab2713ecee3512e4eed30f67e7640f16fb550e2fd3130c0a59f509d210e408064d68065386dd047c4d10047958ca
  | 6, 1 => 0xafab41edaec49d23ad00e8e6a9f3d39ba67c8fdca671f789a4854a1ca45716bea34ecff6a1cecdb8a169a27da09c37de9e1be2129db8fbdf9d588c439d4fe2be99c2d55799259f9c943b8237932ba7cd91cbb4bc8f9c22a68f71a4c18ee5be638eab4ff58d338c9b8c339bdb895eab6788f4729688c4b2de881bd40187c0a39287bf3dd183c101a28205853d817bd17a812efffb80846a69805dea247f54d1e87f2d6e337d4c6cc57bea158a7ba217f97b26f3a77aa4ea557a5efcec79af6fc678963bc975303ff97376e277714a9c656fb00c236e8238a46d3ba9c16bc6f9e5669638c2666c8fe766038cc46458e7ed639e8d296360bd3462ffa7c061a1a2ab
  | 6, 2 => 0xfe1c03edfd98077dfb0c773cf9aef53ff77cc70ff4616d0cf1eaa9a6f19da6b8f1868883f14572d9f0de5299ec261583e954f971e748449fe6e12b12e4f32b28e399db1ce3805f3fe2e1f5badf295f8cdaa721abda258844d9946ef7d7eb2229d6be0f6dd65f2a26d439b108d3310f6fd29c27bfd08418cece95a2b1cc0c2b24cb78c11ac681ed3dc1bdee8fc0cdec64bd58f4f8bc3879babab405a2b47fbb78b36e4454b1841617b148cb36
  | 7, 0 => 0xe9bbe830e0bb6c30dcbec5d0da8d0900d8014360d69f8b30cf5c3750cd142340c902a490c51f0e90c451f2e0bffd62a0bb16cc90ba10a2d0b5267ab0b4e86960b4428630b2a34c60ae507220ae101ee0ac65b250a6775ad0a448bfe0a35e04f0a27a3d70975d7d208ff991c08d2564308c240fe08b20ca80877477e0792a6530728576d06702c4b065386dd061fa530060df97305f64e7405f4b6be05d5d5b505936841057547160562d82e055d923e05154b0104f27c6e04ea104704e05b2604b784ae0469870f04597f0c03ac647f039d8bc80313334202fecccd02f6ee5302e8b61002dd72760285c8da01d9bbc601c8edaf0162624000e3454100ab292d
  | 7, 1 => 0x20cdd00120ae55402095c482204a2fe5202c095d1fc36eba1f5c86281e6fda161e4bb9171df3caa41db97ebd1c355ec21c0f84c21be5404a1bad57cd1b69c1021b5a390f1a82b8fc1a7d1fc81a1cd7b01a05dbac19832d15196f8b13193520121931313f18780cfb17fc2e0c179f56e0178e88c9175808f017219a4d16db87d516d9da4616ba2c2216672ff01629b54d159ab24e152e337514eff6b114e04d8314c20e4a1467593813b644a213a5768b1268610c124b489e12344f221234125412244500120d0f3e11bef23911baf47f11452137110d860010d8fc0c10cb24df10b7f35f1090d49310215d4f0ffd77280fd0eae90f9d2ef00f9d2b490f34d85c
  | 7, 2 => 0x2eecde952ea2529b2e8bd2fe2e7a9d432e51cea52e44bd4a2e1b1a982e17c79a2dd1e7c02d3c4e342cbc7aba2c7c665d2c3280dc2beec9102b6264c42b2ee6b12a9d14172a838c252a6230c029ffda8d29e0b7ed29d8b8d129ce02d529a144a8296ceded294ccd7228e9e73f28e7344628a5e6ce2899f5ac283e128928370b7227daf6192795f4ba27848d532773b8db277030e42763609f272a958826f2287626cf67d32690bff92604191425d99be225b09a14259602d12592bbe82551c1ca254d36b02520698c24a7126b23cbd7ca23bd7fd6230fb7c522e2f89f22a7adbb222e29c8220049b521b89a8621aab8b821811b9d2179fbd5216f5119213bcf58
  | 7, 3 => 0x403b1c194019330d3f939def3f341a963f0028873ed3e4373e9e3d9f3e7ea2cb3e06d4c33da1925e3d3953f53c799cf33c3132a73baa8bb13b28c4d63b175ce43ac8ab9f3abf5c353a12801f39ab11f439a231d33975eaa0396d524c395041b7393070e13926d0fb391876fc390fc926388b98203878e26b377e35a03734ec33372e4aa637235dc3370cfcf836e9b4de35c66e153524f82634ee810e34b1ebf2347febe2343c79b93435bb9833b233f733acb2ed33a14aa8334bd9f533444f00330fd5ca32607e9c325fc72431b11721318162f63151dea330fc9c9530ea050630cc821c30be633530166e862fc206492fbed9f72fab20bf2f996bda2f360500
  | 7, 4 => 0x54a85da15498acb35459f5dc5442c47553f4d42853d69f4a53ba1c8252e70f8f527fbf77525990e151b27c0b515f634650f773b750dcb16350705f9250216f3b4fbbe0534fa9cd984f9b58fd4f794c924f3b85ba4f29e0d14f2366ae4edfaee24ed921a54d9e9b624d9b1f0e4d5727714d00fea84bc22b444b96cca04b52737c4ad8304c4a77870c49d14abc49b20cd0497468f2494dc8ea49247301491384b748eba98648d1af4748a074f04842a79c471f10cd468e74ce4637ed5d4636600c46250cd245805f4b452fd3f844e89d09449786b1446036eb443ebf0243c02be14345d1d1426691544238d4a8420d37044173eeaf41665d3f413e9ec74062af31
  | 7, 5 => 0x630a18df62ccf2c461f528b461b55607617c7006612176f46107235260b4ef9f60946d55602730d05fd8f5d75fc444005f77a7ea5f4ccf1d5f16acb45ec9c80b5ec9502f5ea340ce5e7a48b85e77ec1a5e0842b65dbf7c615d81b6995cbea7345c6f06355c5e381e5c37febe5c240b335c19f3645beaa7ec5bd7019d5ba40c035b72c7095b5bdba75af9d14a5ae429bc5a5d21cb5a5679105a25d2055a1f307859fde2ca5991bd9f5991b0c8594aa4c2591952a058ff5b2158b753e7581ea643580195ae57bbc01057b36da45708b2f556b3e7e056a319c956740f8d563cbfc755e1adfc55cf124055be50ef55919f6c5584b287555b6abc5504e78254c5c3a1
  | 7, 6 => 0x762e75cc7570a549754a76b3746f14e67468dbe8743ee0ce73e0f255737a66e67378819a736e5d0672fb49e772f8aabc72c5d439729ab36a718fe5f471809d01714a9c65708f8134708c04e0707fc9aa705096566eb5dfa46ea37a076e354fdb6d5cf94d6d3864836d25bd346d0f56f16cec92016ce793366ca2f2a26c543ca86bfb4b7e6bdbbe3f6bc734426b86da486b606f4e6aa272886a77f3216a73980169d17f0b69944ca7692745de68cf74db6889e073679e9220679d2e7c67886c836770f194670e1cb866a5e3ea66991e53668ca777668c1d89666906cc65cee4de65a550f965a07173655ad61764e9940363e0daa3638ebfe4638280e9630f3999
  | 7, 7 => 0x868e905285bd7b318550838c85325e8684b70d6c84a63bd9847a429d84634d44842f58ea83f37ebe83bda70983b60a8a83b5fb2483ae5f9e835d25dd82688dbc817ed1338168d1ec815e45788120cad580b062338096d1e37fefb15a7fe70c397f7740317f6643967f34ac6f7f19fcc57f16c98d7ea82eef7e36f1407e15482a7dfe23147d573e807d4e079d7d475ee27cea26557c4de4f57c049b887bce67de7b3c6fc47b2cdee67b205a2c7b0f8c157af6e92c7a71e2597a2bede47964f55f79405c1378d5104f78af36c1788830f1787729be784311967806fab377f5cd5477dab3ce776d562d775bb9297752afe976cf6a3a76981fb576497d33763b3deb
  | 7, 8 => 0x9757991a97457b0a96657f09965f42d8960e62e59606b4f094d7cd7594c5185d94640375943b8237940b350f93da54a1939604c39392007b928f3749926ace639267466c9221ab1091a1805b91945fd991748ace91607a009117501e90f27a0090efb96090b7a4a590a7af9c9085ce4d8faa386b8f9cdb348f4c2bd98f4736618f0d1f5a8e5016ba8e1b7a948da15e9c8d32f1478d0967c28cc75b0d8cafb00e8c692abc8c1de0528b41cc588b41456d8afb01f28aba84428a6c67b38a4cadd08a11c34589a8159289a68d6f898c180c8959ec9e8949df0989260e2888eae02c88b09445883f344587e640478746381b872c744a86e6368f86a6bff686974204
  | 7, 9 => 0xa454e127a44f2b4aa447573fa411b0a7a3ff13cfa314a13ba30a8dd4a2d7f20ba28cf627a2754b28a20951b7a14e09a6a11191f4a0ef8ea5a0d8e4b1a0ba5741a0b572eaa0331f3ea00a0aa4a00816c69fe9ec669f73db939f55cc2d9f2cd1209f15a4db9ef5815a9ee8402f9eb668fa9ea3e3e99e9860309e57715f9e3579fd9d826ce29d693aad9d56dcac9d487c209d1cd3b69cf576d99cb6c4159c9b90cb9c6c5b109c542b6c9befbcf09b99000f9b69b2ca9b680f909b3a01d29aff38ec9ab5ef7f9a9a9c9d9a9081629a53094c9a3a2cdd99f2fabf999ffc31999572f6998905879971b2cb993a6305992c23bd98df513a988348d2981c1dba97f1a088
  | 7, 10 => 0xb5f12616b5cf45d4b55bb435b5582c3eb51290e2b41b8889b3a760c3b37d6ce8b363f10bb2de4f3db2bc8906b2ab3aa7b21132e4b1a695b8b1209a82b11c225ab0b93c27b0b64245b0986419b03607c1b0062f0cafa095e0af67e2a1af44bdc4aedcd46bae322b3fae1cc239adf88a58adab6a14ad5da6dcac65906aac52b293ac2a84c5abdbc5feabc3169aaba17a17ab7fb32bab658904ab468195aaa39cc6aa8ab377aa66fef0aa5056b2aa1d5a1ca9873909a975b853a96d16baa9430d46a8dc3fafa8b0567ea84fa4dfa830697da7d3d57ba76b286fa73cfccca6b3d68ea6b39975a6a1a139a67bea5ba611727ba4f402a5a4bc5e18a48eb513a48c7509
  | 7, 11 => 0xc4c92326c45af3f8c439c78cc412c2bac4106828c3f6374ac3e25d53c3d0f86dc3cfae4fc2f8ab36c295c503c28dedf6c25b691bc21db6f2c1e2b7e8c1894602c1816788c13b6b54c11c134cc0f7b388c0f31e4bc0560409c047c27ec03691f8bff94b15bfee87bcbfc0ef26bf9eb5febf16cc31bebb03bdbe70644dbe28080dbe0edd4dbdde2517bdaed146bda6d551bd816734bd7b3ee4bd492427bd343ab3bd0f724abcc831c9bc62989dbb1884c3ba5aac42ba28122bb9d0372db99d2edcb98de3f4b966b376b9388b3db9113bbdb89c9b0fb846c6edb8326cf4b7f81430b7c8b347b7b5fe2fb777c4cfb754e947b725aa10b678c9cab6783b91b6223002
  | 7, 12 => 0xd654ba97d6377cd4d621e117d5c22955d5998810d5221d85d4f9c91cd4a27a0dd46a1c4fd45cea96d40fa247d40d082cd2a1eb78d2053240d202e162d202a09cd1833311d13e5980d04e8caed020475cd008803ed0070b00cfcce651cfa4cb5dcec838b8ce763cc4cdd59e19cd88a925cd7b9949cd3d5fe9cc669e25cc478247cc3dd6abcc37351ecc15e770cbc0b069cb214f4fcb1e4658cacf588dcace491fca1b98ddc992870bc9544dabc952a32ec90232ecc8bb1e6fc8a5addec86f33eac8673e74c854c46dc8024131c800b15fc76058dbc7383d11c6ebced0c6e1bd74c67ed741c65cab4dc65ac91bc65511a7c5cbca26c57678aac56630fac53386e3
  | 7, 13 => 0xe4b2b810e48b1455e437719be43165f4e3d1af63e3a2571ce37f4679e316bd54e30f56ece2e37376e2a785dae2a40986e2134819e1ed1569e1a96f2de1a18727e13c0a65e123dac1e0cf0ae9e0786e89dfcc4edcdf6a9961df5e8ecfdedfcd84ded807dddebaf748de717c6ede6f68a2de635fcdde1a2cf5de181935de096a95ddf25f6fdcc11cffdc8ee90edc77b289dc536908dc3ecb7bdc1e7956dbb49797dbb46fdbdb80ec10db640746db3f4a84db126aabdae8fa02da925f1dda2b0fa7da208f12d9d9559ed9c5ebe6d9a07129d9946ef7d9541a87d92c6563d8c02ba6d8b3a6c1d8540ed5d7e9df34d79fc674d7494f29d7244ef1d70c6e5bd682427a
  | 7, 14 => 0xf4737d4cf473714bf4182a96f39be306f380d692f3643e79f30456d4f2c866d9f2840f3ff2426102f23eb278f23d4da3f197618bf1558e16f0b490b9f0b3f493f0af8180f01e2c64efed1434efb7bd87ef660c43ef5f6388ef5a62ccef55f99ceee682d4ee543b65ee4424d3ee0f2c2aedd6913feda63b9ded853575ed2790bbec95637bec581153ec3446d8ec1a55b1eb7cfa05eb7388ebeb5b6847eac73b67eab87239eaae415dea0dd1fae9d2a346e99f4477e9608915e8d49d57e8b96856e8314373e7f9ecdfe788a9efe7627b59e75ca57ce744fa7de70272e5e7014dfae6d02b6de602ac70e5e99108e5cf861ae592816be56d3d5be53c10bfe4d7559f
  | 7, 15 => 0xffed5e5cffdf9f6affd52eb8ffa51c9eff6babe3ff68985bff27f417fefc7330fe891603fd3b8b21fc6ba056fc1d4b35fbdf11d5fbb3eaeffba17b77fb7b65c8fb762a92fb71f144fb48ea22fb44f4a7f9ff19d6f905cab7f8a2bf48f88a6de2f882ce78f7cb9982f7c4f1aef714f5daf6be407ff6787feaf5ef30d3f55246cef4f61812f49da2f7f4809262f47418e3
  | 8, 0 => 0x1afe2ed51aea0a4d190c087619056fde18668b021795e897165c07191583786213f1825713741cbf12dcf80212afea601203cd3d12034bf411aa665d1134d98b11337061100673930fd78a7a0fc3b1df0f8b0a810f5b4b4d0f3fa5900f3ad1d20f3808bd0f1efb710f0eb80d0e1ba54d0e0815b50d82bce40c773f860c5d09e50c0d30c80bfe0a830b907baf0b0c56a20a7084620a39349c09de22d1092d7b5908f35af2089092cb088e2d4807db97c807c4f17b072f7f9a069910f8068a02260681adb40611f02b060e483705dedabf04d9263803b7b653034fb32f029f3d0302364b0c02259117021425eb02073845011ae94c00e490f200e34df100ddf2a3
  | 8, 1 => 0x330fd5ca32f7a62632ebe777327bf0533209bee431cd2cc2316461b030290db42ed6cecf2ecb0af82eada9342e8161812e5ad0f42e4d59812dbc729b2d9c2f0a2d616a342d4e2c012c76797b2c75d4d22c1b908a2c07c3d52b6276682b44983c2ae1f8ba2a709c152a4383fa29cf964b29c146902993b03c298a64c9294fefd22946da2728d33cda281f54352795f4ba2770017727335ae825c7729b254a64ef25050bbd24adcced247c3e7f2406283b23d66c0123d4433c2386ef39224ab55921bca95921b11340213adaef209f67772073dbac204a08291ee09f861e7a9e281e1f0c7f1dedaf2f1de9b2d51cf51ab41cca14431c4f9d401b7a5e6c1b5837d8
  | 8, 2 => 0x4f47666b4f402cf04d1f0d0a4c197ce34b8bd08648729a87479eb2bf4729fcca4719203d46a00c7e46710d20455186bb44fac76444bce07c44a1f9124340ea8c43007ac442a966054210a9cf416b83fa412e2e3141082a1640fbaa51404f1c0b3ff68f7c3f4c73e93ef803273ed3e4373eb9d19d3eaffdf93e95daab3e26646d3dd234a33dc259163db6d5af3d79f0be3d4653de3d421e443cecc7523cc3a4413bec44403b860e3b3b7a38d33b6203c23ac240543a9b4ae03a93fdb639b9f00639b58883393070e13918c5e238e13390386f3fd6378e462f375cae6737599ab23740a3f836b8da2f367490733670394336650291360eea8235758c3a3415ef49
  | 8, 3 => 0x6820446d67fd978d670c27f966c3c216668492776673a3f365b7cff0653f8376650d018564fe0ced641f140363e0daa3638ebfe4638c7ff96388f31c6379968f62e4a82462e1516562df2e22623d59bb61c4ca0961aab76f6123ef47611f4c9560e2837260de9ed760c7cc8760b4fdac5f42f66a5f0070025efb95e65ec0a0d45e9179445e76f40d5d9313835d85382e5d2251fb5c6f44e05c09abb45c0969285b75e7395b642e405a9e160e5a85d80d5a3189ca59e10fc7586cdc5d5843cc145759a0dd56f6dacc56e8bb23563eb45254faa4b6548865cf547a381d53a138d552d9dbb352c743405288adbf528778155214412e51e8ca485169f3c25146eedb
  | 8, 4 => 0x8033a9f3800163fe7fd0a08c7f3218677e66cd0b7e439ce07e22d36f7e1a41d17df89e587d8efbe07cd1c3137c5139427c35fc257b4906297b42f7367b34b1e67b0689127a915ed17a73dcc57a71e2597a5260d57a4a86af7947844078e8b0d5789c2ad676f5200b769239d875f5044775df2cbd75835276757c98e975799391755088bc742490e173f5bfea73e2a59b73d84285739aba4d723112c2722f1a6071ed8a39716e180b70c409cc701cc08b700d6a296ff842d26fe334a96fdeeb236fc23a426e99fac66e6019a66ddf9bf86dbc6b376c6fb5386c53776b6c3fb0cc6c2af9786aad1ab56a9ca6ba6a08f33d6990f250696c7d4d687be4eb686b79bd
  | 8, 5 => 0x9ddc40279d99e6009d4346a79c2db8489be8037b99f3538199e605dd99b0d3c29980045f988a940b9856c76d976cea5a971d1063971576b396d0746a96bfd52d9676bde996598bf095a5e4029501a08594964da3946db52f9462b9ff943c37c094228548936e5d7d92b76c1d924c0e44904481bd8f532f108f0d1f5a8e6174548e53f6198d9263128d8d8c8c8d6196138d2ca4e58cf9d90f8bf9ac1f8b411db18b240d1c8af104c38916220788e0c85d8870e3ea87eccaff87d44ae6878bfb7786ca8c49869920c38679d8ee863e8dca860986fd85096e7584c7ef0684515c62843c130382bdd06b82912c5381825f1680f86743808328c380761e008059a252
  | 8, 6 => 0xbf043721beaa9bedbe46a967be28080dbde04f65bda79e73bd343ab3bd0b56b6bca839f7bc493651bbe65413bb3c7291ba5dd02cb9b6b765b94a71c2b8d96746b893fc46b873dd03b6b9fdb8b5f3d32ab38388a0b288bb04b1c03c6db1209a82af18598aaec60e88ae42d19aae320383ad2b887facd12ef0ac905a35ac857047ac36fad4ac0707d9ac03c689abd1ae2fab658904aaab0016aaa5def9aa0ea173a9dcb0daa9873909a8adeb37a89c5e09a87d0737a873edcca854886da7d86a90a7d6ccb2a7b45779a787170ba4b1058ea493f4f9a4219285a3bc95ada381d7eaa250b03aa1f93924a09966279f796eda9f665d639ea809f79e6b37349e2ebeaa
  | 8, 7 => 0xd6d9413cd63718a9d6069045d5785759d56e1b5dd513ef94d4555e61d3dcceafd3c2bc15d33ae6d7d3360f72d2ef6187d2cc32a8d20732cdd1bad79ed12c9509d0a04b2cd08ef8b3d037d80ccf56029bcf2bfc21cee4c0d7ce21b05acdd866edcd2c68a3ccf611f9ccaea0ebcc498e70cbf8a2e1cb9ed109cb644391caff024acaea6e3dcacc134fca6f605dc92832a7c8d4d1d4c88e04d1c7b2b977c7a1eb60c712a95cc6fce2b0c6961c3bc665ab70c65c11b6c5d12534c57106b6c541960cc401c7bcc3fbbc62c3c94e1ec35c2706c32161ebc31a71ffc319c056c28895cfc2838668c267a10bc1c961a3c1a17268c007f3c7bffa6377bf932072bf203be4
  | 8, 8 => 0xf3af6996f39a63bcf28e22a6f2721ab8f1c13b9ff1551f9cf110d2ecf1009c85f0cb414af0c94cbff07ed1b1efced22eefbf048eefa70086ef463ff4edd61869eda38237ed4cb68cec628b55eb9a0147eb693e5beb5d2db6eb2abf7bea52f08fe79942e3e7919837e7484ecae682d354e642a797e5df0074e5b9d19ce4f1973be4c3df4fe4491768e43e99c8e42de242e2b31bb3e2a438f4e2699555e11b01c6e10884fde052c65fdffc3c88df80c0bcdf752a01df3041e7dd4e61d9dd2676c2dcae7700dba8f6f6db22e5a3da3e4308d9ce1a0cd98aad38d980a4dad9572f2ed8a178c2d866e599d85ec19bd76b586dd74a8cf3d744e4e4d7202886d70629eb
  | 8, 9 => 0xffa59132ff59cf87ff4ee851ff42f187ff26a433ff1600c5ff11ddb5fdae81a5fcfd74c7fc481500fbd7cab9fb7f6cb6fb7dff07fb692170fad91c3efa8ae9a3fa3b72c5fa0434e2f891dd94f889789af83aaf27f7e6f7f4f7965a78f6b1a46cf649ea54f6288c93f61b22a4f4ea3e47f4e5aef1f4d53b27f4abbd70f4985f28f42190f3f4063ffcf3f7ad9df3e99500
  | 9, 0 => 0xfbb07c3ff98822deddcd7784cd087d4bc56e85b2be137c31b398956eb2f317faaa179779a31aba409222e77090a7af9c85e9baae7b9511f563e0daa3586cdc5d4328eb013f2081f1343d60ba2efa422725b09a1415d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x151c836414400
  | 6, 0 => 0xea21a861800000000420404003cc418260001940284130000e41b20a1800065054304c000190401a86000194150c1300000c0a84a1800043194434c000228c422a6000000000000020007310609800015014154c0000280d0a860001d4614c1300008c190429800007994104c00000cc4182600018442109300000e2282a1800005054028c00000000210202011c21484300008e1aa6a1800047181314c000390c098a6000114631153000009310609800072181320c000228c622a6000188354c1300
  | 6, 1 => 0x9310609800043588304c0003282a18260000c82604130000ea21a8618000720d9400c0000000021020201d4614c130000641b240180000000042040403906c828600011c35454300000000084080800000042040400a86c828600011c614c130000e430a609800075185304c0003906ca00600001e620c1300008e12a4a1800003988304c0002386a9a86000188650c1300002e328209800004988304c0003106498260000dc620c13000003310609800032080058c000100640a8600005565041300
  | 6, 2 => 0x840808000000420404000cca0826000188624c1300008e1aa6a1800015014350c00030884212600011c354d430000ca0a8609800047185304c000228c622a60001d5620c130000e430a60980002001a320c0002384290860000c82000630000ea0b2401800075185304c0003002a0aa60001c8604c830000c402c609800005054038c0000a82c8286000188150c1300006eb10609800005594104c00003cc41826000185620c13000082310829800062055304c00000000210202000000108101
  | 6, 3 => 0xe41b2801800001988304c0003a8c098a600019442109300008e30a609800004994104c00002cc418260001c8614c130000c221084980000000042040403a886a186000188150c130000641000918000200c9320c000228c622a600011c21484300006a328209800045188454c000390c099060001c830415300002a3106a9800075185304c000000001902040115620c13000000000840808015014048c0001902c90060001d416500300000f310609800025118254c00000000210202019403841300
  | 6, 4 => 0x6a2306a9800003988304c0003a8c2982600018c4511530000c0190429800001988304c000232c418260000000010810100641b2401800005988304c0000000021020201d4064543000000000840808062054304c000238c298260001c8614c130000093106098000720d9400c0003002a0aa6000104621053000062b1060980007510d430c0001a8c41826000095620c130000e41b20a18000700c9320c0001906c9006000000000000030007310609800047185304c0001906c90060001c8614c1300
  | 6, 5 => 0x720d9050c00002cc4182600001e620c130000c40a8609800065588304c0000000021020201946544130000e01aa2a1800041188414c0003282a18260001c0324c8300
  | 7, 0 => 0x2302090000000852108000000c418240000000540a200000000009081000001201880000000001c2040000068c8200000019203100000000000000400000000000200002600e20000000002a081000000000000800000d1824000000320062000000000050810000000000008000000000002000046095200000000000000000011445480000006c81440000003040620000001b280100000000000000000000000000000004540a200000001440100000011830480000002a0aa400000000000001
  | 7, 1 => 0x22a8010000000123048000000000000020000324c12000000302641000000000000004000064182400000000000001000018203100000001201880000006a9a8400000000006102000002407100000018141080000000100c40000003240e20000001b240100000009800880000000000000000000640a2000000000000000000000000004000000014204000003806200000000000001000000000000400000000000400000000000100000006408100000c103880000000c9a8400000065041200
  | 7, 2 => 0x1850588000000ca21a40000000645420000001302090000000140588000000070824000000620c120000000000b081000000a30480000002a22a400000020054200000000000001000000e304800000000000004000036414200000000000000800000a03880000000001420400000000e10200000282a10000000020388000000000a820400000000a10200000000000080000c431480000000001c20400000001610000000000000100001883048000000ca182400000010406200
  | 7, 3 => 0x1000011445480000000000000200003609520000000000000100001883048000000c221a400000035480200000012a0110000000594008000000c421a40000002549420000001aa0a100000001505880000000c8a840000000000610200003188290000000d902880000000002c2040000000000020000310609000000018038800000000000004000000006102000000000000800000000000800000a8a840000004541620000001000b100000018045480000008c1aa400000000000001
  | 7, 4 => 0x3460900000000000000800000002c20400000280e20000003086a90000000c10488000000c0908400000035041200000000000001000000005840800008a22a4000000365002000000000000000000184354800000000000002000002841200000000003081000000000000000008680c4000000620c120000000000000100000d400880000000000c204000000054102000012a20900000000000000800000500c4000000000000020000000000010000185304800000001014400000000054102
  | 7, 5 => 0x10000012038800000000000004000040006200000000000001000000000000400004c0044000000600552000000032051000000000000000000086982400000031441200000023001100000018442480000000002c204000015406200000000005081000019410480000008681c400000032412200000003209100000000000000000000518240000000000000200003084a90000000c80488000000649904000000048062000000310609000000002314800000000000004000000000002
  | 7, 6 => 0xa820900000000000000400000a01c40000000000000200000b20a10000000d905080000000c82440000002540a200000000007081000018530480000000720040000002000620000000000000080000121048000000010a84000000154c1200000000000001000000000000000006499040000000640a200000000000000800001401880000000918240000001540e20000000000000000000120188000000000000000000000000010000024011000000000000008000082a084000000354d4200
  | 7, 7 => 0x800018105880000000b182400000000000002000018a05100000000003840000000c8a8400000060416200000000000000000000004840800000702c40000000005410200000000000080000543048000000c4182400000005841200000000000000000000000000400008c1aa40000006141620000000000000080000d402880000004001c40000001500e20000000000000100000000000080000000000040000000c8102000013020900000000003840000000b00c400000000816200
  | 7, 8 => 0x18862900000009505880000000000000200001500a200000000000001000010d43080000004019040000004341220000000000b08100000000584080000000a8204000002841200000000000000000009515080000006a200400000016480200000002405100000000000000400000000000200000005410200000148010000000020288000000c09904000000000000000000000000008000185058800000000000004000000108101000012a801000000000320408000000000002000000016102
  | 7, 9 => 0x2864100000018830480000000c8a84000000050062000000000000010000000018408000000000002000040012200000031082900000001a1508000000000000000000624c1200000031060900000005431480000000019020400006311520000000000000080000180188000000090aa40000000000000000001a80b100000000000000000008c004400000061109200000032860900000019401880000000b0144000000600d520000002108490000000c54008000000c4182400000035054200
  | 7, 10 => 0x800000002840800000a80c4000000420c8200000002c80100000018835480000000102c400000015041200000002807100000000003840800000000c2040000604c5200000003420900000000000000800002c82840000002001220000000242a10000000c920080000000001c2040000200c8200000022a03100000008001880000002a200400000000854200000000000000800018043480000000a02440000000005410200003288490000000c90508000000ca004400000031416200
  | 7, 11 => 0x3020b100000000000000800000000000400000641220000001aa6a100000000005840000006a80440000000540e20000000282a100000018445480000000000000200000000000200000a80b1000000000038408000000000000000000000001000022a60900000000a30480000004000c40000000640a200000002c20900000010d430800000000000002000000000001000022a0710000000800388000000001902040000000000020000028031000000012058800000000000000000000000001
  | 7, 12 => 0x4000000000002000036480200000000007081000011821480000000000000000000000000000001926410000000d904880000002c9004000000000541020000000000010000000000004000000000002000002900200000000000000000018143080000000000000200000000610200003106090000000580548000000c098840000000000000200000000308100000000000040000000000020000354412000000000000000000000000008000000000002000030415200
  | 7, 13 => 0x7081000018841480000000d0a840000000510d200000002c6090000001884348000000051004000000460c1200000000000000800001935080000002a0aa40000000000000200000006408100000180188000000c622a40000000500a200000031060900000019401880000000b0144000000150c120000000000000080000d515080000008c12a4000000620c120000003108a9000000000150408000000000000000000000002000032886900000019504880000002a01440000000000e102
  | 7, 14 => 0x9081000008015480000000b2004000000620d520000000002a081000000e01880000000101c400000036081200000000000001000000002840800008a82440000002001220000000282a900000001801880000002080c400000015100200000023020900000001935080000000a024400000021484200000030264100000000004840800008419040000006500220000000006408100000d50288000000c0192400000000000002000021a40100000018141080000000100c400000036480200
  | 7, 15 => 0x5081000008015080000000001c20000000000e102000019042900000001904880000000c01c4000000038c120000001aa801000000188304800000000190204000000006102000000000000000019430480000000a0a840000001501620000000000000080000190288000000ca21a400000006454200000021a86100000018505880000000000000200001040e200000000003081000001504880000000000000000006544120000000000000000000c1018800000000000002000045054200
  | 7, 16 => 0xb08000000d401880000000000000000000000e10200001aa0b10000000001504080000000142040000028062000000000640810000188304800000000000004000036095200000000000001000018830480000000000000400000000e100000000009081000000000000800004002c40000002540620000003026210000000d51508000000c6212400000016500200000031086900000019430480000000000c204000005016200000012a4a100000000000000400000001420400000000e102
  | 7, 17 => 0x800000000000400006a1824000000064d4200000000000000000005425080000000c8244000000028c120000003084a900000018830480000006a01c400000031406200000031060900000018530480000000000000200000280e20000003086a900000018121080000004a98240000004609520000003088690000000000000080000000242040000000161020000328209000000000000004000000000000000000000002000000000001000000000000000006c8a840000002540e200
  | 7, 18 => 0x190209000000000000008000064990400000065085200000008203100000000015040800000000000000006504120000000000b0810000000058408000062982400000030441200000000000000800018132080000002c9004000000048062000000024011000000000048408000082a08400000032402200000000000001000001a30480000006400440000003140e200000030282100000010001880000000100c400000036480200000000000000800000015040800008a22a400000036500200
  | 7, 19 => 0x800019443480000002a01c40000000645420000003106090000000123048000000c418240000000384120000000000b08100000160188000000000000020000354d420000000040b100000000000000800000000000000000480e200000000000001000009800880000000000000000000000000100000320510000000d53508000000000a820400000390020000000000000080000020388000000000000040000620c120000000002a0810000012104800000000000002000032441200
  | 7, 20 => 0x2306a90000000594008000000c282c40000006210d20000001b2801000000000000008000000000002000026041200000002c60900000000000000800008c1aa400000025494200000000000001000018105880000000000000400000000000000001008a900000000000000400008c18240000000580e200000000000000000001803880000006c8284000000000c8102000000000000800005430480000000a22a4000000620c12000000000000010000000150408000064128400000000000001
  | 7, 21 => 0x708100000c431480000000501c4000000610d5200000030242100000008032080000000000000400003040620000002326090000000000484080000091a840000000000000000000000508100000c835080000000000000400000480a2000000192051000000019150800000000000002000000006102000001464100000000a01880000006c81440000000000000100000000000080000d825480000006081440000002541220000003106090000001850588000000c4182400000000012102
  | 7, 22 => 0x32a0510000001000488000000c4182400000004802200000020a8210000000c940080000008688240000000000000200000000000100000c840080000008000c40000006311520000000142090000000000000080000ca182400000000000002000000000001000010d00880000000718240000006540e2000000000090810000012314800000000000002000042109200000003209100000000a3048000000090144000000610952000000000050810000000038408000001014400000000000000
  | 7, 23 => 0x1b2209000000000028408000000000004000000000002000003420900000000000000800006082c40000001544120000000000000080000121508000000648a8400000000006102000000000000800000e4008000000640a84000000048412000000000000010000118008800000000000000000061109200000031060900000001415080000006499040000000000000200001822a100000000215480000000000000200000000000200002304a90000000000000040000c4182400000000000002
  | 7, 24 => 0x40b100000005410480000000a01c400000000000002000002c07100000018445480000002c828400000000000001000000000000800005430480000000000000200000000000100000002a081000008001880000000c9a8400000036095200000030a609000000002150800000000000004000065105200000032a60900000005403880000000000000000000481620000001920b100000000042040400000a00c40000000000000000001900b100000000005840800000b00c400000000016100
  | 7, 25 => 0xaa05100000000015040800000000000400000000e102000023042900000018105880000000000000400000001210200001b04290000000d530480000000000000400000480a20000000000000100001814308000000ca08240000003540e20000000b00a90000000803208000000c282c40000001041620000000a82a90000000000184080000868144000000000000010000034609000000080038800000000000000000000000001000002c6090000000020588000000c082c400000035406200
  | 7, 26 => 0xa82a9000000194304800000086a0040000000500a2000000310609000000000000008000000000004000036095200000012a40100000000001840800000000000400001648020000000000000100001084248000000000000020000620c120000000000b081000000000000400000a0a840000000290020000003282090000000950508000000c41824000000310c520000003188a90000001884548000000091824000000254942000000000000010000000000000000040190400000063416200
  | 7, 27 => 0x300310000000d905080000008c082400000000000001000000000001000001431480000004290840000001550020000000000000000000000000040000ca00c40000000281620000000000000080000001504080000868a840000000000610200000000708100000000384080000800244000000200d42000000000000010000000000004000000000000000000000001000001440100000005402880000008c182400000000000001000000000001000001902880000000a1a8400000063115200
  | 7, 28 => 0x19443480000000000000400001541620000000a880100000000245480000000000000400000501220000000000000000000803208000000ca004400000004816200000018203100000000000000400000000000200006111520000000a82a90000001844348000000c420a400000006854200000000007081000000e01880000000019020400000684120000000000000100000803148000000090a8400000000000001000021a0b1000000000000008000000000002000061095200
  | 7, 29 => 0x9081000000000000800000019020400000544120000000320510000000580548000000ca08240000004350c2000000310609000000000000004000000000002000005016200000030a6090000000000000040000400a8400000035412200000000005081000000000000800008419040000000000000200002000b1000000188354800000007182400000045441200000000000000800001415080000000000000200006111520000000008408080000000384000000c41aa400000020012200
  | 7, 30 => 0x1000001402880000000000000200000000a102000030a6090000001802548000000c221a4000000620c1200000000064081000000000000400000000000000000000000100000000000100001813108000000000000040000621152000000000000008000000000004000000000004000046085200000000000000800000000000400000002c2000000620c120000000320910000000003204080000c422a40000000000a102000030286100000008005880000002a02c400000016015200
  | 7, 31 => 0x90810000000058408000000024204000000000002
  | 8, 0 => 0x484000000001a82000000000c1100000000080080000000000840000000010820000000010410000000000000100000000000000000000a8204000000000001000000000001000000002840000000001c20400000000a100000000020880000000000000800000002820000000000000100000000000000000000000040000000a8200000000002100000000000000000000020040000000012a2000000000121000000000090800000000000008000000000004000000006102
  | 8, 1 => 0x108000000000000080000000a820000000000a10000000002a0800000000000000000000000002000000000002000000080080000000005840000000000000400000010c1000000000000008000000324400000000014200000000016100000000000000000000004840000000020220000000000000200000002a0800000000314400000000000000000000000002000000080080000000000000800000001c204000000041100000000000000800000000000400000002c204000000085100
  | 8, 2 => 0x800000035040000000000000400000000000200000000b080000000005040000000020020000000001210200000004a880000000004840000000018220000000000610200000000000000000003244000000000a8200000000015100000000000000800000003840000000002a20000000000a10000000008a080000000020040000000008220000000010510000000002088000000000000040000000282000000000161000000000000010000000058400000000182200000000000001
  | 8, 3 => 0x10000000000008000000000004000000054100000000084080000000000000800000001420000000000000100000004008000000000584000000000000040000000d41000000000030800000000008400000000000004000000055100000000080080000000000000400000002820000000008110000000000000100000003204000000000a820000000000000100000002a080000000004840800000002a20000000010c1000000000070810000000200400000000000004000000000001
  | 8, 4 => 0x2a080000000020040000000021a20000000000000200000000000000000000284000000000000000000000411000000000208800000000154400000000000002000000014100000000040880000000010440000000000c204000000080100000000000001000000000000800000000c200000000002100000000000001000000000000000000000000400000001410000000006a88000000000084000000000000040000000c110000000000b080000000000000800000000000400000000e100
  | 8, 5 => 0x5080000000031040000000001420000000004110000000000308100000000484080000000242000000000161000000000030800000000450400000000000000000000000001000000000000800000000000800000001c2000000000541000000000000008000000000008000000212200000000105100000000060880000000000000800000000c20000000000e102000000000000800000032040000000000000400000000e1000000000428800000000320408000000000002000000100100
  | 8, 6 => 0x4a0800000000154400000000000004000000012100000000000000000000032040000000000c200000000100100000000042080000000001840000000018220000000000000000000006a880000000040040000000000420000000000e10000000006488000000000000040000000000040000000000010000000840800000000000008000000014204000000000002000000005080000000004840000000000c20000000009510000000000b080000000003840000000000000200000000e102
  | 8, 7 => 0x10000000000004000000014204000000041100000000003080000000000000800000000000200000000000200000000b080000000000000800000018220000000000000000000000000100000000000040000002122000000000c110000000000b08000000000084000000000000040000000c810000000000708000000002144000000000a820000000000e10000000000000100000004344000000001a820000000000000200000008208000000000484080000000a8200000000108100
  | 8, 8 => 0x2088000000004104000000000000000000000c1100000000000001000000003840000000018820000000000000200000000000080000000084000000000000040000000000020000000208800000000048408000000000002000000000002000000000000800000030440000000000c200000000006100000000000001000000031040000000022a20000000000e100000000001080000000031440000000020220000000000a10000000008a0800000000028408000000000004000000000001
  | 8, 9 => 0x2088000000000000080000000242000000000161020000000420800000000154400000000028200000000000002000000000001000000030440000000002c204000000002100000000000000000000015040800000000000400000000e1000000000000010000000058400000000000002000000000002000000062880000000032440000000001420000000005410200000000b08000000000484000000000000000000000c11000000000640800000000000008000000000002000000006100
  | 8, 10 => 0x608800000000304400000000202200000000000002000000020880000000002840000000001c20000000008010000000002a080000000004840000000008220000000001410000000000000080000000000040000000142000000000000000000000010800000000354400000000212200000000006100000000080080000000000000400000021820000000000000200000002088000000000000000000000142000000000941000000000070800000000200400000000024200000000002100
  | 8, 11 => 0x2a080000000005840000000018a20000000000000000000002a0810000000254400000000024200000000054100000000000001000000001840000000002c20000000008110000000004a880000000041040000000000000400000000a1000000000000010000000150400000000000000000000000002000000080080000000015040000000002a20000000010d100000000000000800000025040000000001420000000001210000000000b080000000040040000000002c200000000000002
  | 8, 12 => 0x60880000000010440000000001420400000001410000000000000100000000484000000000000020000000c1100000000007080000000000000800000021a20000000005410000000000b080000000000000400000002c204000000000002000000000001000000003840000000000000200000008010000000002a080000000001840000000001c20000000010010000000000a08000000000184000000001a82000000001001000000000000008000000000000000000000002000000000002
  | 8, 13 => 0x800000000000800000000c20400000000000200000002a0810000000050400000000000004000000016100000000000001000000000000400000000c20400000000000100000004088000000000484000000000a8200000000000000000000000001000000000000400000001c20000000000000100000008288000000000000000000000000040000000000020000000000010000000000008000000000000000000080100000000000001000000000000400000000c200000000016100
  | 8, 14 => 0x80000000000080000001aa20000000010410000000000000100000000484000000000000000000000801000000000840800000000104400000000000004000000012100000000000001000000000000400000010020000000001410000000000708100000000000080000000000020000000c11000000000000008000000008400000000000004000000000000000000000001000000030440000000002c20400000000e1020000000400800000000000004000000000000000000000002
  | 8, 15 => 0x10000000304400000000028200000000000001000000009080000000031440000000019020000000000e1000000000428800000000000008000000000004000000000002000000000000000000000000800000008220000000000000000000000000080000001544000000000000040000000c5100000000005081000000004840000000000c20000000000210000000000000100000000000080000000000020000000d51000000000000000000000434400000000000004000000000002
  | 8, 16 => 0x608800000000310400000000014200000000000002000000009081000000000000800000001c20000000000000000000002a081000000004840800000002c2000000000c1100000000000001000000042040000000000000000000000e10000000000308000000004504000000000142000000000061020000000000010000000000008000000014200000000006100000000000001000000020040000000000000000000000610000000008a8800000000414400000000000002000000000002
  | 8, 17 => 0x60880000000025040000000002420000000000000200000000a08000000000384000000000000040000001001000000000000008000000008400000000108200000000000001000000086080000000030440000000002c2000000000000020000000000008000000038400000000192200000000006100000000000000000000015040000000008220000000000000200000000a08000000000184000000000042000000000000000000000800800000000000000000000014204000000016102
  | 8, 18 => 0x20880000000000000400000001420000000000a10000000008a8800000000018400000000024200000000016102000000000001000000000000800000000000000000000000000000008a88000000000584000000002122000000000c110000000000000080000000484000000000a820400000000a10200000004008000000004004000000000a820000000000e10000000008a88000000000000080000000822000000000000010000000400800000000104400000000000004000000014100
  | 8, 19 => 0x80880000000005440000000000000000000000a100
  | 9, 0 => 0x4000000000002000000000000000000000000000000000000400000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000004000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 49 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_320 : ∀ i, 320 ≤ i → i < 325 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 320 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 325 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320)))))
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
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1460 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 1456 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1460 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720)))))) (range_split (range_split (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))) (range_split (range_split z7_816 (range_split z7_832 z7_848)) (range_split z7_864 (range_split z7_880 z7_896)))) (range_split (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split z7_960 (range_split z7_976 z7_992))) (range_split (range_split z7_1008 (range_split z7_1024 z7_1040)) (range_split z7_1056 (range_split z7_1072 z7_1088))))) (range_split (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 (range_split z7_1152 z7_1168))) (range_split (range_split z7_1184 (range_split z7_1200 z7_1216)) (range_split z7_1232 (range_split z7_1248 z7_1264)))) (range_split (range_split (range_split z7_1280 (range_split z7_1296 z7_1312)) (range_split z7_1328 (range_split z7_1344 z7_1360))) (range_split (range_split z7_1376 (range_split z7_1392 z7_1408)) (range_split z7_1424 (range_split z7_1440 z7_1456)))))))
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
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 736 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352))))) (range_split (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432))) (range_split (range_split z8_448 (range_split z8_464 z8_480)) (range_split z8_496 (range_split z8_512 z8_528)))) (range_split (range_split (range_split z8_544 (range_split z8_560 z8_576)) (range_split z8_592 (range_split z8_608 z8_624))) (range_split (range_split z8_640 (range_split z8_656 z8_672)) (range_split z8_688 (range_split z8_704 z8_720))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 42 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 42 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340266687428901083854462522859777425408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101007__k11_aux

theorem PEqualNP.Outside.V_meta_101007__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266687428901083854462522859777425408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266687428901083854462522859777425408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101007__k11_aux.upper, PEqualNP.Outside.V_meta_101007__k11_aux.lower⟩
