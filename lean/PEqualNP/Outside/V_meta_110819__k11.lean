import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110819__k11_aux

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

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffaa0000000000aa00000000000000ffffaa0000000000aa00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffaa0000000000fa00000000000000ffffaa0000000000fa00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffc000c0c0c000f000000000000000ffffc000c0c0c000f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffea00c0c0c000fa00000000000000ffffea00c0c0c000fa00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_121
def pairsG : List (Nat × Nat) := [(25, 57), (41, 57), (41, 105), (48, 112), (49, 57), (49, 113), (56, 57), (56, 120), (73, 105), (80, 112), (81, 113), (88, 120), (89, 121), (96, 112), (97, 105), (97, 113), (104, 105), (104, 120)]
def r1sG : List Nat := [25, 41, 41, 48, 49, 49, 56, 56, 73, 80, 81, 88, 89, 96, 97, 97, 104, 104]
def r2sG : List Nat := [57, 57, 105, 112, 57, 113, 57, 120, 105, 112, 113, 120, 121, 112, 105, 113, 105, 120]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [106863776053616]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x49460cd3
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c000c000c000c000c02020202020202020202020202020202c0c0c0c000000000c0c0c0c000000030300000303000003030000030300008000800080008000800080008000803030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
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
  | 0, 0 => 0xc671cd537f83f81ef90441fff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd675dd577ffffebefb5455fffac
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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

namespace S_125
def pairsG : List (Nat × Nat) := [(25, 57), (28, 60), (29, 61), (41, 57), (41, 105), (44, 60), (45, 61), (45, 109), (48, 112), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 57), (56, 60), (56, 120), (73, 105), (77, 109), (80, 112), (81, 113), (84, 116), (85, 117), (88, 120), (89, 121), (92, 124), (93, 125), (96, 112), (97, 105), (97, 113), (100, 116), (101, 109), (101, 117), (104, 105), (104, 120), (108, 109), (108, 124)]
def r1sG : List Nat := [25, 28, 29, 41, 41, 44, 45, 45, 48, 49, 49, 52, 52, 53, 53, 56, 56, 56, 73, 77, 80, 81, 84, 85, 88, 89, 92, 93, 96, 97, 97, 100, 101, 101, 104, 104, 108, 108]
def r2sG : List Nat := [57, 60, 61, 57, 105, 60, 61, 109, 112, 57, 113, 60, 116, 61, 117, 57, 60, 120, 105, 109, 112, 113, 116, 117, 120, 121, 124, 125, 112, 105, 113, 116, 109, 117, 105, 120, 109, 124]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [111279069542768, 118941472616553, 118976590475324, 61767743519801, 111244840890473, 106863843425392]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 5
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd1e7d8fac529f8c4920f2f0a3aa2d0fc0266de7b
  | 6, 0 => 0xeeaae7c2d61221bdd06af930ce189fc0b31c75feaed23dd2ab927ca78b6345506423bffa5ee3a7ef5765dfc4328aca9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00cc030303030303030303030303030303030cccccccc0000000000000000000000033333333000000003333333300000000cccc0000cccc0000cccc0000cccc000320032003200320032003200320032008888888888888888888888888888888b3333333333333330000000000000000
  | 0, 1 => 0x88008800880088008800880088008800000000000000000333333333333333300cc00cc00cc00cc00cc00cc00cc00cf3333333333333333030303030303030444444444444444444444444444444473003300000000003300330000000000888888880000000088888888000000033330000000000003333000000000000
  | 0, 2 => 0x3333000033330000333300003333c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c80000000333333330000000033333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x85182051a8c12aa0e6481507304aa4188205
  | 6, 0, 0 => 0x20d4608188730640620cf108186730600620ce678188339920671067305883305a06220e60818833b020620ce6095883399606
  | 7, 0, 0 => 0x83398206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03c3e03ff38cc878e6ffc0000003ff003fff8003fcffc1f00e0c00ff0daab19b77ffffc0000
  | 0, 1 => 0x2830037400003ffff0fc3c1fc03ffffc78e6f2554e648bc000380f80d80019b6000003ff00
  | 0, 2 => 0x3ff00c00f8cfbbb1fbfc00ffc0007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf4bc3eabff38cc978e6fffff95643fffffffffab7fcffdbf52e0daaff5daab39b77ffffe5590
  | 0, 1 => 0x54a8328b7400001aa6f0b43c15403fffff7df6a2554c648bd2f0faaff5daab39b76adff3ff6f
  | 0, 2 => 0x15200c0090dfbbb7fbfc000000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x7d9d939f
  | 6, 0 => 0xe15f7ebecfc91526c3e03a5073bf584e13568186
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 78), (22, 86), (28, 60), (30, 62), (30, 94), (44, 60), (46, 62), (46, 110), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (70, 78), (70, 86), (74, 78), (76, 78), (80, 112), (82, 86), (82, 114), (84, 86), (84, 116), (88, 120), (90, 94), (90, 122), (92, 94), (92, 124), (96, 112), (98, 114), (100, 116), (102, 110), (102, 118), (104, 120), (106, 110), (106, 122), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 22, 28, 30, 30, 44, 46, 46, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 70, 70, 74, 76, 80, 82, 82, 84, 84, 88, 90, 90, 92, 92, 96, 98, 100, 102, 102, 104, 106, 106, 108, 108]
def r2sG : List Nat := [78, 86, 60, 62, 94, 60, 62, 110, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 78, 86, 78, 78, 112, 86, 114, 86, 116, 120, 94, 122, 94, 124, 112, 114, 116, 110, 118, 120, 110, 122, 110, 124]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [99188483701872, 59572912812092, 63902038519868, 57570249035376, 112382891146352, 112279944982606]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7d0ad8a4
  | 6, 0 => 0xfb022fcef5aa3706ef1d8f74d37497c9d208be0ac9dcc0d1a2731a4e77c76deb4900c2cb3f07944f14e06d24
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000140014001400140014001400140014002020202020202020202020202020202055555555555555550000000000000000
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00aa0001555400015554000155540001555488888888888888888888888888888888505050505050505050505050505050588888888888888880000000000000000000000015555555400000001555555540000000000000002aaaaaaaaaaaaaaad5550000000000005555000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4365f0643625064765e064376d0643761064375c0643760b63765a06943765638765064376506
  | 7, 0, 0 => 0x4376506
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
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
  | 0, 0 => 0xf83e0cf03f71cc62c3cff368c67ccb6fff0003ffe0003ff0ffc7b00c02000fd0600030c36ffffffc0000
  | 0, 1 => 0x7c1f30fc0bff003c00e1c9739833490e339d3c300368c670000000fffc001f000000ffffc000003ff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3e0df53f75cd6bd7cff769cefccb6fffad43ffecadfff2ffdfb48d03554fd5614af4c36ffffffeab93
  | 0, 1 => 0x5c1f20ac09480034008189631033490a329428300769cef88a4c0052bc0013000000551b2b7ad43ff6c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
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
def pairsG : List (Nat × Nat) := [(14, 78), (15, 79), (22, 86), (23, 87), (25, 57), (27, 59), (28, 60), (29, 61), (30, 62), (30, 94), (31, 63), (31, 95), (41, 57), (41, 105), (43, 59), (43, 107), (44, 60), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 57), (49, 113), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 57), (56, 60), (56, 120), (58, 59), (58, 62), (58, 122), (70, 78), (70, 86), (71, 79), (71, 87), (73, 105), (74, 78), (75, 79), (75, 107), (76, 78), (77, 79), (77, 109), (80, 112), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (84, 116), (85, 87), (85, 117), (88, 120), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (92, 94), (92, 124), (93, 95), (93, 125), (96, 112), (97, 105), (97, 113), (98, 114), (99, 107), (99, 115), (100, 116), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (104, 105), (104, 120), (106, 107), (106, 110), (106, 122), (108, 109), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 15, 22, 23, 25, 27, 28, 29, 30, 30, 31, 31, 41, 41, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 49, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 58, 58, 58, 70, 70, 71, 71, 73, 74, 75, 75, 76, 77, 77, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85, 88, 89, 90, 90, 91, 91, 92, 92, 93, 93, 96, 97, 97, 98, 99, 99, 100, 101, 101, 102, 102, 103, 103, 104, 104, 106, 106, 106, 108, 108, 108]
def r2sG : List Nat := [78, 79, 86, 87, 57, 59, 60, 61, 62, 94, 63, 95, 57, 105, 59, 107, 60, 61, 109, 62, 110, 63, 111, 112, 57, 113, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 57, 60, 120, 59, 62, 122, 78, 86, 79, 87, 105, 78, 79, 107, 78, 79, 109, 112, 113, 86, 114, 87, 115, 86, 116, 87, 117, 120, 121, 94, 122, 95, 123, 94, 124, 95, 125, 112, 105, 113, 114, 107, 115, 116, 109, 117, 110, 118, 111, 119, 105, 120, 107, 110, 122, 109, 110, 124]
def mpG : Nat := 0x7fffffffffffffffffffffff
def pool6G : List Nat := [63975323168825, 56466460785776, 113452487635049, 113650946699350, 63906350250300, 61767743519801, 100189679153238, 100257946810729, 56261510319673, 113383768282702, 116751072850025, 63906350264380, 99205679889776, 100292758368342, 109071422798192, 54258846027376, 91496214051184, 60676738476345, 91496214575472]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 11
  | 6 => 197
  | 7 => 1286
  | 8 => 806
  | 9 => 48
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfd86aa92dc28c2c2d95f2767d3821d5ba3b26e9ca2e1c58d9f129d607f2756cf7d27ffa8417067343a55e956
  | 6, 0 => 0x4e7cffe54c65d1834c0dfd034bfb95894a722e714a219f00491a439a49048f0148c8cb11442f1a90441ee50343ebabbc4317e327413d3c973fc4d69e3f65e7f43c06c8543a7f17023701c371367d8b87342c811f334cebe1334a799e33354f042fcbabee2dcb98f82da4a7862c81572b2c14dabd2bc5d5e62b52e68d2a7904972a2e2b6d281ed4c3276bf1142717319825f9d85725a0957921b7d72220c376241f655a1f1ea9ec001e708c311c767c481c465ea61b6779e0199e634317f6bf5a1605267d146b8b1413863b64135d12e311cc76e710eee767104281040fc615a70db84e1c0cf95e9b0b81095d047c4d100453b61d02941f4d01c6b55200230636
  | 6, 1 => 0xa72f422ca6b25357a58fd4dfa5634d9aa5627e44a2b3650ba1bdea7ca106065ca0abddc39f06af359dc09ab39d3a01dc9c67beb79c409f9e99259f9c969c12c395932e609364265a91cf9a308efd1abf8df247078cf978fa8cdb9e198c03d519890e09fe88c4b2de8756b36886a2239d83f8df6482015d0e812efffb8120078c80f3d90c7f54d1e87bea158a7906935b77ac8df575bc646c728d3149728cd00e7219a2d6703bf0c27009635a6cdf2b396b5a6c72693f071d67bd7f8a64e6d5ba6425a81962ed0c3661f2789261e2a40260cce5f65cc451b75c5407bc5a7f16b65a42e12259a5c11f594311d45912eafc591270ca53b5d43d524bda1851cc636e
  | 6, 2 => 0xf94cd436f83da8edf6b22716f5d78a13f560cce8f4edeba8f490ecd5f3f7fb52f3e6424bf3539d92f28e4b8eee7838ffeafbfc99eaec39f0e7ed00f9e7ac0757e74f12ace704dad0e55accb7e4a10ad8e392bed3e3094c3de29fc211e1376e0ce0e58dd4df4548b4de2c2ce8d8ef011bd59aa622d44a7643d12d4ba0cf71a7dfcd7e540fcb78c11acab14746c9ef0aa9c9439cb4c8ba167ac7ec58a8c6e7d77ec62a5cc8c5efb6e1c563a74ec463debec3518257c289b0abc18e893ec11ed75ac111d594bb1c93a7ba7d9b82b96108cfb6e9522bb54d66bab3c64f44b2255057b12e33d6b0704765aecc224fab7ed8a2ab053593a9f3d39ba9b5004ba90c9d51
  | 6, 3 => 0xfff89809ffe8c203ffb3482efef0babafd2d8d62
  | 7, 0 => 0xbc14fd20b54e87e0b5267ab0b4e86960b39e2650b37ca880af91c830aef37990a91bd830a5779500a54bc5a0a35e04f0a3338700a16031a0a03363809e8b8d709928d3a0990f8f608ff05a508bd1d9008a75b8a089a90f10891d3ec0877477e0827c1c507f9538907b3f6a5079868840782a06a076ca8b50769d0c8074e261306eb86ba06e6a5af06e6829306931115067fba6506795472065e0f150630f1ee061fa53005d95f5205a2884c0587632c056c0a5804c274a204999e05044817e30409a9b203ac647f0307533203037fac02d6b59702b5072002af43b602941f4d01fe7fba01d9bbc601c8edaf01c0a2e701520e1400ca600300bd3370002734cd
  | 7, 1 => 0x1b5065e51ad7126d1aa030a61a8af6b41a609bfb1a3b5f241a1c587a19f69888198d37cb1923326719011df918c2ec08187aa23a1874ded01815c0da17e67a6017c38246179f56e0178e88c9175808f017115e6916672ff0166030cc163e723d163d2d17160187df15e7beba15e1007b15c96317157a293414e9bf2214d3854214bc4ede14a27132146ac20b142c76a413db80c413cca60e13a8855013a74aa01385109f137d159a133b4337120d0f3e1198a3781184775f110d860010c2f5051091180410820ec2105fae6e1019c3b40f7709dd0f4dab8f0f3ec5f50e9bbe830e7231730e6fa2b50e150fb00cdaac260cd661dd0cb169890be626c50bda7539
  | 7, 2 => 0x287c78b028727a44286818862831dca62829122c27d81af0278b7ca52773b8db274327e3268b581726668a43265d76572604191425d0e70c25b8ea7e24b201962430c39a23daaaca2378220f233d998e231151c222d4f8802225308921b8a3e121b89a8621833ea1214d435820d44a1520cf6a4720b904b820ae5540208cfc252086e9f0206c5824205b4efb20525893204a2fe5203d16de20187a702014f6c6200418632003596b1fe02fab1ebb6f221e6fda161e54eed61e4bb9171e164d8a1df8bd821df847301df416091d3c2d0e1caf01861cadccc41c71e4881c5e9a9f1c355ec21c1b4f211bf5e1041be5404a1bbca6341baa94c31b7a376a1b6db82a
  | 7, 3 => 0x3352c39633153461330b3971328181fc327dfa05325fc72431fa49f931cb1f3231b1172131af5226318250eb30f8a76830ed730b30ea050630c1874830c0c03f30be63353096061d3070eca3305d900f2fbed9f72fa98a592fa77c282fa1bc442f96fda92f89be502f4f3ae72f3605002ea2529b2e7a9d432e2d98992e1b1a982dfeff862dd1e7c02dcef4e22d8fa4172d7813492d46e0c92cc663a72cc62e0b2c8ff57a2c5edd722c46766c2bc41b672ba9d5592b92157d2b895bc02b57f9062ae907422a90604b2a5c92ff2a5397032a23f4e02a11410629ffda8d29ecf39b29e3487529e0b7ed29118cb728fb3b4428e7344628c575b728b48a2f2899f5ac
  | 7, 4 => 0x40fe280f40cb0ceb407c8821407773e1406732c9404f3bbe3ffd49f73fea01423fd7371e3fbea8f13f61959f3f4384b93f0ca2f23f0028873e4b1ee13e02b9c43df1af803dcb5fbb3d6d90453d57ec1e3d46296d3d3953f53d2edc593d0b30453c766e513c763adf3c7613233c04213f3bdd40a63b8dcaae3b7d12d03b56b80b3b4a39333af7f12a3a6dfa2b3a12801f39f0b0df39cae2fd398866643966a7d5395d73d238dddf4338b4604b386169bc37e546ce37e3d60a377e35a036c2c61036ae235836a54b32367e9fd2365c1b033652973f364a855435d2ac59352a871635001e8d34f5a8ff34ee810e34b1ebf2347ab70e3435bb9833fed9d133a2557d
  | 7, 5 => 0x4f95f2914f902fbe4f475a144f3155844f2366ae4eec50ff4e04f6154deb8f024d9065bf4d5727714d39769e4d00fea84ced377e4cdeec904c83a5fa4c30b8a94bf834c04bc22b444b5bdbda4b55cbb84b4903c74b0b215c4b032b994af7ca634ac5b9a74ab3b23d4a77870c4a4e73654a011a0449dd75b749c3ddf94991c11b496f69e7495d7fa1494aa0a1485aadf048471d16483e998a47dec64c47c2e0ae47bfe5134776b23b472c79c246a7880d463687bd46250cd24598f8e745553f8844b9d7f2446036eb43ed5e424361a93f434e2aa4432d4a3a42d04324428bfec1426a4032424d1e514246cc51422a4e4241dca50e41d1236f4173eeaf41597799
  | 7, 6 => 0x5c6f06355c5e381e5c4ac3c15beaa7ec5bc0aead5bbae5095b2f385c5a9269665a82492a5a659f515a3f1ea55a25d20559c7dc1a59c2a18859b96e77593432a15913de8958fc3f3e581dde9757efe95c57bbc010578f333a57896fd0576d74ab57105f8756cf2e8f56b5173b56a319c956706fb2565609d9563d0efb55e8acb955e5f96d55e3890655d28c735596417f5584b2875547e0d554ff352254ff0d6654f92f2554c5c3a154ac180854ab2a7e5476faa35462dc165431929653fe502253e2c52953be1ef953b74a9a533f520a5302960f52e70f8f51d60f3151cc636e51bceae651aa5b7b516870d550216f3b500991ba4fdeef984fd735c54f9b58fd
  | 7, 7 => 0x6a09992e69fa57be69f72db069d17f0b6983ba13695d18486937a9b768c8312968ba7f1368631a7e6810f87c6810395f67ba188f67886c83678286006689ded7665459e066411bde65f834e665a3f96a655ca04e6526cf0a64e4a61b64bc79c563f6989a63d7187c63ad1c90637cb39062e9a1cf62afc3ac6236c44d62369c9161c56d4a61a383066181971b617bcd02612176f4610723526105ed1760f3955360b4ef9f60ad96c6608021b660674cdf603d677f6039df88601628c45fe8db155f57bf115ec75b615e7eeda35e7a70745e60fb0d5e21f32a5e1180a65e0501665dfd2e695dde03f45dca229c5da43b845d4a518f5d448e255cc3198c5c79e6b4
  | 7, 8 => 0x78804a33786ac26e776d562d775bb9297713c9a176f25705768628ac762ce7f97603029975b65fd375ae762f759330d2757ec6317570a5497567283f751f57d874ffc07c74fe44c97477b381746f70fc7415c86473e0f255737288607318b350730835df72df4f9f71f0a601713c407e711e87ac70ff8aad70f0696570e818fb70b89b57709007b3708c04e0705baf72705a60a27047e444703d20ac7001187e6fe36aab6f0d31046ed9ebf36e93a4626e86f26e6e6c0d696e295eb96dff6f096dd475796d5cf94d6d294f9c6cf31dd56cf2dada6cf2899a6ce793366c38bf4e6b7f01cc6b3c4b4b6b34f9f16b2975c86b12ba756ac05b686a5d6d8d6a1c8914
  | 7, 9 => 0x847892e484554d61842f58ea840328a083d5cc5e83c1538f83bdb7d783a1def08395fa1283631c4283420aeb83089a6582f8317e82c43cda8266625e82649a20819f7753817ed1328168d1ec815d7e598139b63e812d36fe80b06233802d20f97fd841517f6643967f480f877f172dab7f0d5c5f7eeebb767ebd748f7e86ee8c7e738c597e5078317e0913087e01dd267dcb65a27dadb6747d9d1b4f7d7f39fa7d573e807d4e079d7d475ee27d2177ed7d033f977cd4ce537c674eb07c4de4f57bf5e21c7b92d5907b6994847b4e4f277b22aca07b2246947b205a2c7b0f8c157a9af9cf79f31e1879bc33b479b41a437915f6877907e91678fac20b78ba07ce
  | 7, 10 => 0x8f9568fc8f4736618f3d7c9e8f212ce38f156fc48edb91a18ec5d16a8ebddac68e51afca8e0787ad8de891008d8cb23a8d4c72af8d44168d8d391bff8d32f1478d31ab898cd964bb8c8f94688c4661908c0c10e38bb7d2648b313f378b0637128af201d28adf24788ac96ee18aa6c8a889fc154189f3052f89a68d6f896d434e88eb1ddf88dc4f8288db1f0e88d88a2d88cdd0f988856b3a885e78c2884a06e7880cee8687ef607b87e4af5d87c77d8587bd0df2875cc5a7875bae168739ef8786e9adc286d476138698f625868b433b868151188645f2558611d76785d7f94485caad4c857a9b8085666c83854b18bd84a63bd98494ef128490abad848f9194
  | 7, 11 => 0x9f80774c9f73db939f6208409f3403d49ef5815a9ef1b5419ea443139e522e459e4b06549e1e2fe69dbfc3e49d65f69e9d1992669cc42ee09ca0039b9bab27c59b0d9c679b0cbe509aff38ec9add7a5d9a5d01ff9a552cae9a53094c9a3e72399a1ae87b99ffa31e99d39a8b99a96ef6999572f6993a63059907b8ee98f0df7498e9397c98c488089886f9ef981c1dba97ed280797b63d41979656a297047a5c96ec295d965f42d896306b7795c3dd1095738f3a9537d78c94b45690944ae957941a97b693c53f13937bc7e492cbdb9a92228e6392165aca91d10b0191945fd9915194519148ac6d913362cd9112ac209110daea90faa97290e847ba90e37b61
  | 7, 12 => 0xaea20834ae536968ae46bcf3ae322b3fadf88a58ade9067cadc0bf04ad97e07ead49e388ac9d4b7eac910fbfac65e7a8ac5bd2c7ac523555ac2a84c5abf60691abef5dd6abe0428aabc4f88bab8d39dcab6fb49cab40e85fab392a54ab2b35feaafa63baaaf7b587aa5056b2aa1d5a1ca9b78b09a978411ba92d2baba92d13a9a8dc3fafa8984b13a881cff4a7dcc229a77c3381a6d67604a699e0a7a626a7f1a5f12649a5ecd2b1a5eb437ea4d55030a4cde5cda418a43da3cd22c7a3120dc9a2feb719a2d4b0bba2d128c4a23591f7a1bba7cca17cfcbda14e09a6a1340ca8a12ecd69a0ba5741a0801229a0761805a03607f4a0331f3e9fe9ec669fac8b84
  | 7, 13 => 0xbc53f60abc4b637fbc2fee86bbd9aa7dbbd46856bbc864ccbba811cdbba7e2a8bba4b099bb70eca8bb700a64bb3418a8bafc974ebace1b3bbabe8c3aba7e2584b9be1247b94cd0e8b9375b9fb9113bbdb9012b50b8d0c4b4b89a4bd5b888e3f1b84bc6d0b846c6edb8160f6db8154242b7c8b347b78e6097b777c4cfb710088cb6a0808bb6783b91b5a4d64fb55bb435b5179399b4b86120b45d2689b4098ec8b34f9867b34e3acdb2df2d80b25f9167b2115aa0b1c24a7fb151df95b11e3baab11cd10cb0b93c27b0909555b08b28f8b06b73f1b0632387b0121dedb010d0e0b0040d53afdf39f1afbf71ebafa095e0af6debc9af586127aec6dd05aeb1f0d4
  | 7, 14 => 0xc7f61b65c7e261f9c7d6f5bac7846e85c6ce09bdc67ed741c66feddcc639282cc5fce653c5f95e5cc5c6048cc5c38ed1c59b4121c5850d05c56630fac55a2346c537b917c53386e3c53154c8c522a6e1c50741ccc506b13dc4a55fa2c4a27a40c43e23fcc42598aac2d5e48fc2d18c7bc2931cfdc24e5a2fc244f79fc21e179cc21db6f2c1f6f43ec1ef4465c1e6d52bc18604b2c17a63ddc1609695c13b6b54c1275bc5c112eb68c0c99b53c0aad342c0979772c047c27ec041c7fec03c5ecdbffec577bffe1095bfee87bcbf9f4a40bf9a88d3bf96f89dbf4c849dbf16cc31bed35d5dbe8be309be0edd4dbda6d551bd7b3ee4bd3c256ebd166e26bc62989d
  | 7, 15 => 0xd30e7a80d2c617f7d2b1965ad275bea4d202a09cd1d9204fd1d4c5dad1b12bfdd1a91410d1a54692d16d7dc2d144a0a0d140a754d130158dd10f5981d1012d1bd0f9b3c2d0e8f49cd0e5cc5ed0aad1dcd0a2f2ecd0563805d0298d22cfb91ec9cf8088dccf1eccafcf0cfdf0cf007eb0cefcf6b9cee74e3ace860bb7ce7c4248ce763cc4ce2a00c4ce229952ce21b9b5cdd1fc9ccd9d804ecd88ff95cd886acdcd7830fccd3d5fe9cd2dcdf1ccc662e4ccb0237dcc88d239cc493475cc3dd6abcb82671bcb214f4fcb03894ccaeb4cdeca8794b4c951df9bc945605bc90df1b9c8c84686c8bb1e6fc89102e4c861f688c825cba5c813aa97c80901c9c800b15f
  | 7, 16 => 0xdd1950dedd191330dcda2a33dcd3cf97dc9f5b07dc348dbadc2a033fdc198727dbc2816ddbbbd8b2dbb49797dbb46fdbdba99926db8b9fa6db8828b0db6cb036db620d20db5d52acdb57c61adb5596eadb3e4505dae8fa02da88417eda706628da4d867dda222d67da17b84ad9ec8cf9d9c529f5d9adeb45d9a07129d98405e5d969bdaed95c77e4d92f797bd90dbaecd8c55910d8c49050d8b3a6c1d79fc674d74b9fccd739dc77d72631afd6ecf6dfd6cee20ad654ba97d64c5e49d6076318d600bbaed600ba5dd5fe0f03d5b7f70fd568b0f1d46a395dd4467142d43ee6d4d40d082cd3e51f19d3c8e790d3ab40f6d3a750bdd3a72901d39c51fed3984e2a
  | 7, 17 => 0xe86fde28e84acca2e83af8b5e7e1bd1ee7ce666ee788a9efe7889a4fe779f7cae776c717e74256dbe6e9c486e69c1567e670b23be668c321e603d098e602ac70e5eb0704e5d3c32de57f5db4e5714e56e53031e4e52a800ee4fa7372e4f43369e4ae3a4ae485ba91e441dd62e403b329e3f6a68ee3f062c0e392bed3e31ab5a9e316bd54e2f08521e2c2be6be2a5312be2a40986e243d4c0e2269ec9e1e899f6e182e072e13de105e0f8803fe0cf0ae9e0277a65dfdd4bbcdfc005fcdf7e4a35df739917df56673fdf4ebc90df4de598df358e02deea97d0de50faa1de4894d4de1a2cf5de096a95ddf1c139dd777b33dd5f9754dd4a099fdd455094dd3d3700
  | 7, 18 => 0xf264f621f25e5fc3f25c94edf2536c16f2467e6df2366f09f20accbaf1ee5b8bf19ff405f19517eaf160cdedf0f49127f0e6f45bf0ca90eaf0c5b5e6f0b3f493f0b3b958f08ed41ff0804fb8f0759afdf05a6807f05630cdf008d9a9ef660c43ef5f6388ef189e53eeefc172eeaa9cb3ee9f484bee936416ee5c41c7ee587d50edbe51e7edb1d2a7ed8889f2ed853575ed2790bbed0991efecb0f16cec4ed445ec48cf8fec1a5c24ec1a55b1ebcdba36ebc656c8eba62559eb8a2c20eb795483eb7388ebeb477ce2eb0a9791eaf71c16ead19e9beab89a10ea5ac554ea4dbb54ea2a57a9e9d2a346e9615dc4e95de944e92cd22be8bdf12de89cd21ce8773174
  | 7, 19 => 0xfeb05e48fe8e9fb3fe611dbdfe0093cffd9c6aa0fd75bc15fd3f3366fd3b8b21fc79fb90fc792c06fc5978d2fb9fd784fb8547f4fb44f4a7fb3c12e1fb34167ffb0291e7fad770f3facdb0a8fac0a2e2fa73d564fa6d2ca9f9d88315f9c94e43f992519bf968ac25f9573119f94cd436f906bdb1f8f9f519f8bf6ecff8b68fc1f8aa079bf8861ebcf87c35dcf85763bff7f01294f7c4f1aef7aedcd5f7ae3510f76c416df766e720f7481018f6be407ff6be1b59f5ef30d3f574474bf55cc17ef4fcfb72f4dc82a0f4d3bca8f4b52652f48dc47df481db33f4694b06f43424c9f40e2feef3e928d1f3ba0ee0f380d692f32ad085f2db4fabf2c866d9f2967310
  | 7, 20 => 0xffe8da52ffcfb59fff797c13ff49b02fff206256fed01455
  | 8, 0 => 0x13b9b2991398ef5013172ba712d340b412afea6012859ef0127e0843120d0f3e12034bf411f2fca411aa665d1134d98b10fb98ac10cf47f7105fae6e100673930fd78a7a0f5b4b4d0ebf39420ea43b7c0d1f0d050ce9471e0cd5cba30cd062b30ca67d530c96cc030c8c6ab90c5d09e50c51f0e90c3965cf0b0609310adca4e30ab35a530a7c280e0a7b81a90a79ceff0a6e173a0a1fa6d609bf261d09b19a350958a75709362f25090539cd072f7f9a06eb5efe06313f630630f1ee0542e9eb05133d1404f0cf2c04c06354039fa6b50335e21d030b9f2e02c61e3b029f3d030207384501dbcf08012c952501203cb5009aa86a0028e6e600274461002734cd
  | 8, 1 => 0x27700177263c19f42629e4ba2603f20d25eb3ab625c7729b25b8ea7e257f0c5b252c39f925050bbd24582c84242898c823d4433c23c8f7f123511c7e224ab559213adaef211ed87820e0c95520d53b2f20d44a152073dbac204a082920413c611f714bb31f6c42e51f598dcd1f233dd11f1de2f31e1f0c7f1d6cc1251d29cf891d12c60c1cf51ab41cb620801c4397801bfa5e071b7a5e6c1afe2ed51a8a871e1a69146e1a64ce4919d9378519cec22119adf713194af0fa191da05119056fde18d249fc18a1d52217d0b1b817beeb92179e9253168f19c11634e8be15ecdf7b15c9f8f414e4c63814a557e01472a59a143b447a13f1825713e03d4013d5d671
  | 8, 2 => 0x3ab903833a709d8139a231d33958a0f3394fb8b4392c4c5d38b5980337db8c59379bce5137839df33758d8c136c21e2336703f89360b263135d77e8e35a63ddb351f28e73517af4534f2412834ee810e3415ef49340a2dc333fa8a6f3380ffa7326090e2321af59831e4c1ee31caa44b31b11721316461b0315b8c383157935130f8a76830be63352ee480802ecb0af82e8161812de250752d9c2f0a2d964cd22d8fa4172c75d4d22c6412602c54b4db2c07c3d52b7606152b6edaf12b61d0852b57d14a2b1fd4852adb030f2a92cbe42a4383fa2a23fcd82a134ad929cf964b299e18fb2993b03c29488055292cd5a028e43b1e28e371b928d33cda278bc274
  | 8, 3 => 0x4f3dc68f4f23b3f54ef8d9b44ea4dd984d8b8bdc4d654bd94d625a1e4c976bcf4c197ce34beff0934b9d19a84b7de2204a46c8134a225d6049e3d24e4982a83a48c49ed048812873485d335648262bfc4824f9f147aa8650479eb2bf4747e7a84729fcca46a7880d462e36a1462a81b7460f7327454ab35b451c491b44cc331244a1f9124464ac9d431145a44299814b4273a13c426ce2424210a9cf41f729fd41dca50e41bedf38416b83fa4157e95441579f7d4129e34b40bb73743f6bf1183f3c68383f22939f3ea9d6383e8e344a3e70b6583e26646d3de0fba83dc259163db6d5af3d421e443ceb48163c82caf53c1a0eb13bef7fd43b6409d33ac24054
  | 8, 4 => 0x642c250c62e151656256236e623d59bb61c4ca0961aab76f619d587e615fcb7161437d3a612176f460de9ed75ffebdc45fe8db155faa0f485ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5d2960755d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c83f2055c2887bf5c09abb45bd7019d5b104e755b03cc9f5abc8ed05ab1743c5aa50f235a659f515a3189ca58d9d41758afec95583fe4dd5709eed656cab36256bc14ea55802c59555817c955432b3054faa4b653f686ff53af9a6d53ad0ab1536d36bc52f4ce4052d9dbb352c74340528778155259d3f65214412e520cb61851e8ca4851b693ab50f2b44d4fd860234fb65641
  | 8, 5 => 0x75ae762f75a338447506df3b7433b9e77432ac4a73f2d57473ed845973d6544573c806ee739aba4d7349f80672de8bd97265fc27724be98d712eded371246430709007b3701382ee6ffb47d66f7703606f18262b6efb5b9c6ecbe70b6e9f6f316def1a866ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16ce1db266ccba2d86caaddd26c7230226c53776b6c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916bc50eb06ba28d866b6945db6ad2bbe86aad1ab569a020e96990f250698745fb6905f1de68cac9576810f87c67c38335679d2e7c66a00faf668492776633c4bb661c891c65a9e55465a3f96a65a07173659bd6d46589e6d0657e3cb1648b31c7
  | 8, 6 => 0x873abcfc873a7812869920c38679d8ee863e8dca860986fd85618e7784c7ef06848e733984554d6183a2a3aa8379858d8335bccb8319792382d244e082912c53826e74648269d1828245fc6c81a96b4a81825f1680bf2f29808328c380761e00805cdfa18059a2527f4e6f717f1aac2e7e439ce07e29b6107e29734e7dbe67387c6652a27c64df8a7bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b4f81ea7b0410d47ae5581c7a915ed17a72d5957a4a86af7a32246e7a0189a879eed83c79eac4a4796de2c77947844078bbf1df78684b4e781bbe887761408c775fe21d77039448768084537656ba3b7646b1b3763302ef76104223
  | 8, 7 => 0x9a1ae87b99f3538199563c299953801d98a02c339856c76d9838f144980b9786973ed5bb971d1063971b78fa971b0b0c96bfd52d95f617029575775e94a40e899462b9ff9403e07a93ef512a936e5d7d924c0e4492271bc392251e7692239134916cbbed913ca0a89117501e90f3b9b090e558af90bb5efa906cc8fd9052b663904481bd9016997d8fd5b8278f7e85b78f532f108f0d1f5a8f07ff298e51afca8d9263128d8d8c8c8d1ef3018cf9d90f8cf5db518ca08ee28bfe1f158bf9ac1f8bf8ef468bd5dd3d8b313f378af104c38aebb8cd8addefd28abc432d8ab1aaa88a80765f8a59084f8a31c075891d8b73890870db88d988be887fc317878f7c00
  | 8, 8 => 0xb12b8a76b0ba412eb02a5e0aafe6373aafb0ccd5af1e1cf4ae320383adeac070ade478c5adb40031ac857047ac6a2aeaac0707d9aba938e9aba72f48ab8d39dcab8343f3aaab0016aa913bfaaa8f5ebaaa83b7faa9167427a8f285a3a7b6a8d1a7451c10a7325707a729c84aa6ccf1cda6c36e48a69ea38aa641cd3da6132c8fa51d260fa5131d6fa3bc95ada381d7eaa37e26e0a2dc573ea2856c09a22ad984a1dd5d1fa1227608a0996627a0580e3aa02f27bea01ea3699fdffdca9f7083209eb37de09e7fde839e57715f9d9b0b2d9d7dd3be9d74f3089d5b548d9d4346a79d31aa1e9d1ccf2c9c702a6a9b2729919af4a6149ac5a49b9a6fb1559a24df75
  | 8, 9 => 0xc74fc98cc749d4ecc712a95cc6d9260ec5abd254c4c3a943c397ce49c35c2706c31a71ffc2f82f95c25b793ec24a4dcbc2054b3fc1c7c6d9c1c2c016c1905420c1162fb5c0b1d38bc01f313fc007f3c7be9151c1be3cff8dbd919daabd29a123bceb6dddbca76cc7bc61b383bc358b80bbec2fc5bba1d803bb73ec4ebaf6b536bac7e909ba7e2584ba6412eaba5dd02cb9b6b765b917cd8fb91526ddb8a6039ab7f3667ab77b7096b777c4cfb7304f88b6e81122b6b9fdb8b6b87180b6ad522db54ee1f2b521d7e2b3a73663b38bd90ab38388a0b36f1e86b359fd8cb34f9867b3491b5db3294770b2eae545b270e6dfb21132e4b1c7f7b8b1b9b89cb1835a13
  | 8, 10 => 0xdc73032bdc400327dba8f6f6db9cc1d4daaf06cdda67937eda3bba91d9d7a6ccd980a4dad96314cbd92f797bd90dbaecd909a4cbd8bf007fd8a058a1d866e599d76b586dd7575791d744e4e4d64c5e49d57b2f68d54d50f2d513ef94d4f48d21d4555e61d4289873d4029aa7d3dcceafd3c2bc15d3261dd9d303e22ad2ef3c3dd2e7ae7fd220727dd18f0176d170931fd134612bd0a58c92d08ef8b3cfe6e6c3cfe6bf07cf7e006acf1e1ca8cee4c0d7ce88a557ce21b05acdfdc547cd75390ecd3d5fe9cc498e70cbeb459bcb9ed109cb56f0a8cb0bf4d2caada87dcaa8a944ca6f605dca247a61c9eba3e0c95ae30ec93813c2c8056c20c7d6cdfec78ef939
  | 8, 11 => 0xf2806609f2301733f1b3c92ff16dda4df1585dc2f1551f9cf0fd7c3cf0c94cbff09d6ea6ef83ac5cef56e089ef463ff4ee9ef714ee936416ee43f5cfece089b5ec628b55ec4d3744ec49cb77ec02065ceb9a0147eb6e52dfea5ac554e9c11186e9b0e5b2e9ac4e8ae98d012ee955a311e90c618ae905cf20e7b46f4be7a23e5ee6c9add1e6b6c017e646e807e642a797e60659a2e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee48b24f7e3e7eb29e3db6be9e1b418c1e02ff8c6dffc3c88dff6d8e6dfdc66f4df7e4a35df632782df333469df3041e7deea97d0ded08536dec9a6b6de635fcdde2301cdde1a2cf5dd836026dd2676c2dcdb46dbdcda0277
  | 8, 12 => 0xffdc5800ffa59132ff6babe3ff42f187ff26a433ff11ddb5fea82cddfe1aa226fe02d276fcfd74c7fc566e63fc1715cdfbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8cfa46cffdfa3b72c5f9305a69f891dd94f8213c27f7e6f7f4f7c4f1aef7705476f6ba45b7f65a6128f5fca222f5d284e5f589f083f4ea3e47f4e5aef1f4a87c20f43ab31cf412b20ef39a63bcf2d80fa1f28e22a6
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fe2409462dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eac905a35aa83b7faa11191f4904481bd85e9baae7be7163e6aa615616992b6f763e0daa35e7a48b85c4f4d0e4d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffaaaa00000000fafaaaaa00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fafaeaeac0c0c0c0fafaeaeac0c0c0c0ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00eaeaeaeac0c0c0c0fafafafaf0f0f0f0ffffffffffffffff0000000000000000
  | 0, 1 => 0xfafaaaaaf0f00000fafaaaaaf0f000000000000000000000ffffffffffffffffea00ea00ea00ea00fa00fa00fa00fa00c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0ffffffff00000000f0f0f0f000000000eaeaeaeac0c0c0c0eaeaeaeac0c0c0c0ffffaaaa00000000ffffaaaa00000000fa00fa00fa00fa00fa00fa00fa00fa00
  | 0, 2 => 0xccccccccccccccccccccccccccccccccffffffff000000000000000000000000ffffffffffff0000ffffffffffff0000f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafafa0000fafa0000fafa0000fafa0000f0f00000f0f00000f0f00000f0f00000ffff000000000000ffff000000000000
  | 0, 3 => 0xffffff00ffffff000000000000000000cccccccccccccccccccccccc00000000f0f0f0f0f0f0f0f0f0f00000f0f00000ff00ff00ff00ff00ff000000ff000000ffff0000ffff00000000000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 4 => 0xff00ff00ff00ffffffffffffffffffffff0000ffff0000ff000000ff000000ff00ff00ff00ff00f000f000f000f000aa00aa00aa00aa00aa00aa00aa00aa00ffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f00000000000000000ffffffff00000000ff00ff0000000000
  | 0, 5 => 0xaaaaaaaa00000000aaaaaaaa00000000ccccccccc0c0c0c0ccccccccc0c0c0c0ff000000ff000000ff000000ff000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000c0c0c0c0c0c0c0c0f0c0f0c0f0c0f0c0f0f0e0e0c0c0c0c0f0f0e0e0c0c0c0c0
  | 0, 6 => 0xffffffffcccccccc000000000000000055555555555555555555555555555555ff00ff00ff00ff00000000000000000000000000ffffffff00000000ffffffffffffeeeecccccccc000000000000000005ff05ff05ff05ff05ff05ff05ff05fffaf0aa00faf0aa00faf0aa00faf0aa00ff00ff0000ff00ffff00ff0000ff00ff
  | 0, 7 => 0xffff0000ffff0000ffff0000ffffff00ff0000000000ff00ff0000000000cccccc00cccccc00cccccc00cccccc00ff00ff00f000f000ff00ff00f000f000aaaaaaaaaaaaaaaaaaaa0000aaaa0000c0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c0ffffaaaaffffaaaaffffaaaaffffaaaaf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
  | 0, 8 => 0xffffff0000000000ffffff000000000000ff00ff00ff00ff00ff00ff00ff00fff0f0f000f0f0f000f0f0f000f0f0f000ffff0000ffff00000000ffff0000ffffff00000000000000ff0000000000000033333333333333333333333333333333aaaaaaaaaaaaaaaaaaaaaaaa00000000f000f000f000f000f000f000f000f000
  | 0, 9 => 0xffffaaaaffff0000aaaaaaaa00000000ffffc0c0c0c0c0c0ffffc0c0c0c0c0c000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0faa00aa00aa00aa00aa000000aa000000cccccccccccccccccc00cc00cc00cc00ffff0000cccc0000ffff0000cccc0000151515153f3f3f3f151515153f3f3f3f
  | 0, 10 => 0xaaaaaa00aaaaaa00aa00aa00aa00aa000000ffff0000ffff00ffffff00ffffffc0c0c0c0c0c0c0c0f0f0f0f0c0c0c0c0ffffcccc00000000ffffcccc00000000ff00ff00ff00ff00ff0000000000000000000000ffffffffffffffff00000000ffff0000ffff0000aaaa0000aaaa0000f00ff00ff00ff00ff00ff00ff00ff00f
  | 0, 11 => 0xffffffff00000000ffff000000000000cccccccccccccccccccc0000cccc0000cccccccccccccccc0000000000000000000000ff000000ffffffffffffffffff0000ffffffff00000000ffffffff0000aaaaaaaaaaaaaaaafafafafafafafafafafaaaaafafaaaaafafaaaaafafaaaaaf0f0f000f0f0f000f000f000f000f000
  | 0, 12 => 0xffffffff00000000fafafafa00000000f0f0f0f0f0f0f0f00000000000000000fafaeaeaf0f0c0c0fafaeaeaf0f0c0c0eaeaeaeaeaeaeaeafafafafafafafafaf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fcccccc00cccccc000000000000000000
  | 0, 13 => 0xff00ff00ff00ff0000ff00ff00ff00ffffffff0000000000ff00ff0000000000fafaaaaa00000000fafaaaaa00000000ffff0000ffff0000ff00000000000000ffffffffff00ff000000000000000000fafafafa00000000fafafafa000000000505555505055555050555550505555500ffffff00ffffff00ffffff00ffffff
  | 0, 14 => 0xffffffffffff00000000000000000000f0f0f0f0f0f0f0f0f000f000f000f000ffff0000ffff0000fafa0000fafa000000ffff0000ffff0000ffff0000ffff00ffffff00ffffff00ff000000ff000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ff00ff00ff00ff00fa00fa00fa00fa00fafafafafafafafafafafafafafafafa
  | 0, 15 => 0xff0000ffff0000ffff0000ffff0000ffffffaaaaffffaaaaaaaaaaaaaaaaaaaac0c0c0c0c0c0c0c0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffffffff0000000000000000ffffffffffffccccccccccccffff000000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0faaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 1, 0 => 0xfa00aa00fa00aa00fa00aa00fa00aa000000ffff0000ffffffffffffffffffff0000ffff0000ffffffff0000ffff00003f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0fcccccc00cccccc00cc00cc00cc00cc00ffffff00ffffff00ff00ff00ff00ff0000ff00ff00ff00ff00ffffff00ffffff00ff00ffff00ff0000ff00ffff00ff00
  | 1, 1 => 0xffffffffffffffffff00ff00ff00ff00ffffffffaaaaaaaa0000000000000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffccccccccffffffffccccccccffffffffffffffffffffffff00000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffaaaaffffaaaafafaaaaafafaaaaa
  | 1, 2 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0aa88aa88aa88aa88aa88aa88aa88aa88cccccccccccccccc88888888888888883333333333333333222222222222222200000000ffff000000000000ffff0000ffffffaaffffffaa000000000000000033333333333333330000000000000000cfcfcfcfcccccccccfcfcfcfcccccccc
  | 1, 3 => 0xffffffffffffffffffff0000ffff0000aaaaaaaaafafafafaaaaaaaaafafafafaa00aa00ffffffffaa00aa00fffffffffffffffff0f0f0f0fffffffff0f0f0f0ffffff00ff00ff00ffffff00ff00ff00ffffccccccccccccffffccccccccccccffffffff00000000ffffffff0000ffffaaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | 1, 4 => 0xccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa00000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaffaaff00000000aaffaaff00000000ccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaaccccccccccccccccffffffffffffffffffffffffff00ff00ffffffffff00ff00
  | 1, 5 => 0xf3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f00000ffffffffffff0000ffffffffffffaaaaaaaaffffffffaaaaaaaaffffffffff00ff00cc00cc00ff00ff00cc00cc00ffffaa00ffffaa00aa00aa00aa00aa00ffffff00ffffff00ffffff00ffffff00555055505550555055505550555055500000ffff0000cccc0000ffff0000cccc
  | 1, 6 => 0xffffffcc00000000ffffffcc00000000fff0fff0fff0fff0fff0fff0fff0fff0aaaaaaaa88888888aaaaaaaa888888880f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000f0f0f0f0f0f0f0fffff0000ffffff00ffff0000ffffff00f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0
  | 1, 7 => 0xffffffffffffffffffffffffaaffaaffaaffaaffaaaaaaaaaaaaaaaacfcfcfcfcfcfcfcf0000000000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fffffffffffff0f000000000000000000f000f000f000f000f000f000f000f00aa00aa0088008800aa00aa0088008800ffffffffffffffffffff000000000000
  | 1, 8 => 0xff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000fffffffff0f0f0f0ffffffff00000000ffff0000ffff0000f0f00000f0f00000ffff0000fafa0000ffff0000fafa0000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ff00ff00ffffff00ff00ff00ffffff000000000000000000fffffffff0f0f0f0
  | 1, 9 => 0xc0c0c0c0c0c0c0c0ccccccccccccccccfffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ff00ff000000ff00ff00ff000000ff00cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfaaffaaff00ff00ffaaffaaff00ff00fffffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 1, 10 => 0x33333030333330303333303033333030f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0aa00aa00aa00aa00aaaaaaaaaaaaaaaaccccc0c0ccccc0c0ccccc0c0ccccc0c0cfcfcfcfcfcfcfcfccccccccccccccccf0f0f0f0f0f0f0f0fffffffffffffffffffff0f000000000fffff0f000000000fffffffffffffffffafafafafafafafa
  | 1, 11 => 0x55005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaff5555555550505050555555555050505005050505050505050505050505050505fe00fe00fe00fe00fe00fe00fe00fe000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff000000
  | 1, 12 => 0xffffffff0000ffffffffffffc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8aaffaaaaaaffaaaaaaffaaaaaaffaaaaccccccccccccccccffffccccffffccccccccccccccccccccc0c0c0c0c0c0c0c0000000000000000000ff00ff00ff00fffffffffffafafafa000000000000000033333333333333333030303030303030
  | 1, 13 => 0xff00fa00ff00fa00ff00fa00ff00fa00ccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfcffffffffffffffffaaaaaaaaaaaaaaaaffffaaaaffffaaaa000000000000000055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500
  | 1, 14 => 0xffff0000ffff0f0fffff0000ffff0f0fffffffff0000ffffffffffff0000ffff5500550000000000550055000000000000ff00ff0fff0fff00ff00ff0fff0fff00000000ffffffff00000000ffff0000fffffafa00000000fffffafa000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00005555000055555555555555555555
  | 1, 15 => 0xf0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000cccccfcfcccccfcfcccccfcfcccccfcfffff0000ffffffffffff0000ffffffffccccccccccccccccffccffccffccffccaaaaaaaaaaaaaaaaaaffaaffaaffaaff30303030303030303030303030303030
  | 2, 0 => 0xfffffffff0f00000fffffffff0f00000ffffeeeeccccccccffffeeeecccccccc55555555000000005555555500000000ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000fffffff000000000fffffff000000000aaaaaaaa00000000aa00aa00000000000000ffff000000000000ffff00000000
  | 2, 1 => 0xaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000fffff0f0fffff0f0fffff0f0fffff0f0aaaaaa0000000000aaaaaa0000000000ccffccffccccccccccffccffcccccccc00ff00ffffffffff00ff00ffffffffff33333300333333003333330033333300ff00ff00fc00fc00ff00ff00fc00fc00
  | 2, 2 => 0xffffffff00000000ffccffcc00000000f000f000f0f0f0f0f000f000f0f0f0f0ffffeeeeffffeeee0000000000000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffeeeeeeee0000000000000000cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdfffffffffffffffff0f00000f0f00000cfcfcccccfcfcccccfcfcccccfcfcccc
  | 2, 3 => 0xcc00cc00cccccccccc00cc00ccccccccf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffff0000eeee0000ffff0000eeee0000aaaaaaaa0000aaaaaaaaaaaa0000aaaaffff00ffffff00ff00ff00ff00ff00ffffffff00ffffff00ffff0000ffff00000000ff000000ff00ff00ff00ff00ff00ffffcccccccccccc0000000000000000
  | 2, 4 => 0xfffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00
  | 2, 5 => 0xf0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f0000fa00fa00fa00fa00fa00fa00fa00faaa00aa00aa00aa00aa00aa00000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffff00cc00ff00cc00ff00cc00ff00cc00
  | 2, 6 => 0x33333333333333333333000033330000ffffffff00000000ffffaaaa000000005555555555550000555555555555000000ff00ff00ff00ff00ff00ffffffffff00000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaffffffff0000000000ffff0000000000000000ffff3333ffff0000ffff3333ffff
  | 2, 7 => 0xffffffff000000ffffffffff000000fff0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffffffffffffffff00ff0000000000ffff0000ffff3333ffff0000ffff3333ff00ee00ff00ee00ff00ee00ff00ee00333333333333333333003300330033000000ffff0000f0f00000ffff0000f0f000003333333333330000333333333333
  | 2, 8 => 0xffffffccffffffcc000000000000000000ff00ff00cc00cc00ff00ff00cc00ccaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaffaaffffffffffaaffaaffffffffffffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffccccffffccccffffccccffffccccffffffffffffffff000000ff000000ff
  | 2, 9 => 0xaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffcfcccfcccfcccfcccfcccfcccfcccfccffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf0f0f0fff0f0f0fff0f0f0fff0f0f0ff0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffffffff0000ffff0000ffff0000f0f0f0f0fffffffff0f0f0f0ffffffff
  | 2, 10 => 0xf0f0f0f000000000f0f0f0fffff0000ffff0000ffaa0000ffaa0000fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffff000000ff0000ffff000000ff0000aa00aa0000000000aa00aa0000000000eeeeeeee00000000eeeeeeee00000000ffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00
  | 2, 11 => 0xffffffff00000000ff00ff00fffffffffff0fff000000000000000000000000000000000ffffffffccccccccffffffffffffffff000000000f0f0f0f0000ffff0000ffff0000ffffffffffffffffffffffffffff0000000033333333ffff0000ffff0000ffff0000ffffffffffff0000fcfc0000ffff0000fcfc0000
  | 2, 12 => 0xffffffff00000000fffff0f00000000000ff00ff33ff33ff00ff00ff33ff33ff3232323232323232323232323232323200ff00ff00f000f000ff00ff00f000f0aaaaaaaaffffaaaaaaaaaaaaffffaaaaff00ff00ff00ff00ff00ff00cc00cc00ffffeeee00000000ffffeeee000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
  | 2, 13 => 0x55445544554455445544554455445544aaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff00000000000000000f0f00000f0f00000f0f00000f0f0000fffffffffffffffff0f0f0f000000000cccccccccfcfcfcfcccccccccfcfcfcf
  | 2, 14 => 0xff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ccccccccccccccccdddddddddddddddd00000000ffffff0000000000ffffff00ffffffff00005555ffffffff00005555
  | 2, 15 => 0xffffffff00000000ffffcccc00000000fffffffffffffffff000f000f000f0000000000000000000ffffffff00000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccffffffff00000000ffffffff00ff00ff
  | 3, 0 => 0xffffffaa00000000ffffffaa00000000ffffffffff00ff00ffffffff00000000c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc000f000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00ffffffffaa00aa00ff00ff00aa00aa00ff00ff00ffffffff00000000ffaaffaa00000000cccccccccccccccc00cc00cc00cc00cc
  | 3, 1 => 0x55555555555555555555555500000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000ffffffffff000000ffffffffffffccccccccccccccffccccccccccccccaaaaaaaaffffffffaaaaaaaaaaaaaaaa
  | 3, 2 => 0xfffffffffcfcfcfc0000000000000000c0c0ccccc0c0ccccc0c0ccccc0c0ccccaabbaabbaabbaabbaabbaabbaabbaabb000000ff000000ff00ff00ff00ff00ffff00f000ff00f000ff00f000ff00f000ffff0000ffff0000ffcc0000ffcc0000ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 3, 3 => 0xffffff00ffffff00ff00ff00ff00ff00ff00ff00ff00000000000000ffffaaaa00000000ffffaaaaff00ff00ff00ff00ff00ff00aa00aa00ffffffffffffff0000000000000000005555555544444444555555554444444400ff00ff00ff00ff00ff000000ff0000ffff0000ffcc0000ffff0000ffcc0000
  | 3, 4 => 0xffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaafffffffffff0fff0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0ffffaa00aaaaaa00aaaaaa00aaaaaa00aaaafffffafafffffafa000000000000000033333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00
  | 3, 5 => 0xffff0000fffffffffffff000f000fffffffff000f000ff00aa00ff00aa00aa00aa00aa00aa000000000000ff00ff0000000000ff00ff00005555ffffffff00005555ffffffffff00ff00ff00cc00ff00ff00ff00cc0000000000f0f0f0f000000000f0f0f0f0fafafafaaaaaaaaafafafafaaaaaaaaa
  | 3, 6 => 0xffffffffffffcccc0000000000000000aaaaaaaa00000000aaaa000000000000aa00aa00a000a000aa00aa00a000a0000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff000000000000ffff0f0fffff0000ffff0f0fffffff00ff00f000f000ff00ff0000000000ff00ff00fa00fa00ff00ff00fa00fa00
  | 3, 7 => 0xffffffff00000000ff00000000000000ffffff00ffff0000ffffff00ffff0000ffff0000f0f00000ffff000000000000ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff0000000033303330333033303330333033303330aa00aa00aaaaaaaaaa00aa00aaaaaaaa
  | 3, 8 => 0xffffffff00ff00ffffffffff0000000033333333ffffffffffffffffffffccccccccccccccccccccccccccccff00ff00ff33ff33ff00ff00ff33ff33ffffff00ff00ff00ff00ff00ff00ff00cccfcccfcccfcccfcccfcccfcccfcccfccccccccc0c0c0c00000000000000000000000000f0f0f0fffffffffffffffff
  | 3, 9 => 0xaafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaa33333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00c0c0c0c0ccccccccc0c0c0c0ccccccccff00ff00ff0fff0fff00ff00ff0fff0f
  | 3, 10 => 0xffffffffffffffff0000ffff0000ffff0000ffff0000ffff00000000000000000f0f0f0f000000000f0f0f0f00000000ffffffff00000000ffffffffffffffff000000000000ffff000000000000ffff5555555555555555555500005555000055555500555555005555550055555500faaafaaafaaafaaafaaafaaafaaafaaa
  | 3, 11 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffff0000ffff0000cccc0000cccc0000ffaaaaaaffaaaaaaffaaaaaaffaaaaaa00003333000033330000333300003333ccccccccffffffffccccccccffffffffaaaaffffaaaaffffaaaaffffaaaaffffff05ff05ff05ff05ff05ff05ff05ff05f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3
  | 3, 12 => 0x555555550000000055555555ffccffccffccffcc000000000000000000000000000000005555555555555555ffaaffaaffaaffaaffaaffaaffaaffaaffffffccffffffccffffffccffffffccffccffccffccffccffccffccffccffccffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffc
  | 3, 13 => 0xffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffccccccccccccccccffffccccffffccccccccccccccccccccfffff000fffff000fffff000fffff000ffffffffff000000ffffffffff000000ffffffffccccccccccccccccccccccccffaaffaaffaaffaa0000000000000000
  | 3, 14 => 0xff00ff00ff00ff00aa00aa00aa00aa00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcaaaaaaaaaaaaaaaaffffffffffffffffffaa0000ffaa0000ffaa0000ffaa0000ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaff000000ff000000000000000000000000000000333333330000000033333333
  | 3, 15 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0eeee0000eeee0000eeee0000eeee0000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ffff0000ff000000ffff0000ff000000ffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000
  | 4, 0 => 0xffffffffffffaaaaffffffffffffaaaa00000000000000003333333333333333ffffaaaaaaaaaaaaffffaaaaaaaaaaaaccffccffccffccffccffccffccffccffccccffffccccffffccccffffccccfffffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefe
  | 4, 1 => 0x330033003300330033003300330033ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000ff00ff00ff00ff00cc00cc00cc00cc00fffff0f0ffff0000fffff0f0ffff0000ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffcccc
  | 4, 2 => 0x550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaaffffffff00000000cccccccc00000000fffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa00fff0fff000000000fff0fff000000000eeeeeeeeeeeeeeee0000000000000000
  | 4, 3 => 0xffff0000aaaa0000ffff0000aaaa0000fff00000fff00000fff00000fff00000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccff00aa00ff00aa00ff00aa00ff00aa00fffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000
  | 4, 4 => 0xfafafafafafafafaaaaaaaaaaaaaaaaafffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccfafafafafafafafa000000000000000000005555000055550000555500005555
  | 4, 5 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff0011111111111111111111111111111111ffff0000000000000000000000000000
  | 4, 6 => 0xfffafffafffafffafffafffafffafffafffff0f0fffff0f00000000000000000ff00ff00ff000000ff00ff00ff000000ff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccffffffff00000000aaaaaaaa00000000fffffffffcfcfcfcfffffffffcfcfcfcffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 4, 7 => 0xffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000fff0ff00fff0ff00fff0ff00fff0ff00ffcc0000ffcc0000ffcc0000ffcc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x900812018005040020440a001403040020140050400203c0600140e010030080150380400c0d0314030080b028005024030200600140300807018005010030080500140400c02004005
  | 6, 0, 0 => 0x10008110182f001800010030202e04c006000040b41805c2c07d800010030082b028006000030642a05c130598000380400c020a41360000900c020a01300180009c040981805c1360000400c250182400180008c020881704c216000030801805c1307d800068020601e04c166000040701d05c1306d8000101c0601704c1b60001a0641805c13059800054100081404c006
  | 6, 0, 1 => 0x10100081404c0006dc00010260601704c1f6000040e4020480600180001003008110280060000400c020e0130dd800010030080c0d800600003064180781305980001026060170d8356000090081206017001800038030080c04c3460000400c0203c06001800010030201704c2160000400c02060130cd80001003018130c80060000400c020c40600180000c300601704c006
  | 6, 0, 2 => 0x400c0c04c460018000102d1141704c1f6000040081805c131118000102d060170d81f60000410c1805c1307d8000100300840028006000040981804c420d580000c020a81710416600004100060903f0018000403e0603d04c0060000400c020502400180008c3c0881704c006000040701805c3b06d8000380400c020e813600003040020502f00180000c020a8170bc166
  | 6, 0, 3 => 0x310006090340018000380400c0203024600004138020441300180001003008220280060000400c4d0601704d80000c021301704c006000040701805c4b06d8000102d060131081f60000400c020302f00180000c200604a04c356000030f02205c1308580001026060170bc3560000412402050130018000100300818120006000040701805c3606d80011c2d0603d04c006
  | 6, 0, 4 => 0x40081d05c3b06d8000101c060170bc1b60000409818018130d58000380400c080181360000409818128130d5800150030081804c3760000400c1802846001800010530601704c1b60000900c02060130cd8000102d060170bc1f60005200c020601704d80002402060171440060000400c5005c13001800040020601713c006000040701804c4206d8000380400c02030136
  | 6, 0, 5 => 0x4070180181306d80017c020605e04c1b60001a0081804c16175800010490083804c006000040b4180181307d8000403e1141704c0060005c0102d0601704d800040020603d0bc0060000e010030081802980001003008140d8006000020601704c5b0018000380400c021680660000400c5901846001800010031601715c006000040601704c560d58000380400c02154136
  | 6, 0, 6 => 0x470b41805c1307d80001003008140bc0060000e01003008640318000380400c020303660000408c4005c240018000100218c1704c006000620081805c130018000102605c131843560005f0701805c1306d80000c20060130d45d6000470b44505c130018000100305013118006000100f81805c1307d8000102d0601307c6060005f0081804c1b1758000380400c02164066
  | 6, 0, 7 => 0x400c020186900180001008018130fc0060000400c4005c240858000380400c0c04c466000040981804c351758000101805c131a01f6000040b41704c6107d800024030201805c00600003040020600a00180000c0201c1805c00600003008670181300180000c0202c170bc6660000e010030081404d800010030086505c006000030641804c1617580001002030130fc006
  | 6, 0, 8 => 0x900c021c0060018000102d0601307c5d6000100084505c2f001800010030601704c6f600004008180283f00180000c02030130d0006000031b85805c130018000380400c020302f60000400c02028610018000981805c130d03560000400c021b4060018000106c0601704c356000040701704c6106d80000c3e060131ac5d6000030086a05c130858000103900c08018006
  | 6, 0, 9 => 0x30082205c7808580004002060131dc5d6000030807605c130d5800010021d40604c006000040601704c7400180004002060170bc1f6000041cc1805c1306d800010030207205c0060002d0601704c3407d80001002164060fc006000030200604c340018000101c0601306c5d60000400c71018130018000101c0605e04c1b6000200981805c130d580017c020741704c1b6
  | 6, 0, 10 => 0x40987605c130d58000107f0601704c006000040701805c7e06d80000c02164060d0006000040981805c130d5800010030080c090006000030082205c2f08580001002050130fc0060007d010030087c04d80000c020601704c7b6000040981805c240d580000c0202c060bc00600003008180283400180000c7a0081804c1660000400c0205c131e58000701805c130d01b6
  | 6, 0, 11 => 0x40b41805c1307d8000100300887018006000860101c0601704d800010850081805c136000100080f060170018000380400c0204c8460001a0082a05c1305980000c6e0601704c1f6000040b41805c2407d80000c6e0608304c006000040b4180f41307d80004082060170bc0060000e01003100060918000101805c132041b60000400c5805c2400180000c1805c13200006
  | 6, 0, 12 => 0x38040080c04c3f6000030081404c3400180001026060172243560000400c02220060018000101c060170901b6
  | 7, 0, 0 => 0x400c0202c1704c6670000300820060130005d70000400c02060131081f70000400c02240131840070000400c8f05c13184357000030600604c460d00070000400c1805c78118007000000101c0601704c1b60000400c02060132385d70000400c18078131180070000400c1809042118007000042341805c132300070008b150030081804c0070000400c02060170902170008a068020601704c1670004700c020601704c007
  | 7, 0, 1 => 0x40082605c131840070009900c020601704c0070000400c1805c131181f7000030081805c980d00070000300859060170d00070000e010030089705c1370000400c0225c172580070000400c020601704c2170000400c1804c951180070000400c0206013250007000030081805c2f24c0070000400c020601704c9270000400c02114170bc0070000400c2b05c13118667000030400205c2f1840070000400c0204c61000917
  | 7, 0, 2 => 0xa10380400c0204c617000a000c3e0600604c0070000427c02060170ec1b70000001003008180280060009a00c10008180bc0070000400c02060172780070000423c1805c130fc3570000400c020607e0005d7000030081805c9d0d00070009c010030201704c0070000e010030082a05c1370009b00c3e0601704c0070109a04002060130001b80000400c020a8171040070000400c02100060900070000300870018130d0007
  | 7, 0, 3 => 0x400c02060060ec007000040081805c132a00070000400c020d8610005d700004008180f4130fc0070000e024030081805c1370000400c02060a704c0070000426803008180900070000400c0206017298007000150400206017294007000030081805ca50d0007000100081805c2f0fc0070000400813108610fc0070000400c0206017290007000a3010030081804c007000040081804c3f000917000030081805ca20d0007
  | 7, 0, 4 => 0x4138030081804c0070000400c0205cad18400700004268030081804c0070009c00c020881704c21700003008180182f0d0007000a1038040081804c3f70000400cac060170900070000400c020601e0bc0070000400c02060172ac0070000e010030084505c1370000405c13184460fc0070000e010030604005c247000aa11c2d0601704c00700004068020600604c0070000400c19060170bc0070000400c02060172a4007
  | 7, 0, 5 => 0xb20081805c130d00070000400c19060171040070000400cb105c132c00070000e010030087c0181370000317c02060170ec007000040081d05c130fc0070000400c02060170bc1f70000400c022bc13000917000030081805c7e0d00070008a00c02060170d81670000400c02060240585d7000040081805c130fc007000030081805c2f2b80070000400c020ac170bc66700004008180d83f0005d70008a00c020a81704c167
  | 7, 0, 6 => 0x1003008590180060000e01003008180781370000e01003008180904270000400c020601e1040070000400cb6100170bc0070000400c02060131dc5d700003008170d8610d00070000400c82060170d8007000040081805cad0fc0070000400c0205cb51840070000400c1805c132040070000400c0205c132d0007000040087605c130fc0070000400c02018132cc0070000e010030641805c1370000e010030080c04c007
  | 7, 0, 7 => 0x400c0204c61000bd700004008170bc610fc0070000400c0205cbc1840070000400c020601704cbb70004700c02060170b00070000400c02018132e80070000400c0221c1805c007000042a81805c131a00070005400c02060170bc0070000408c021001704c007000042a82d05c131840070000400cac060172e40070000e00c020600604c3470000e010030081805c787000042e0020601704c1b7000b700c020601704c007
  | 7, 0, 8 => 0x8a00c190601704c16700003040020602f0005d70000400cc10601704c007000c0010030081805c1370000427c02060170d81b70000400c0206041108007000bf228030081805c137000041240205c131840070000400c8f060130d45d700002060170d83f0d00070009c0082205c130fc0070000e010030081804c957000040081805cb50fc0070000400c1805cbe1180070000400c02060170903770000e0100306017090467
  | 7, 0, 9 => 0x400cc70601704c00700004268490081804c007000040081805cbc0fc0070000400c3c060170900070000400826060130005d70000900c020600604c0070000400c02088060900070000e010032d84005c137000c600c020601704c007000c500c020601704c1670000400c023100604c0070000430c020601704c0070000400c020605e0900070000400cac060172d40070000400c020604a0d80070000400c02060c2090007
  | 7, 0, 10 => 0x400c023400604c0070000e0100205c131843f70000e010030081833c1370000400c023380604c00700004008cd05c133300070000400ccb0601704c0070000400c02328241840070000400c1805cc91180070000400c13184460005d700004320020441704c00700004040021141704c0070000e010030601704c4670000400c022201805c0070000400c1805c961180070008a00c020601e04c1670000400c1805c41118007
  | 7, 0, 11 => 0x400c820601704c1f70000400c0205c891840070000400c3e1000604c0070000400c02060d304c0070000400c1c060170900070000400c820608304c0070000317c02060170d800700004060131183f0005d70000323c1805c130d03570000400c0205c2c184007000040086c0601704c007000d2010030087c05c1370008a00c0206013108167000d100c02060170bc0070000400c3c0601704c00700004124ac0601704c007
  | 7, 0, 12 => 0x4364020601704c0070000400c02060172d437700004008d80601704c1b7000030086e0601704c0070000400c020601335c0070000400c020ac060d800700003008180f4130d00070000400c190600604c0070008a00c1805c131181670000400c02060ad0005d700004008d605c130fc0070000e010030081805cd570000300813108610d00070000400c8206013108007000030081804c340009170000400c02060d40d8007
  | 7, 0, 13 => 0xa1038030081804c3470000400c02060de1080070000400c02060173740070000400c1c0601704c0070000400c02060061e00070000400818328130fc0070000305c13184460d00070000400c02018133700070005c010030081805c1370000400cdb0601704c007000040081805c2c0fc0070000408c02060170d80070000400cac3581704c0070001504002060170900070000400c0205c13368007000020981805c130d0007
  | 7, 0, 14 => 0x30081805c130d0007000040083805c130fc0070000400c18018241180070000400c020601704ce1700003008180d8340005d7000040b41805c1306c3570000400c02060133800070009c00c3c0881704c0070000400c180941709000700004040020601704c1f70000400c1c0741704c0070000427c02060131081b700002060131083f0d00070000400c020bc610005d7000040081805c890fc0070000400c02060df108007
  | 7, 0, 15 => 0x400c02060173940070000427c1805c131181b700000010030081404c0060001805c131183f0d0007000030081d05c130d0007000042a82d060130005d70000400c1805cdf1180070000400c02060c22f00070000400c1805cde1180070000400c020600604c1f70000e010e400c0206013700015040020601704c00700004124020601704c377000040081838c130fc0070000400c1805c133883570000400c021001704c217
  | 7, 1, 0 => 0x400c02060173a80070008a00c02060170bc1670000e010030081805c9670000400c02060173a40070000e010030081805c4170000400c02060173a00070000400c0205c3b184007000030081805c1339c0070000400c1839813118007000a101003008180d8007000030081805cad0d00070000400c1812813118007000030087605c130d000700004008180bc3f0005d70000400c02060bc0005d7000a000c3e05c13184007
  | 7, 1, 1 => 0x400c02060172740070000400c02060ee04c007000030081805cb50d00070000317c02060131080070000e01003008ed0601370000408c02060171e000700003008170bc610d00070000400c82060170bc007000a00f81805c130fc007000040080604c610fc0070000400c02060173b0eb70000323c200601704c3570000400c023581704c3770001000818044170bc0070000e01003008131845d7000040680205c13184007
  | 7, 1, 2 => 0x317c1805c131180070000400c02044060d8007000aa0b41805c130d00070004700c02060170d80070000400c1805c130c80070000e01002060130fc5d70000400c0205c133c40070000400c02060172880070000400c02060173c000700002080260601704c0070000300820060170900070000400c020601307c6070000400cef0601704c007000040081805c3b0fc0070000400c020c41805c0070000400c020602e0d8007
  | 7, 1, 3 => 0x400c02060173d4007000490081805c130d00070000400c1805c133d00070000400c2b01813118007000030081805c133cc0070000400c0203c1805c007000aa04002060170bc0070000400c020602c0005d70000427c02060170bc1b70000400c0202c0604c0070008a00c020601710416700002060170bc3f0d0007000030081805cbc0d00070000400c18350131180070000408c0206013108007000f200c020601704c007
  | 7, 1, 4 => 0x7d0380400c020601370000400c180d8421180070000400cfa0081804c0070000400c02060170d82170000400c02060173e40070000400c02060133ac5d7000040081804cf80fc0070000e00c0205c131843470000e010032081805c137000043dc020601704c007000f60081805c2f0fc0070000408c1805c1311800700003008200601704c0070000400c02060890005d70000400c020604a0bc0070004700c021141704c007
  | 7, 1, 5 => 0x400c020881704c2170000400c020602e1e0007000040e4020481805c007000043f8020601704c0070000e0081805c130fc347000043f4020601704c007000042c8020601704c00700003008d605c130d00070000e010030081805cdf70000e010030081805cde70000400c02060fc04c0070000400c02060171f80070000e01003008180182470000306013118340005d700003008201d81704c007000fb0081805c1324c007
  | 7, 1, 6 => 0x300818328130d00070000400c02060d40bc007000a101003060131180070000400c0206006104007000040089705c130fc0070000300820060174040070000400cb101813118007000030081805c2c0d00070000e01003008183981370000317c02060170bc0070000e01003008181281370000900c0205c131840070000400c02100060d8007000f60081805c134000070000400c023340604c0070000400c023fc1704c007
  | 7, 1, 7 => 0x4700c020601704c1f700004418030081804c007000030083805c130d00070000400c020603b0005d70000400c02061051080070000408c02060170bc00700004410020601704c0070000400d030601704c0070000426803008180d80070000400c020605e0ec0070000400c020ac060bc007000a000c3e060130005d70000400c021a80604c007000030081805c890d0007000040082a05c130fc0070010200c020601704c007
  | 7, 1, 8 => 0x400d080601704c0070004700c1805c131180070000e00c5f0081805c137000040084505c130fc0070000400c1805d0511800700003008180bc340005d70000400cac060170d8007000000380400c020301360000400c180b813118007000040604005c240fc0070000400c02060171e02170000406802060130005d7000090081805c130fc0070004700c020601310800700107040020601704c007000030081838c130d0007
  | 7, 1, 9 => 0x10d0081105c130d00070004700c02060174300070000400c02060360585d70000400c020610b04c0070000400c02060131ac5d700004040820601704c0070000423c260601704c3570000400c8f060170903570000400c820601715c0070000e01003008183501370008a00c020600604c1670000427c820601704c1b7000a000c1805c134280070000400c02060134240070000400c11018131180070000400c1905c13184007
  | 7, 1, 10 => 0x400826060170900070000400c0244013184007000a101003008180bc0070000e010230081805c1370000400c020603d090007000030080604c610d00070000400c0205c781840070000400c820600604c0070000400c1c060170ec0070000400c020601743c00700004438020601704c0070000400c02090421840070000400c02060240009170000400c021c02e04c0070000e010030082b0181370000400c0206013108217
  | 7, 1, 11 => 0x400818078130fc0070000400818090420fc0070000400c024440604c0070000e00c02060130d05d70000400c0205c131841f7000a10380400c020602470001a0081805c130d00070000400c020609004c0070000400c17090611180070000400c8f0601704c357000030081805c3b0d00070000e01003008180d84270000400c1805c131182170000400c020480604c007000040641805c130fc0070000900c02060173b0007
  | 7, 1, 12 => 0x40082b05c130fc667000bf010030081804c5d70000400c020602e0bc00700004008260601704c0070000400c021c01704c2170000400c8f1d81704c3570000400c02060170d83770000e01003060170d84670000300820060172240070000427c020600604c1b70000400c1805ca41180070000400c020611204c007000020600604c3f0d0007000040081805c780fc0070000400c020600637c0070000400c0206006378007
  | 7, 1, 13 => 0x400c020601704d1570000400c020611404c377000030081804cf80d0007000040081805c130fc1f7000a10380400c020601370000400c020605e0d8007000a000c3e060172600070000400c02044060bc007000040081804c950fc0070000400c02060c20d80070004700c02060170bc0070000400c40018131180070000406017090460fc0070000400c02074170900070000400c020601704d1370000400c1704c61118007
  | 7, 1, 14 => 0x400c1805c1346c00700004468020601704c1b70009f17c020601704c1b7000040601704c460fc0070000400d190601704c0070000400c0206013001187000042d84005c130fc0070000400c02328361840070000426803060131180070000345c020601704c0070000900c02060130005d7000030091605c130d00070000400c3c060170d80070000400c02088060d800700004008261d81704c0070000400c021d817090007
  | 7, 1, 15 => 0x30081847c130d0007000030089705c130d00070000e0100300811018137000042a82d0603d04c0070000e11c030081805c13700004008260601704c3570000400c024781704c0070000e010030081805d0570000317c020600604c0070009c00c02088170900070000400c02060172b400700004474020601704c007000040081805d1c0fc0070000400c180bc421180070000e01003008180b81370000400c02060170bc217
  | 7, 2, 0 => 0x400c0249c1704c0070000400c19060130005d70000400c02100060bc0070000408c020600604c0070000400d260601704c007000030081805c13494167000030081804c344900070000400c1804c460585d70000448c020601704c0070000e010030080c05c137000030082a05c130d0007000042a82d060170900070000400c020612204c0070000400c1c060170d8007000044841805c134800070000400c0806013108007
  | 7, 2, 1 => 0x426803008180bc007000042a82d0601704c0070000e0100306013108467000030604005c240d00070000400c0205c134bc0070000e01003008170906170000400c0205c134b80070000400c1805c134b40070000400c19060174b0007000040081805c134ac007000032e0020601704c1670000400c02060174a80070000412402060170900070000400c020612904c0070001504002060170d80070000400d2806017090007
  | 7, 2, 2 => 0x400c02060174d40070000400cac060170bc0070000400c1805c131183770000400c1805c134d00070000400c1c0601712c0070000400c18090460005d70000e28c0400c02060137000040081105c134cc0070000400c18018361180070000400c0206013000bd7000030084505c130d00070000400c02060174c8007000034c4020601704c007000040081805c134c00070000400c3c060171e00070000400c02060780005d7
  | 7, 2, 3 => 0x400c02060134e0007000030641805c130d00070000400c18178131180070000400c020603d0b00070000400c18308131180070000400c02060134dc0070000400c8f060172243570000e01003008400181370000e01002060170903f70013600c020601704c0070000e010030081704c6170000400c0205c961840070000400c02358170900070000400c3c060131080070000400c0205c411840070000400c020601307c5d7
  | 7, 2, 4 => 0x30081805c780d00070000400d3b0601704c0070000e010020601704c3f7000040081805c960fc0070000400cca04c61118007000040081805c410fc0070000300818078130d00070000300818090420d00070000400826060172240070000400c02060134e80070000e0109a00c020601370000400c02060ca0900070000400c2201813118007000040081805c134e40070000400c020602f0585d70000400c3e0603d04c007
  | 7, 2, 5 => 0x13f00c020601704c0070000400c020200604c007000030082b05c130d06670000e010032b01805c1370000400c02060064140070000400c024f81704c0070000412402060172d4007000030093d0601704c1670000400c02060e30900070000e01003008180bc4270000400c1c060131080070001a0081805c130001670000400c020e01709000700004040020440604c007000044f0020601704c00700004008131843f0005d7
  | 7, 2, 6 => 0x1003100060900060000400c8205c131840070000400c183784211800700004504030081804c3770000400c02060170bc3770000e01003060170bc467000150400206013108007000030081805c130d01f70000400c0805c13000667000030081804c950d00070000400c020601704d407000040082d0601704c1f70000300820060170d80070000306017090460d00070008a00c0205c131841670004700c020600604c007
  | 7, 2, 7 => 0x8a0081805c130fc167000030601704c460d00070000400c020605e0bc0070000400c020601704d4770000400c02060c20bc0070000e010030201805c1370000400c021d817224007000044340204417090007000032d84005c130d00070000400c1805c135180070000400c1805d451180070000400c0206017510007000040e40206017144007000aa00c200601704c0070005f0081805c130001b700143011420081805c137
  | 7, 2, 8 => 0x400c1805ce51180070000400c0205cdf184007000270100323c1805c1370000400c0205cde1840070000400c0205c1352800700149040020601704c0070000400c3c060170bc0070000400c02088060bc007000a000c3e060170900070000400c530601704c0070000300948018130d00070000400c020182418400700003008182b4420d00070000400c02358172d40070000400c020600604c217000150401805c13118007
  | 7, 2, 9 => 0x4068020601709000700004544020601704c0070000400d500601704c0070000408c020602e04c0070000e010030081801836700003060172b4460d0007000040081c0601704c1b70000400c020601753c0070000400c025381704c0070000427c0205c131841b70000400c023282f1840070000400c02534131840070000400c02060175300070000400c0252c1704c0070000205c131843f0d0007000042081805c130fc007
  | 7, 2, 10 => 0x400c02060a51080070000e0100300818308137000040081805cdf0fc007000040081805cde0fc0070000400c025540604c00700004550020601704c007000a000c3e0601704c0070000400818018240fc00700004124023581704c007000a000c3e0601754c007000042a82d060170b00070008b00c020615204c007000030801805c130003570000400c1805ce91180070000e01003008180905d70000400c0206098108007
  | 7, 2, 11 => 0x400818398130fc0070000400818128130fc0070000400c02060243e00070000400c02074170ec0070000e010030f01805c1370000e01003008220181370000400c02060410005d70000e010030085a06017700004068020601704c0070000400c70018131180070000400c1c060170bc00700106024030081804c0070000400c1805c9811800700004558020601704c0070000400c59060171180070000e0100300818178137
  | 7, 2, 12 => 0xf600c02060170bc0070000400c020601704d5c7000040081805c1356c0070000317c0205c131840070000400c100081404c0070000400c020601704d5a700004564020601704c0070000300820060131080070001504002060170bc0070000400c020a81704c16700004560020601704c0070009c01003100170900070000400c1805ca5118007000030082205c1355c0070000e01003008ca04c6170000408c020601704c217
  | 7, 2, 13 => 0x400c020940604c0070000400c080600604c0070005f0081805c130fc0070008a00c02060130585d70000400c08060e604c0070000400c0225c170900070000400c8f060170d83570000408c0205c131840070000e010030701805c1370000400c020607e1080070000400c180182f118007000a1010030080c04c007000030801805c131180070009c00c021a81704c0070000e00c02060170903470015d010030081805c137
  | 7, 2, 14 => 0xe0100306017378467000040082b018130fc0070000300813184340005d70000400c82060130005d7000030641805c130001670000e054100081805c1370000400c020603d0d80070000400c1805c7e1180070000e00c020601704c347000030081805c960d0007000030081805c410d00070000400c020601704d5e70000400818350130fc0070000400c020d8421840070000400c02060360009170000400c020a817090007
  | 7, 2, 15 => 0x32086e0601704c0070000427c020605e04c1b7000042a8260601704c0070000e010030600604c46700004008180d8420fc0070000400c8f0601704c1f70000400c020601713c007000a10380400c020603670000e00c02060172b4347000030081805d630d00070000400d620601704c0070016100c020601704c0070000400c170d8611180070000400c0205c13580007000030081805c1357c0070000400826060170d8007
  | 7, 3, 0 => 0xe010030085906017700004060170d8460fc0070000400c02074170d80070000300820060170bc0070016700c020601704c0070000400c1805c135980070000427c020601306c5d70000400c020601e04c1670000400c020601359400700002060130fc340005d70000400c1805c135900070000400c020602e04c217000a101003008131840070000400c02060df0005d70000400c02060de0005d70000400c0211417090007
  | 7, 3, 1 => 0x400c020601e0900070004700c0205c131840070000400c7a0081804c0070000400c0205d051840070000400c025a40604c0070000e010030081805ca57000040981805c130003570000400c1906017090007000a101002060130fc0070000400c020616804c007000032081805c130d0007000042082d0601704c0070000400c021d8170d80070000400c3c0600604c0070000e01003008700181370000e010030081805c987
  | 7, 3, 2 => 0x400c1c0600604c00700003040020602f1080070000400c020ac170906670000400c190601704c007000042a8430601704c007000030081805cdf0d00070000e00c020801805c137000030f81805c130006b70009c00c02088170d8007000030081805cde0d00070000317c020605e04c0070000400c8f060131083570000300818018240d00070000400c02018135a80070000400c1842c131180070000427c1c0601704c1b7
  | 7, 3, 3 => 0x400c0205c13184217000470081805c130fc0070000300818398130d00070000400826060131080070000300818128130d00070000400c02060170901f7000042a82d060170d8007000040081805d050fc0070000e010033e802060137000040b41805c135b40070000400c020603d04c1f7000030081805c135b16b70009f0081805c130d01b700004008180b8130fc0070000317c02060130005d70000e01003008180182f7
  | 7, 3, 4 => 0x30081805c135c40070000400c180f4131180070000304002060130585d70000400c020611004c0070000408c3c0601704c0070000408c02060130005d70017000c020601704c0070000400c18018de1180070000e010030081805c7e70000400c02060175bc007000030401805c2f1180070000400c13108611180070000400c1804c4600091700015040020600604c0070000400811018130fc007000030081805d6e0d0007
  | 7, 3, 5 => 0x400c020617504c0070000400c180d8460005d70000400c1805c135d17370000406013108460fc0070000400817090610fc007000a10380400c1804c467000040081805c130fc2170000317c1c0601704c0070000400c020601704c1f70000300818018ad0d00070000e01003008170d86170000400c020617204c007000040981805c13118007000042a82d1141704c0070000400cb6100170900070000412402060170d8007
  | 7, 3, 6 => 0x30082b018130d00070000400d7a0601704c0070000400c1d05c13118007000040081804c3f5e40070009c00c02088171e00070000426803008131840070000e01002060170d83f70000400c025200604c0070017800c020601704c0070000300818350130d00070000400c02358170d80070000400c02060062600070000400c02060ad1080070000400d770601704c0070000400c1805c131180070000400c020601704d767
  | 7, 3, 7 => 0x40b41805c130001f70000400c02060ca0d80070000400c020602f0009170000400c02060062940070000400c82060171f80070017f00c020601704c0070000400c023591404c0070000400c1805cad1180070000400c025f80604c007000230081805c130d0007000045f4030081804c5d70000400c7605c131180070000400840018130fc0070017c010035ec1805c1370000400c8f060170bc357000040081704c610fc007
  | 7, 3, 8 => 0x42a82d0601704c1f70000400c3c0602e04c0070000400c02060e30d800700003008670601704c0070000400c020e0170d800700003604020601704c0070000400c02114170b000700003008200604a04c0070000400826060170bc0070000426802060130fc0070000400c1804c4660000700003008180d8420d00070000400c020603d0bc0070000400c080611405c0070000400cac05c131840070000400c020bc42184007
  | 7, 3, 9 => 0x4008180bc420fc0070004700c02060130005d70000400c4005c136100070000400c02060bc10800700003060170d8460d0007000a10380400c020602f70009c00c2205c131180070000400c02061050005d70000400c1805cb51180070000400c0204c610585d70000400d830601704c0070000400c3e1141704c007000030081805d820d0007000042a82d060131080070000400c170bc6111800700003008200600604c007
  | 7, 3, 10 => 0x400c02060176300070000e010030081804c9170000400c020601762c007000030081805c136280070000400c02060061f80070000400cb6100172f00070000400d890081804c007000a100c02060130d0007010030400206013001188000030081805d880d00070000400c0805c13184007000042b01805c130fc0070018700c020601704c0070018600c3e0601704c0070000427c02060171f81b70000400c1861413118007
  | 7, 3, 11 => 0x400c021d8170bc0070000400c02018361840070000e010020981805c137000041241805c13118007000040081804c3f0585d70000e01003008180f41370000400c260601704c3570000443402044170d800700004060170bc460fc0070000400c02074170bc0070000400c1805cbc1180070000400c026380604c007000040701805c130001b70000e00c100081805c2f70000e010030081310861700003634020601704c007
  | 7, 3, 12 => 0x406802060170d80070000e01002060131083f700003008180b8130d0007000040e4030201805c0070008b010030083804c0070000400c0205c131843770000e0100305c131844670000400c02060171a400700004068020a81704c0070000400c02090610005d7000040201805c130fc007000a000c3e060170d800700004390030081804c0070000400c02060172f80070000400c3c0601704c2170000400c02060130845d7
  | 7, 3, 13 => 0x4008180903f0005d70000400c3c05c131840070009c00c02088170bc0070000400c02060173240070000400c020602c1080070000400818018360fc0070000400c02060170b01f70000400c020601704d9170000300811018130d00070000e010030081805c1370000400c026401704c007000030081804d6c0d05d7000100081805c130007770000400c020601763c007000030081805d050d00070000e01003008180d85d7
  | 7, 3, 14 => 0xe010030087605c137000042a82d060170bc0070008a00c02060170901670000400c021b41805c0070000400c0234c131840070000400c02060176540070000400c1805c136500070000400c02060891080070000400d93060170900070000400c021640604c007000040081805c130fc3770000e0101805c131183f70000e010030081d05c1370000400c3e0601704c1f700004648020601704c0070000400cd605c13118007
  | 7, 3, 15 => 0x30081805c130d02170000400c02060176680070000400c18328131180070000400c1805c136640070000400818178130fc00700004660020601704c0070000400c02060363e00070000400c1805c2c1180070000400818308130fc0070000400cac0601704c3770000e010030081805cad70000400d3e05c131180070000400c020601758c0070000400c020601704d9770000400818658130fc0070000432c1805c130fc007
  | 7, 4, 0 => 0x400c3805c131180070000400c1c05c1318400700004068190601704c00700004008ca04c610fc00700003040020601729400700004504490081804c0070000412402060170bc0070000400c020601704d9b70000306013108460d0007000040f01805c130fc0070000300817090610d00070000400822018130fc00700004208260601704c0070000400c8206017090007000860109f0081805c1370000400c1805c89118007
  | 7, 4, 1 => 0x150400205c1318400700004040020603d04c007000030081704c610d00070000400c820601704c0070000400c8f0600604c3570000400d9c0601704c00700004068020601e04c0070000400c8f0604a04c3570000e00c02060170d8347000044682d0601704c0070000e270030082205c1370000e010030081805cb570000400d3d0601704c3570000400c1838c131180070008a00c020601704c1670000e01003008170bc617
  | 7, 4, 2 => 0x450403008d604c0070007d010030081804c0070000400d9e0601704c007000030081805c136740070000400c02358170bc007000a000c3e060131080070000304002060060bc0070000400cd80601704c3570000400c0225c170d80070000400c17378611180070000427c02060170901b70000e010aa0b41805c1370000400c0205c132cc6670000300840018130d00070000400c180bc460005d700002060170903f0d0007
  | 7, 4, 3 => 0x400c020603b108007000040081805da30fc00700004008260600604c0070000400c020601704da27000044341105c131180070000400c08060130005d70000400c2d0601704c1f70000400c02060136840070000e01002060170bc3f7000040701805c130fc00700004008260604a04c0070000400c020604a090007000036803e0601704c0070000e010030081805cbc70000400c020a8170d80070000467c030081805c137
  | 7, 4, 4 => 0x400c02060ca0bc0070000400c020614d04c007000045501805c131180070000400c026a00604c007001a7040020601704c007000020601704c3f0d00070000400c02060176980070000400c0604c611180070000400c02060173780070000406802060131080070000400da51001704c00700015268100081804c00700003008172b4610d00070000e010490081805c1370000400c026901704c0070009a00c02060130d0007
  | 7, 4, 5 => 0x400c02060e30bc0070000900c021c01805c0070000400c020e0170bc007000040081805c131580070000e01003060131185d70000400c02114170d80070000400c0205c98184007000040681805c13118007000032b01805c130d00070000427c020741704c1b70000400c1805c3b11800700003008180bc420d00070000400daa0601704c0070000406017378460fc007000030094805c136a40070000427c020601704c1b7
  | 7, 4, 6 => 0x400c0205ca5184007000040081805c136bc1b7000030081804c340585d70000400c1c0601704c1b70000400c710601704c007001ae00c3e0601704c0070000400c02060176b40070000317c020601709000700003060170bc460d0007000030f81805c136b00070000e01003008d605c137000040600604c460fc007000030081805c136ac0070000400c820601704c35700000010260601704c35600002060172b43f0d0007
  | 7, 4, 7 => 0x10030080c04c0060000400c821601704c0070000400c1804cf8118007000040081805c980fc0070000400859060170fc0070000400c3c060130005d70000400c023381704c6670000400c020ac060900070000e010030081805c2c7000030201805c130d00070000400db10601704c0070000400db00601704c0070000400c02060062b4007000150081805c132b80070000400c190a81704c0070000400c02060d4090007
  | 7, 4, 8 => 0x400c020601e0d8007000040081805c136d00070000400c020182f184007000040e40300870018007000033041805c130d00070000400c1805c136cc0070000317c020601704c007000030082005c13184007000040081805c136c80070000e00c02060131083470000443402044170bc0070000e010030081805c8970000408c02060170900070000400c19060170d80070000400870018130fc0070000e0100300818328137
  | 7, 4, 9 => 0x30081805c130d03770000e00c1805c131183470000400c02060136e40070000400c1c0605e04c0070000300818090340005d7000030081805db80d00070000400c020601704db770000300818018360d00070000317c02060176d80070000317c020741704c0070000e010030081838c13700004008750601704c0070000e010030083805c137000040081805ca50fc007000a000c3e060170bc0070000400c3c060176d4007
  | 7, 4, 10 => 0x400c9705c131180070000400c02060062f00070000400c02060170d81f7001be040020601704c0070000300818308130d0007000046f4020601704c007000020801805c130fc0070000e01003008180bc5d70000400c1c060130005d70000400c0205c7e184007000042a82d0600604c0070000406802060170bc0070000400dbc0601704c0070000408c020601704c0070000400c020ac170d8667001bb00c1805c136e8007
  | 7, 4, 11 => 0xe0110d0081105c137000a101003008180900070000300822018130d00070000400c02061c504c0070000400dc40601704c0070000400dc30601704c0070000e01003008180301370000400c2a05c131180070000400c02061c204c0070000900c02060131080070000400c0206013085c170000400c700200604c007001c0010030081805c13700003009bf0601704c00700004008180182f0fc0070000300818178130d0007
  | 7, 4, 12 => 0x400c020602f3e00070000400dc80601704c007000040081805c7e0fc007000030081805c1371c0070000e280030f81805c1370000400c021141704c1f700003008ca04c610d0007000100081805c2f0001b70000e010030080604c6170000400cb6100170d80070000400c02060176080070000400c18378460005d7001c6010030081805c137000030083e060130585d70001504002060130005d7000030f01805c130d0007
  | 7, 4, 13 => 0x400c4505c1311800700000010030200604c0060009c08c020881704c0070000372c1805c1372800700004008cd018130fc007000a1010030081804c00700004008170d8610fc0070000e0101a0081805c1370000400c022c40604c0070000406802060171040070000400c020601762000700003008182b4340005d70000e010030081805c3b70000400c190601e04c0070000900c1805c131180070000300818724130d0007
  | 7, 4, 14 => 0x400c02060177440070000400c027400604c007000030081802c170bc0070004700c02060170900070000e00c02060170bc347000030701805c130d00070000400c1805c242c00070000e010020600604c3f70000400c1805dcf1180070004700c020603d04c0070000400c0206017738007000000102d0601704c1f60000e010030081805dcd700004268030081404c0070000400c020602e0900070000400c0206013730007
  | 7, 4, 15 => 0x400c020a8170bc0070000306017378460d00070000400c02060062240070000e010030081804cf87000040081805c1375dd670000400c0225c170bc0070000400c02018137540070000400c020604a2240070000400c02060060b0007001d45f4030081805c137000100081805c1374c0070000400c02060177480070000400c02060980005d70000400c1906013108007000aa0403e0601704c0070000400c0204406090007
  | 7, 5, 0 => 0x400c02060135b05d70000400dd90601704c0070000400c027601704c0070000400c02060a50005d7000a10380400c020301370000400c0206078108007
  | 8, 0, 0 => 0x427c030081805c24002000010030083e0601754c0080000400c021c01704c61002000280030081805c130d00080000400c020601704c0023a00001003774020601704c0080000400c020601704ddc00200022c0400c02060170d80080000400c02061db05c130020000100206017768130fc0080000400c026a01805c13002000010030081805c135b000800000010030081101813001c000100304002060170d80080000400c1805c13184460020000004700c020601704c007
  | 8, 0, 1 => 0x1df00c020601704c34002000010030081805dde04c00800004008700601704c3f0020000109f00c020601704c008000000380400c02060170d9c0000c020601704c460d000800039024030081805c1300200001003008185481704c0080000400c020ac1805c24002000010030081805c136e80080000400c020801805c130020000000400c1804c4211800700000010030081709061001c0022c0400c020611404c00800000010030081805c13085c00010030083e0601704c008
  | 8, 0, 2 => 0x1e1010030081805c130020000110d00c02060130005d80000400c020ac1805c130020000380400c020600604c0080000400c020b41805c24002000010030081805c2f184008000040e40300870060170020000000400c021000604c0070000001002060170903f001c002800400c02060172600080000400cb60081805c2400200001003780020601704c00800000010030081704c61001c000109f00c020741704c008000040081805c130fd000020002280400c02060170bc008
  | 8, 0, 3 => 0x400c020601704de50020002280400c02060171040080000400de40081704c61002000010031c0080601704c0080000400c100081804c42002000010030082d0601704c0080000400c8f0081805c36002000000040081805c130fc0070000478c030081805c13002000010032d8020601704c0080000400c184501704c460020002840400c020601704c008000a000c020f81805c13002000010030081805c136bc008000000109a00c0206013001c0000de20081805c130d0008
  | 8, 0, 4 => 0x4790020601704c3f0020000000400c02060130585d70000001003060170bc46001c00010020601704c3f0006680000400c020601704c001de000010030401805c13118008000042a80323c1805c130020000380400c020601704c6180000400c020601704c0079a000010030081805c1355c00800000010032b01805c13001c00010030081805c2400016800003008180881704c340020000000400c020602f1080070000e2280400c020601704e00005403040020601704c008
  | 8, 0, 5 => 0x400c020601105c240020000000e010030081804c4270000400c027401805c130020002700400c021001704c0080000400c02060170d80006e0000103900c020601310800800004504030081805c36002000010030081805c13001e880010d00c020601704c340020000000400c080601704c0070000400c020601704c0005a000010023341805c130fc0080000400c020601704de700200001003008b10601704c0080000400c020601704dd700200022c0400c1805c13118008
  | 8, 0, 6 => 0x400c02060ec04c950020007a80400c020601704c00800000010030081805c130ddc003480400c020601704c008000000380400c1805c13119c0001003008187a41704c00800000010030081809000175c00010032d802060172f000800000010030081801836001c00010030081805cad04c008000040e4030601704c46002000010030097b0601704c0080000400c020601704dd50020000100300870060130005d80000400c8f0601704c000d6000010030081805c13610008
  | 8, 0, 7 => 0xe01003008184501704e000011eb00c020601704c0080000400c1805cec04c46002000038045f4030081805c1380008b0114100c020601300200022c0400c02060170bc00800000010030f01805c13001c000000400c020880604c007000042a8030081805c240020000100323c020601310800800015010030081704c610020002840e010030081804c008000042a803008180f413002000010030081805c135d00080000400c100081805c2f00200001003008183b013108008
  | 8, 0, 8 => 0xc020601709034001c00010030081805c137c0008000047bc030081805c13002000010aa00c020601704c0080000400c02061ee05c1300200069c0400c020601704c00800015010020601704c3f0020000109a00c020601704c00800004484020601704c3f00200001003008187b4170900080000400c020604005c2400200000c021c01805c130d00080000400c8f0601704c460020002280400c020600604c0080000400c02061ec05c130020000000400c0232813184007
  | 8, 0, 9 => 0x54100081805c13001c00000030081805c130d00070009c010030081805c360020000388b010030081805c1380000400c02060131080006e0007500400c020601704c0080000400c020ac1838c130020000000e010030081805c2f700000010030701805c13001c000100379002060130005d80000400c0206017090000d60000380400c100081805c1380000400df30081805c13002000011f200c020601704c0080000400c020601704c007c600050c0e010030081805c138
  | 8, 0, 10 => 0xe0103900c020601704e000010030081805c360d00080009c010030082205c13002000000030081805cad0d000700004009f60601704c3f0020007d40e010030081805c1380000427c030081805c3b0020000380400d420081805c1380000400c1805c131180006e000010030081805c360fc0080000400df40081805c13002000010030081805c1300035800000010030601737846001c000114100c1805c13118008000a0010030081805c2400200001003008190601704c008
  | 8, 0, 11 => 0x400c020601704c007e20000000400c021c00604c00700000010030085906017001c00010030081805c137dc008000030081805c130d09300200001003694020601704c0080000e010030081704c61002000010030081805c241180080000400c020601704d3300200000de40081805c130d00080000400c020601704cb30020002800400c020601704c008000030081805c130d00019a0000380400c020607c05c13800000010030600604c46001c000100323c02060170bc008
  | 8, 0, 12 => 0x400dfa0081805c13002000010030081805c2f0001b80000e0100323c020601704e000010030081805c130017380000e010020601704c3f0020000114100c02060170bc00801003040020601704c0006e40001003788020601709000800015010030081804c00176000010030081805c131180080009c010030081805c78002000010032d8021001704c0080000400c020601704cba0020000380400c02060173b0138000046f8030081805c13002000010037e4020601704c008
  | 8, 0, 13 => 0x400c02060131083f002000010030081805c13000eb80000400cb80081805c130020000000400c02060060bc0070000400c020f81805c3600200001003008187f81704c008001fd010030081805c130020000100300818088170900080000000c020801805c13001c0001003008183101704c0080009c010030081804c4200200001003040020600604c0080000400c020981805c13002000010030081805c13494008001fc010030081805c13002000010037ec020601704c008
  | 8, 0, 14 => 0x1500c020601704c34002000010030601704c460fc0080017c010030081805c130020000380400c020601704c1b800004434030081805c240020000109f00c02060170d80080000400c020601310834002000010030081805c1374c0080000e0114100c020601704e0000000400c02060171f80070000400dff0081805c13002000010aa00c3e0601704c0080000400c023401805c130020002700400c1805c131180080000400c023381805c13002000010aa00c02060170b0008
  | 8, 0, 15 => 0x1002060170d83f001c00010032d802060170d800800201010030081805c13002000010030081805c1337000800004434030081805c1300200001003008430601704c0080000400c3e0601704c000d6000010020601704c3f3300080000400c028001805c13002000010030082b060170d8008000000380400c020600604dc00010030601704c460d00080000400c3e0604005c130020000103900c020600604c0080009c010030087005c130020000000400c0205c36184007
  | 8, 1, 0 => 0x400c820601704c0006e000010030081805dda04c0080000400c8f0081801813002000010aa00c2d0601704c0080008a010030081704c61002000010030620405c1311800800003009f60601704c340020000100323c020604a04c008000a0010030f81805c130020000380400c02060130005d80009c010030081805c2f002000010020620305c130fc0080000400c024f41805c130020000100300818018ec04c00800202010030081805c13002000010030082d060170d8008
  | 8, 1, 1 => 0x4040020601704c0006e000010020601704c610fc0080000400c0264c1805c13002000010030b41805c13000358000000100323c1805c130d5c000109f00c02060131080080000400c3e0601704c46002000228040081805c130fc0080000400c02060170bc34002000010030081805c360001680000400c490081805c13002000010030081805c130006b800015010030081805ca500200001003008d80601704c0080000400c02060170bc3f002000010030083e06013108008
  | 8, 1, 2 => 0x10020981805c13001c00010030082b060131080080000e010030081805c130fe0000109f00c1805c1311800800027010030081805c130020000100300818018130001b80000e00c020601704c34002000010030081805c138180080000400c020601704d00002000010030601704c466e800800004814030081805c13002000010030081805c130586680000000c100081805c2f001c000000400c0204c4218400700000010030081804c00245c000389c010030081805c138
  | 8, 1, 3 => 0x400c02060170900019a0000000400c02060360005d70000400c2b0601704c46002000010030082d060131080080000001002060131083f001c00010032d802060131080080000400c020600b05c1300200001003008188241704c0080000e010030081805c130d2000000a10380400c0206013700208010030081805c130020002fc0400c020601704c008000000100305c1318446001c000100300818044170d80080000400c820081805c1300200081c0400c020601704c008
  | 8, 1, 4 => 0x4024030081805c13002000010030081805c1323000800000010030081805cad001c00010aa00c02060170d800800000010030087605c13001c00010030081805c135b40080000400c024501704c6100200000c020601704c340016b80000400c2d0601704c46002000010030081805e0b04c008000000101805c131183f001c000000400c020741704c0070000400c020f81805c2f002000010032d81805c1311800800004234030081805c130020000120a00c020601704c008
  | 8, 1, 5 => 0x1003008170bc61001c00010030081805c1324c0080008a010030081804c00176000010020611405c130fc0080000400c02061ed05c3600200001003838020601704c00800004434030081105c130020000100300818100170d8008000042a8030084505c1300200001003008cd0601704c0080000400c100081704c610020000109f00c02060170bc00800004834030081805c13002000010020601704c3f4800080000400c02060131080005a000010030081704c610020c8
  | 8, 1, 6 => 0x10aa0b41805c13001c002700400c020600604c0080000400e110081805c130020000109a00c100081804c0080000400c020ac1805c2f002000010030081805c360003580000400c021a81805c130020000380400c020f81805c1380000000c02060170d834001c0022c0400c0205c1318400800186010030081805c130020000009c00c020881704c0070000400c020601704c00842000010030601704c460001680000400cb10601704c46002000010030081805c1383c008
  | 8, 1, 7 => 0x380400c0205c13185c000100384c020601704c0080000400c028481805c130020000103900c0205c131840080000400c020ac1704c0019a0002800400c02060170d800800000010490081805c13001c000380427c030081805c1380000400c0205c131856a00200022c040081805c130fc0080000400c020600604c3f002000010030082d060170bc0080000001002060170bc3f001c00010032d802060170bc0080000400c1a0081805c13002000010100081805c130fc008
  | 8, 1, 8 => 0x42a8030081805c1307e000010390081805c130fc00800216010030081805c1300200000c020601704c610d000800000010030601311800175c00010030081805e1504c0080000400c020601704cae0020000380400c020ac1805c1380008a00c020601704c34002000010030601704d7411800800214010030081805c130020000540400c02060170900080000400c020601704c0007e0000100300818018130d00080008b010032b01805c13002000010030601105c13118008
  | 8, 1, 9 => 0x9c010230081805c13002000010037880225c1704c0080000400e180081805c130020000540400c020601704c0080000e010030082d0601704e000010030081805c1385c0080000400c020481805c1300200001003484020601704c00800000038040081805c130fdc000380400cb60081805c1380000400c0205cec04c610020000000400c023581704c007000a10380400c020601704e000010030081805c36118008000042a8030081804c42002000010030081805c2f000168
  | 8, 1, 10 => 0x8b010030081805c130de0000000400c020e01704c0070000400c181001704c460020000100300a1a0601704c0080000400c0206013108000d600001002060173b0130fc0080000400c027d81805c24002000000030081804c420d000700004150030081805c130020000100378802060170d80080000372c020601704c340020000000400c02060ca04c0070000400c028641805c13002000010aa00c1805c131180080000400c020611105c130020000100323c0205c13184008
  | 8, 1, 11 => 0x400c0205c131840006e00001003680020601704c0080000486c030081805c130020002800400c020601310800800004504030081704c610020000000400c020602f0005d70000400c1805c13118000d60000100304002060130005d80000400c020602205c36002000000030601704c460d00070000400c020f818018130020000108f0081805c130fc0080000e010030081805c1305a0000103900c02060173b00080000400c020601105c2f00200001003061ed05c13118008
  | 8, 1, 12 => 0x9c01003008180b8130020000380400c020601105c13800000280030f81805c13001c0000c020611405c130d0008000042a8030081805c2f0020000380400c020601709000800004434030081805c360020000000400c02018131840070000400e1e0081805c130020002800400c1805c13118008000d20380400c020601704e0000121d00c020601704c008000000110d0081105c13001c000109f00c020600604c0080000e010030097b0601704e0008700400c020601704c008
  | 8, 1, 13 => 0xe010030081805c13002000010030081805c136b000800003040020601704c34002000010030081805c138800080000400c02061ed05c2f0020000000e010030081804c5d70000400c020604005c2f00200000004068020601704c007000040e4030081804c0017600077c0400c02060131080080000400c020ac1801813002000010030081804c42118008000040081805c130fc0006e000010d100c020601704c0080000400e1f0081805c13002000011410081805c130fc008
  | 8, 1, 14 => 0x400c02060ec04c001760002700400c020601704c2180000e010aa00c020601704e00001003008188881704c0080008b00c020601704c34002000010030081805c130022180000400c1805c13118005ce000010030081805c2f000358001df010030601704c460020000111a00c020601704c0080000000c02060170bc34001c0027c0317c020601704c0080000400c020b418018130020006b80400c020601704c00800000010020600604c3f001c00010032d8020600604c008
  | 8, 1, 15 => 0x38030081805c130d1c0001003890020601704c0080000400c020601704c005ae000228030081805c130001680003900c020601704c340020000380400c02061ed05c1380000400c020600604c0005a0000380400c020604005c138001d40380400c020601704e0000100323c02060130005d800223010030081805c130020002800400c02060170bc0080000400de20601704c460020006ec0400c020601704c0080000400c0206017378130020000000400c02060133e0007
  | 8, 2, 0 => 0x4040020601105c13002000010030081805c1300225800000010030082a05c13001c00010030081805c2f118008000030081805c130d1a90020002280400c020601704c1680000400c0205c131843f0020000110d00c020601310800800003040020f81805c130020000000400c0225c1704c007000040081805c130fc0075a0000380400c020601704c3580000400c180881704c4600200041c0400c020601704c0080000400c022b01805c130020002700400c0205c13184008
  | 8, 2, 1 => 0x8a010030081805c240020000000400c021141704c0070000400c020620305c130020000100378802060170bc00800000010030604005c24001c000122600c020601704c0080000427c020601704c0006e00000c8f0081805c130d000800000024030081805c13001c000110d00c1805c131180080000400c02060130001b176000010030081704c610d00080000400c020201805c13002000038a0010030081805c1380009c010020601704c3f00200000c02060173b0130d0008
  | 8, 2, 2 => 0x400c020f01805c13002000504030081805c130d0008000040082d0601704c0006e000010030081805c130022880008a010030081805c130020003d8040081805c130fc008000042a80300818018130020000100300818088170bc00800003009480601704c34002000039df010030081805c1380000400c020601709061002000010aa040020601704c0080000400c02060170d80019a0000380400c020601704c4680000400c020601789c13002000010020601704c3f0d0008
  | 8, 2, 3 => 0x10030082b05c13199c000380400c020602205c1380000400c020600604c000d6000010031c01805c131180080000400c020601704e290020000000300818018130d000700000010030081809042001c0001003009550601704c00800004434030081805c2f002000010030083e05c131840080000e01003788020601704e0000100378802060172580080000400c021c01804c42002000010030081805c13388008000030081805c130d00006e0000000400c190601704c007
  | 8, 2, 4 => 0x400c020601704c510020002800400c020600604c008000fb00c020601704c340020002700400c3c0601704c0080009c010030081804c00176000010020f81805c130fc0080000400c020701805c130020000000400c020601704c1f70000323c020801805c130020000109b00c020601704c0080000427c030081704c610020000100372c020601704c00800000010030601709046001c0000c100081805c130001680017c0380400c020601704e0000100317c020601704c008
  | 8, 2, 5 => 0x400c020602505c13002000000040081704c610fc0070000400cb60081704c610020000100379002060131080080000400c02060130d0001760000540400c02060170d800800004234030601704c460020000109f0081805c130fc008000048ac030081805c13002000010030081805cde11800800000010030601704c46001c00010030082b05c131840080000e0110d00c020601704e000010030081804c3f0005d800000010032d84005c13001c00010038a8020601704c008
  | 8, 2, 6 => 0x400c020601704c00832000010020b41805c130fc008000042d8020601704c3f00200022c0400c02060170900080009c00c020601704c34002000010037901805c131180080000400c100081805c24002000010030601704c46000668000040082b0601704c3f0020000117d00c020601704c0080000400c1805c131188c00200077c0400c020600604c0080000400c020601704c680020000100300818018131180080000400c020601704d20002000010030082d05c13184008
  | 8, 2, 7 => 0x411c030081805c13002000010020601704dd70fc0080000400c020f81804c001760002a84700c020601704c0080000e01003008700601704e0008b40400c020601704c008000030081805c130d1ca0020000122c00c020601704c0080000400c027d81805c3600200001003040020601704c0080000427c030081805c1306e000010030081704c6100016800143010030081805c1300200000c020601704c3f0d00080000400c021c01704c0019a000010030081805c7e0001b8
  | 8, 2, 8 => 0x380400c020601704dc000109f00c02060130005d8000044340300818018130020000540400c02060131080080000400c020601704d6a002000010030081805e2f04c008001f5010030081805c13002000010038b8020601704c0080000427c03008181781300200001003508020601704c0080000400c02060170bc0019a00001003008185a41704c0080000400c020601704c00086000010020601704c3f000168000000380400c0206017091c00010030081704c61754008
  | 8, 2, 9 => 0x86010030081805c1300200000c020f81805c130d00080000400cb600818308130020000100308c020601704c00800004524030081805c13002000010020601105c130fc0080000400c020ac1804c001760000108f008260601704c0080000400c8f0081805c240020000540400c1805c131180080008b010030081805cb500200000c02061db05c130d00080000400c020601704d0a0020000000400c0204c610005d7000030081805c135b0340020000380400c02060170d8008
  | 8, 2, 10 => 0x400c027b41704c6100200027c030081805c130d000800231010030081805c130020000008a00c020601704c1670008b010490081805c130020000100323c020601704c0080000443403008183501300200022804068020601704c0080000400c020b41804c001760000109f00c1c0601704c0080000e01003790020601704e000000040081804c3f0005d70000400cb60081804c00176000010030081805e3004c008000042a8030081704c610020000380400c020601704c668
  | 8, 2, 11 => 0x8b01003008d605c130020000540400c02060170bc0080000400c02060130001617600000c020ac1805c130d00080000400c021c0180181300200001003009480601704c0080000400c0205c13184000d60000100300870060e604c0080000400df60601704c46002000010030081805c240001b80000000c0205c1318434001c000000400c820601704c0070000400c8f0087605c13002000010aa0081805c130fc0080000400c1805c13118b00020000114100c0206017090008
  | 8, 2, 12 => 0x40081805c130fc000d6000010030081805c13002348000000109f0081805c1306dc0000c020b41805c130d0008000a0010030081704c61002000010038cc020601704c008000000081805c130fc34001c0000cb60081805c130d00080000400c020601704c0006e0000000400c020601737c0070000400c020601704e320020000000400c02060173780070000400c020617e05c1300200001002061ed05c130fc00800004008181001704c3f0020000000400c0206006090007
  | 8, 2, 13 => 0x43ec030081805c1300200000c020601704c34000168001df010030081704c6100200001003009f6060170bc00800004320030081805c13002000010030081704c611180080000400c020601704c008da00003815010030081805c1380008a010030082a05c13002000280040081805c130fc0080000400c0205c13184ba002000010030081805c130003780000e010030601704c460020000100300a350601704c0080000400c8f0081805c130d60000380400c0206013108008
  | 8, 2, 14 => 0x42a8030081804c001760002700400c0206017090008000030081805cad04c3400200077c040081805c130fc0080000400de20081704c61002000010020601704c460fc0080000000c5f0081805c13001c00010030081805c361840080000400e380081805c13002000010030081805c1306c358001bb010030601704c46002000010038dc020601704c0080000400c1805cde04c4600200001003790020600604c0080008a010030081805c36002000010030098e0601704c008
  | 8, 2, 15 => 0x400c0206017090340020002280400c190601704c0080009c010030081805c130020000100323c02060172240080000400e3a0081805c13002000011e20081805c130fc0080000400c021641805c130020000000400c02060361080070000e010030081805c2f002000010030081805c240fc00800003008180441704c340020000380400c027d81805c1380000400e390081805c130020000000408c020601704c0070000400c020601704c0075a0000000400c020ac0604c007
  | 8, 3, 0 => 0x400c020601704c34002000000a1010030081804c007000aa00c020601704c34002000010030081805c13728008000042a8020b41805c130020000110d00c0205c13184008000048f0030081805c13002000010020602205c130fc0080000400c020601704c3f0020002280400c020601e04c0080000001003060170d846001c003140400c020601704c008000030083e0601704c0005a000010030081804c000d45d80023b010030081805c13002000000030081804c340005d7
  | 8, 3, 1 => 0x30081805c130d0000d60002280400c1805c131180080000400c02060171f8130020008f80400c020601704c00800004504030083805c13002000010030081805cad0d000800003008187b41704c340020000110d0081805c130fc008000048f4030081805c1300200000c020604005c130d0008000f6010030081805c130020000540400c020600604c0080008a010030081804c4200200001003009280601704c008000a0010030081804c0017600005404040020601704c008
  | 8, 3, 2 => 0x400c020f81805c2400200077c0400c02060130005d800000010030081805d05001c0001003008188101704c0080000400c021c01845017002000010030081804c460005d8
  | 9, 0, 0 => 0x2800400c020601704c008010030081805c13000358000030081805c130d000701003008187b41704c00801003008181001704c008010aa00c020601704c0080000400c02060130005d701003008180441704c008010030081805c13000168010030082d0601704c008000040081805c130fc007010032d8020601704c008010030082b0601704c0080000400c0205c131840070109f00c020601704c008010030083e0601704c008
  | 9, 0, 1 => 0x10030081805c131840082280400c020601704c0080000400c02060170d80070380400c020601704c00801003009f60601704c0080540400c020601704c00801003790020601704c008010030081805c130006680000400c020601704c0070000400c020601709000701003008700601704c0080110d00c020601704c00801003008180881704c00801003788020601704c00877c0400c020601704c008010030081805c13118008
  | 9, 0, 2 => 0x10030081805c130d0008010030081805c130fc0082700400c020601704c0080000400c020600604c007010030081805c130001b80114100c020601704c0080100323c020601704c008010030081805cec04c0080000e010030081805c1370103900c020601704c00822c0400c020601704c0080000400c02060170bc00701003040020601704c00801003008184501704c0080000400c1805c131180070000400c0206013108007
  | 10, 0, 0 => 0x400c020601704c007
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
  | 0, 0 => 0xcdb0000000003ff6cde00001e000000001e07801e03c3c03f6c0000003c0ffdbf7f87fffffc00000007fffffff000000007ffff800fffff001ff9fe000ffc00fe1f8001ffffcc03f6c0000003c0ffdbfffe7fffffffffffff80000000000
  | 0, 1 => 0xcdb781e000003ff6cdff980000000000001ffffffffffc0000199001b4000003ffff9807800000000781fe07f0fcffffff8000000003fc0fe000001fb60000001e07e6dfbfc3c0336c00000003fffff37800700003f2003e8000007ffff3
  | 0, 2 => 0x1cf1c0781e0efe3c38f19e5ffffff0000000000000000003fffffffffe003fffffffffe007800000000781fe0780f0f00cdb665996dc03336cdf97400000fcbf200007fec003ff000001e07800000ff00007e600000000000007ffff800000
  | 0, 3 => 0xff0007ffffff00000000000039e380f03c1dfc7871e3000383f81e0781c3c0ff00007e67f8003ff003f87e000000ff0000007ffff8000000000000000000fffff001ffffe000003fc001ff801fc3f0003ff800707f03c0f038781fe07f0fcf
  | 0, 4 => 0xfff801ff80fffffffffffe00000fffff001f8000003fc3fc001ff801fc000003f87e180000332003680000066fcb200000781e0000fffff001f99c1fc00000000007f81fc0003fffffe0781c3c00000000007ffffc00000007e0007ff000
  | 0, 5 => 0xcdb0000000003336cde00039e380000001fc7871e33c3c00001ff800003f0000007f800000332ccb680199b66fcbafffffffffffff03fc0fe1f9fc1fc0f03c0e1e07f81fc000003c000000003c0f003f87e7807e00000000781fe07e0f0f
  | 0, 6 => 0xfffff8781e0ef00000000001fe649334cd247f9992640d17fc001ff801fc00000000000000003fffffff80000000fff1cfdf0781e0ef000000000003ffff037ff05fffffe00003000001f9781b400ff0337fff7f800000ffc07fe0007ff00c
  | 0, 7 => 0xfffff800007ff00000ffe007fe00000000001f8001ffc000700001e0783838f0e3c6797ff8003c0003807e0007fffc300cdb665996dc0333600197001e000000001e07f81e03f3c0336dfffffb73fffff37fff007803c0f000781fe0780fcf
  | 0, 8 => 0xff00000000000fffffffe00001fff003ff01e07ffe00003380001e0781c000ff03f87e7800003ffffc00000007ff0030000000000000fc000000001c61c7f0fc3e203878e1cc3400336d99665b700ccdb37800700003c000380000007f0fc3
  | 0, 9 => 0xcdb7ffff80003336cde00001e000000001ffffffe03c3c03ffe007fe03ff0003ffff9f07f003f0fc7801fe07f003000000664006d00000000196039e380f03c1dfc0001e33c8c000001e078003ffffc007967f8127ffffff87e0648100f0
  | 0, 10 => 0x665996d000000cdf965fffff00000ffe07fffffc03c03c000000003c0ff03f87878e78e000000007fffff8c000ff0007fe007f0fc00000000000000fffffffffffffffc00000001ffffe0000ccd80065c7000ffc00ff800001fff0fc3
  | 0, 11 => 0xfffff80000000fffff00000039e380f03c1dfc7870003cb073c701e0783bc0000000000007ffc0000007fffffffffffffffffffff80000000fffff8019b6ccb32db807fedfffffc0336df97e5b700ffdb37fff700003c0f0380000007f0fc3
  | 0, 12 => 0xfffff8000000003ff6ffe001c1fc0f03c0e1e0000000000003f6de078003c0ffdbf7fe7807edb32ccb6f81ffb7fffff1f01ff81e00f003fc001ff980000000000fffffffe00000c7c07e1f87e3c3f00fc078180e00003c0f07000000000000
  | 0, 13 => 0xff0007fe007f003fff000019fe00000000001f8001ffc0000336c000000000ffdb37800000003ffffc007e000000000fffffffe007f000000000001c1ff60000000007fedffc003fcc920681a48ff0024c8000fffffc00fffff81ffffff00f
  | 0, 14 => 0xffffffffff80000000000001c1fc0f03c0e1e00001fc3f0c00001ffffe0000ffd8007fe7f800000ffff801ffffff00fff0007ffffff0fc000001fe001980f03c0c1807f81983f3bfc001ff801fc000003ffff9f07fdbf2fcbef81ffb7fffff
  | 0, 15 => 0xfffffe0000ffc000001fe0019b6fffffdb80666d9bf2e803c000000003fffffffffff800000000000001fe07f0fcffffff8000000000000001ffe39e380f03c1dfffffe00000383f81e0781c3ff00fc078180066db00c03060199b66fc8a
  | 1, 0 => 0x7e4006d000000cdffe5fffff00000ffffffffffffffffffe00001fffffffc007fe7f87ffffffff87e01f80f0301c0000781e0e0e0000f19e47fe000ffffffe1f8001ffffcc03ffe007fe03c0ffffff807807fffff003f801fff800ff3
  | 1, 1 => 0xffffffffffffffc000ffffe7fffffccb32db80000000000003fffffffe03fffffc007fe00000000ffc0001fff80000cfffff8781e0efffffffffe5fffffffffffffffffffffc0000336d99665b700000337e590066dbfffff6e01ffb66fffe
  | 1, 2 => 0xe0f007800070f03c00fe1f9e01830cc830db8060619bf2e873c701e0783bc0c0c30661571871fc3f0f8800183063090000007ffff80000000001ff9ff9b6fffffff8000000000038c38fe1f87c4000000000000ff8fc3c0f077ffe1ff8ff2f
  | 1, 3 => 0xffffffffffffffffff001ff8019b6cff3fdf80666d9bf2e800001fffffffc0000337fffffffffc0f0387fffffffffcfff0007fe007f0fffffffffe639e380f03c1dffffffe33cbfffffe00000003fffffff8018066db32003680199b66fcb2
  | 1, 4 => 0x1cf1c0781e0efe3c38f19ffe019b6000000000666d9bc0000336d996640000ccdb37e5c007ffc000000001fffe6f0001cf1c0781e0efffffffffe5e019b6fff32ff80666d9bffec73c701e0783bfffffffffffffffffff003f87fffffffff3
  | 1, 5 => 0xe3fe3f87e1f1f03fc0fe1f9fffffffffffffe00001fffffc0336dfffffffc0ccdb37fffff80003c000707e0007fff23000007ffffed000000cdf965fe000ffffffe1ffffffffffffcc806698048ff3300c81a2fffffc0000077800007ff003
  | 1, 6 => 0xfff1c00000000fffffffe001fffc0fffc0ffffff81fffffc0336c180603300ccdb37e150f80fc3f0fc787e01f80f0000000000000000fc03f01e06000000ffffffe1ffffe003fff83fffe07ffc3c0fffff87e7807f0000f000781fe000000c
  | 1, 7 => 0x7fffffffffffffffffe01fffccbffdbe0666d9bf2e87fc7e1f87e3fc000000000000660332c036e0198066fcbafffffffffff0f000000000003e0000fc001e1f800003c0c000000180003000000337e117fffffffffffffffff800000
  | 1, 8 => 0xff0007fe007f0fc000f19fe7fffff00000001fffffffc003fffffe0781c3ffffffff800000003ffffc0001fe0000fcc000007e5f9000fffff001ff839e000f0001dfc7801e33cbffc001ffffffc3f0003fffff80000000000007ffffffffcf
  | 1, 9 => 0xf000000000fe3c38f19e5fffffff03c0e1e07f81fc3f3ffffffe0781ffc0ff03fffe7f07f000000387800007f0003ff000000007f0fc000ffe0063fe3f0fc3f1ffff87fe3fcfc03ffe007fe03c0ffff37806707f03c0f0387fffffff0fcf
  | 1, 10 => 0xe00e0787e1f001c3c70e01a1c1fc00000001e07f81fc3c3c0000199001b400ccdb37e5d0078003c0f007f1e1c780f2f1ff1f87e1f8ffe3c38f19e5fc1fc0f03c0e1ffffffffffff83f8000000003ffffff80007ffffffffffff81ffb7fffff
  | 1, 11 => 0xff00019a00120fc00032068201fffccbffdbe07fff9bf2fbfcc926018040ff3324c81a28f80240d034107e004800000fc0007fc007f0e0000ffffe63e03f0fc3f1e1f807e0000c000001ffffe003fff00007fe7fffffffffffffe000000ff0
  | 1, 12 => 0x7fffffff00000fffffe01e300c03019e07861e33cbc0336d997ffb700ffff37e5f0e78e03c0f077ffffff8cfff1cf1c0781e0ef03c00f01e1e000000000000007ffe000033ffffff97e5f7c000000000071871fc3f0f88001e00700c0
  | 1, 13 => 0xe00007fe007d0fc000ffffe639e380f03c1dfc7871fffcbc73c701e0783bf8ffe3fe7f7fffffffffffff8199b66fcba00cdb7ffffedc00000000001fe649334cd247f8000640d0403fff99665b700ffff37e5d7f9924cd000907e664990341
  | 1, 14 => 0x7ffff8f0fffff001ff9fffff00000ffffffffffc00ffc00000000003f0000c8000007ffc3fffc7f81fff80003c000007fffffff00000001ff9c1ff600000001fffffffc000700701f87e383f00fc060187f99240000091fe664990345
  | 1, 15 => 0xe0fe3f81e1f0f03fc7fe1f9e00000fffff001ffffe0032e000001fff80003ffffc007fe0ff8fc3c0f07ff1e1c78ff2f000007ffffffffffff001ffe39e380f03c1dfff871fffffc0336d99665b700ffff37e5f700703c0f0380001e00700c0
  | 2, 0 => 0xffffff81e0000fffffffff9839fbe0f03c1dfffffffbfcbffcc9200000003f3324c8000000003ffffc007ffff800fccff0007fe00700fc000ffffe7fffc000000001fffffffc0000336c0000000000003378007ffffc0000000000007ff000
  | 2, 1 => 0xcdb7e7f9fdc03336cdf9f400000fffff001ffffe003cb383f81fffffc3fffffff87ff80000000000000199b66f0001cfff8781e0efe3ffff19e5e01ffffffffffe07ffe003fff8c001e1f87c4070f1c398687f8003fc003f07e0007fffe3
  | 2, 2 => 0xfffff80000000ffc38ffe001c0000f03c0e1e00001fc3f3c73f7dfffffbfc00000000000e7efb3ecfb7ff1f9f7effbffffffe7d9f6ff000000000003fe390f43d1dfff873e33cbfffffffffffffc0ff00007e60e78e03f0fc77ffe1ff8cf3f
  | 2, 3 => 0x1c0000781e0efe0000f19e5fc1fc0f0fc3e3e07f81fc3f7c000019f67c003ffffc007de0066d8000036e0199b66f00200ffffffff80f03fff000019fe000ffffffe1ffffe003ff3fc00000001fc3f0003ffff98e78e03c0f07780000000000
  | 2, 4 => 0xe0fe0781e070f03fc0fe1f9ffe000ffc00fe1f80019bffc8000000000000000000007ff8e78e03c0f07780000000f2f000007ffff800fffff001fe039e380f03c1dfc7fffe33cbffffffff801ffff0003ffff9ff800000003f8000007ff003
  | 2, 5 => 0x1f00007e1f8f0fc03f01e0603e03f0fc3f1e1f800003c0c003fec007e403c0ffd80000600000332003680000066f000fffff800007ff00000ffe006019b6ccb32db80666dfff2ec73ffe1e0783bf8f0e3c67978e0003ff000707e00078cff3
  | 2, 6 => 0xe30e3f87e1f101c3c70001a1fffff00000001fffff9bc003fcc926699a003f3324c81a2007ffc00ffc0781fff800fff1f01f800000f00000001e00001fffccb32dbe0666d9bf2ebfc00000000003ffffc000007fffffc3f0fff800007ff0d3
  | 2, 7 => 0xfffff8000000ffffffffe001c1ffff03c0e1e07ffffc3f3fffffffffffffff0003ff800000003fffff887ffff800ffc1c0007fe006f0fc000fdffe7c61c7f0fc3e20380001cc343ffffe00001c3c00003ff801f1871fc3f0f88000000730d0
  | 2, 8 => 0xfff1c7fffffff0000000000001fff0003c01e07ffe0000300336c006640300ccdb37804007ffffffffff81fffe6ffff000007ffff800ffffffffffe0000000000001ffffe003ff073c71ffffe3bffffffc67fffffffffffffff80000000000
  | 2, 9 => 0xcdfe659fedc0333fcdf975c1fc0f03c0e1e07ffffc3f3c7fc701f8783ffff0e3c7f9f8066dbffccb6e0199b66fcbae0ffff81e070f03fc0fe1f9e3e03f0f03c1c1f807e03c083fffffffffe003ffffc007fe707f03fffffff81fe07f0fff
  | 2, 10 => 0x7e1f8f00000000006000000fffff001fe66c003fe3fff81fff81ffc0ff03f87e780000000ffc007ffff80000c000000000000000000cde00039fbe00000001c7e7dfbc00000001ffffe003ffffc007fe7f80033e003787e0007fffb3
  | 2, 11 => 0x7fffffff00000001fe7ffffffffc0ffe000000000000000000000003ffffffff97fffffffffffff80000000030fffff800007ff00000ffffffffffffffffffe0000000034000001ffffe003ffffc007ff800003fcff0007ffff800fec
  | 2, 12 => 0xfffff80000000ffffffe000001ffff0fffe3e07ffe0003738038de1785c4000f1839868007ffc00f000781fff80000c00cdb7ffffedc03336cdfffdfe000ffc00fe1f8001fffc8c73f7c00000003ffffff78000f80e03f0f0787e01c00f030
  | 2, 13 => 0xff30419a06123fcc0832068a019b6fcbf2fbe0666d9bfffc03ffe0000003c00000000007ffffffffffff80000000fff000007fffffff00000000000000000fc3f001f807e0000c3ffffffffffffc0ff03f80000e78e03f0fc7ff1e1c78cf3f
  | 2, 14 => 0xff0007fe007f0fc000fe1fe7fffc0fffffffe0000000000073c701e0783bfff0ffc7f9ffffffffffffff81fff80000c00fff801ff80f0000000000039e380f03c1dfff9f3e73dbc00001ffffffc000000007fffffffc0000091ffffffff001
  | 2, 15 => 0xfffff80000000ffffff18001ffffffffffffe00001fc3f0c0000000000003fffffff8007f8003ff003f87ffffffffff0000000000000fc000ffffe7fe000ffc00fe1f8001ffffcc73c701e0783bc00003c6001fffffc00000007fffffff00c
  | 3, 0 => 0xffcdb00000000fffffffe001fffffffc00fe1fffffffc00003c700007803c0f0e3c07878000fc000fc000001f800000ff0007fe007f0fc000fffffe00000ffc00fe0000019bffcfffffe00000003fccdbff8000e78e03c0f07781e1c00000c
  | 3, 1 => 0xff32499a66923fccc9320001c1fc0fffffe1e07f81fc3f3fffffe00000003fff03ff8000066db32ccbff8199b66fcbb00cdb665996dc03336cdf97401ffffffffffe00000003ffc73c701e0783bfff0e3c67978066dbfffffff8199b66fcba
  | 3, 2 => 0xfffffff9fe7ef0000000000039e38000001de07801e33c3c033ef997e7b700cfdf37e5d007ffc000000781fff80000ce00007fe00700fc000fe1fe600000fffff001ff870003ff3fffffff879ffc0000000000707f03c0f038781fe07f0fff
  | 3, 3 => 0xffffffffffffe000ffc00fe1f8001ffffc000001fffffb7000000007ff7f8003ff003f87e0007ffcb2ffffffffffff000000000001fe6490300c047f9992640c1403ffe007fe03c0fffc00006000003ff0f0007ffff800ffc
  | 3, 4 => 0xffffffffff800fffffffe000019b6ccb32db80666d9bfffffff81e0781c3ffff03fffe7f07f03c0f038781fe07fffcf00cdb664006dc00000cdf965c1ff6ffffffbe000000000038c38fe1f87c4070f1c398007fffffff003f87e0007ffff3
  | 3, 5 => 0xffe007ffffff0000e01fffffffff0c00001ff801b400000337e5900000000ffc078000000000cff324ffffffff00000321ffffe000ffc001c1f8001ffffcc00001e0781c3c00000007e7f07fdb32ccb6e01ffb7ffcba
  | 3, 6 => 0xffffffffff8ef00000000000019b6000000000666c00000000001800018000000337e417ffffc00003ff800007ff00000fff801ff80f03fff000001fffff0fc3fffe00001ffc0cffc001e0001c03f0003ff8007f8003f2003e87e0007ffff3
  | 3, 7 => 0xfffff80000000fc000000001fe000fffff001ffffffffff000001e0780003ffffc000007f8003ff003f87e0007fffc3fffff801ff80ffffffffe01801fff0000000007ffe0000038c381e1f81c4070f003986800000332ccb6e0000066fcba
  | 3, 8 => 0x7fffffff03fff001ffe00000f0fc3e21ffffffffffc73c701e0783bf8f0e3c6797ff8003fff0ff87e0007ffff3ff0007fe007f0fc000ffffe639e3f0f03f1dfc787fe33cbc73c700000003c00000000000000003f0fc787ffffffffff
  | 3, 9 => 0xffb665f96df03ff6cdf97c019b6ccbffdbe0666d9bf2f80336c000000000ccdb37e5d71871fc0f03800e1e38730c0ff0007ffffffffc000fffffe00000ffc00fe000000003fcc03c001e0783bc0f003c0797ff8003ff0fff87e0007ffff3
  | 3, 10 => 0xfffffffffffff00000ffe007fffff00000ffe000000000007c07e00000003f00fc078007ffffc00000007ffffffffff00000000007ff00000000007fe649334cd247f9992000d13fc0006699a483f3324c81a2f066dbf2ccbee0199b7ffffb
  | 3, 11 => 0xfffffe65996dcffffffff97400000fffff001c7870003cb00336dffe65b73fccdb37ffd71871c0000388000000730001cf1c7fffffffe3c38f19ffffffffccb32ffe0666dfff2effc013ff81bfc3f0027ffff9f1ff1fc0f038f81fe07f3fcf
  | 3, 12 => 0x19a669230000000068bffe38ffc3cffe000000000000000000000003f3324c81a2ffe6dbffccbfe7f99b7ffffbfff1c7ffffffffffffffffffffe38ffc3cfffff871fffffffffff9f67dbffffffffffdfffffe3ffff3ffffffc7fffff
  | 3, 13 => 0xffffffffffffffffffcdfffdfffffffffffffc7e7dfbfefffffffffffffff8f0e3c67978e78e3ffffc77f1e1c78cf2fe00007fffff00ffffffe1ffffffffffc00001fffffffffc3ffffe1e0783bf8f0e3c6797ffe6dbffccbfe00000000000
  | 3, 14 => 0xff0007fe007f000000cdf965f9ff8ff3fcfdfc7ff1ff3fbc0336d99665b73ffffffffff800003ffcc8007f99b000ff81cf1c7fe1e0efffc38f19fffff9b6fffffff9ffffffffffc00001ff8000000000000000000003c3f0f88000000000d0
  | 3, 15 => 0xe0fe07ffe070ffffc0fe1ffe00000cfb3e001c7e7c003ef3fffffff879ffffffffffffffffffffff03ffffffffffffffffe07ffe07fffc000ffffe600000ffc00001ffffe003fc3fff7dffe7dfffffcfbfffff8e78e3ffffc7780000000000
  | 4, 0 => 0xffffffffffedcffffffffffc00000000000003878e1cc3400336d99665b73fffff37e5d0e7ffc3cffc77f1ffff8cf2ffffff8781e7ffe3c38fffe5fffffffffffffffffffffff3fffffffffffffffffffffff9fe7ffbfeffbfff1fff7fffff
  | 4, 1 => 0xe3801e1800003c7000001ff9b6ccb32db9fe66dfff2ebf3ff1ffffffbfffffffe7ff8f80fc3f0fc7800000000000ff0007fe007f0e0000f19e47c1fc0fffff001ffffffc3ff0700019f001bc380003f7fd9ffffffffffc77fffffffffff
  | 4, 2 => 0x3248006680300cc9000009ffffffff32ff9fffffffffefffffe000000038f0e3c60007ffffff2fcbefffffffffffffffffffffffffff336fffff7fe000cc800da1f8001fff2cbfff8000000003fff03ff8000e7efb3ecfb7f80000000000
  | 4, 3 => 0x66599000fffff00197000000fffc0001fff80003ff383fedffffff7ffffffffffffffffffffffffffffffffcbafffffffffffffffffff19ffe00000ffc00da1f80019bffcbfffffffffffff8ffe3fe7f7fff8e000000007fe1c7ff000
  | 4, 4 => 0xe0ffb7e5f97df03336cdf975fffc0ffffffffffffffffffffff81fff81ffc00000000007ffffffffffffffe1c7fffffffffffffffff0fffffffffffffe38ffc3cfffc7871e33cbf83fedf97e5f7c00000000007f9924000009180000190001
  | 4, 5 => 0xfffffe65996dc03336cdf975ffffffffffffffff81ffffffffffffffffffffffffffffe0e7efbfffff7fffffffefffffffffffffffffffffffe1ffffffc0ffc00fe1fff81ffffcf8c082609824007030408020000000000000000000000000
  | 4, 6 => 0xffffb7fff97ffffff6ffffffc1fc0fffffe1e00000000003fc001ff800003f0003ffff87f8000000000000000000000fff1c0781e0efffc38fffe5ffffff000000000666d9bc003ffffffe7f9fbffffffffff7ffe6dbffccbfe0199b66fcba
  | 4, 7 => 0x1fffffffffffffffffffffcbf83f81fffffc3fffffc007fe7ffffffffffffffffffffffffffffffffff0ffffffffffffff9b600000001fe66dffc003fc001fff81fc3fff03fffff800003ff0f0007fe1c000ffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb7effd5755c90fffffdfebe091e00551546de87801e03c3fb7fedfb7edffdbffdbffffffffffeabaae487fffffff5f092ab6fffff80afffff56bff9fea92ffc00febfaaa5ffffcdb7f6dbb6edffdbfddbffffffffffffffffffc9556d4aa0f
  | 0, 1 => 0xa5efb7edfb49a6fff6dffff80000000000000daaa4ad57c1b5525bb001fd5b554bffff9a4780154551b7a5ea07b0fcffffffd5755c90dbfedff4b80dbfb6ddb76ffecfe6dfbfefedfbff55d57243fffff7faf876aa4bf6003fab6aa97ffff3
  | 0, 2 => 0x5cf1c2f8be3efe3c38f19e5ffffffaaeab9212555b528003ffffffffff26bfffffffffe647d03d4f51b7a5fe07b0fcf25cdb665996dc27336cdf97501564fdbf6014dffecad7ff202a81ea7a80292ff01587e64955b6abaac007ffffab55f0
  | 0, 3 => 0xfffffffffffff92aada9541eb9e385f17c7dfc7871e33cbfa3f81ea7a9dbd2ff03f87e7ffaa4bff003fafeaa97ffff392ab6fffff80a92aad0014192556dfffff015ffffead7ff3fd525ff801fd7f554bffff9f47f03d4f53b7a5fe07f0fcf
  | 0, 4 => 0xab6801ff80a6ffff56abf92556dfffff015ffffead7ff3fd525ff801fd765503fd7e192a24b320036a1288966fcb292ab6fffff80afffff56bff9d1fc0a028080097f81fc1703ffffffffffffe4aab6a5507fffffeabaae487fffffff5f0
  | 0, 5 => 0x25cdb4451149027336cde960b9e385f17c7dfc7871e33cbe48001ff800003f55495aff812e6db32ccb6e1399b66fcbafffffffffffffdbfedff5f9fd1fc0f53d4ede97f81fc3f3d23c00aa2a8dbd2f503d87e7f47f03d4f53b7a5fe07f0fcf
  | 0, 6 => 0xfffffffffffff92aada9541fb4649334cd247b1992640d17fd525ff801fd640002a550180000154551b780000000a0ffffffffffffff92aada9541e2556d027ff0152555a00003297ba5fb7a9b79bff4b7ffff7faa4aab5524d7eaa97ff5fc
  | 0, 7 => 0x6d549000007f500000a94007fea92aac00921faaa5ffd7c173c70be2f8fbf8f0e3c6797ffaa4bff003fafeaa97ffff325cdb665996dc27336cdf97491e00551546de97a81ec3f3edfbfffffffb7bfffff7ffff647d03d4f51b7a5fe07b0fcf
  | 0, 8 => 0xfffffd5755c90fffffffebe00156d003ff0140555a000033a3f81ea7a9dbd2ff03f87e7c955b7ffffc0549556800a0c9200055600000fd55256abe1461c7a0e838203878e1cc3409736d99665b709ccdb37e5d742a03d4003b2a4aa07f0fc3
  | 0, 9 => 0xb7efffffffc9ab7bbfcdfd79b5f6dfffff6dffffffed7ffc02ada007fe029bfffd5aafe747f0280a020025fe07f05c025449664006d425112cdf964b9e385f17c7dfc7871e33cbe4aadbffffe02bffffd5affe49012489224004c064810040
  | 0, 10 => 0x25cdb665996dc27336cdf974daa9200000fea0000152800d23c00aa2a8dbd2f503d87e7ef7df6abaac407fffffbd5f0ff5497fe007f5fd552ffffe600000551546dedaaa4ad7ffe4aadbffffe02adeefd12f5e742ab7d40afb2a4ab6ff0fc3
  | 0, 11 => 0xfffffd5755c90fffffffebe0b9e385f17c7dfc7871e33cbd73c70be2f8fbe0a0a284507800000000000036aa92b55f06d5492a8aa49a00000a954184b9b6ccb32db8deeedbff7ea97bedfb7edb79bffdb7ffff747f03d4f53b7a5fe07f0fcf
  | 0, 12 => 0xfffffd5755c90fffffffebe1d1fc0f53d4ede0550150283fb7fedfb7edffdbffdbfffffb6fedb76ddbffb7fbb7fffff85aa97a9ea09a4bfc0575f992556daaeab6cbffffead57cc5c07e15856242d00fc078182e78e17c5f1f7c1414508a0f
  | 0, 13 => 0xff5497fe007f590000a95407fffffaaeab921fffffffd7c297bed51545241bffdb7faf84955b7ffffc057ffffab5ffcffffffff55ff592aada95407dbff6a8aa2920dffedffd7c168412048124864002480000b6fffc00fffff81556d4a00f
  | 0, 14 => 0xffffffffffc9a92aada95419d1fc0f53d4ede97f81fc3f3e4aadbffffe02bffffd5affe36fffc00fffff81556d4a00fffffffffffffffffffffffff41dc0f53d4c9c97f81bc3f3bfd525ff801fd7f554bffff9f6ffdbf6fdbffb7ffb7fffff
  | 0, 15 => 0x920007fe00000fd55256bfe16fdfffffffdbd6f77f9bfaf923c00aa2a8dbdbf54bdafff800000000000024aa02b05c0fffffd5755c9092aada94001bdf7dfffff7dffffffef7fffa3f81ea7a9dbc9aa4aa2d1f92e6db32ccb6e1399b66fcba
  | 1, 0 => 0xa54497ec006d46d552dfffe4daa9200000feadaaa5ffd7cdb552400001fd5b554bffaf9db87feabaae485a15f84f0305cf1c2f8be3efe3c38f19e5ffffffffffffffffffffffffc02ada007fe0280aab4000060055b554aadb281556800a03
  | 1, 1 => 0xfffffffffffffffffffffffffffffeefbbdb92555b52a02a4aadbffffe02bffffd5affe0055b400ffc050155680000cfffffffffffffffffffffffffffffffffffffffffffffffc9736d99665b709ccdb37e5d5bf7fffffff6f7ffffeffffe
  | 1, 2 => 0xe8f407a8aa76f4bd40fe1f9e4b8b2cc930db84e2659bf2e973c70be2f8fbe8e0e386717d1871e83a0e080a1c3863090000002a8aa00a00000001419fffffffffffff2555b52a83e8c38f41d0704040a14210002ff8fd7f5fdfffbe1ff8ff3f
  | 1, 3 => 0xfffffffffffffffffffffffe4b9b6ccb32db84e66d9bf2e895125bb2a9ffc9444b37f5fffffffffffffffffffffffffffffffff55ff5fffffffffe7bdf7dfffff7dffffffef7ffffffff55d57243fffffffaf812e6db3288b6a1399b66fcb2
  | 1, 4 => 0x5cf1c2f8be3efe3c38f19e5f6fdffaaeab9216f77f9bd2c09736d996652609ccdb37e5c12f7fe22aae4813ddfe6f4b05cf1c2f8be3efefd7af7bffe4b9b6ddb32ffa4e66d9bfaed73c70be2f8fbfbf5ebdefffffffffffaaffaffffffffff3
  | 1, 5 => 0xebfe3fafebf7f5bfc5fe5f9edaa9255154ffe0000152a83c9736dbb6edffc9ccdb37f5fffaa4bff003fafeaa97ffff3b7efffffffedeb7bbfcdfd7dffffffffffffffffffffffff68c806698848f63300c81a2b6aa4800003fa8000054a003
  | 1, 6 => 0xfffffd5755c90fffffffebe1fffd2fffd4ffffffa5fffffc9736d99665b709ccdb37e5d0b80fc2b0ac485a01f80f03000000000000002401200a0612556dfffff6dfffffead7fffa3fdbea7ffdbd2ffb7f87e780550000f50050154000000c
  | 1, 7 => 0x2a8aa36f6d55256bffe4bdffccbffdbc4f77f9bf2f97fc7ebfafeffe4a0b68550792e64b32c436e1398966fcbafffffffffffff92aada9541e2e0120ac001216802403c0c09512599001b509444b37e597fffffffffffffffffffffff
  | 1, 8 => 0xff5497fe007f5fd552ffffe7fffffaaeab921fffffffd7c3fffffffffffffffffffffffc955b7ffffc056dff6ab0fcc92ab6fffff80afffff56bff8b9e105f1547dfc7821e33cbffd525ffaa9ffff554bfffff800000000000036aa92b55f0
  | 1, 9 => 0x48f002a8aa36f63c10f09e5ffffffffffffffb7fdbfebf3fb7fa5ea7a9ffd2ff03fd7e7b42a0000003b280000540003ff549556007f5fd552ffebe6bfe3f5fd7f7ffef87fe3fcfc97bff117ff2689eeff37a5e7d7fb7fffffb7fffffff5fff
  | 1, 10 => 0xa20e2d0741c001c3c70e21a1d1fc0f53d4ede97f81fc3f3c9512599001b509444b37e592c78a17c5f1b7f1e1c784f2f5ff1fafebfbfff3c3df1de5fd1fc0f53d4ededffa5fd7fffebfdb55d57003ffffffaaf87fffffffffffffffffffffff
  | 1, 11 => 0xda10019a00121d84403206824bdffccbffdbc4f77f9bf2fb68c926699a48f63324c81a2890024090240048004800000fd5497fc007f5ed552ffffe62e03f0ac2b1216807e03c0c24aadbffffe02bffffd5affe7fffffffffffffffffffffff
  | 1, 12 => 0x2a8aa36f0000000141e99e305d1747dec7861e33cbc97bff997ffb789eeff37e5f2e78e17c5f1f7f7ebd7bdfff5cf1c2f8be3efc3c28f11e1e000000000000000000000003ffffffffffffe4aab6a5507d1871e83a0e080c1e28720c0
  | 1, 13 => 0xff5497fe007f5fd552ffffe6b9e385f17c7dfc7871e33cbd73c70be2f8fbfaf5e3de7f7fffffffffffffdbddff6febfb7efffffffede92aad89541db4649334cd247b1992640d1497bff99777b709eeff37e5d6d1924cd22490ec664990341
  | 1, 14 => 0x92ab6fffff80afffff56bff9fffffaaeabfebfffffffd7cf684004480000361100c80a00055b400ffc050155680000c000002a8aa36f0000000141ffffffaaeab921fffffffd7c05807a15856202d00fc068182408000000090a4220190141
  | 1, 15 => 0xe8fe2fa9ebf6f4bfc5fe1f9f2556dfffff015ffffead7ff24aadbffffe02bffffd5affe2ef8e97c5f1fff1e1c78ef2f92ab6fffffb6ffffff56bffeb9e385f17c7dfdfaf5ef7ffc9736d99665b709ccdb37e5d50070280a0200041e00700c0
  | 2, 0 => 0xffffffffffc9affffffffff9ffffffffffffffffffffffff68c924491200363324c80a04955b7ffffc057ffffab5ffcff5497fe007f5fd552ffffe7fffffaaeab921fffffffd7c09736d114452409ccdb37a5836aa4800002480000054a000
  | 2, 1 => 0x25cdb665996dc27336cdf9752556dfffff015ffffead7ff3ebfdbfffffdbfffffffafff92e6da2288a481399b66f4b05cfbeaf9ffbefe3ebdf19e5e0156d553ff6de0555a00283e8c38f41d0704070f1c398687faa4bff003fafeaa97ffff3
  | 2, 2 => 0xfffffd5755c90fffffffebe1d0a80f5154ede92a81fc3f3fffffffffffffe4aab6a5507befefb7edfbfff3f9f7effbffffffffffffff92aada9541ebde395f57d7dfe7873e33cbffffffffffffff6ffb7fd7e7af78f57f5fdf7fbe1ff8df3f
  | 2, 3 => 0x5c5082f8aa3efe1410f19e5fd1fc0f53d4ede97f81fc3f3e4aadbffffe02bffffd5affe12e6da2288b6a1399b66f4b292ab6fffff80a92aad001419fffffffffffffffffffffffdb552400001fd5b554bffaf9ef7df7ffffdf7c9556d08a0f
  | 2, 4 => 0xfaff6ffffff6fdbfedfe1f9ffea92ffc00febfaaa5ffffcc000000000000000000000002e78e17c5f1f7c1414508a0f92ab6fffff80afffff56bff8b9e385f17c7dfc7871e33cbffd525ff801fd7f554bffff9b6aa4800003fa8000054a003
  | 2, 5 => 0x1701f85615890b403f01e0602e03f0ac2b1216807e03c0c002ac8007ec0280aa900000612a24b320036a1288966fcb26d549000007f500000a940064b9b6ccb32db84e66d9bf2e973c70be2f8fbf8f0e3c6797ef2843ff001f2feaa97bdff3
  | 2, 6 => 0xa30e3d0741c101c3c70e61a1fffffaaeab921fffffffd7c368c926699a00b63324c81a20055b400ffc050155680000c0500900000090000000140004b9b6ccb32db84e66d9bf2ebfffff55d57243fffffffaf836aa4800003fa8000054a003
  | 2, 7 => 0xfffffd5755c90fffffffebe1d1fedf53ffede97fdbfc3f3ffffffffffffffffffffffffc955b7ffffc057ffffab5ffcff5497fe007f5fd552ffffe7461c7a0e838203878e1cc341b552400001fd400002a5001908208000020800000042000
  | 2, 8 => 0xfffffffffffff92aada9541e0156d003ff0140555a0000309736d116652609ccdb37a5c12f7ff76fffff93ddfe6febf92ab6fffff80afffff56bff80000000000000daaa4ad57c37befbffffefbffffffdeffffffffffffffffc9556d4aa0f
  | 2, 9 => 0x25cdfe659dedc2733fcdf975d1fc0f53d4ede97f81fc3f3d7fc74bfaf8fffdf0ebc7f9fdbe6dbffccb6e5b99b66febae8fe07a9ea76f4bfc0fe1f9e2e03f0ac2b1216807e03c0c3ffffffffff26bfffffffffe747f03d4f53b7a5fe07f0fcf
  | 2, 10 => 0x12556dfffff015ffffead7ff3fffa5fffa9fff6ff03fd7e7c955b6abffc057ffffab55fc254494440049025112cde960fbfbe8aa2a921cfe7dfbd6c24aadbffffe02bffffd5affe7faa4bff003fafeaa97ffff3
  | 2, 11 => 0x2a8aa36f0000000141ffffffffffffff2555b52a83c0000000000001b55495aaf87ffffffffffffc9556d4aa0f6d549000007f500000a94007fffffffffffff2555b52a83e4aadbffffe02bffffd5affe4955b7ffffc057ffffab5ffc
  | 2, 12 => 0xfffffd5755c90fffffffebe00156d003ff0140555a0000328438d4150504030f18398680055b400ffc050155680000c25cdb6edbb6de27336cdfd7dfea92ffc00febfaaa5ffffcffffff55d57243fffffffaf80b80e82b0a0485a01d00f030
  | 2, 13 => 0xda30419a26123d8c4832068a4b9b6ddb76ffe4e66d9bfafc000000000000000000000007ffffffffffffc9556d4aa0f000002a8aa36f0000000141e2402d0ac2b0016807e0140c3fffffffffffff6ffb7fd7e7ae78e17c5f1f7f1e1c78cf2f
  | 2, 14 => 0xff5497fe007f5fd552ffffe7fffffffffffff2555b52a83d73c70be2f8fbf9f0ebc6f9ffffffffffffffc9556d4aa0f00ab6801ff80a02aad000018b9e385f17c7dfd78f1e73dbc00000aa2a8dbc0000000507fffffeabaaed8ffffffff5f1
  | 2, 15 => 0xfffffd5755c90fffffffebe1fffffffffffffb7fdbfebf3c0000000000001b55495aaf87faa4bff003fafeaa97ffff300000000000006d55256abe1fea92ffc00febfaaa5ffffcd73c70be2f8fbe0a0a284507fffffeabaae487fffffff5f0
  | 3, 0 => 0xfffffd5755c90fffffffebe1fffffffeabfebfffffffffcd23c50aa2f8dbd0f0a3c07878000b4000ac0000016800000ff5497fe007f5fd552ffffe64a892dd800fea4a2259bfacffffff55d57243fffffffaf82e78e17c5f1f7c1414508a0f
  | 3, 1 => 0xda32499a66923d8cc932068bf5fedfffffedfb7fdbfc3f3ffffff55d57243fffffffaf812e6db32ccbfe9399b66fcbbb7efff77ddedcb7bbfcdf97400000551546de0000000283f7bc71ffaf8fbfff5ebdefff92e6db76ddbff9399b66febf
  | 3, 2 => 0xfffffffffffff92aada9541e99e10551547de87801e23c3c973ef99767b709cedf37e5d000000000000000000000000fa5407fe00765fd552febfe72556dfffff015ffffead7ff3ffffffffffffe4aab6a5507f47f03d4f53b7a5fe07f0fcf
  | 3, 3 => 0x6d55256abe1fea92ffc00febfaaa5ffffcc00000aa2a893800000005077faa4bff003fafeaa97ffff3fffffffffffff92aada9541fb4649334cd247b1992640d1402ada007fe0280aab4000064955b7ffffc057ffffab5ffc
  | 3, 4 => 0xffffffffffc9affffffffff84b9b6ccb32db84e66d9bf2ebfffa5fffa9ffffff4bffffff47f03d4f53b7a5fe07f0fcf25449664006d425112cdf965fffffffffffff2555b52a83e8c38f41d0704070f1c398687fffffffaaffaffffffffff3
  | 3, 5 => 0x1fffffffeabfebfffffffffcedd125ff801b52d444b37f5900000000550050000000000c481002a8aa36f0000020141ffea92ffc00febfaaa5ffffcc00000aa2a8dbc0000000507f6ffdbb2ecb6e37ffb7ffdfa
  | 3, 6 => 0xfffffffffffff92aada9541e4b9b688a229204e66d9bd2c09512599001b509444b37e5936aa4800003fa8000054a00300ab6801ff80a02aad000018daa9200000fea0000152800ffd525ff801fd7f554bffff9ffaa4bff003fafeaa97ffff3
  | 3, 7 => 0xfffffd5755c90fffffffebe1ffffffffff935ffffffffff24aadbffffe02bffffd5affe7faa4bff003fafeaa97ffff3fffffd57ffc9afffffffebf80156d002ab0000555a0000028c38541d0104070f083986812a24b324436e1288966fcba
  | 3, 8 => 0x2a8aa36f0000000141e0000000000000daaa4ad57c37befbffffefbfcfaf7c6797ffaa4bff003fafeaa97ffff3ffffffff55ff5fffffffffe6b9e3d5f17f7dfc787be33cbd73c70be2f8fbe0a0a284507800000000000036aa92b55f0
  | 3, 9 => 0x25efb665fb6de27bb6cdf97c4b9b6ccb76dbc4e66d9bf2f89736d114452409ccdb37a5851871e83a0e080e1e38730d0ff5497feaa7fffd552fffffe00000550006ca0000000280d23c00aa2a8dbd0f003c0787ffaa4bff003fafeaa97ffff3
  | 3, 10 => 0xfffffffffffff92aada9541edaa9200000fea0000152800c5c07e15856242d00fc078187ffffeabaae487fffffff5f0000000000036500000000007b4649334cd247b1992640d1768c926699a48f63324c81a2f6eedbf6ccbfeb7bbb7ffffb
  | 3, 11 => 0xffffff77ddedcffffffffbf52556dfffff015e7d7aa13cb2df36dffe65b73fdddb7fffd1082080000208000000420005cf1c2f8be3efe3c38f19e5edbbb6ccb32ffa4e66ddbf2effd537ff813fd7f556fffff9f4ff0bd4f53bfa5fe07f2fcf
  | 3, 12 => 0x88221230000000040bffebaffd7cfff2505152a83c000000000000121100480a07feedbffccbfeffbbb7ffffbffffffffffffffffffffffffffebaffd7cfffffaf5fffffffffffffffffffffffffffffffffebffff3ffffffd7fffff
  | 3, 13 => 0xfffffffffffffffffffffffffffffffffffffeff7ffbfefffffffffffffffcfaf7e7797ef7df7ffffdf7f9f5ef8cf2ffaff6ffffff6fffffffebffffffffffeab921fffffffffc3fffffffffffffcfaf7e7797ffeedbffccbfec911254aa0b
  | 3, 14 => 0xff5497fe007f5b5112edfd67f9ff8ff3fcfdfd7ff1ff3fbc9736d99665b71bdddb7fefd494493ffcc8047fbbb2b5ff8def1c7febe3efffd7af7bffffffffffffffffffffffffffe48001ff8000024000000500000000000000000000000000
  | 3, 15 => 0xfafe07ffea76ffffd2febffe2152cdfb7e015cfe7ca97ef3ffffffffffffffffffffffffffffffffffffffffffffffffffe97ffea7fffffd2ffffff2556dffeab001ffffead7fc3fff7dffefdfffffdfbfffffef7df7ffffdf7c9556d08a0f
  | 4, 0 => 0xffffffffffedeffffffffffc0000000000000182840c4342dfbffddf77b73fffff7fefd2e7df57cffdf7f1f5ef8cf2f7df5d2f8be7ffe3c38f9de5fffffffffffffffffffffffffffffffffffffffffffffffffefffbfeffbfff7fff7fffff
  | 4, 1 => 0xa28014180000285000001ffbb6eef32db9feeedfff7ebfbffbffffffbfffffffefff8b80fc2b0ac484801680a000ff5497fe007f5f1410f9de47f5fedfffff815ffffffd7ff1f5525bf001fd79544bf7fd9ffffffffffffffffffffffff
  | 4, 2 => 0x2248006680200889000009ffffffffbbffbfffffffffeffffff55d57243cfaf7e72907ffffffffffffffffffffffffffffffffffffffffffffffffea92eec00da9faaa5fff7cbfffa555d01243fff4bffaf83efefb7edfbffc151654aa0f
  | 4, 3 => 0x92ab6f77dd808fffff56bbf125540fffd4015fffa4ad7ff3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6e892ffc00da9faaa5bfffcbfffffffffffffefff7ff7f7fffaeaab0a2487febd7ff5f0
  | 4, 4 => 0xedffb7edfb7ff27bb6edfd7ffffffffffffffffffffffffffffa5fffa9ffe4aa02a5507ffffffffffffffffffffffffffffffffffffffffffffffffffebaffd7cfffe7871f3bcbfb7fedfb7edffc0aa92a5507a40800000009080000100001
  | 4, 5 => 0xffffff77ddedcb7bbfedf975ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd2ffe80febfffa5ffffce080824090200060304080204955b6abaac0049556800000
  | 4, 6 => 0xffffb7fffb7ffffff6fffffff5fedfffffedf2555b50283ffd525ff801243f554bffff87faa4aab002484800054a000fff5d7febe7ffffd7afffffffffffaaeab9216f77fdbd2c3fffffffffffffffffffffffffeedbffccbfedb99b76febb
  | 4, 7 => 0x1ffffffffffffffffffffffffebfdbfffffdbfffffffafffffffffffffffffffffffffffffffffffffffffffffffffffffbb6aae22921feeedffd7c3fffa5fffa9ffffff4bfffffc950a3ff5f0057febd2b5ffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 95 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 95 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 575 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 575 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 575 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 575 then wireAt i else 0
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
  | 6 => 48
  | 7 => 608
  | 8 => 462
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfb8a5074f8861ebcf471c7a2f31f8cd1f0bf377de86fde28e5fc3eaae5d08470e04287acd9c0cd35d690940ed5346418d245fe88c8d88206c2dbc266c26950a0a7926221a23519979d84e3ab9b5d75e195bbaa94955448fb8b91666286b4123186b3ee7f793f8f916fa685936f6ce1206e95811f68c0ccc05ff6521a5e4dbcaf59cf68d058df0ba54abb23553a286d1c378053da35b6d60d330b39712bdfb587287314ea2868bc6c181d2f3d17c3824613e221290ca251fd0a802de507073192
  | 7, 0 => 0x18a1d52217d0b1b817c643f8171ee2dd16d9da46165ad6cc1557faf415323cde14fe3c5e14c20e4a14b6dbab14a557e0129de70a1285c3ea1268610c12373fbc12344f221224450011f6069911baf47f10c14a931090d493105286ac0ffd77280fd0eae90fd04d310f1bbb400eb4685e0d69f8b30ca67d530c51f0e90c3989910bffd62a0ae507220ac65b250a6e173a0a448bfe0a27a3d709c352630975d7d209380fd408f199e808d25643080ed28007682a9a074862a9072f7f9a06eb5efe069f90bd06702c4b05adbcb60593684104f27c6e04bc78390469870f039d8bc80285c8da02364a08022d51b701dfc60500fcbcf600e3454100ddacaa00c98b41
  | 7, 1 => 0x2b57d14a2b41ce8e2b2ee6b12ada22932a9d14172a3acd562a05234829d8b8d129c542c329bbf25329a144a8296ceded29689b0728b5cf0b28a985ec287f38ec285c4dd9284b5f0428370b722795f4ba278bc274277030e42730c365270442b326cf67d326bde4b625b09a14259602d1255e7f55254d36b0252e773f23f4142323d66c01237cdf752372d72e2351940422ee679722e324e62277646122508b89220960de21dde09f20ec95f420e5525020e0c95520cdd0012095c482207154e2202c095d1f47c6a71f3c79491e8773b91e17dfef1dc68fde1cf51ab41cbc460c1cb72b1e1b7c88eb1b5175891a64ce49199b8946193520121931313f18ee90b7
  | 7, 2 => 0x48d1af47487a726246401453461ee800449cab7f44589164443990f343eeb5a243c02be1435449374313e077416478b34128b8584062af313e87bd2c3e06d4c33da1925e3d79f0be3d1524cf3cf65e7f3cb5178d3b6bad703ac8ab9f3a709d8139b5888339a231d3399b3f9c3926d0fb38fac1bc389862be377d400337235dc336e9b4de35d77e8e35bd43ca35182b3f350a0b96347febe234001f3133ac98ca338d7ef4335a973e32a9b6423293c93d32607e9c31d1f65631336a2330fdb59830e893b330cc821c306c487630166e862fab20bf2f996bda2f8b44352f3b37e52f2ce4cc2eecde952e44bd4a2e2af0ab2df7d7e62d964cd22d3c4e342b6264c4
  | 7, 3 => 0x64e7d4c5647e4f74645d12ab63e0daa3638ebfe462ccf2c461c4ca0961b8fef3602730d05fc444005fb94ce95f58cc9f5f24a6265eec8e9d5ec9c80b5ea479365e7a48b85dd4e3c05dce8e755d81b6995d2738d75d2251fb5c75eba05c64ed535c2887bf5c09abb45bd7019d5bc1c96e5b5bdba75af9d14a5a1e2c7e5991bd9f58952d38586b5a9a5795859a577cac4656b5b48c56b3e7e0566cd1dc5565e3aa54096d6653f4d42853d69f4a51f992f851b27c0b4f794c924f3dc68f4f29e0d14f10b6a24e8cd0c24e0cadc64e04851c4cafc42b4c7b214e4c3be6884bef3d264b9d19a84ad8304c4a476bf949f3b1cf4982a83a495f0b0c48f1b05748eba986
  | 7, 4 => 0x8031dae5800163fe7fefb15a7f7740317f1aac2e7f16c98d7f0181c57e36f1407e1a41d17d87add67b4e07a07b3c6fc47b2cdee67abdbb327a90138879478440788830f17843119677a154d277848f7c774daf8576abe47e765476527542fefd7516bf6673fad5ba73ed845973b93c3b7340ec50731dec5972fb49e77265fc277261ed79722f1a60719899b970988420705096567029b86d6ee49ddb6e872d706def1a866dc9ac696d6340dd6d3548756d1b0e596d0f56f16caaddd26c99d2e26bc734426b88996c6af397156a77f3216a7398016889e07367fe6ecb679e9220679d2e7c6770f194675ff00466e2dce066dbb40165cee4de65a07173654de651
  | 7, 5 => 0x9c115c8e9b69b2ca9b0f5f309ac98a6a9a9a9c9d9a3a2cdd9932bd7e98d5e95c97457b0a969f2afe96952d76956f33f7956998aa94a40e8993da54a193646bf09305119f928f3749918535209181ceca914b90ad9117501e9113a2ba90f27a0090ab7929906cc8fd90274c788ff1716e8faa386b8f9cdb348f0d1f5a8eebe2598e1bccad8df3f5888deb1aab8db6e1138da15e9c8d6196138bcc62508b41cc588a89fb078a6c67b389da4aa789a81592898c180c8959ec9e890870db88ae477488100a5d87e64047868e90528624ab3a85ab29b385325e86846045eb84408b86842ce84783b5fb2483b3d10982bdd06b82af60f181c60dd48159c9f080761e00
  | 7, 6 => 0xb3467aafb2de4f3db2ab3aa7b21132e4b1e014ccb1d6f7a8b17be717b1575fe5b12b8a76b07fffe4b03607c1b01f7f16af30a67baf1e1cf4af18598aaec08c48ae532b4aae42d19aad87244fac52b293ac013418ab658904aacff15eaaab4b85aa66fef0a9859404a8d35f4ba8929e0ca84c7657a7d3d57ba6971700a5f5ae79a5b70c88a5131d6fa4e9eed6a488fc3ea454e127a3f4557ba2e7a993a22fb625a20951b7a1dd5d1fa144e972a13bc272a11191f4a0d8e4b1a08cbf2ca07761cba00a0aa49f4083149f15a4db9eeddbd39ee8402f9ecddde99e57715f9e5494c79e3937269dede79d9d693aad9d2c109c9d2587949d1829b39c76cb349c542b6c
  | 7, 7 => 0xd65bff9ad633f60ad5c22955d4f9c91cd4a41cafd4a27a0dd3dcceafd349a2bdd2218c4dd12ff64bd02833bad008803ed0070b00cf1008b0ce21b05ace143b7dcd88a925cd679067ccf611f9cceb452acc478247cbedf5bbcbc0b069ca9d12e7c994b0ecc98ecf11c952a32ec7d6cdfec61e73d1c463f80ac45af3f8c439c78cc3a53f24c33a5035c2a5a972c1d83ae8c1816788c11c134cc07bc497c03691f8bf9eb5febf82158cbd9f2fcabd816734bd0f724abb30dd3eba1b9cc9b99d2edcb98de3f4b98847d3b89c9b0fb801eb92b7ae08a2b7a1f54db7599c14b754e947b725aa10b6b87180b678c9cab5f12616b5582c3eb4fa91afb399a7ccb398956e
  | 7, 8 => 0xf0eb88a8f0af8180ef23c38beefdf988ee0f2c2aece089b5ecd489f7ec95637bec3446d8ec296628eba40d57eb693e5beb5b6847eab87239ea86bbddea04f79ae97ea80fe97b99cce965b42be8d49d57e8b96856e888e5d8e5fce83be4d7559fe4cb9d88e43165f4e4002b32e3d9d697e3d1af63e30f56ece2e25028e2b088c6e2409462e2134819e1ee79a3e1d906c6e13cfe9de123dac1e11b01c6e02ea024e01c9ac7dfcc4edcdf5e8ecfdf0e1470dedfcd84de6f68a2de635fcddda7b50cdd8c6fafdd48edc6dd47f4a6dd375138dca64ce1dc944d12dc1e7956dbef145fdb126aabdad63e3ada208f12d8c02ba6d7cd678fd7b78622d7494f29d6751751
  | 7, 9 => 0xffd52eb8ff6babe3fefc7330fe2600bafc1f910ffbb3eaeffb7d8017fb7b65c8fb762a92fb71f144fb619c8bfb1d43cffaa06856f94511dbf905cab7f71cb87af6a6a6fdf6819ca5f5c9ffdaf55246cef4cad83af4c76597f4a87c20f494a606f47d578cf4737d4cf473714bf335e1abf28e22a6f24d3e18f0f635b8f0efa983
  | 8, 0 => 0x1e6c691a1dedaf2f1cca14431c4f9d401b5837d81b23c1681aea0a4d1a3c9bce1a0a90471795e897165c071915d59321158378621526407d1383d22813753dcd13741cbf12dcf8021203cd3d11f56dd81148f4dd1133706110bf01891082a12f0fc3b1df0f3fa5900f3808bd0f1efb710f0eb80d0e0815b50dcb36fc0d82bce40c773f860c0d30c80bfe0a830a944c7d0a7084620a39349c09de22d109d68ccf092d7b5908f35af2089092cb084ce4640833f081082f42f207db97c807c4f17b069910f8068a0226065071920611f02b05dedabf053879fc04f8aa7204d926380449746d03b7b65302364b0c02259117011ae94c00e490f200e34df100ddf2a3
  | 8, 1 => 0x3eeef4383e95daab3dd5d1c13d79f0be3d64d1663d5b38783d4653de3cecc7523c7335f03c5a87423b7a38d33a93fdb63a5d6d8d39b9f00639b5888338e13390386f3fd6378e462f375cae673739210536b8da2f367490733665029135758c3a353ad8eb343d60ba32f7a62632ebe7773211bcff31cd2cc22efa42272ed6cecf2eaf12402e5ad0f42e4d59812dc2dfc42dbc729b2d85324f2d616a342c1b908a2b6276682af013f42a709c1529c14690298a64c92946da2728c93b4a281f543527b71d742795f4ba2651bd6226404a9025b09a14254a64ef24ebbc022406283b23d66c0123ba19b0237cdf752337f35b22a83ace227957f7217a73ff209f6777
  | 8, 2 => 0x640b0b2163e0daa3638ebfe4632cf89862e4a824611f4c9560e283725f42f66a5f0070025e7a48b85df314645d9313835d2251fb5c4f4d0e5c2d31435c0969285b642e405ad9714959e10fc7586cdc5d5843cc1457071c3856f6dacc56e8bb2356be7b5a55ca6f1f548865cf547a381d53f2a6e153e0855e53a138d55288adbf5169f3c25146eedb4fd5168d4f8c4ec84f47666b4d1f0d0a4d0926484b8bd086487a726248729a8747b97a1f475dbbe84732c7a14719203d4674aa7a46710d20455186bb44fac76444bce07c43ce3f714328eb0143007ac441a5e6104127055141082a1640fbaa5140e84f8e404f1c0b404bf1993ff68f7c3f2081f13ef80327
  | 8, 3 => 0x87d44ae6878bfb77873e452386ca8c4985e9baae85096e75847d64f584515c6282bdd06b8162dfe380f86743800163fe7fe33ba27fd0a08c7f3218677eb1fcf27e66cd0b7e1a41d17df89e587d7af2fe7cd1c3137c5b23ec7c5139427b9511f57b42f7367b34b1e67b0689127a7d51517a73dcc5789c2ad676f5200b769239d875835276757c98e975799391744b2fc673f5bfea73d84285723112c2722f1a60716e180b70c409cc709f29e0701cc08b6ff842d26fe334a96fdeeb236e6019a66def14606d9071996c6fb5386aa615616992b6f7696c7d4d687be4eb686b79bd67fd978d670c27f96673a3f3658d4dec653f8376650d018564fe0ced64ea79b1
  | 8, 4 => 0xb398956eb2f317fab288bb04b1c03c6daf18598aaec60e88ae42d19aad59fbe6ad2b887fad0ecbffacd12ef0ac905a35ac03c689ab658904aa179779a9dcb0daa87d0737a854886da8249728a81cf1a1a7d86a90a7d6ccb2a7b45779a787170ba4b1058ea477a994a4219285a31aba40a1f93924a11191f4a0d911b69f9d36f59f796eda9f665d639f1e214a9ea809f79e6b37349e2ebeaa9ddc40279d99e6009c2db8489a2e810c99e605dd9980045f988a940b971576b396d0746a95a5e40294964da394354ce09422854893ed392e92e0a5cc92b76c1d9222e77091d4f78c90bdf7528e6174548e2c693f8dbb17a38d7050208d6196138c564a1f87eccaff
  | 8, 5 => 0xd3770f2dd33ae6d7d3360f72d2ef6187d2cc32a8d292fa8ed12c9509d0a04b2cd037d80ccfa4eee7cf2bfc21cd2c68a3cd221a8ccd087d4bccf611f9ccaea0ebcbf8a2e1cbc2a3a1cb644391cb4cccc0caff024acaea6e3dcacc134fc8d4d1d4c89dcc01c88e04d1c7ca2bc0c7b2b977c7a1eb60c6961c3bc665ab70c65c11b6c5d12534c5bd75a7c57106b6c56e85b2c4fea445c4a0b612c439c78cc401c7bcc3c94e1ec319c056c28895cfc2838668c1c961a3c1a17268c188a4c0c11ea7c2bffa6377bf932072bf203be4bf043721beeed9bebeaa9bedbe46a967be137c31bca839f7bc493651bbe65413b94a71c2b8d96746b8acea46b873dd03b5f3d32a
  | 8, 6 => 0xf9f4cbb4f98822def83aaf27f6b1a46cf65cc7a3f649ea54f6288c93f5c820e0f50052a3f4d53b27f42190f3f3f7ad9df3b5d1abf3481209f2d2750bf2becd6af2721ab8f110d2ecf0cb414af0ca0198f0c1a738f07ed1b1efced22eedd61869ed4cb68ced407379eb693e5bea52f08fe7f270b6e7919837e7484ecae682d354e5b9d19ce4f1973be4491768e39c45fae2b31bb3e2699555e2409462e1daa23be1693461e11b01c6e052c65fdf752a01ddcd7784dd4e61d9dcae7700db22e5a3da3e4308d9ce1a0cd98aad38d8a178c2d85ec19bd7a55292d7202886d70629ebd6d9413cd6cc961cd5a17579d5785759d56e1b5dd544fd3ed4950c5cd399d939
  | 8, 7 => 0xff4ee851ff1600c5fe2600bafdcbb131fdae81a5fc481500fbb07c3ffb7f6cb6fb7dff07fb692170fb443382fad91c3efa8ae9a3fa15893b
  | 9, 0 => 0xfbb07c3ff98822decd087d4bb2f317faaa179779a31aba409222e7707b9511f5586cdc5d3f2081f1343d60ba15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc20200210404008a0808004110100024202002104080007080801081010002c20200038408000b0810000a102000242040002840400030810001410200000002004304080082080800551010000000400310406188a100c310820184228402842008050820101604c42010008020000100408000000026041201
  | 1 => 0x21880100800021010021820200008408004008080100101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x410c0183047141145143186045144185044043081040000
  | 6, 1 => 0x451051412410c80c00460c1
  | 7, 0 => 0x44f3d550b0414c304104b4914013c12cb2cf3ce3413012ca
  | 7, 1 => 0x7543dc3d96cf6952986922d92c10163c16172c1281056041
  | 7, 2 => 0x3cf0627cf66104378b74b0422e075d0415df05e79a051041
  | 7, 3 => 0x4d806351c3cf08e2c104164f8572cb0415022e23c1411381
  | 7, 4 => 0x2d28c10963519010903cd10f6cf4cf2c104f88b0418953d5
  | 7, 5 => 0x54f2812d22813ce8416d53cf4cb05535d3c22c134b143741
  | 7, 6 => 0x436a280140278b4423cf58f3dc0416412835c10d2454715
  | 7, 7 => 0x90160b2cb64104b5cb55e0612c23c12cf3cc39f3d75015d6
  | 7, 8 => 0x3cb05d05a84f4c179064b45a04e90f3cb2c104f7c13cb043
  | 7, 9 => 0x3cb05104f3c12c148b51a05205309d89f0628418e32c1056
  | 7, 10 => 0x80104e58b6cb8cb04b0410418115029162cf80f48f89649b
  | 7, 11 => 0x4811824cb7d004104b40f04160168d6935d50590d42cf5cf
  | 7, 12 => 0x5413d905638f04e4242cf8133dd0592df0414522cf05d395
  | 7, 13 => 0x8933d475790204244f29b2ce2cf7933cb0412c281a3cf042
  | 7, 14 => 0x8db4c32cf88b2e56c12e13cb2e14c19122c150159604204f
  | 7, 15 => 0x5f58b8136412817c14417d20572d50412cd40c0556e050b
  | 7, 16 => 0x3c10810563db5cb3ce0412d784a70104f2d92e054174f2d8
  | 7, 17 => 0x7d408104c78f2c104f2cf58d79a40104b0414410572cf05d
  | 7, 18 => 0x4cb50f9013812c13226cd04d64139405051b0532c36e384b
  | 8, 0 => 0x54f6cf82404104b3cf3cf04b59430b04b3cf3c13cb6cb2d1
  | 8, 1 => 0x2c12d50412d028f04b2cf38b5cb04f08f3c22cf2cb5813c1
  | 8, 2 => 0x412cf2cf80b0414d62c104b3cb8de3d32d13cf3cf041092
  | 8, 3 => 0x3412cb4013cf3cb0510612e42cf2cf90b5cb2cf2cb74b3e1
  | 8, 4 => 0x5660f4920513d33c13df3cf0412cf3c13cf2c13d63c13cb
  | 8, 5 => 0x3cb2e25d62c14cb04b3cb3e045a80b64f04b3cb2d441c2df
  | 8, 6 => 0x2c17cf3cb04b90b3cb4c12c13cb04b0542c10542e22d72d0
  | 8, 7 => 0x48f3cb3c12cb3cf64b3d354f04b2cf54f90b2d92cf0576cf
  | 8, 8 => 0x8013cf04b0573cf6cb0412cf80204f3d22c288b3cf04b2c1
  | 8, 9 => 0x3cb3cb2cb3cf2c104150b3d95d588f2cb64184f7cb7cb04f
  | 8, 10 => 0x412cf3c12d604b3cb5563cf04f2c13cb44b2c14413cb041
  | 8, 11 => 0x3cb2cb3cb3c12d050b2cf2c13cb2e22c12cb3db04f84b6cb
  | 8, 12 => 0x5150414d93e23cf4cb3cf7d244b2cb3d004b2c23c16d004b
  | 8, 13 => 0x8f0543e12cb3cb84b2cf88f2cb04f3c104b64f3cb05f90f
  | 8, 14 => 0x3c13cf4813d52cb2cf3cf
  | 9, 0 => 0xf3cf2cf2cb2cb3cf2cb
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 197 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 197 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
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
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1286 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 1280 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1286 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 z7_576) (range_split z7_592 (range_split z7_608 z7_624)))))) (range_split (range_split (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704))) (range_split (range_split z7_720 z7_736) (range_split z7_752 (range_split z7_768 z7_784)))) (range_split (range_split (range_split z7_800 z7_816) (range_split z7_832 (range_split z7_848 z7_864))) (range_split (range_split z7_880 z7_896) (range_split z7_912 (range_split z7_928 z7_944))))) (range_split (range_split (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024))) (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 (range_split z7_1088 z7_1104)))) (range_split (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 (range_split z7_1168 z7_1184))) (range_split (range_split z7_1200 (range_split z7_1216 z7_1232)) (range_split z7_1248 (range_split z7_1264 z7_1280)))))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 806 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 800 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 806 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384))))) (range_split (range_split (range_split (range_split z8_400 (range_split z8_416 z8_432)) (range_split z8_448 (range_split z8_464 z8_480))) (range_split (range_split z8_496 (range_split z8_512 z8_528)) (range_split (range_split z8_544 z8_560) (range_split z8_576 z8_592)))) (range_split (range_split (range_split z8_608 (range_split z8_624 z8_640)) (range_split z8_656 (range_split z8_672 z8_688))) (range_split (range_split z8_704 (range_split z8_720 z8_736)) (range_split (range_split z8_752 z8_768) (range_split z8_784 z8_800))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 48 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340281920767581325482068652070304481280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110819__k11_aux

theorem PEqualNP.Outside.V_meta_110819__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281920767581325482068652070304481280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281920767581325482068652070304481280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110819__k11_aux.upper, PEqualNP.Outside.V_meta_110819__k11_aux.lower⟩
