import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105366__k11_aux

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

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffccccffff0000cccc000000000000ffffccccffff0000cccc000000000000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffff00ffffff00ff00000000000000ffffff00ffffff00ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xfff0fff0fff0fff0a000a00000000000fff0fff0fff0fff0a000a00000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffcfcfffff0f0cccc000000000000fffffcfcfffff0f0cccc000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffccffffff00ffcc000000000000ffffffccffffff00ffcc000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffff0fffffff0ff00000000000000fffffff0fffffff0ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfffcfffcfff0fff0a000a00000000000fffcfffcfff0fff0a000a00000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffff0fffffff0ff00a00000000000fffffff0fffffff0ff00a00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffcfffffff0ffcc000000000000fffffffcfffffff0ffcc000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffcfffffff0ffcca00000000000fffffffcfffffff0ffcca00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_114
def pairsG : List (Nat × Nat) := [(16, 80), (18, 50), (18, 82), (34, 50), (34, 98), (48, 50), (48, 112), (64, 80), (66, 82), (66, 98), (96, 98), (96, 112)]
def r1sG : List Nat := [16, 18, 18, 34, 34, 48, 48, 64, 66, 66, 96, 96]
def r2sG : List Nat := [80, 50, 82, 50, 98, 50, 112, 80, 82, 98, 98, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [72645653705296]
def xsM : List Nat := roots_114.map (· &&& dom_114)
def goalM : Nat := goal_114 &&& dom_114
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xef4f3068
  | 4, 0 => 0xad9f2e14
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x500050000000000050005000000008000800080008000800080008000940000001400000014000000140002000200000000000200020000000050005000500050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 115 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7831e067018f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7a73e9ef63afd5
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_114 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_114 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_114 == dom_114) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_114 goalM u ys) : RunD dom_114 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_114 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_114 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_114 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_114 roots_114 goal_114 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_114 goal_114 := by
    have h0 : isConstB dom_114 goal_114 = false := by decide +kernel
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

end S_114

theorem low_114 : Lower dom_114 roots_114 goal_114 5 := S_114.noCircuit

namespace S_120
def pairsG : List (Nat × Nat) := [(8, 72), (16, 80), (24, 56), (24, 88), (40, 56), (40, 104), (48, 56), (48, 112), (64, 72), (64, 80), (96, 104), (96, 112)]
def r1sG : List Nat := [8, 16, 24, 24, 40, 40, 48, 48, 64, 64, 96, 96]
def r2sG : List Nat := [72, 80, 56, 88, 56, 104, 56, 112, 72, 80, 104, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [105725723955272, 105656870258768]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808000000000808080800000004040000040400000404000004040002000200020002000200020002000201010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcf00ce03df00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcf4ade57dfab
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_120 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_120 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_120 roots_120 goal_120 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_120 goal_120 := by
    have h0 : isConstB dom_120 goal_120 = false := by decide +kernel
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

end S_120

theorem low_120 : Lower dom_120 roots_120 goal_120 5 := S_120.noCircuit

namespace S_109
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (8, 72), (9, 73), (12, 76), (13, 45), (13, 77), (36, 100), (37, 45), (37, 101), (40, 104), (41, 45), (41, 105), (44, 45), (44, 108), (64, 68), (64, 72), (65, 69), (65, 73), (96, 100), (96, 104), (97, 101), (97, 105)]
def r1sG : List Nat := [4, 5, 8, 9, 12, 13, 13, 36, 37, 37, 40, 41, 41, 44, 44, 64, 64, 65, 65, 96, 96, 97, 97]
def r2sG : List Nat := [68, 69, 72, 73, 76, 45, 77, 100, 45, 101, 104, 45, 105, 45, 108, 68, 72, 69, 73, 100, 104, 101, 105]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [106812232517700, 106709086192712]
def xsM : List Nat := roots_109.map (· &&& dom_109)
def goalM : Nat := goal_109 &&& dom_109
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb786fed9
  | 5, 0 => 0xce061594
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc000000000000cccc00000002222000022220000222200002222cc000000cc000000cc000000cc030300000303000003030000030308888000000000000888800000003333000033330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x56a05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 110 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c3fc0661b6a00f8f8018fcf00d807f8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c3fd0663b6aaafaf8abafcf01d907fd6df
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_109 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_109 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_109 == dom_109) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_109 goalM u ys) : RunD dom_109 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_109 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_109 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_109 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_109 roots_109 goal_109 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_109 goal_109 := by
    have h0 : isConstB dom_109 goal_109 = false := by decide +kernel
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

end S_109

theorem low_109 : Lower dom_109 roots_109 goal_109 6 := S_109.noCircuit

theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050005000500050005000500050, 64, 68)] (by decide +kernel) (by decide +kernel) low_114

namespace S_122
def pairsG : List (Nat × Nat) := [(8, 72), (10, 74), (16, 80), (18, 50), (18, 82), (24, 56), (24, 88), (26, 58), (26, 90), (34, 50), (34, 98), (40, 56), (40, 104), (42, 58), (42, 106), (48, 50), (48, 56), (48, 112), (64, 72), (64, 80), (66, 74), (66, 82), (66, 98), (96, 98), (96, 104), (96, 112)]
def r1sG : List Nat := [8, 10, 16, 18, 18, 24, 24, 26, 26, 34, 34, 40, 40, 42, 42, 48, 48, 48, 64, 64, 66, 66, 66, 96, 96, 96]
def r2sG : List Nat := [72, 74, 80, 50, 82, 56, 88, 58, 90, 50, 98, 56, 104, 58, 106, 50, 56, 112, 72, 80, 74, 82, 98, 98, 104, 112]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [105657004478536, 72680147661392, 72748595562594, 72748965056584]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x95745bd494313c4089219d18
  | 6, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000000a0a0a0a00000000000000014141414141414168280000282800002828000028280005050505000000000505050500000000a000a000a000a000a000a000a000a010101010101010101010101010101010000282800002828000028280000282d050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x15ae174ad2c6885
  | 6, 0, 0 => 0x4ad05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f007fc03ffff00e07f383fe00001e78c70679aff1f80ffc0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0055c01aaa88aeaff3c3fea8455e78cf0e79a751500ffe5557
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfdd9de2f64925a5d53eefe433175902124ac2c94
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x9
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_114 roots_114 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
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

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 7 := S_122.noCircuit

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10101010101010101010101010101010, 64, 68)] (by decide +kernel) (by decide +kernel) low_120

namespace S_111
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 70), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 76), (13, 45), (13, 77), (14, 78), (15, 47), (15, 79), (34, 98), (35, 99), (36, 100), (37, 45), (37, 101), (38, 102), (39, 47), (39, 103), (40, 104), (41, 45), (41, 105), (42, 106), (43, 47), (43, 107), (44, 45), (44, 108), (46, 47), (46, 110), (64, 68), (64, 72), (65, 69), (65, 73), (66, 70), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (96, 98), (96, 100), (96, 104), (97, 99), (97, 101), (97, 105)]
def r1sG : List Nat := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 13, 14, 15, 15, 34, 35, 36, 37, 37, 38, 39, 39, 40, 41, 41, 42, 43, 43, 44, 44, 46, 46, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 96, 96, 96, 97, 97, 97]
def r2sG : List Nat := [68, 69, 70, 71, 72, 73, 74, 75, 76, 45, 77, 78, 47, 79, 98, 99, 100, 45, 101, 102, 47, 103, 104, 45, 105, 106, 47, 107, 45, 108, 47, 110, 68, 72, 69, 73, 70, 74, 98, 71, 75, 99, 98, 100, 104, 99, 101, 105]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [73835507173444, 73835003855971, 73732360856137, 73732427958597, 47447632528429]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 3
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x9918226635d4fe5d16423131
  | 6, 0 => 0xb0028674a3f1d6579fe18c576bd497415aa6019c57517cde39d473da1a971b4c
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaaff000000ff000000ff000000ff00ffff000000000000aaaa00000000ffff000000000000ffff00000000f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccff000000ff000000aa000000aa00ffff0000ffff0000000000000000
  | 0, 1 => 0xffff0000ffffaaaa000000000000aaaa0000000000000000ffff000000000000ffffffff0000ffff0000aaaa0000aaaaffcc0000ffcc0000ffcc0000ffccaa000000aa000000aa000000aa000f0f00000f0f00000f0f00000f0ffcfc000000000000fcfc00000000
  | 0, 2 => 0x5555000055550000555500005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x19033814c31140a4188205
  | 6, 0, 0 => 0x218628019e430c476218627018c311da062186260188b30ce062186250188611d206
  | 7, 0, 0 => 0x86188e06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe38c0db6b6aa0000ffc03ff0fc000db68000fc00ffffc0000000f03f3f0f03f0ce38f8cc00000d8036a0ffff00000000
  | 0, 1 => 0xffffffffe0000db6800003ff00003fffffff0db6b6aa03f0fff8fffc00000d8036a0ffff0fc0c0f00000fe3fc000
  | 0, 2 => 0x1c73f2494955
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe38c5db6b6aa912affd23ff0fe40ffffd200fe40ffffd2004895f4bf3f0f27f0ce38f8cc912affd23ff0ffffab6dedff
  | 0, 1 => 0x54921200e2005db6920001bf00002dffffffffffffffb7fafffafffc81085d9236a0b76a0b40c0f06e40febfd200
  | 0, 2 => 0x1c73a2494955
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x4cffe2c8
  | 6, 0 => 0xb1606fc28166842f59688df5277dd493
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_109 roots_109 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 8 := S_111.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (8, 72), (9, 73), (12, 76), (13, 45), (13, 77), (16, 80), (17, 81), (20, 84), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (36, 100), (37, 45), (37, 101), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (44, 45), (44, 60), (44, 108), (48, 56), (48, 112), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (64, 68), (64, 72), (64, 80), (65, 69), (65, 73), (65, 81), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113)]
def r1sG : List Nat := [4, 5, 8, 9, 12, 13, 13, 16, 17, 20, 21, 24, 24, 25, 25, 28, 28, 29, 29, 36, 37, 37, 40, 40, 41, 41, 41, 44, 44, 44, 48, 48, 49, 49, 52, 52, 53, 53, 64, 64, 64, 65, 65, 65, 96, 96, 96, 97, 97, 97]
def r2sG : List Nat := [68, 69, 72, 73, 76, 45, 77, 80, 81, 84, 85, 56, 88, 57, 89, 60, 92, 61, 93, 100, 45, 101, 56, 104, 45, 57, 105, 45, 60, 108, 56, 112, 57, 113, 60, 116, 61, 117, 68, 72, 80, 69, 73, 81, 100, 104, 112, 101, 105, 113]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [106842297288772, 45309244762168, 106777923830865, 106760894235720, 106777872779333]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xee5da1b6
  | 6, 0 => 0xce189fc0ab927ca7a22344f898823a3f8b634550730c1085
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00cf3003300330033003300330033003300cc00cc0000000000cc00cc00000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc000000000303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | 0, 1 => 0x3333333300000000333333330000000000000000cccccccccccccccf3333333333333332222222222222222cccccccccccccccccccccccc000000033333333000000003333333300000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4621c06b8462168462a06946210684217064652106
  | 7, 0, 0 => 0x8462106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff00e01e0c00003fc7f87c00000ff000000003fc007ff8000000ff000000003c383f8673e38cc1cd995abffc000000000
  | 0, 1 => 0xfc00007ffff000fffffffffffff30736656afffffffe00003f03ffff80000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb6daa00a01e0d24957fd7f87c48055ff4aa082493fd247ff8049255ff5fe1f0927c393f8673e38cc3cd995abffeaa4ad57df
  | 0, 1 => 0xfc0000557df000556d4aa083fffbafbf77ffffffffffffffff03ffffaa820
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf7abb98
  | 6, 0 => 0xd61221bdc3e03a50b31c75feaed23dd2aa938d8773bf584e596020a7328aca9e159f1e9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1aa19
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_109 roots_109 6 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050505050505050505050505050, 64, 68)] (by decide +kernel) (by decide +kernel) low_122

namespace S_127
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 70), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 76), (13, 45), (13, 77), (14, 78), (15, 47), (15, 79), (16, 80), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 84), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 50), (34, 98), (35, 51), (35, 99), (36, 100), (37, 45), (37, 101), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 45), (44, 60), (44, 108), (46, 47), (46, 62), (46, 110), (48, 50), (48, 56), (48, 112), (49, 51), (49, 57), (49, 113), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (64, 68), (64, 72), (64, 80), (65, 69), (65, 73), (65, 81), (66, 70), (66, 74), (66, 82), (66, 98), (67, 71), (67, 75), (67, 83), (67, 99), (96, 98), (96, 100), (96, 104), (96, 112), (97, 99), (97, 101), (97, 105), (97, 113)]
def r1sG : List Nat := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 13, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 34, 35, 35, 36, 37, 37, 38, 38, 39, 39, 39, 40, 40, 41, 41, 41, 42, 42, 43, 43, 43, 44, 44, 44, 46, 46, 46, 48, 48, 48, 49, 49, 49, 52, 52, 52, 53, 53, 53, 64, 64, 64, 65, 65, 65, 66, 66, 66, 66, 67, 67, 67, 67, 96, 96, 96, 96, 97, 97, 97, 97]
def r2sG : List Nat := [68, 69, 70, 71, 72, 73, 74, 75, 76, 45, 77, 78, 47, 79, 80, 81, 50, 82, 51, 83, 84, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 50, 98, 51, 99, 100, 45, 101, 54, 102, 47, 55, 103, 56, 104, 45, 57, 105, 58, 106, 47, 59, 107, 45, 60, 108, 47, 62, 110, 50, 56, 112, 51, 57, 113, 54, 60, 116, 55, 61, 117, 68, 72, 80, 69, 73, 81, 70, 74, 82, 98, 71, 75, 83, 99, 98, 100, 104, 112, 99, 101, 105, 113]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [73835507173444, 106821024105571, 47396094627890, 43015227983917, 57372830805304, 73801147435079, 106778074825800, 72662914385232, 47413274493997, 58443254751794, 72765858989410, 47447632528429, 73852619932744, 73865571944516, 73835306174563, 106880985680452, 50707514479410, 34218527830596, 58443253895218, 47413274497080, 47447633052717, 73895569933392, 72697508611400, 47413274497071, 73852486042722, 106837968773736]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 5
  | 5 => 38
  | 6 => 322
  | 7 => 1109
  | 8 => 605
  | 9 => 42
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa214b62b9570f449821523d80c1cc25501e93c53
  | 5, 0 => 0xed13dfc1ea1c3e87e98078ffe77fd126e4dfbface49e12f6e1db8100dc1c3ab3d6bea1c8d309979acb6c5d13c7a90c68be588873b34b75e9a58da971a56c04bb9d0bd1ab924549e78e39e845867be33580883abd7d1b94527b1e145f70ae98216b038a5965c4facb418ebd9340242b634020b46732bcd42d2f5142402ee1db652b40e33b240abb1523cccd7a1fc3b6451070fd0906734eaf
  | 6, 0 => 0x25da082924f2364a24dd62ff24964923244c07e5239b218721fa29312194f11f20235d851ef415b71c95c176197579101960071c1852058a17f6bf5a17f2dafd17d1e8d617ccbf5f17c4a8a8175bdb2f14d7bc661393cb5913544da112f75cc312992067127ddb0a11f1ff9611228410111122ff10ebc884107f4da10f9f8a9e0f2a895a0ee413ee0ec83a160e78cbea0e12d0350dd78e5f0dd5866d0d9e30670d893ca40d16b5400bde99090b776d830a1f7f3d09f6570c0995880a0979ed90090d1bc107d28755075d8a6206465e5306025b07054f4b3c04e9cd9004b9af3904747175047261490425735d03ec1459039a6c0200e0341000a5667e0026f5ed
  | 6, 1 => 0x5bb034445b3573905a555c3d59c319b659822fa0594311d45861a1a0585099655768cfbc56c529a455eaf10b55bb77d953b4238a532b842352b3ff7551adb1675119aa2d4e25f7264e0ab1c94d1f34424be3a8884b2cf9b94adde83549895e8e497cdd05480c93eb45fcdf2f45a14705458601a845225ec94422cca34421c5534418f5f243dfe70243ca6a4243a1c50f42fd5bdc41ea668a402555f13ef512063e4d4adc3df2c24f3c9daea83c4626903a9275c83930020a38ec6ded38605c0c3743915f36e7fb333675fc9f33af4c6531cef0cf2ef6692a2dfdebf52de4a6562d6001622c3ae2342b67aadc297e3c9b28758d5428717a7227b79ab027a68329
  | 6, 2 => 0x91b90bc59122a46190f7c04490afb8a68ee8ae288b0cdaa28ad0f7b68a0ff7cc897eaa898961ba6e884a16ca8837e8c187f1f6bd86ba15df84d0784584c738cd84bc536284b5d80584333deb829ba7f58275190381d4892480f0b8428016c4c27e50a6c87dd712257daa136c7ce10a687c37a3417c18facf7ba0719d793e80fe775d8dc875dbaa57758d21cf74f6400e746ccbd073211365721789747154150d70892a4870375a316dfaef226d5540bf6c9e7fc76ad65b0269993266697bd24b69717d1568c5cc2368909014686ad0dc66cc2bb065129c226482b2b0619f98ce6166af70616570cb6119f38460ecccf4609370a35fcc97555ef91b5b5e4406b4
  | 6, 3 => 0xc07020f2c04e8930bfd9256dbf8c1b37bf1c6504bf19080ebef512a9be5b156abd3db496bd2f5e39bca59625bc1084bbbb9fcc82ba505d40b96bf457b96108cfb8f1f560b69cf86bb5402dceb2e5e3d4b2ca9e77b2669446b142cb21b04a3118b03bd3ebad2ac57facfe4a55ac75b2bfaafc07f6aaf4a1a5aa548321aa084d68a9e24b77a9526205a93c9b21a8d2bc83a8853733a67553c0a64ae9a1a514a877a50cc0e9a3d60936a3b96852a2616c50a233897ea217f94ca00087129fee95a49f8d47cc9f7a92b49f2c27ab9dccbccc9d2048ba9c2047629b129c379a13c44b9a0462e899a2e11c98bf5b1b9738af3b93dab780939b9741938f82ea93597fda
  | 6, 4 => 0xff3698dffcd3854dfb2515bbfad7e124f67e28edf59a1be2f454becef420d3fcf2a8e30ef2a100def1fa74d4f048fcd6ef243276eed5eb64ec05f7beebaddd6deb450315ea2432ede9a5e6aee92e566ee92d4aa2e926f6c5e912bca5e75b8941e66d5272e5002c9ee4c971e0e3befe6ee39b818de30d8213e309892ce1f3ab73df7c5890df62dff5df56e48cdf4548b4dcdbf407dc44c1bfdc0b2ae1d9919b83d79a553bd782c7dfd6de2fd4d5d3c0afd5b110e1d2f4f953d1dae6fcd1c0e516d0632dfdd015f85aced9b455ce3169c3cb8322aac9f88ac1c9b13cd1c803b5fcc779c2cac76d15a1c70c0a77c62d0551c5cdff1ac4257fddc2bf9db1c0f4f264
  | 6, 5 => 0xffbb3ca1ff531d4e
  | 7, 0 => 0xcc9a0420c902a490c7135af0c633c1a0c3a54940c18f2de0b37ca880b2abbb60b1f45b30af6d4f80aec1de60ab2907d0a8a9ccb0a5779500a3f68350a35e04f0a3338700a0f49de09fc4ace09e8b8d709e6470a098f4acd097f3202090bc3260909518d08ae8b74089a90f10891d3ec08809e490863fbfc0827c1c5080399df07b3f6a507689f9506c55f4a06a7f1d6069311150585680905674f4a054191a10538722e052b320004cf7e7604b9af39049e69dc046c56c703e2399003bdfd7703afe77803688d65033ef2f10210f54d01d9bbc601c8edaf0187ef96016262400161eef3013e243700faa88400cb95c900bd337000b9ea4b008cadbf00569969
  | 7, 1 => 0x1c1b4f211bf0ceec1bbca6341baa94c31b6db82a1b072cbb1a364f471a05dbac19edad7f19dc943419c4bac9191b9f8b181272f717e67a6017bbf6e5179f56e0178e88c9173fb09716e9591b16ac91371693c1f2165248d91651f184163d2d1715e1007b15cdc5e315c963171549c6d41525feb91515ef1014e9bf2214bc4ede14775ec413b0aa691394c563137d159a13608136132f3bae1311b136130c3d47126af72b1243ec5711bc74d3114315eb110fb50c1101aadf10f7812610c2f50510b1f34d10820ec2106f59aa1019022e101329a210048b0e0f4c91730f2ca1f70ebad8e80e57d3860e4427690e150fb00df55ab60dbeb8340d4eb07c0d302e45
  | 7, 2 => 0x2a84f4352a7c20932a23497e29e3487529b8cb4329af40fd293bf0c22930187f28fb3b4428f0bc2c28e7344628d16eec285fbd65282aaa3b27daf61927cfa7ba27c49a3a278674e227780b05274327e326e0e4b826c7b7642678b849263cde682634f4c42604191425d99be225c807b92572e91c2449b05c241df10323dc85f723daaaca23ae3ad02316509722ee04ba223690b121f7707221eb5c1b21c323032169b05720d44a1520ae554020a9d5a320a3203c2039438d20053528200418631fb8a6361f055ef91ef8e0651ed15e401e40051e1e2d3a7e1e2997161e14bd7d1e0e51b91df8bd821d9922031d79596f1d5aa8681cfaceec1ce8747d1c71e488
  | 7, 3 => 0x36e1106436c2c61036b585e236ae235836a54b32367e9fd2366f70bd365c1b033652973f364a855436269e4a35c8ed5934ee810e34dbcbf634a6c2d2347ab70e3403f10633c7430733aaa627338cd1a733754a043375498132c06a06328181fc3203985531fc0fd3318180a431554b2230fe794130fc9c9530e4f3ac30c1874830bd458130298b252f6984fa2f6347442f1cdf502edc79862ea2529b2e8cb5ee2e5c60432e4893422e2d98992e1b1a982e0e63d32de920fd2de207d32dd66be52dd1e7c02d4c76482d0d35552d054bb12ce16d0d2cc663a72ca18c992c8f927f2c5b9b5e2bba257a2bb3d4342b7c21eb2b2bb8e62b0f830c2a994cca2a96d1fd
  | 7, 4 => 0x44a83e8944902830448c154e446036eb4410d9a1440e2e5c43d9593543ce403943a1c50f439c06ff434e2aa4428bfec1428814b94238567641ff797741f61e4f41f4a30541eaaf0b41dd505641af5a81417fc0944141bd05412677a840f7fddb40b0f8cf40ace5ed405d41384002d3a33fe026c93f7e665d3f61959f3f4ff9ff3f4384b93e8175fb3e1573a43e14c40d3de670753dab0aa53d18ce7a3c2e3a943bb7bdcc3bac22e33b869eb03b4a39333af99c2c3af7f12a3acbdbe63a6dfa2b3a6728ad3a6585f13a3594ac399419c339751d05395d73d23957e127390fcfdc38b4604b38531087383e24a837ccf38237ca00c637c37a0f37be18d5377e2382
  | 7, 5 => 0x547a4150545a9bac5429d84b53da5f27535f21fc535bbafb5302960f52b3ff755283bea752594175523cf5d7521ad36151f7db0251f3d5ae51bceae65171bdfd515586d550e3cf25509bc7874f2366ae4ef1aff64eeebebe4edadf1c4ecbfa234eb43a874ea77e204e78ead74df529104dec75334d58c6b54d4648444d3320ad4cdeec904c83a5fa4c0a31dc4be3a8884b7f74904b4d97c54b1f58a54afd6da54af7ca634abd06974ab3b23d4aa167104a6c5dec4a2d75e249895e8e497f9b44497a9c3e496638ed491384b748f03d5148d7f3d048471d1647bfe5134776b23b46dbfe324685813f463b8892463433174621067a45a8854c459b6cdd459b451e
  | 7, 6 => 0x63d7187c63a10d956368653462f9466b62e40f5e6285beb2620f1b3461a9ab93613cf9a560eaa9e660da198d609c057b603d677f5ff310fc5fd7cb9f5f8e52905f7e12cc5f4037585ee5f0345ecd89fe5e84028c5e0d79de5e0501665de5ef405dca229c5d7c42285d6411ef5d5dca445d3e28165d358d865d1f2cc75d1cf2565c5e68305c5e381e5c3084cd5c13b8715bf9ce315b408bb05b2f385c5b21f82e5b192a585b0e71645acaf7bb5a9ac02b5a7aa1765a51b0685a518d535a2bf1ae5a25d2055a1bbdbb59b96e7757ba3e1f573d22f156ef789f56cf2e8f56bd98f55640acd055d15a3455bfdfbe556ef3b35566d9d95510b39e54e7a8d654e2d8f7
  | 7, 7 => 0x713c407e70dfdc7e70d40c7e708c04e070652fe0703d20ac7033ff517001a38a6fdf32616f6568216f41c2ea6f21f7fd6ece9a516e3e6d736dbeb9266d9f73646d7d4e1a6d309e626d2c8b806cf2899a6ccbae7c6cc13a4b6c23e7526be8a20c6ba255f86b828e3b6b34f9f16ad8341f6aad43f06a9519376a85f1956a4092026a38353a6998740d68c83129687dea256810f87c67d9817c67d0742167a33ad967886c8367828600674db09067479495671fb65166b9731466b53a3f66769177666162a1661882bf6609cdbe65fb578f65b647216599a71c65539065653a090565371b5d6535539b6533a78264f409c664d2b61a644c9915643aed976403b657
  | 7, 8 => 0x7e8830077e5e499c7e5ac8fb7e1641fe7da049527d814a4c7d4e079d7d2fe58a7d1b6d1a7d172f8c7d0d2faf7cbda2ed7c91b8dd7c5e952b7ba30c417b4e4f277b3cfa317b2246947b205a2c7b1d5f0e7b0f8c157aa53a517a5ea1907a513b9979a21aeb798cf91f7984b0567909d34878c7fc7178be7594786ac26e785501427837810e77cacf207782cff6776d562d775e60db770b5dba7708dc6a770294bf76f25705767f722f7646d89f761fd34a761b00327603029975b7627275b65fd375522111753ea86674ffc07c74c4193773ec8ea573eb9fbf73a42e167356a80d723e8fa472397c5b721b12707217918371d4fb0671b6386671a88b0c71695b44
  | 7, 9 => 0x908c724c90864efd90243caa901b65d28fe80ac78fd751e68f3c0d418f344a188ec594d28e9086588e8f709d8daef67f8da333cb8d906a3a8d32f1478d30e9e78c8f94688c4661908b1ba26e8ab0e49f8a0358c089f3052f89e3b78289dd6fd789b5f8108980eeec88eb7e1588eb1ddf88ddddb188856b3a8884ab7f880cee86875bae168717529286d2dcde86a57798861c2e0f85ab3a868583aa2985553dd6852758b68507db2c84da021e84a63bd98494356b847892e48469c0f984554d6183fff40483ad5b25834dc40282c1fb1882b097ff8168d1ec81673100812d36fe80cb074280a7c5e68094519480564e057ffcc4f07ef0b9af7eeebb767ebd748f
  | 7, 10 => 0xa06b45529fee25ea9fe3b1b99fb676039f25729f9f07a1fc9ef5815a9ef1b5419edb3ba09e86ebbb9e4b06549dfb63cf9d65f69e9d39eba59d0baa739d0b531e9cc802e89cc33aea9c89ed749c3367909c2486ca9bfa09989b8d484a9b875ffd9b5d29f39b0d9c679a8db0ae9a1ae87b9a091a559a018e7999ffa31e99f0740999d39a8b9997dd09992c23bd991dcefd98dce247980233ce97bb0c79972ba97396c78a5796c5f82596c3850396416d52962e6086960ed42695f6980894b4569094b35c5a94a1bc98945e3438944352c79408121693fa080b93e5cbe993dbdd189346e5669315886a92e10834929de29c91f6d31a91d10b01910866ae90fc68cc
  | 7, 11 => 0xb17d4069b125e16cb0560262b01a8c67b00e470fb00381d6aff5525cafe89d7eafdf39f1afaa1dc6afa095e0af7cf345af667fe5ae44f2e5ae399f34aded6138ade8777fad97e07ead49e388ac65e7a8ac1622fbabf2069fabcaee65abc91156ab40e85faaf7b587aa95e791aa1d5a1ca9f41e6da9cdad30a9c1d4f0a93c9b21a8fecb86a7e9b306a7d15241a78f31a8a73ee2d2a71d0a4ba6f2a527a6d67604a6addebba641fffca621c07ea610798ba60c64d3a5ecd2b1a5cab01da586cc79a5079c5ca500c3e0a4c2c051a452839da447f228a40fe6ada3d1e73ea36d567ea3597091a3120dc9a2ff69a9a2ff17c2a2d4b0bba1bba7cca07a6f98a073543c
  | 7, 12 => 0xbe5b156abe32d5b9be14056cbdd6c696bdd2b3b4bda6d551bd6609febd635636bcb84041bcb499b3bc9cfae4bc464da1bc21c0afbbf0f2a6bbd88bbfbbbbda93bba7e2a8bb8cd21dbb3b416bbace1b3bbabbfff4baa00935ba3e9c41ba181eb7b9a4f6d3b9279b05b8a7942cb89a4bd5b87a7b33b83ae23eb7fe05cdb7d5f1a2b7c8b347b7b5fe2fb75b6273b6d16685b6cd53a3b6bf8d3bb62f0854b61ca8deb5c78f63b5a3bbd3b5979071b57cd63cb578de4eb574d8fab55bb435b4b0f075b48a66c7b45bb2ddb45b3c1bb435e15ab430c5d5b41304f0b3c3bd06b3b4a7e4b363658eb3393c30b3296dc5b30c7f63b2d0ee38b2ab907ab253e4fab1d73d3f
  | 7, 13 => 0xce2e473cce007d58cdc1954ecd7b9949cd3d5fe9cd3421fbcd2dcdf1cd19a312ccf2f9cfcca9240dcc88d239cc493475cbe243f8cbc6fe9bcb82671bcb7526edcb699e77cb214f4fcb03894ccaf987d9ca427d5fc9f7080bc9e265edc945605bc8ef08dfc8c84686c8a7baefc813aa97c7c0d10dc748471ec716a2d2c6bc353dc5fce653c5baed76c5abc950c56fb8e0c56630fac543d464c537b917c5032ca6c49fd20fc47709d4c42598aac411823ec36abd8dc3377371c2deab9bc2c13aa4c2ac82fec21db6f2c20b2596c1dcdf04c18604b2c151670dc0c99b53c0c0a2aec0979772c05b82abc042572fbfeb7082bfd1185dbf7ad17dbece5cbabe86551c
  | 7, 14 => 0xdb2135bedb12bdacdafe273adae8fa02da89dfb6da83980bda656d29d9b8e341d988d2ead98405e5d96c8116d8ab8c6dd895c88ed88de144d84a93f8d82b1f97d81694bbd7b6f9d4d77898e0d74b9fccd6ecf6dfd6e6c563d69cffafd67945fdd65b3f0fd64c5e49d6159a45d5fe0f03d4f3ebffd4c9ed5ad49d8724d48e1c56d4550fcad44bf036d43d7296d411b917d40d082cd3fd2036d3e1dad9d39f0defd37e37fad2c617f7d27ea5d4d2495e30d240b5b8d1b51155d16fa2d1d16d7dc2d161d4ccd15ac8aad0f9b3c2d0e5cc5ed07c3b97d0563805d0463fbbd01cb6e7cfcce651cf575a83cf38cdaacf007eb0ced644e2ce9b3c12ce3c247dce30afc8
  | 7, 15 => 0xec8e6bc5ec1e805eeb59dbd0eb477ce2eb27efb9eb05faafeaf44f31eab89a10ea267ae4ea0c0d75e9d2a346e95de944e8a85c02e8975068e878a723e81538b7e7efaa47e7e1bd1ee776c717e72dc9e7e7151fd0e6ac7296e6665ef0e5fd3d0de5abbc3ae592816be5661d35e52102d5e4c971e0e4ae3a4ae485ba91e44858dae435a3c2e401bf97e3e67a3ae3e02e5be3b08f7ce3873068e35afae6e330be7de31ab5a9e200074ae1e899f6e1db59c8e1875d54e14ef3e7e10fd8a6e0db5870e0cf0ae9e08e32fbdfdd4bbcde50faa1ddbea2e1dd5f9754dcdc3decdc8abbcedc81d057dc668afadc44c1bfdc203b73dc198727dbc2816ddb7b0d73db2d4183
  | 7, 16 => 0xfb394d56fb3400ebfb262d6afb0291e7fafd0f78faebec65fac6a98ffa73d564f9fb3edcf9573119f94e73fef906bdb1f8fa125af8b68fc1f85763bff84907b6f8076cb5f7cbb98cf7b651eef7ae3510f7a0f4e2f79e4b70f78595cbf77d9447f766e720f75ce064f7481018f6c7e8b2f6968bb6f66e5f27f6620b80f638aeeaf5ef30d3f5b4a99cf58fcb81f54e4889f510b050f4f981c9f48dc47df3c3f0e4f3a53ff6f36e7553f2a5904bf25056e8f1fdc921f1e5d68df18bfcb5f12ff9cbf1116d86f0b3f493f022ec49effb71ffefc288a1efb71904eef4141feeaa9cb3ee9d5c85edc280a3edb1d2a7ed404841ed0991efecf2db84ecc76e41ec9fdfe5
  | 7, 17 => 0xffb18372ff4d4586ff237150fee120e7fec8e3d7fe8e9fb3fe3959bdfe34b6e8fe172c6afcead502fc792c06fc6a6169fc56c853fbea2cbffbccd141fbb616dcfbb119f0fbb044bdfb7d7ad1fb44f4a7fb3c0fc5
  | 8, 0 => 0x1bcad3701b7a5e6c1b37b0251b2c93f61afe2ed51a69146e1a18ad0219d9378519adf713198c707319056fde18d249fc17d0b1b8179e925316a9a7d61634e8be15c9f8f414e4c6381472a59a13f1825713e03d4013b9b29913b0aa691398ef501363b45d127e084312034bf411aa665d1147512f1134d98b10cf47f7100673930fd78a7a0f4b63b70edacd9f0dac57240da60f790ca67d530c96cc030c7be21b0c5d09e50adca4e30ab35a530a6e173a0a1fa6d609362f25090539cd07e8d250077fc41e07778738072f7f9a072b442105133d1404e2615e03adfa42039fa6b50335e21d029f3d0302073845015fae670150beaa01203cb500e40cbc009a68d5
  | 8, 1 => 0x38b59803379bce5137933a5537839df33758d8c136c21e233670394335a63ddb351f28e73517af4534ee810e3415ef49340a2dc333af252d333debc032a3cb59322fe9df31b11721316461b0315b8c3830be63352ecb0af82eb4e17b2e5e87332de250752d964cd22cfa0dc62b7606152b61d0852b57d14a2b1fd4852adb030f2a7f57d22a4383fa29ea602029b903242993b03c298482ee28e43b1e2770017726c7b76426bb18582629e4ba2603f20d25c7729b252c39f925050bbd24582c84245271392433e4f4224ab55921fceae3216a7a5e20d53b2f20d44a152073dbac1f6c42e51f598dcd1eb998df1d6cc1251d48f2521cf51ab41c92f1f71bff427b
  | 8, 2 => 0x583fe4dd582b812f5709eed656fefd6556bc14ea561caa3e55802c5954faa4b654b439e8535bbafb52f4ce4052c743405259d3f651b693ab5184b15050bb99714fd860234f3dc68f4ef8d9b44eca5aec4eaf31d84c3413564bc1e32f4b7de2204974c047497468f248c49ed0485d335647fa03ff47aa8650479eb2bf479b573f4747e7a84729fcca462a81b7454ab35b451c491b44cc33124464ac9d4424224d4210a9cf41cdcf1041bf3ebf416b83fa41533fe14129e34b40cb005240bb7374407127ea4005044c3ee651823ea9d6383e8e344a3e70b6583e26646d3dc259163d4090303c5548163c44578e3bef7fd43b6409d33b20111c3ac2405439a40a08
  | 8, 3 => 0x73e2a59b73d65445739aba4d737fb8a673254b117265fc27712e11c77108e7e3705be07b6ece9a516ecdba586e9f6f316e99fac66def1a866deb298d6ddf9bf86ddf391b6d7021b16ccba2d86c3fb0cc6c2af9786aef6af06ad2bbe86aad1ab56aa09af06990f2506905f1de6810f87c67fe436467c3833566e9ba7566a00faf6633c4bb65a3f96a64a3f812641f140363457f726285beb26256236e61da8d7c61c4ca0961aab76f619d587e61437d3a60de9ed75ffebdc45fe8db155fcb7c025f9283995ec4e5225e76f40d5e10b92b5d220a4f5cf92bd15ccd19515c5e68305c13339a5c09abb45b5f44915b104e755b0a368f5a659f515a3189ca58afec95
  | 8, 4 => 0x8addefd28a59084f8a31c0758a11f00d88f3d1a288895147887fc317878f7c00874219ae873a781286b12f5d86ae6631869920c38679d8ee863e8dca85d3cf878494356b84554d61841082cd83eba4b28379858d8335bccb8319792382912c5381fd568a81825f16817a4a49816091638108163e80bf2f2980761e008059a252802e66107f4e6f717e439ce07e29b6107dc3de7e7dbe67387d4fed507cc55b347c9d6db97bf5a68f7b6994847b4f81ea7b36ec387aa53a517a915ed17a4a86af7a32246e7a2aab2279fe75a079eac4a478bbf1df78668a14781bbe887761408c768084537656ba3b75f5044775ae762f75a33844756a51b3741e585273f2d574
  | 8, 5 => 0xa381d7eaa2dc573ea23a47c4a22ad984a1798e48a1227608a09fc588a0580e3aa01ea3699fdffdca9f7083209d74f3089d4346a79b5d29f39b2729919b2579739a1ae87b99f3538199563c299953801d98a02c33986b230f9856c76d976f1083975d6505973ed5bb971b78fa971b0b0c96bfd52d961097e39579d74f95244d06943c37c09415222e93ef512a936e5d7d9315886a92fa430d924c0e4492251e76919acc22916cbbed913ca0a89117501e90bff9e9909eb996904481bd9016997d8f7e85b78f76f72b8f532f108e446f9c8e2a5d028d8d8c8c8cf9d90f8ca426748ca08ee28c9532ee8bf8ef468b46ae338b313f378af699a08af104c38aebb8cd
  | 8, 6 => 0xc007f3c7bf45b7d7be9151c1bdbf2075bceb6dddbcd86f7ebca76cc7bc99bf6dba7e2584ba5dd02cba51b58aba0fad65ba0d321fb9797ea2b917cd8fb88bf100b7f3667ab78bf1b0b777c4cfb6e81122b63c66bbb5c96880b574d8fab4cd11d0b41962a2b4125d4eb4005fd8b3a73663b36f1e86b2f97e81b2eae545b270e6dfb21132e4b1b9b89cb1aaa775b1835a13af3dcd76ae5f719fae320383ae0204a9ada8e087acf5c393ac857047ac6a2aeaabdbde47aba938e9ab8d39dcaaab0016aa83b7faa90a9eb1a86d7689a7e690a5a7a52599a7451c10a7325707a707e295a6ca2c42a6b6a45ca69ea38aa6132c8fa5e1048ba51d260fa41dbc29a3a5a005
  | 8, 7 => 0xda3f81b9d9b0c9aad980a4dad92f797bd909a4cbd866e599d8233b4ed7e537bfd7db7475d76b586dd7575791d744e4e4d64c5e49d621e117d60cd6cfd54d50f2d4f48d21d49761c3d4029aa7d303e22ad289d360d2353266d22a196ad220727dd134612bd1300d07d051f780cfe6bf07cf7e006acf56029bcf1e1ca8cee4c0d7cdfdc547cd75390ecd3d5fe9cb9ed109cb10881bcb0bf4d2caada87dcaa8a944ca6f605dca5fb61aca4e20e1c9c2ec3ac9a9074bc963e4c0c949d226c93813c2c8056c20c7d6cdfec74fc98cc6160ec4c5c05a0ac57e8c6bc4c3a943c3a8c66bc397ce49c35c2706c2797b39c24a4dcbc2054b3fc1d0a481c1b2fdc6c01f313f
  | 8, 8 => 0xf2806609f2301733f16dda4df1551f9cf0f93e04f0f52b22f0c94cbff0af7675f09d6ea6f06af465ef463ff4ee5db8d9ee5c5056ee4e9137ee18f3a5edc89cd9ed6113afec49cb77ec489f2bec02065ceb9a0147eb6e52dfea7dd9e1e92179cde89b55bce8975068e81538b7e7b46f4be7489cb8e6dd75bfe6c9add1e6b6c017e65117a9e548998ee5439b84e4fa4eb6e4ee52bee3e7eb29e3db6be9e25122e0e231d891e1e9a166e19a597ce144e1cae10fd8a6dffc3c88dff6d8e6dfb16006df80c0bcdf333469df3041e7deea97d0ded08536de635fcdde2301cdde1a2cf5dd2676c2dc400327dbfc84aadba22175db9cc1d4db6181a4dab1a916da67937e
  | 8, 9 => 0xff6babe3fea82cddfe1aa226fd95197efd6648a9fd04dd5bfcfd74c7fc9a46a4fc1715cdfbd7cab9fb615ed6fa7fc083fa3b72c5f81e769cf7e6f7f4f7705476f6968bb6f5e3b212f5d284e5f52ca743f4eb2b32f4e5aef1f4d26aa8f4a87c20f498f3c6f3efffe7f3af6996f2d80fa1f2cdd8a2
  | 9, 0 => 0xf7e6f7f4f1b3c92fe0183b01ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c439c78cbe137c31b777c4cfb398956ead4d2290aa83b7faa11191f4904481bd85e9baae7be7163e6aa6156163e0daa35e7a48b84d8b8bdc4328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272a92cbe429b903241b37b02519d9378514675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffff0f0fffff0f0fffff0f0fffff0f0ffffaa0000000000ffffaa0000000000ffccffccff00ff00ffccffccff00ff00ffff0000ffff0000ffff0000ffff0000ffccffcc00000000ffccffcc00000000fffcfffcfff0fff0ff00ff00ff00ff00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffffffffffffccffcc00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffffffcfffff0f0ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffff00ffffaa00ffffaa00ffffff00ffffff00ffffff00ffffff00fffff0f0fffff0f0ffffa0a0ffffa0a0
  | 0, 2 => 0x330033ffffffff00330033ffffffffff00ff00ff00ff00ff00aa0000000000cccccccc00000000cccccccc00000000ffccffccff00ff00ffccffcc00000000aa00aa00aa00aa00aa00aa00aa00aa00ffffffff00000000ffffffff00000000ffccffccffccffccffccffccffccffccffffffccffff0000ffff0000ffff0000
  | 0, 3 => 0xffffff00ffffff00aaaaaa00aaaaaa00fffff0f0fffff0f0aaaaa0a0aaaaa0a0ffffffff00000000ffffaa0000000000ccccccccccccccccccccccccccccccccff00ff00ff00ff00aa00aa00aa00aa00fffcfffcf0f0f0f00000000000000000ffccffccff00ff00ffcc0000ff000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 0, 4 => 0xa0b0a0b0f0f0f0f0a0b0a0b0f0f0f0f00000ffff0000ffff0000ffff0000ffffffffaa00ffffaa00ffffaa00ffffaa00ffccffcc00000000ffccaa8800000000aa00aa00ff00ff00aa00aa00ff00ff00f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a00000000000000000ffffffffffffffffffffa0a0ffffa0a0ffffa0a0ffffa0a0
  | 0, 5 => 0xffffffffffffffffaaaaaaaaaaaaaaaa00000000ffffffff00000000ffffffff000055ff000055ff000055ff000055ffff00ff00ff00ff00ff00ff0000000000aa00aa00aa00aa00aa00aa0000000000ffffffff00000000ffffaaaa00000000ff00ff00ff00ff00ff00aa00ff00aa00cccccccccccccccccccc0000cccc0000
  | 0, 6 => 0xaabbaabbaabbaabbaabbaabbaabbaabbffffffffffffffffffff0000ffff0000ffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000ffcc0000ffcc000033333333333333333333333333333333aaaaaaaaaaaaaaaaaaaaaaaa00000000ff00ff0000000000ff00ff000000000000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 7 => 0xffffaaaa00000000ffffaaaa00000000ffccffccffccffccaa88aa88aa88aa88ffffaaaaffff0000ffffaaaaffff0000ffffffffffffffffaa00aa00aa00aa00fffffff0fffffff0ff00ff00ff00ff00aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaaaaa00000000aaaaaaaa000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 8 => 0xffffff0000000000ffffff0000000000ff00ff00ff00ff00cc00cc00cc00cc00f0f0f0f0f0f0f0f0f0c0f0c000000000cccccccc00000000cccc888800000000aa88aa88aa88aa88aa88aa88aa88aa88ffccffccffccffccffccaa88ffccaa88a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f000005555000055550000555500005555
  | 0, 9 => 0xaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000fffff0f0fffff0f0aaaaa0a000000000ffffffff00000000ffffa0a00000000055555555555555555555555555555555000000ff000000ff000000ff000000ffff00ff0000ff00ffff00ff0000ff00ffffff0000ffff0000ffff000000000000
  | 0, 10 => 0xffffffff00005555ffffffffffffffffff00ff00ff00ff00ff00ff00fffff0f0fffff0f0a0a0a0a0a0a0a0a055555555000000005555555500000000ffffa0f0ffffa0f0ffffa0f0ffffa0f0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0aa88aa8800000000aa88aa880000000000ff00ff00ff00ff00ff00ffffffffff
  | 0, 11 => 0xffeeffeeaaaaaaaaaaaaaaaaaaaaaaaaffcceecc00000000ffcceecc00000000ffff0000ffff0000ffff0000aaaa0000ffffffff00000000aaaaaaaa00000000aaffa0f0aaffa0f0aaffa0f0aaffa0f0fffff0f0fffff0f0aa00a000aa00a000ccccccccffffffffccccccccfffffffff0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0
  | 0, 12 => 0xaaaaaaaaaa88aa88aaaaaaaaaa88aa88ffffffffffffffffaa88aa88aa88aa88cccccccc88888888cccccccc88888888aabbaabbffffffffaabbaabbffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa88aaaa0000aaaaaa88aaaa0000ffffffffffffffffa0a0a0a0a0a0a0a0fffff0f0fffff0f00000000000000000
  | 0, 13 => 0xffffaaaaffffaaaaffffaaaa00000000cccccccccccccccccccc8888cccc8888ffccaa88ffccaa88ffccaa88ffccaa88ffffffffffffffffffffffff00000000ffffffffffffffffffffaaaa00000000ffffffff000000000000000000000000ffffffff00000000ff00ff000000000000000000ffffffffffffffff00000000
  | 0, 14 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000000000f0f00000f0f00005f5f00005f5fffccffccffccffccffcc0000ffcc0000aaaaaa88aaaaaa88aaaaaa88aaaaaa88aaaaaaaaaaaa0000aaaaaaaaaaaa0000cccccccccc00cc00cccccccccc00cc00ffffaa88ffffaa88ffffaa88ffffaa88ffffa0a000000000ffffa0a000000000
  | 0, 15 => 0x55445544000000005544554400000000cccccccc00000000ffccffcc0000000033333333000000003333333300000000cccccccccccc8888cccccccccccc8888aaaaaaaaaaaaaaaaaa88aa8800000000ffffffffffffffffaaaaa0a0aaaaa0a0ccccccccc0c0c0c0ccccccccc0c0c0c0ffeeffeeffeeffeeaaaaaaaaaaaaaaaa
  | 1, 0 => 0xffffffffffffffffff00ff0000000000ffffaa88ffff0000ffffaa88ffff00000033003300ff00ff0033003300ff00ffaaaaaaaaffffffffaaaaaaaaffffffff00000f0f00000f0f00000f0f00000f0fffffffffffffffffffffaaaaffffaaaafffff0f0fffff0f0fffff0f00000000000000000000000005555555555555555
  | 1, 1 => 0xff00ff00ff00ff0000ff00ff00ff00ffffff0000ffff0000ffcc000000000000ffccffccff00ff00ff00ff00ff00ff00ffffffff00000000ffff000000000000ffccaa8800000000ffccaa880000000000005555ffffffff00005555ffffffffaa33aa33aa33aa33aa33aa33aa33aa33aaaaaaaa88888888aaaaaaaa88888888
  | 1, 2 => 0xff00aa00ff00aa00ff00aa00ff00aa00ffffffff0000000000000000ffffffff00330033003300330033003300330033ffccffcc000000000000000000000000ffccfccc00000000ffccfccc00000000ffffffffffffffffffffaa00ffffaa0000000f0f00000f0f55555f5f55555f5ffffcfffcf0f0f0f0f0f0f0f0f0f0f0f0
  | 1, 3 => 0xa0a0a0a0ffffffffa0a0a0a0ffffffffaaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaaaaaaaaaaaaaa88aa88aa88aa88ffffffffffffffffaa88aa8800000000ffccffcc00000000aa88aa880000000055445544554455445544554455445544fffcfffcf0f0f0f0fffcfffcf0f0f0f0ffffffffff00ff00ffffffffff00ff00
  | 1, 4 => 0xffffffffffffffffccccccccccccccccffccffccffccffcc0000000000000000ff00ff00ffffffff00000000ffffffffffffaaaacccc8888ffffaaaacccc8888cccccccccccccccccccccccc00000000fffffff0fffffff0fffff0f0fffff0f0ffffff00ffffff00ffff0000ffff0000ff00ff00ff00ff00ff00f000ff00f000
  | 1, 5 => 0xffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ffff5555ffff0000ffff5555ffff0000aa00aa00ffffffffaa00aa00ffffffffffccffccccccccccffccffccccccccccaaaaaaaaaa00aa00aaaaaaaaaa00aa00fffffafafffffafaaaaaaaaaaaaaaaaaffffffffffff0000ffffffffffff0000
  | 1, 6 => 0x5f5f5f5f5f5f5f5f00cc00cc00cc00cc00cc00cc00cc00ccaaffaaff00000000aaffaaff00000000aaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000ffffffff00330033ffffffff00330033cccccccccccccccccccccccc88888888aaaaaaaaafafafafaaaaaaaaafafafaf
  | 1, 7 => 0xffffffffff00ff00ffffffff00000000ffffffaaffffffaaaaaaaaaaaaaaaaaaffccffccffffffffffccffccffffffffffffffffffffffffffaaffaaffaaffaa00000000ffccffcc00000000ffccffccffffffffaa00aa00aa00aa00aa00aa00ffffffaaffffffaaffffffaaffffffaaccccccccccccccccccccccccffffffff
  | 1, 8 => 0xffff0000ffffffffffff0000ffffffffffffffcc00000000ffffffcc000000000f0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0f000f000f000f000ffffccccffffccccffffccccffffccccffff0000ffffff00ffff0000ffffff00ffffffffff00ff000000000000000000ffffffffffffffffffffffffaaaaaaaa
  | 1, 9 => 0xffeeffee00000000ffeeffee00000000ffffffff00000000ffffff0000000000cccccccccc00cc00cccccccc00000000ffff5500ffff5500ffff5500ffff5500000000000000000055555555ffffffffffffffffffff0000ffffaaaaffff000000000000ffffffffffffffffffffffffaaffaaffaaffaaffaaaaaaaaaaaaaaaa
  | 1, 10 => 0xfffffffff0f0f0f0fffffffff0f0f0f0aa00aa00aa00aa00aaaaaaaaaaaaaaaaffccffccffccffcccccccccccccccccc55005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaffffffffff00000000a0a0a0a00000000055555050555550505555505055555050ffccffccff00ff00cccccccc00000000
  | 1, 11 => 0xffffaaaaff00aa00ffffaaaaff00aa00aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffaaaaffffffffffffaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffccffccaa88aa88ffccffccaa88aa88ffff0000ffff0000ffff5555ffff5555ccccccccddddddddccccccccddddddddffffffff00000000ffccffcc00000000
  | 1, 12 => 0x55555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500ffffffffeeeeeeeeaaaaaaaaaaaaaaaacccccccccccc0000cccccccccccc0000fffffffffafafafaaaaaaaaaaaaaaaaafffffffffffff0f0ffffffff00000000000000000000000000ff00ff00ff00ff
  | 1, 13 => 0xfffff0f000000000fffff0f000000000fffffcfc00000000fffffcfc00000000ccccccccccccccccccccffffccccffffffcceeccffcceeccffcceeccffcceeccffffffffaaaaaaaaffffffffaaaaaaaaffffaaaaffffaaaa0000000000000000ffffffffffff0000ffff0000ffff0000fff0fff0fff0fff0fff0fff0fff0fff0
  | 1, 14 => 0xffffffff55555555ffffffffffffffccffffffccffffffccffffffccccccccccccffccffccccccccccffccffffffffaaffffffaaffffaaaaffffaaaafffcfffcfffcfffcfffcfffcfffcfffcaaaaaaaaaaaaaaaaaaffaaffaaffaaff00000000000000000000555500005555fffff0f0fffff0f0ff00f000ff00f000
  | 1, 15 => 0xffccfcccffccfcccffccfcccffccfcccaaaaafafaaaaafafaaaaafafaaaaafafffffffffffffffffffffa0a0ffffa0a0ffffffffccccccccffffffffccccccccffeeffeeaaaaaaaaffeeffeeaaaaaaaaffffeeee00000000ffffeeee00000000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f500000000555555555555555555555555
  | 2, 0 => 0xffffffffffffffffff00aa00ff00aa00ffffffffffaaffaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0ffffffffffffffffffccffccffccffccffccffcc00000000ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffff0000aaaaaaaaaaaa0000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 2, 1 => 0xffffffffffffffffaaaaaaaafffffffffffcfffc00000000fffcfffc00000000ffffffffa0a0a0a0a0a0a0a0a0a0a0a0ff00f000ff00f000ff00f000ff00f0000000000000000000ffffaaaaffffaaaaffff0000ffff0000ffffaaaaffffaaaa00005f5f00005f5f00005f5f00005f5fffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 2, 2 => 0xffeeffeeffeeffeeffeeffeeffeeffee0000000000000000ffffffff00000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f0f0f0f0f0f0f000f000f000f00ffffffffffffff00ffffffff00000000ffffffffffffffffffccffccffccffccffffffffffffffff5555555500000000000000000000000000000000ffffffff
  | 2, 3 => 0x330033333333330033003333333333aa88aa88aa00aa00aa88aa88aa00aa0000000000000000000000ffff0000ffffffffff00ffffff000000000000000000333333333333333333330000333300008888888888888888aaaaaaaaaaaaaaaa55555555555500005555555555550000fffffff0fffffff0fffffff0fffffff0
  | 2, 4 => 0xfffffffff0f0f0f0000000000000000000330033003300333333333333333333fffffcfcfffffcfccccccccccccccccccccccccc00000000ffffffff00000000ffffffffffffaaaaffffaaaaffffaaaa000055550000ffff000055550000ffffffffffccffff0000ffffffccffff0000ffffffffffccffccffffffffffccffcc
  | 2, 5 => 0xffccffccf0c0f0c0ffccffccf0c0f0c0ffffaaaaffffaaaaff00aa00ff00aa00ffff0000ffff0000ffff0000ffffffffff00ff00ff00ff00ff00ff00aa00aa00ffffffffff00ff00aaaaaaaaaa00aa00ffffffffccccccccaaaaaaaa88888888fffffff0fffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff0fff0fff0ff
  | 2, 6 => 0x55ff55ff55ff55ffffffffff00000000fffff0f00000000000330033000000000033003300000000ffccffcc00000000cccccccc000000003333333333003300333333333300330000000000000000005555555500000000fffffffff0f0f0f0aaaaaaaaa0a0a0a0cccccccc00000000cccccccccccccccc
  | 2, 7 => 0xff00ff00000000ffffffffffccffccffccffcceecceecceecceeccccccccccccccccccffccffccffccffccffffffffffffffff00000000ffffffff00000000ffffffff000000000000000000000000ff00ff0000000000ff00ff00cccccccccfcfcfcfcccccccccfcfcfcff0f0f0f0fff0fff0f0f0f0f0fff0fff0
  | 2, 8 => 0xffffffccffffffccccccccccccccccccff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0accccccccffffffffcccccccccccccccc000000ff000000ff0000ffff0000fffffffffffffffff0f0fffffffffffff0f0ffffffffffffffffeeeeeeeeeeeeeeee
  | 2, 9 => 0xffffffffffffffff5500550055005500f0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaff00ff00ff00ff00ff00ff00fffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffaaaaffffaaaaf0f0a0a0f0f0a0a0
  | 2, 10 => 0xffffffffffffffff0000555500005555ff33ff33ff00ff00ff33ff33ff00ff0033333333222222223333333322222222fffffffffffffffffffff0f0fffff0f0ffffffffffff00000000000000000000ffffffffaaaaaaaaffffaaaaaaaaaaaa55555555444444445555555544444444ccccccccccccffffccccccccccccffff
  | 2, 11 => 0xffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000aaaaaaaaaaaaaaaaafafafafafafafafffffffffffffaaaaffffffffffffaaaa0000000000ff00ff0000000000ff00ffaaaaaaaaaaaaaaaaaaaaaaaaffffffff33333333333333333333333300000000ffffffffffffaaaaaaaaaaaaaaaaaaaa
  | 2, 12 => 0xff00ff00ffffffffff00ff00ffffffffaaaa0000aaaa0000aaaaaaaaaaaaaaaaffffffff00000000aa00aa0000000000ffffffffaaaaaaaa0000000000000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffccffccffcc0000ffccffccffcc0000ffffffffffffffffffffaaaaffff0000aa00aa00aaaaaaaaaa00aa00aaaaaaaa
  | 2, 13 => 0xff00ff0000000000ff00ff00000000ffffffff00000000ffffffffffffffffccccccccffccffccccccccccffccffcc0000555500000000000055550000000055555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaa33333333303030303333333330303030
  | 2, 14 => 0xffff0000ffff0000ffffffffffffffff00000000333333330000000033333333ffffffffcccccccccccccccccccccccc00000000555555550000000055555555ffaaffaaffaaffaaffaaffaaffaaffaa000000000f0f0f0f000000000f0f0f0fccccccccccccccccffffffffffffffffffffffffeeeeeeeeffffffffeeeeeeee
  | 2, 15 => 0xffff000000000000fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffffff0fff0fffffffffff0fff000ff00ff00ff00ff0000000000000000ffffff00ffff0000ffffff00ffff0000fffffafafffffafafffffafafffffafa00000000000000000f0f0f0f0f0f0f0faaaaaaaaaaaaaaaaffffffffffffffff
  | 3, 0 => 0xffffffff00000000cccccccc00000000ffffeeeeffffeeeeffffeeeeffffeeeefffffcfcfffffcfcfffffcfcfffffcfcffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffcccc00000000000000003333333333333333fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 3, 1 => 0xfffffffffcfcfcfcfffffffffcfcfcfcfffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000f0f0f0f0fffffffff0f0f0f0ffffffffffffffffffffff00ffffffffffffff00ffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcffffffffffaaffaaffffffffffaaffaa
  | 3, 2 => 0xfffffffffffffffffafafafafafafafaffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00ffffffffcccccccc0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0182c020050001c14030020001208018010000703014008040180802005
  | 5, 0, 0 => 0x10060b0f001400070302c2a0050001c3a0b0e001400090200c30005000101c1b0b8014080305804001a60901c320b0680180004058602e005000102c0e0a8014000a0200c1c0050200c040e06801800080200c16005000480e0a08801400040a0382600500048120808801400100782c1c0d5
  | 5, 0, 1 => 0xc1c1b1300140012038a45000500010060b1380140003058604c0050600c160e0680180012038940a00500010480b07001400040708c2e005000180805070014000401838460050008408030706d400040182c4400500084080305861400091000c1c00500010060e0f801400070200c36005
  | 5, 0, 2 => 0x1006290700140004160543000500010280e15801400071280c160050001c540b14001400040589c2e005
  | 6, 0, 0 => 0x105815068e000c000200c160e1b801800121b02c381e0030006a04028c41c0060000c680b0703400c0009010520e19801800210902c381813300042040182c1c0d600074080b0707000c000200c160e19001800040880c16180030000a31070344c006000480e250e0c000c000182c1c2f130018000408838462e0030002407058705a006
  | 6, 0, 1 => 0xfc080b0a8e000c0009010220e0f8018002c070541a260030480e360282c1a007000a8080b070cc00c000200c160e1f001800040e060602e0030007a040182c1c006000480805070f000c0002014620e1780180012020ec383a0030002407020443600600018080b0705400c000202c3033170018000405838721700300024040882c3c006
  | 6, 0, 2 => 0x48900b0e06000c00238100a0e06801800120585430260030000803071181a0060004812200883800c000200c1645068018002a0202c1c440030000811018383600600084080b070342ec000202c1c430b8018002a0203838300030006a04160382a0060004808420583800c0010848080b0e10580004058703c2e00300008030583880006
  | 6, 0, 3 => 0x10060b0713800c00020b01c1515801800000200c16180028002404058709a006000480a0e0989800c0010810161c0c0b9800070200c164b0030009804058383800600010160e0085c00c00108480829070718002109010220b0c3000120401838960060008424071282c38c000200c1c0d250018000424838380d003000082c070545e006
  | 6, 0, 4 => 0x48080b0e15400c000200c160e2a0018000405854302e003000000401838360050004808290705400c000914c081c18001800040182ca40d003000080b071442e00600010060b070f000c000901c4a0b0a8018002109010220e0db000080e0a834a0006000840803058389ec0010010060b070018002115010160e0e3000080b110705c006
  | 6, 0, 5 => 0x174160e0e17000c0009010385b18001800120202c385a0030002404058703c006000100a0e098b800c0010810060b0712d80012040103830003000080b2c8605c00600010060b0e06000c000202c385817001800090200c1c3900300024080202c66006000a8080b0705400c000202c1c1c2b80180004019581c0d0030000e040183460006
  | 6, 0, 6 => 0x10060b0719000c001081c080305835800070200c164300300008030707036006000d408030583800c000200c160e3180180012021046630003000060b070344c00600010060b0718800c0009010161c30981800040182c1c5f00300042090200c1c0d60002408030710c00c0003810060b1c801800030583826260030006a042f02c1c006
  | 6, 0, 7 => 0x1c08030580400c00020b01c15098018006b0202c1c1c3530006a04058382e006000100a690703400c0034010160e0e035800040182c1c670030004204018381a3060002c1c0d0b89800c000200c160e330018002109020080b0e3000240b0e1044c006000fc080b0719400c0004810060e00801800040182c1c2f003000080b068e02e006
  | 6, 0, 8 => 0x1c08030594400c0009020080b0a80180012020a41c6e003000161c0c0985c006000a8080b0e0e000c0010810060b070e58002109010384118300008033682c1c00600010060b0718400c000904416181300180012128100a0e003000120401838a200600010160e1785c00c0036010161c0c1a98000405838c817003000080305838b8006
  | 6, 0, 9 => 0x480815208c000c000901c4a110580180012020a41c28003000080305838e600600010161c208b800c00020b01c7206801800120202cb218003000540405838dc00600040060b0703400c00090441c1b13001800210200c160e21b000e2040182c1c006000a8080b1107000c0038010160e0a8018006f0202c1c15003010060b07034001a7
  | 6, 0, 10 => 0x480e750583400c0004810060d1c0018002a02044160e003000080305838f000600010520e0e0b800c0002014580e06801800250200c160e0030000811058605c006000a8080b070a000c002402cee1506801800120202c38760030000e25058705c0060004812750703400c000200c160e3a001800210200c160e00b0007e0405838e4006
  | 6, 0, 11 => 0x10060b071fc00c0010810fc0b07035800120202c307d00300024040c0cc6000600010220e0d8b800c00240b01c150680180012020141618003000900b07070b8006000fc080b071f000c0010810060b07145800040182c1c7b0030000e040182c74006000fc08050583800c000182c1c4b13001800120202c387a3030007e0405838f2006
  | 6, 0, 12 => 0x10060b0721000c001a810060e180018000702014620d003000082c07054960060000c1c0d1809800c0003810060b1780180004161dc2a0d00300024250587106006000480e82058a000c00090100a0e0d801800810202c2a0d00300024040e0786000600010060b0720000c0004810060e17801800040182c5e1800300024040587866006
  | 6, 0, 13 => 0xc160e1c89800c000907082301300180004058381a17003000080b07055140060001c6c030583400c0010848080b0c0cd80004018385e300030002404058391200600010060b0722000c000202c1c130b80180048058382a390030000803070bc36006000100a870703400c0043010060b07001800091b00c1c0d0030000831070350a006
  | 6, 0, 14 => 0xd1c0b0703400c000200d1a0e06801800211a810060b0730004203058381a2660000c160e2189800c0009020081105801800074602c383900300024081b02c3800600010068b0583800c0010810060b068e18002109010161c0f3000900b07054640060020808030583800c0002050160e06801800210901038181830000e04160541a006
  | 6, 0, 15 => 0xc160e0089800c00090101c1342801800120202c2a1e00300024070201426006000840805188381ac000200c160e2780181236188382a0d003800540405838380060004814040883800c00090102a1818001800121b02c380130300042040182c1c2f6000480e060587000c001f8101c1518001800080202c382e0030002404070701a8f6
  | 6, 1, 0 => 0x4812080587000c00108fc080b07055800040182c1a83003000060b071444c0060001c54360587000c0010810580e0a83580004160382a32003000081c208c05c006038d816310a83400e0015010520e0e001800040280c1c13003000080305a401a00600120060b0703400c0010848080b1107180012038d8521c003000082c0705472006
  | 6, 1, 1 => 0x8424040283826c0003810060b0980180012020ec3801003000080b070701a96600048080b0c25400c0004810060e06801800040782c1c0d4a30480819058381a0070001c08930583400c00020b01c1500801800090200c1c130030000803059dc1a006000480e920587000c0010848080b0a861800122e82c381800300024040587122006
  | 6, 1, 2 => 0x4816181989800c00048101c0d0b801800040182c1c9c00300008030583936006000486c0b0e0e8c0c001f810060b070018006c0202c2a180030000803058393400600010160e2585c00c0002264060b00801800070200c160d00300024070502c38006001ac080b0705400c004c010060e0980180004018b01c0d003000240402a5c1c006
  | 6, 1, 3 => 0xa8080b0e06000c00020381a300b801800040182c5e38003000240401838360060002408030727800c00360100a0e09801800350200c1638003000240902044300060001c080b0685c00c0002050580e0680180003058347026003000240405870b60060004838181809800c000200c160e4e801800120200c161800300024040706d2a006
  | 6, 1, 4 => 0x1203894163300300042040182c1c136
  | 7, 0, 0 => 0x10160e0e0354a0070004948040583838007000d40803058381a00700048080b0704cfa00700048080e518346000700048080e098cc6000700048160e06a544c007000487e040583866007000486c0405888380070004944a1058701a007000480e04500701a007000842404058382a2f7001b0900b070701a6a7000842404058701a837000101c15068c05c00700048080b070713e007
  | 7, 0, 1 => 0x842404059dc380d7002600831070541a007000101687070541a007000481204558381a00700010160e0e2a85c00700048080b0707152007002a024040587030007000487e04070706000700048900b070700200700048160e0a8044c00700048080b0e200700070000042040182c1c0d6000000803058388600600048080b0729c1aa67000486a04058392a0070001c080b188541a007
  | 7, 0, 2 => 0x48080b070716a00700010060b070bc1a0070008424040882c1c01700010160e0e2d05c007090246c31070701a00800048080b0703566007002c8080b070701a007000101c59068c05c00700048080b072c45e00700048083b070701a00700048080b0707160007000495e0e0e0344cae7000495a04058383800700010060e0e0346000700010160e0e2b05c007001b0080b0a83470007
  | 7, 0, 3 => 0x1006af058381a007000486a04058cc7000700010160e0e03576007000101e03058381a00700048080b07071740070004972044b8383800700048080b072e01a00700048080b070716e007000480e04068c16c0070004808030583470007000486a045783838ae700048080b070bd2a00700048160e0e2004c00700010160e0e1cc5c00700048161c178604c00700048160d198e04c007
  | 7, 0, 4 => 0x48060b070344c00700048080b0e21070007000486a040e0e060007001b06a04058382a007000857e0405838380d700048080b070717c007000484a040882c1c007000480e045582c1a007000117a0b070345c007000113203058381a00700048080b0e0050600700048380d1c0c04c0070004808bc0707036007001b0160e0a8344c00700010160e0a8e45c007000484a360583838007
  | 7, 0, 5 => 0x480e36058707400700048080b07070c600700048080b0a83506007001b0080b07070966a700048080b178cc70007001b0080b070701ac170004812040883470007000486a040182c1c0070901c6c0b188701a00800000080305838020060004808af070705eae70008424070202c38137003002404058703000700084080b07070022e700048081105838f0007001b0080b3b8701a6a7
  | 7, 0, 6 => 0x842404058382633700048081c178e060007001b0080b070545e007000115603058381a007000480e040882c7400700084080b070541a2e700094080b070705c00700048160e0e2104c00700048080b0e0358a00700010160e2c8e45c0070004816c40e0344c0070030c0803058381a00700010060b070707200700048220b0712c4c00700084240416038380d700308160e0e0345c007
  | 7, 0, 7 => 0x2c1c1c258985c007000490404058707000700048160e0e2204c00700048080e0e32060007000842404070702630700084243f0202c1c1c70001d8e0b0e0345c00700048080b4b83866007002600831071c81a007000480803058385e007000842404058703000700048160e178cc4c007000480e8c058701a00700318080b070701a0070008424a105838380d700084240405839460d7
  | 7, 0, 8 => 0x1b00e04058701a6a7002fc080b073341a007000499804058383800700084080b071641a2e700048080b0707196007000480875058381a00700084080305838380d7000fc080b070541a00700010060b0707086007001b0082c070701a6a70001c080b0e0e85c007000486a0414838380070004994040583838007000481c1c178c04c007000480805188381a00700324d80405838380d7
  | 7, 0, 9 => 0x84240b0e0347026700084080b188382a0d70001022030583470007002fc080b070541a0070004808110583900007000481204088385e007000480811058bc30007000490404058883800700048080b073401a007000842404070701a307001b0080b0728c1a6a700048080e3283460007000119e11058381a00700010160e06a545c00700000080305838a200600338080b070701a007
  | 7, 0, 10 => 0x48082c070541a007000480e0405871a600700048080b07071a4007000115e0e0e0345cae7000480e0405871a200700048080b07070b800700049040405838dc007000d4540405838380070008424350202c38387001b0080b07034666a7000487a04058386600700048080b071649600700048080b070bd6c007000480829070705e007000480e04058542600700010160e0a8045c007
  | 7, 0, 11 => 0x486a0405839aa007000480e040882c5e00700048086d0583838007001b0080e0e034606a7000487a0407070600070001022d8058381a00700010160e0e2005c0070035c0803058381a0070008424040583838d6700010161c178605c00700010160d198e05c00700044060b070344c007000480e36058705e00700048160e6a8344c00700048080b070cc80007000480e0405871a8007
  | 7, 0, 12 => 0x48080b0734c66007000480e04058703c007000a8080b070705e007000842404058705e38700048080b6e0701a60700010380d1c0c05c0070004808db058381a00700049b404058383800700010160e2c8045c00700048080e0e0c08000700010060b070700200700048220e068c04c007000d408110182c1c0070008424040703460b6700048080b073641a00700049420b070541a007
  | 7, 0, 13 => 0x480811070bc3600700048160e0e06c4c007000480e36058701a60700010060b070345c0070008424045582c1c0d700049be0405838380070002c1c0d198985c00700048d6040583838007000481236088381a00700048080e0a84c6000700048160e0e3784c00700048080b073506600700049ba0405838380070004808110583908007000487e04058382a007000486a040883860007
  | 7, 0, 14 => 0x1b02404058703000700010220b0712c5c00700084240405a5c1c1c700048080b0738c5e007000490404058385000700048080b07071c400700084240b070705e26700038380d180985c007000480e04059641a007000102203058385e0070001c080b0e0bc5c00700048080b073545e007000480e36058a01a007000d4080b070cc5c00700384080b070701a00700048080e0e035c0ae7
  | 7, 0, 15 => 0x480e360882c1a00700048900b0e03470007000481615068e04c00700048080b07071ce007001b0080b07070726a7000842404058383843700084240405838ca0d700048080b07071cc007000842404058383832700048080b07071ca00700048080b07071c800700048160e0e13c4c00700010160e0e2105c007000d4080e0e0c05c007000480811070bc600070001016c40e0345c007
  | 7, 1, 0 => 0x486a047602c1c0070008424070202c384f7000480e040592c66007003ac080b07070b800700010060b07070a200700260620e0e0344c0070004904040882c1c007000486a04058547000700048080b070705eea70004808e8058046600700048220b070e44c00700010160e178cc5c007000480e04058709c007000480ee9058701a0070004808e805870c2007000240811070345c007
  | 7, 1, 1 => 0x2c1c1c1c8985c007000480805058389600700048080b0713866007000480e040e12c600070001c6c0b0e0345c007003b8080b070701a007000002404058606600600048080e2c83460007002606a041883838007000101c1c178c05c0070008424040882c1a38700048080b070715800700010160e06ad85c00700048080b073b41a00700048080b0e0e90600700010160e0e2205c007
  | 7, 1, 2 => 0x48080e0e1386000700048080b780701a0070004808bd058381a007003bc080b070541a0070008424040583838407000842411058381a26700048220b0710c4c0070000024040e06060006000842404058389e337000484004058386600700208080b070705c0070001c0811058345c00700048080b0a8bc7000700084243d0202c1c1c7001b0080b07070646a7000480e040587078007
  | 7, 1, 3 => 0x48080b0712cfa007000842404070709e307000484004070706000700048080e258cc6000700049e8040583838007000842404058382a13700011e603058381a0070000008030583470006000002404058703c00600084243502044160e700048080b07071e400700084080b0e034702e7002600831070705e007000481204028381a00700048080b07071e2007000d80803058381a007
  | 7, 1, 4 => 0x48080e0e0f06000700048080b073d41a00700010160e718345c00700048080b0716472007000480e0405870a800700084160e0e0344c2e70008424040583838d470008424040583838d3700010160e6a8345c00700048080b4b8382a00700010060b6e0381a00700048080e390346000700010060b070340094700048900b070705e00700048080b070f06600700048160e0a8bc4c007
  | 7, 1, 5 => 0x10160e0e3785c0070004816770e0344c00700048080b7c8705e007000006a040182c1c00600048080b070350a00700048080b07071f000700048080b07070f000700048080b07071ee00700010160e0e2785c007000480e040282c1a00700011180b0707072007000846a0405838382e70008424040882c1c2f700010220e068c05c00700000060b070344c006003d80803058381a007
  | 7, 1, 6 => 0x10060b07034006a7000480e0405834fa007000480e04068cc6000700048080b0715066007000480e040587152007003f02404058703000700010160e0e06c5c00700048220b070044c00700048080b0e0bd06007090246c0b070707200800011f603058381a00700048080b0704d2a007003e86a040583838007000480ec7058701a00700010060b0703400a67001b0080b07070026a7
  | 7, 1, 7 => 0x10160e0e13c5c00700048080b0705480007000489011058381a0070008424070202c384b700049fa04058383800700048080b070352a00700048080e0e15060007000000803058385e006001b0080b070541a6a7000487a04058382a007000100a03058381a007000480e041d8701a0070008424047402c3801700084240405838b20d700048080e3c8346000700084080b070705e2e7
  | 7, 1, 8 => 0x8424040583896337000487e04058707000700048580e0e0344c00700084240405838384e7002fc6a04058383800700010220b070e45c00700048080b07072000070000042120202c38186000480e047f82c1a0070002c1c1c008985c007000000805188381a00600048080b07071fc007000101615068e05c007000480c0405838380070004808050703460007002fc160e0e0344c007
  | 7, 1, 9 => 0x48080b070710000700048160e098cc4c007000486c041483838007000486a04160383800700084240405838e40d7000481004058705e00700120160e0e0345c0070002c1c15068985c007000486c0b0e0350600700048080e069f460007000119e0b070701a00700048080b07055a800700048080b07072020070008424200202c1c1c700048080b07055a6007001b0080b0705426007
  | 7, 1, 10 => 0x48080b071640200700084240405838383c7000486aa105838380070004808af05870300070004a06040583838007002fc080b070705e0070008424040707096307000101659068e05c00700048080e0e2d460007000d4080b070545c00700048080b8103466007000480e04058e46600700010060b0e0347000700048081105835060070004808030583826007000480e0405870c6007
  | 7, 1, 11 => 0x11b00b070701a0070002c1c59068985c00700048080b0718c660070000c160e0e0344c00700048082c070705e007000480803058381a007000240803058381a0070004808050583872007000480e040e0e4600071b0101631070541a0080041442120202c3801700000082c070541a006000481c1c098c04c007000840811058381a2e700010220b0710c5c007000480904058381a007
  | 7, 1, 12 => 0x8424070202c1a33700084250a0202c1c1c700048080b0707212007000d4080b071645c00700049420b070705e00700048080b0728c5e007000d4080305838380070004812040883826007000480e040587210007090246c0b070700200800048080b8383838007000a86c0405838380070004808e8058540200700010160e0a8bc5c00700010161c06a0c5c00700048080b070720c007
  | 7, 1, 13 => 0x48080b070721a007000002404058543000600084240405838385470002c620e0a8344c00700048080b07071080070901c6c0b860701a00800048080b070e4fa00700048080b0e1703000700048080e1c8cc6000700084240405838f20d7000498604058703000700048080e0e18c600070004a16040583838007000007e04058382a006000480e04058549600700010060b0729c1a007
  | 7, 1, 14 => 0x10220b070045c007000842404058382a4f7000484004058382a00700010160e0e036206a700010160e2c8bc5c00700010160e0e43c5c00700010060b070705e007000121c11058381a007000480e36058702600700048080b07420660070001016770e0345c007000d4080b188382a0070008424040282c1c0d700048080b070549c007090246c0b070541a008000842407020701a307
  | 7, 1, 15 => 0x48080b070722a00700048080e0a92c60007000842404058381a7d7000842404070346630700048080b070342e00700048080b0e03628007000480e0405870b80070044c080b070701a007000481c0d182d84c007000480912058381aa6700048080b0707222007000492404058383800700048080e0e0bc60007002600803058381a007000480e040882c260070004808af0707036007
  | 7, 2, 0 => 0x3ac0803058381a007000102203058382600700048080b07072320070001c080b0e04c5c00700049560b070344c007000480e0405804660070004a3004860701a007000480e0405870c2007000122e03058381a007000486a04070c16c00700048080b0705478007001b0080b071c81a00700048161c178e04c00700458080b070541a007000101631070545e0070026024040883826007
  | 7, 2, 1 => 0x4808050583802007000480e040e00460007000487e040882c1c00700048080e1403460007000480e0b0e0363a007000486c0b070701b1c700084240405c08380d70008424070202c3839700048080b070363600700048080b0717066007000486a045582c1c007000002404028382600600084240405838391a700084240b07070262670004808110583934007000a8080b070701a007
  | 7, 2, 2 => 0x284160e0e0345c00700048160e0e0c84c00700010160e518345c007000480e040e34c6000700010160e098cc5c007000102203058381a00700048080e0e17060007003840e04058701a00700048080b0718466007004800803058381a0070004a3004058700200700048080e178c16c00700048080b070363e0070004808050583a3c00700010580e0e0345c0070035c7e040583838007
  | 7, 2, 3 => 0xfc080b070705c00700048080b07004fa0070001c080b0e2105c00700048080e008cc60007001b0080b071e41a00700048080e0e1846000700084240405838723370004814040583838007000480e040a834600070004808ab058385e0070008424040583838637004840803058381a00700049040414838380070011c080b070541a00700048080b07054a800700048160e0e10c4c007
  | 7, 2, 4 => 0x48080b070364c00700048080b074941a00700300080b07070b800700490080b070701a007000486a040882c7000700048080e698cc6000700048080b0e0605c0070008424040707072307001b00805058381a007000480e821b02c3800700048080b0e0e08000700048220b068e04c0070004a4604058383800700048080b0707244007000101c1c098c05c007001b0080b0e034706a7
  | 7, 2, 5 => 0x2c380d1c0985c007003b80e04058701a007001b06a0405838386a7000842404058382a4b7001b0080b07070c66a7001b0080b070701b2770004854040583838007002085404058383800700084240405838390870001c0803058381a007000481204088393c00700010160e420cc5c00700084240405838382f7001b0160e0e0344c6a700048080b071945e007000101c1c068c05c007
  | 7, 2, 6 => 0x48160e0e3504c00700048160e0e34c4c0070001dde04058541a00700048080b948701a007001b0900b070541a00700048080e0e3986000700048080b810541a007000480e040585472007000d4080b0e0e05c007000480811058bc7000700048080b0e3f90600700048900b070702600700048160e0a84c4c007000101c1c420c05c00700010220b070342e00700048080b940701a007
  | 7, 2, 7 => 0x48080b0712d2a00700010161c178e05c00700084240405838385c700048092c070705e00700048080b07054c600700048080b070725600700048220b070bc4c007090d808e8058700200800048080b0707254007000101c0d182d85c00700049e8a105838380070008424040882c1c137001b0080b070705e6a70008424070202c3801700084240405838500d700048080b7c87100007
  | 7, 2, 8 => 0x48080b7c8701a00700048092f058381a007000482234058381a007000481204070352a00700048080e0a8e460007000486c04058703000700048080b9703838007000842404058380233700084240405838386170008424040882c1c0d70008424070202c2a0d700011560b070345c00700048080b0e04d060070004a5a0b070701a00700048080b2c834700070004904040583838ea7
  | 7, 2, 9 => 0x10160e0e0c85c00700048080b070705a007000484a040583866007000486a0405838b200700048080b070726400700048080b07056100070008424040707002307000101697070705c00700049d00b0e0044c00700048080b070726200700048160e2c8344c0070002c1c1c178985c007000480811058386e0070008424040583a600d7000000803058382600600084080b07070262e7
  | 7, 2, 10 => 0x480e04058352a007001b0080b070549600700048160e0e1384c007000480811058387c007001b00811058381a6a7000487a040882c1c00700000240b0e0604c00600048080b074d01a007000000803058381a00600084240407071a630700048080b070366600700084080b070701a2e7001b0080b3b8541a0070004942af070701a00700010160e0e10c5c00700010160e328345c007
  | 7, 2, 11 => 0x480e04058540200700048080b071645e00700048080b070721e007000480803058389600700084240b070709e26700010220b068e05c00700048160e258cc4c0070004808af070701b1c7000480e0405871fc00700048080b070366a00700084080b07071082e70004808110583880007003e8080b070701a00700048080b0e06100007000842404070541a307000484a040707060007
  | 7, 2, 12 => 0x48080b070726e00700010160e0e1005c00700044160e068985c007000480e040e0e86000700010060b070352a00700048160e0e0f04c007000480e04578701aae7000481204018381a00700048080b0e060006a70008424040583838aa7000f4080b070705c00700048080b07054b8007000481c1c258c04c007004d8080b070701a007000fc080b07070006a7000480e04058e866007
  | 7, 2, 13 => 0x1b00e04058541a007090d80805058381a008000481204088389600700010160e0a84c5c007001b0082c070541a007000d40811058385c00700048080e068c12a00700084240405838387370004808110703494007001b0080b07070b800700048080b07054c2007000121c0b070701a0070004a3004058707400700048080b074e41a007000480e0405871000070001017380e0345c007
  | 7, 2, 14 => 0x48080e0ab4c6000700048160e0e1504c0070008424049e82c1c0d700010160e0e036793b700048080b0720066007000480e040182c1a00700048080b178606600700010160e0a8367400700010160e0e3505c00700010160e0e34c5c00700048080e0a804600070004808af0703466ae700048080b071c85e007000842404058382a397000480805058347000700000080b070342e006
  | 7, 2, 15 => 0x480e04058710800700010160e0aa105c007000480e040882c96007000480e0405870f400700010160e2c84c5c0070000024071282c3800600048080e0e2006000700048080b069f47000700048080b070713400700048081c178606000700048080d198e060007000480a0b070344c00700010060b070702600700048080b074f85e007000480e36058709600700010220b070bc5c007
  | 7, 3, 0 => 0x48de040583838007000480e04058bc660070004904040587030007000480811058389c00700505de04058701a007000481204058703000700048080ba00703000700048080b070e52a007002a00803058381a0070000024040882c30006001b0080e0a834600070035dde04058701a0070008424250202c1c1c700010160e0e0367e00700048080b0e0bc3c007000486a040282c1c007
  | 7, 3, 1 => 0x48080b0721066007000486a04070cc600070001c080b0e12c5c0070008424040882c1c4f70004840040882c1c007000494404058701a00700010160e0a83678007000480803070346000700048e004058383800700048160e069f44c007000002404148383800600048080b071e45e00700011d00b0e0045c00700010160e2c8345c007000481c0d198c04c0070004840360583838007
  | 7, 3, 2 => 0x48080e0e21060007000240811018381a00700010160e0e1385c007005182404a2838380d700048080b0e0be8800700010160ea18345c00700000080b0e0605c0060008424070202c383a700010160e2ca105c00700048160e0e03684007000480805058385e00700084240b070709626700048080b5387030007000480e040e0bc60007000486a0405838fa0070001022030583896007
  | 7, 3, 3 => 0x54040583838006000486a0405c0838007000101669070541a00700084080b070709e2e700080080b070705c00700010160e258cc5c00700010060ba48381a007002607e040583838007000842404058381a95700048080b075203800700048080b0710d2a00700048080b0751c1a00700048080b0e18c7000700048080b0e004006070004817020e0344c0070004808110583878007
  | 7, 3, 4 => 0x10160e0e0342e00700048160e1c8cc4c007000002404088383600600048160e0e18c4c007000101c1c258c05c00700010060b070342e00700048094a070701a007000480e36058346600700010160e0e08c5c007000842404058382a0170026024040587030007001b0080b070547200700048080b070dd2a00700010160e390345c00700048080b070bcfa00700048080e178cc60007
  | 7, 3, 5 => 0x481c1c1c8c04c0070008424040583838807000484a04058382a007000842404058705e187000842404058346638700048081105838a800700048080b070729800700048080b810705e007000480e360e03460007003ac7e04058383800700010160e0e52c5c0070001c08110182c1a007000480e0405b541a0070004904040583866007000480803058387200700010160e0e0f05c007
  | 7, 3, 6 => 0x480e04058703600700084240b070346626700010160e3c8345c007000481204088387200700048080b070052a00700048160e0e4204c0070001c080b068cc5c0070008424040e0347030700084d804058382a0d700048900b3b8701a007001b0080b070546400700048080b0707190007000840803058381a0070004808112b0381a0070004904040707060007000480e040883460007
  | 7, 3, 7 => 0x100a0b070345c0070008424070202c382f70001c081c068c05c0070008424350202c1c33700084240405838380d700010160e0e27c5c00700048080ba70701a007000480e0405c941a007000480e040585474007000480811058703000700048080b070729a00700010160e0e1505c0070008424040182c1c0d7000480803058388600700048900b070709600700048160e0a92c4c007
  | 7, 3, 8 => 0x480e360587072007000842435020383830700084240405b10380d7001b0080b07070266a700084250b0202c1c1c700048080b070706e0070008424040882c1c4b700048080b070729e00700048080e7183460007002c80811058381a00700048080b0e1707000700084240e0e0346026700048080b070703e007000d47e04058382a007000102203070346000700048080b071b85e007
  | 7, 3, 9 => 0x10160e069f45c007000842404058385e3370004808e85787002007001b0080b070701b537000101c0d198c05c007000842409020441c0d700048120408838860070004aa4040583838007000480e040882c7200700048080b07072a200700048220b0704c4c00700010220b070357600700048080b075401a00700048080b0706c66007000122403058381a0070008424040583838847
  | 7, 3, 10 => 0x48160e0e1844c007000480956058381a007000842404058381ab6700084080b07070962e7000842404058383888700048080b07036aa0070004808af070541aae7001b0080b070540200700048080b070707c007001b0080b070701a6a70004aa804058701a60700048902c070701a00700048160e0e1704c0070004812200583838007002600e04188701a00700048080b0e12d06007
  | 7, 3, 11 => 0x48080b07072b0007000862c04058382a0d7000102203058387200700260083107034660070001017020e0345c0070001c080b0e0e45c0070008424071b02c380d700048080b07072ae00700048081105838c60070002c1c1c098985c007000480803058380200700048160e008cc4c00700048080b0705500007000000803058389600600048080b0a8bc30007000842404070705e307
  | 7, 3, 12 => 0x10160e1c8cc5c00700010160e0e18c5c007000481c1c698c04c00700048080b07072b4007003180811058381a00700010161c420e05c0070008424820202c1c1c7000481c1c008c04c00700084240702044160d7000480e040882c86007000001204018381a006000480815068e06000700048080b07036b200700084240b0707072267000480811070703600700048080b070a05e007
  | 7, 3, 13 => 0x486a0407054600070008408110182c1c0d7000102203058388600700048080b070703c007000490204058701a007000840e04058701a2e700084240405839aa0d700048080b07164260070002c1c1c420985c007001b00803058381a00700048900e0e03460007000481c15068c04c007000481204088380200700048080b070709c6a7000480811058385e007000480e04058545e007
  | 7, 3, 14 => 0x480e36058700200700048160e0e2a84c00700084240405838389e700048080305838a200700048080b068cd06007000842404088381a30700010162c070541a007000486c0b070701a60700048080b07072ba00700084240405839c60d7005707e04058383800700048081105838cc007000000e040182c1a006000101c1c1c8c05c00700010620e0e036b600700048080b0705508007
  | 7, 3, 15 => 0x24080202c3800600086480405838380d700084240405838381b700048160e0e036be0070001e6c04058701a00700048080e0a8bc6000700048081c068c10600700048080e0e036bc00700010160e0a92c5c007000480e040882c0200700084080b07034662e70008424040583838de700010160e0e4205c00700048080b071641a00700048080b0e0e80060700010160e0e0bc5c007
  | 7, 4, 0 => 0x1c080b0e0045c00700010160e140345c007002fc0e04058701a0070004808113682c1c00700048081105838c2007000490404058382a007000000803070346000600048900b070707200700048160e0a8e44c00700048080b0750c1a00700084080e0e034602e7000480e36058541a00700010160e0e5805c007000480805578381a00700048080b071650800700048081105838b8007
  | 7, 4, 1 => 0x48082c0728c1a007000240803070701a00700010060b0758c1a007000480962058381a0070004ac2040583838007000480e04160701a00700085300418838380d700048080b070711400700010160e0e1705c0070008424040882c1c39700010160e2c92c5c00700084240b070700226700010060b0707096007000842404058541a387000102203058380200700010220b0704c5c007
  | 7, 4, 2 => 0x48080b07072ca007000480ea1058701a00700048080b0e0e50600700084244805838380d700084240b070541a267000480e040584c6600700048080b070705f647004142404058700200700048900b070706400700010160e008cc5c00700048080b070729600700010160e0e1845c00700010220b070345c007002fc080b07034660070001c080b0a8345c00700010160e0a83620007
  | 7, 4, 3 => 0x240831070541a00700048080b07072d80070000024040e1046000600048080b07072d600700048080b0e0343c00700374080b070705c00700010220b072105c00700084080b07070722e70008424350202c1c15700048080b07072d40070004808af810701a0070008424040583839697002c8080b070352a00700048080b07036d000700012ce0e0e036740070008424040583839667
  | 7, 4, 4 => 0x101c1c698c05c0070001c0803058701a00700048080b070543600700049420b0703466007003f00803058381a007005ba2c0405838380d700010160eb68345c0070008424040882c1c437000480805058382600700048080b068e12a007000000803058387200600048e2040882c1c007001b0080b0738c1a007000480e040e04c6000700048082c0703466007000101c1c008c05c007
  | 7, 4, 5 => 0x48ba0b070705e00700010220305838a20070004808bc05870300070001c080b2c8345c0070004840047402c38007
  | 8, 0, 0 => 0x480e0405d8c380d00400000120202c1c0d3e801c0000090101c0d198c000e0010848080b0707002008000486c0405838381300400024070202c1c1c17802000eb09010220b07034010004c010160e0e0345c00800048080b070701a00b24001f8120202c1c1c25802000120202c1c590e03401000095500e04058701a0080000024040282c1c0d003800240405838380d9e002000000901c081c068c000e00090122e11058381a008
  | 8, 0, 1 => 0x5c0240405838380d004002b8121a810160e0e002000fc0901c080b0e0340100000048080b810701a0070000024070202c3839003800001205838381313001c009809010160e0e2a80100010848080b070541a0080004808f305838380d004000d8120202c1c1c1c802000eb0202c1c1c068b80100000084240405838384b700010160e0e034602e004000240405838380db7802000120202cd20e0e03401000900480811058381a008
  | 8, 0, 2 => 0x48080b070701a00534000240405838380db9002000120202c1c1c09800d500000048080b070e46600700084d8120202c1c1c06c000240405838380d400020000009010160e0e18c00e0036048080b0707064008000480e040882c1c0d00400024045782c1c1c25802000127b010160e0e03401000090101d630e03460008000480e3605838380d004002e2120202c1c1c06802000120202c1c1c06c740100002044160e0e0345c008
  | 8, 0, 3 => 0x240405838390800380024350202c1c0d198020000009010160e0e0bc00e00090d40973058383800800049860405838384b0040000e0405838380d1700200012410d8080b070700100009010160e0e034006a800048080b070701b7400400024351f810160e0e002000fc090101c1c068c001000095cc160e0e0344c008000002404070707230003800240405838380d0054e00000108480e04058701ae000902408af070701a008
  | 8, 0, 4 => 0x24040882c1c13003800001203810161c00801c00120202c1c2f068cc0100009012e60b070705e008001b024040583838010040020a120202c1c1c068020000010848080e0e03460e0009010160eba8701a00800048080b07071080d004000243502038380d1800200012038115e0b0e03401000090115e0e0e03400ae8000002404058382a4b003800002109010160e068cdc0012023a016dc0e034010000901c080b0e0bc1a008
  | 8, 0, 5 => 0x240405838023300380024040583a801c068020000009010160e0e18400e00000480811058381a00700048080b0729c3813004000001203810161506801c0012022bc1c1c068c00100010848080b0758c380d800000240405838385c003800d8120202c1c15068020001202038382f068c0010001084a2c0405838380d8003f0240405838383900400024090202c1c1c0980200012022bc160e068cc0100054048080b0e03470008
  | 8, 0, 6 => 0x486a0405a5c1c1c00400000120203838d318001c0012618101c1c068c0010004c048080b070702600800000080b070701a2e00380042fc09010160e0e0360001203810161c06800c100000048080e0e00460007005b8240405838380d004000002109010160e0e0e5c0012022f0160e0e0bc01000092e4080b070701a008005dc42120202c1c1c06c000000405838381317001c00120202c1c1c06dd80100009208080b070701a008
  | 8, 0, 7 => 0x842404058701a38004000240405838380d41802000120202e920e5383401000025cc160e0e0345c00800048080b070701b7900400130120202c1c1c06802000121a81017490707001000090115e0b07070720080008424350202c1c1c06c000240405838384b17002000000202c1c1c420b800e000902e920e0e0344c008005e042120202c1c1c06c0000012020382a0d18001c00a809010160e0e0bc0100009010220b070352a008
  | 8, 0, 8 => 0x2404058382a3900380024350202c1c1c20002000c009010160e0e0bc010001084808af05838380d800048080b070701a00be4000421205838380d130020001261810160e0e0e40100009010220b070702600800048080ba4838382f004001f8120202c1c1c00802001410901c080b0e0340100010848080b070705e0d80004af60405838380d004001ae1203810161c06802000120245c160e0e03401000095e86a040583838008
  | 8, 0, 9 => 0x48080b070701b7f004000421261810160e0e0360001204810620e0e034010006b848080e0e0346000800048080bbf038380d00400024090202c1c1c4f002000120202c1c1c06801d5000000842404058383801700480240405838380d00400024040880c160e06802000a809010220b07034010006b848080b0703466008000480e04058701a2e004000240405838380d8800200021090d4080b0707001000be848080b070701a008
  | 8, 0, 10 => 0x604240405838380d004000001205838384b13001c018009010160e0e0340100009010160e0a8bc1a008000480e04058c4380d00400024045782c1c1c00802000120204417490703401000090101c1c068c05c0080000042120202c1c1506b800001212810160e0e001c00a80202c1c1c068b801000a3048080b070701a008000486a04058382a0d00400024360202c1c1c25802000120202c1c0d198b80100010848080b070705e008
  | 8, 0, 11 => 0x48080b07070722e00400024070202db81c06802000120202c1c1c25800d500000048080b070540200700048080b070701a0060c000421202044160e06802000a809010160e0e1cc01000090101631070346600800049860405838380100400000120202c1c0d4a801c006c09010161c068e0010000202e920e0e0345c00800260240418838380d004000240405a1c1c1c0680200012022bc160e0a83401000000480e040587074007
  | 8, 0, 12 => 0xd804058382a0d003802b8120202c1c1c06802000120202db80e068cc01000090d8080e0e0346000800084080b070701a2e004000240405838380dc10020001202038380d185bc0100000048080b0707100007000002404058705e1800380000120202c1a331c001c001203811d00b0e0340100010b5c240405838380d8001b024350202c1c1c0040000012022bc1c1c06ab9c00121b010160e068cc0100036048160e0e0344c008
  | 8, 0, 13 => 0x10160e0e0345c009dc0000012070701a3013001c00000901c080b0e0bc00e00000486a040583866007000480e04058701a0035400000120200c160e06801c0012023701c1c068c00100036048080b070705e00800000240b07034662600380024047402c1c0d19802000120202c1d840e0340100010848080b070701a2e80060c240405838380d00400192120202c1c1c068020000009010380d1c0c000e00090122411058381a008
  | 8, 0, 14 => 0x2fc240405838380d0040002404070701a30001aa000120202c1c1c06a54010000902c1d630e0344c00800048080b0729c384b00400000120202c1c2f19801c00121b010160e0e0e40100009614080b070701a008000002409020441c0d0038002404058381a33001aa000121f810160e0e0340100000048080b070710800700000243502038383000380024090202c1c1c258020000009010220b0712c00e0009010160e0e03494008
  | 8, 0, 15 => 0x4b0c350202c1c1c00400042121b010160e0e036000fc0902c1c1c0689801000000490404058383800700000240702044160d003800001205838383913001c00d736010160e0e03401000000480e36058701a007001b024040882c1c0d004000001202038382f18001c00120202c1c1c008b80100010848080b18838380d8000486a040583ac61c004000000405838384b17001c00d709010160e0a834010007e048080b0e03470008
  | 8, 1, 0 => 0x48080b07070720035400000070202c380d17001c000009010160e6a83400e00c4048080b070701a00800048080b070730e0d00400024070202d4e1c06802000210901016dc070701b00036010160e0e0345c008002a02404058383813004000240405838380d00472000fc090d4080b0707001000000842404058701a3870004808bc05838380d00400024040583ac61c17802000120202c1c15068b8010004c048080b0707096008
  | 8, 1, 1 => 0x26024070202c380d004000096705838380d17002000120202f120e0e0340100009024080e0e034600080000042121a810160e0e380024045782c380d1c0020000009010220e068c000e007e048080b070705e00800048080b071641a2e00400024040182c1c1c068020000010848160e0e0344ce001084808e805838380d8000480e04058701a0057400000040880c160e06801c017110848080b070701b00009024080b0703466008
  | 8, 1, 2 => 0x42120202c1c1c17b8000004070701a3017001c001204810220e0e0340100009010220b0758c1a008000495e0b070701a2600400042120202c1c1c069aa000121a810160e0e0bc01000090101ca70e0346000800000240405838381b0038002404058381a33002ba000120202c620e0a83401000090d8080b0707002008000480e04058701a83004000240b070705e0d13002000000202c1c0d198b800e0009010220b0707096008
  | 8, 1, 3 => 0x842404058383813004001301202038380d180020010510848080b070701b000000480811058387200700000240b07070022600380000120202c2a0d1c001c0021090101745070701b00060048080b070701a008003ac24070202c380d00400024042b02c1c1c06802000121b010160e0a834010000901c080b0e034600080004b140405838380d00400130120202c1c0d198020001261810161c068e001000090d408af0583838008
  | 8, 1, 4 => 0x48080b070701a4000400024c30202c1ca706802000120202c1ca70e0e40100000048160e0a8344c0070004808e8058382a0d004001d6120202c1c0d19802000120202c1c0d198c001000090115e0b070705e00800049de0405838380d004000240702044161c06802000d709010160e3c834010007e0480811058381a00800001300418838380d003800240405b701c1506802000040583ac61c068b80100009024080b0707072008
  | 8, 1, 5 => 0x2a0240405839c60d00400008110182c1c1c068020002109024080b070701b00009010160e6a8701a00800000421202044160e06b800001202044160e21801c00fc0202c1c1c068b801000090101c1c068c0017c8000486a040882c1c0d004001d61202038380d180020001250810160e0e0340100000010160e0e0e45c00700048080b07070020035400000121a810160e0a801c002109010160e0e0340100009010160e0e036b6008
  | 8, 1, 6 => 0x420405838380d17380024048902c1c1c06802000120202c1c1c068027700036010160e0e034006a8000d4080b070701a2e00400024040882c1c2f068020002109010160e538701b00000048080b070545e007000002404058701a83003802dc2109010160e0e0360018b09010160e0e034010004c048080b0707072008000480811070701a300040002404058382a0d001aa000120202c1c1c17970010000930c080b070705e008
  | 8, 1, 7 => 0x48081105838383900400025180202c1c1c06802000d7090d4080b0707001000022bc160e0e0345c008000481204058383801004000240702038380d180020000009010220b0700400e0009010161c068e05c0080008530120202c1c1c06c001ae1205838380d130020000405838382f068b80100036048080b070701a6a8000480e04058381a3300400000000200c160e068018002109010160e0e0355d0000901022af058381a008
  | 8, 1, 8 => 0x1b0240405838380d004001ae120202c1c1c17802000121a810160e0e0b801000000480e04058702600700000080b07070022e003800080bc6038380d170020002175848080b070701b00075848080b071941a008000481204058382a0d00400000bf0202c1c1c06801c002109010160e0e034610000902c1c1c068985c00800048080b0729c3801004000d8120202c1c1c098020001203810170c0e034010000930c0811058381a008
  | 8, 1, 9 => 0x24040707026300038028c2109010160e0e03600000090fc080b0707000e0009011180b070701a00800048080b070705e2e00400000125082c1c1c06801c000009010160e098cc00e0009010160e0a83400ae80026024040583838010040000004058382a0d17001c002109010220b070701b00009010220b0707086008090d8080b18838380d004800240405838380d700020000009010580e0e03400e0061810160e0e0345c008
  | 8, 1, 10 => 0x4aa80405838380d004001ae1202044160e0680200000090101c1c068c000e00108480e0405838380d800260d80405838380d00400024350202c620e0e002000000202c1c59068b800e0000010060b070701a0070004b0a070202c380d0040002407025cc161c068020002109010160e0e13c0100063810160e0e0345c008000481631070701a2600400130120202c1c1506802000121b010161c068e00100009012ce0b070701a008
  | 8, 1, 11 => 0x3f0240405838381300400024350202db80e0e002000d70202c1c1c068b80100009010220b070345c0080004816dc070701a2600400000121a810161c1c001c00128b010160e0e03401000090101631070705e00800000240b0e03470260038002404b982c1c0d19802000000202c620e0a83400e0009010220b0707002008003ac2404058382a0d0040002404058382a0d18002000a809010160e0e12c010121b011d00b070701a009
  | 8, 1, 12 => 0x48160e0e0344c00354000002109010160e0e04dc001223810160e0e034010000901016dc070705e0080000024045582c1c0d00380130120202c1c72068020018d09010160e0e0340100000048080b0e0bc7000700010160e0e0345d3a00400025860202c1c1c06802000121a811d00b070700100009010161c068e0006a8005dc240405838380d00400024360202c1c1c1780200000090101c0d182d800e00093a0160e0e0344c008
  | 8, 1, 13 => 0x10160e0e036782e00400042120202c1c1c258020000010848080b070701ae0054048080b070346600800048080b070705e800040002404058383863068020017809010160e0e03401000090131c0b070701a008000486c0405838500d00400024350202c1c1c001aa000000901016970707000e000901c080b070541a00800048080b07070c600354000001205838382f13001c0012023a0160e0e0bc0100009010160e0e03401278
  | 8, 1, 14 => 0x1b0244805838380d00400024040882db80e068020002109012e60b070701b00009024080b0e034700080004af4070202c380d004000240479844160e068020000009010220b068e000e000202c620e0e0345c00800049d20405838380d004000240405838382f001aa000121b010220b0703401000090115e0b0707026008002a02404070701a3000400024070202e921c06802000fc09010160e0e220010000202c1c590e0345c008
  | 8, 1, 15 => 0x243502044160e003800421203810161c0680200012025241c1c068c00100000010161c068e05c0070004808af05b10380d00400024c30202c1c1c098020000009010160e0e10000e0000048220b070344c00700049ec040882c1c0d004000240405a9c380d1c002000360202c1c1c068b801000c7848080b070701a00800000d80405838380d35380000121e810160e0e001c001203bbc080b0e03401000090115e0b070701a008
  | 8, 2, 0 => 0x486a04058394e1c00400130120202c380d1c00200012022ac160e0e034010000002c1c1c068985c00700011d00b070701a2e00400000120202c1c1c6a001c00120202c1c1c069700100000048080b07071a600700048160e538701a2600400150120202c1c1c1c802000125c8d4080b070700100009010220b0703400a680001016dc070701a2e00400024821a810160e0e0020000009010160e0a84c00e0009010178c070701a008
  | 8, 2, 1 => 0x48080b0729c382f004000240405838380d001820002154048080b070701b00036048080b3b8701a00800260240b070701a26004000240405838380d0064200021090101c1c068c001000090d4080b0707000ae800049040405838382f00400024090202c1c1c17802000120202c1d400e0bc01000000d4080b070705c0070000024040882c1c2f00380042120202c1c0d198020001205838380d130015d00009010220b07034006a8
  | 8, 2, 2 => 0x120202c3818003000080b07071080d17002000128c01c080b0e0340100075848160e0e0344c008000480811058701a38004000240b070701a3013002000000901c080b0e12c00e0009010160e0e0bc00ae80000024047402c380100380000120202c1c5906801c00000202c1c1c178b800e0036048080b07070960080026024350202c1c1c0040002404b982c1c15068020001263810160e0e034010000202c1c1c068b8006a8
  | 8, 2, 3 => 0x48080b07070262e004000d812020b01c1c0680200012022bc160e0e3780100009044160e0e0344c0080000042120202c1c1c27b800001210010160e0e001c000009010160e258cc00e0009010160e0e0bc36008000842404058383839004000240902044160e0680200021090101749070701b00000048080b070709c007003ac24350202c1c1c00400024091b02c1c1c068020009809010160e0e0bc01000090d4080b0707060008
  | 8, 2, 4 => 0x2a02404058382a0d004000240405838380d17002000090202c1c1c068b80100000010220b070345c00700000240405838383c00380025910202c1c1c06802000eb09010160e0e0bc01000090d4080b0707000ea8001b0240405839460d00400024040882c1ca70680200000090101c1c258c000e0009010160e0e0bc60008001b024070202c380d004000243502044160e0e0020014109010160e0e0340100054048080b0707002008
  | 8, 2, 5 => 0x48080b07070a800700010160e0e0345c00574000d81202038380d1800200012023a15e0e0e03401000090101793070705e0080000024070202c1a3300380324120202c1c1c068020009809010220b070340100009010160e0e2105c00800010160e538701a2e004001506c0202c1c1c068020001202044160e0e0bc0100036048080b0703466008
  | 9, 0, 0 => 0x9010160e0e034600084c048080b070701a00809010160e0e03400ae800010160e0e0345c00709010160e538701a00809024080b070701a008000480811058381a00700048080b070705e00709010160e0e034006a8000486a04058383800700048160e0e0344c00709011d00b070701a0080901016dc070701a00800048080b0e03470007090d8080b070701a008090101631070701a008
  | 9, 0, 1 => 0x48080b070707200709010160eb18701a00800048080e0e0346000700048080b0703466007000480e04058701a00736048080b070701a00800048080b070709600710848080b070701a008090101749070701a00854048080b070701a00809012e60b070701a00800048080b070701a00700048080b07070260070901c080b070701a00809010220b070701a00875848080b070701a008
  | 9, 0, 2 => 0x9010160e0e0345c0086b848080b070701a00800048080b070541a0070930c080b070701a00800048080b0707002007090115e0b070701a00809010160e0e0bc1a00800084240405838380d7090d4080b070701a0087e048080b070701a008
  | 10, 0, 0 => 0x48080b070701a007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 85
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
  | 0, 0 => 0x3ffff003fc3ffffffff0f000003ffc0e700000000000000000000003ffffe3ffffc003ff0000003ffc0000003ffffffc000000000003ffffe3c0000000000000000003fffc003fffc003ff00000038000003983300320360afffffc00000000000000000000
  | 0, 1 => 0xfffffc003ffffe3c0000000000000003f03f003fc3fc03f03f0ff0f0e38e00e739b333332cb6aa000003ffc0000003ffffffc000000000003fffc003fffc003ff0000003ffc0e70003fffffff6a0000003ffffffc003fffffffff0000003ffc0003983fffffff60a
  | 0, 2 => 0xffffffffc00001c3ffffffffff0000000000e7000000000000000000000038f83e3c0000000000000000003ffffe3c00000000000000000000e7000333300036a0ff0003fffffffffc000000000000ff00003ffffe3fffffcf3ffc000003ffc0000003ffffffc000
  | 0, 3 => 0x38e00e7000333332cb6a00000038e0000398333332cb60aff0003ffc0e70000000000000000ff000038f83e3fc3c3cf38cc0000000000e7000333300036a0000000000000000000000000000000000000000003fffc0000000000038000003983300320360a
  | 0, 4 => 0x3f0000039c3fc03f03f0ffffffc003ffffffc0000003fff000003ffc0e70003fffffff6a00000000000e7383000000000000000000000e70003fffc003ff0000003f000003983fc03f0360a000003ffffffffffffffffffff000003ffc0003983fffffff60a
  | 0, 5 => 0xffffff8e00e739b333332cb6aa00fffc0000000003fffffffffffffffc003f18fffc000000095f000000003fffc00000000000000000000000e700000000000000ff0003ffc0e739b000000000000000000000e70003fffc0036a000ff000000000003c3c3cf0000
  | 0, 6 => 0xfff0ffffc0e739f333333cf6abffffffffc0000003ffffffc000f0f0e3ffc0e739b3fffffff6aa0000000000000003ffffcf0000ff00ffffc707c1c03c3c30c733f0f0e38e00e739b00000000000000000003fffc0000000000000ffffffffc0003ffc0003ffc00f
  | 0, 7 => 0xf00003ffc0e739b0000000000000ff000000e7383333330c36a8f00003ffc0e739b3ffffffc000fffffc0000e7000333300036a0000000003fffc003fffc003ff00000038e0000398333332cb60af000038e00e739b00000000000fffffc0fc0ffc03c03fc0fc0f0
  | 0, 8 => 0x3ffffffc00000000000000000000038f80003c3c00038c0000000003f003e0000000000000000000000e03830000000000000f0000000e7383333330c36a800ff000000e73833ffffcf36a8000003f000003fc33003f0360f0f0f1c003f18c64c0000000955
  | 0, 9 => 0x38e00e739b333332cb6aaffffff8e00e739b000000000000000038e000039800000000000ff0003ffc000398000000000000f0f1c71ff18c64cccccd34955fffffc0000003ffc000000000f00fffc003fffc0000003ffc00f000003ffc00000000000000000
  | 0, 10 => 0xfffc003f18c64fffffffffffff0000003fffc003fffc003ff00000038000003983300320360a0f000071ff18c64c0000000000000003ffc0003fc3fffffff60f000000003f003e03fc03c03f0c0000000000e738300000000000ffffffffc0003fffffffffffff
  | 0, 11 => 0xf0f0e38e00e739b333332cb6aa0000000038ff3e3c0000000000000003ffc000000333332c8000ff00038e00e739b00000000000000003ffc0003fc33333fff60f0000000000000003333000360000fffc0038f83e3fffffffffff0000038000003983fc03f03f0f
  | 0, 12 => 0xf0f0038e00e739b333330c36a8fffffc0000e7383333330c36a800f0000038f83e3f03030c3088ffffffffc0e739f3fffffffffffff0e38e00e739b333332cb6aa0000038e00e7383333332c8000ffffff8000003983300320360a00000000000000000000000000
  | 0, 13 => 0xf0f0e3ffc0e739b0000000000000ff000000e03833c3c3cf308800f0000000e73833ffffcf36a8fffffffffffffffc0000000000ffffffffc0e739b00000000000ff000000000000000000000000ff0000003fffc000000000000000fffffffffffffc0000000000
  | 0, 14 => 0x3f03f003fc00000000000fffffc003fffc67c00000009f500ff000000000003ffffcf000000f0038e00e7383333332cb6a8f000038e00e739b333332c80000000000038f83e3fc3c00038c000f003ffc0e73833fffffff6a8000003ffc00039800000000000
  | 0, 15 => 0x3f18c60c0000000000000000003ffffe3c0000000000ff0003ffc707c1c0000000000000f0000038f83e3fc3c3cf3088f0f0e00000e738300000000000ffffff8e0000398333332cb60a0000000038f83e3fc003c0380cf0ffe38e00e739b333332cb6aa
  | 1, 0 => 0xfffffc003fffc0000000000000000003ffc0e73833ffffffc000ffffffffc00001c00003ffc00ff0ffff8e00e739b3fffffffffffffffc0000ffc03c00000000f0ffffffffc0e739b3fffffff6aa000003ffff003fc0000000000000000071ff18c64cccccd34955
  | 1, 1 => 0x3ffc0003ffc0003ffc00f00000000000000000000000000000000003fffc003fffc003ff0ff0003ffc000000000000000000000000000e7383000000000000ffffc003f18c64fffffffffffff00ffffc0e701c3333030f6a3f0f0038e00e739b303030c3088
  | 1, 2 => 0xe70003fffc0036a0ff00000000000003ffffffffffff00ffffc00001c0000030c00300000000000000000000000000000000003ff83e3c0000000000ffffffffc0e70003fffffff6a0fffffc71ffffc67cccccd349f5000003f03f003fc3fc03f03f0f
  | 1, 3 => 0xffff8000003983ffffffffff0000038e00e7000333332cb6a0f0f0e00000e7383333330c36a8fffffc0000e7383000000000000000000000e738300000000000000f00003f18c60cccccc30954000003f03ffffffffc03f03f0fff0003fffffffffffffc003ff0
  | 1, 4 => 0xfffffc0038f83e3fc3c3cf38cc00ff000000000000000000000000fffc0000000003fffffffffff0f003ffc0e739b3c3c3cf308800ff000038f83e3c0000000000000003ffff003fc3ffffffff0f000003ffc0000003ffffffc000000000003f000003fffc003f00
  | 1, 5 => 0xfffffc003fffc003fffc003ff0000000000000000000000000000f0003ffff18c64fffffffc00000fffc0000e70003ffffffffff00ff00003ffffe3fc3c3cf38ccf000038e00e739b333300036a0f0f0e38e00e739b333332cb6aaff0003ffffffffffffffffc000
  | 1, 6 => 0x7fffffc67ccffcdfc9f500ff000000003e3c0003cf000cff0003ffc0e73ffc0000000000f0f0e38e00e739b3ffff2cbffaff0003ffc707c1c03c3c30c000ff00fffffffffffc000030c00300ff000038f83e3f03030c3088f0ffff8e00e739b333ff2ff6fa
  | 1, 7 => 0xff0003fffffffffc0000000000f0f0e38e00e739b333332cb6aa00fffc003ffffe3fffffffffffffffff8e3ffff9b3ffff2cbffa00ff000000000003ffffcf3ffcff00000000e7000333300036a0f0f0e3fffffff9b3fffffffffa00ff000038f83e3fffffffffff
  | 1, 8 => 0xffffffc0000003ffffffffff000003fffffffe3c0000000000fffffc0fc0ffc03c0000000000000000003f000003fc00003f0000ff03fff8f83e3ffffffff8cc000003ffc0000003fffffffff0ff000000000000000000000000ffffffffffffffff33332cb6aa
  | 1, 9 => 0xf000038e3fffffbc0000000000ff0003ffffffc00000000000000000000038f83e3c0000000000000003ffff18c003ffffffc95000000071ff18c64fffffffffffff0003ffc0e739b3ffffffc00000ffffffffffffffffffffffffffffff8e00e739b333332cb6aa
  | 1, 10 => 0xff0003fffffffffffc03f03f0f0000038e00e739b333332cb6aa00ff000038f83e3fc3c3cf38cc000000003f18c000cccc000950ffffffffc0e73fff3333fff6afff00038000003980000000000000000071ff000640ccccd349050000000038f83e3c0000000000
  | 1, 11 => 0xf00003ffc0e739b3fffc0036a0f0f0e00000e7000333300036a0f0ffffffc0e739b3fffffffffffffffff03f003fc3fc03f03f0f00f000003ffffe3f33330c36a8000003ffff18c64fffffffc95500ff1c0038f83e3fcfcfdf79ddff0000003ffffe3c0000000000
  | 1, 12 => 0xf0f1c003f18c000cccc000950fff0e3ffc0e73fff33332cb6aa0f000071ff18c64ccccc000950ffffe38e00e739b333332cb6aa0000000038f83e3fc3c3cf0000fff0e38e00e739b333332cb6aaff0003fffffffffc0000000000000003ffc0003ffc0003ffc00f
  | 1, 13 => 0x3ffff003fc00000000000000003fffff83ffc000000000000ff00003fffffffc3c3cf3fff00ff000038ff3e3fffffcf3eecfff0e3ffffffffff33332cb6aaf0f0e000000000000000000000ff0003ffc0000003ffffffc000000003f03fffffc3fffff03fff
  | 1, 14 => 0xfffc71ff18c64fffffffffff00ff03fffffffe3ffffffffffc00fffc0038f83e3fc3c3fff8cff0f0e3ffc0e739b3fffffff6aa00ff03f03fffffffffffff3ffff0f0e3ffc0e73fff3333fff6af000000003f18c64c0000000955000000003f000003fffc003f00
  | 1, 15 => 0xff00003ff83e3fffffcf3fccffffff8e00fff9bf33332cb6faffffffffc0003983fffffff60affff03ffffffffffc3c3cf38ccf0f0e38e3fffffbf33332cb6aaf00003fff8ff3fbc0000000000000003f1ff18ffcffccff37f5f000f1c71ff18c64cccccd34955
  | 2, 0 => 0xfffffc0000e70003fffc0036a0fff0e38e00e739b333332cb6aa000003ffffffffffffffffffff00ff00003ffffe3c0000000000f00003ffc0e739b3fc03f0360a000003f03f003fc3fc03f03f0fff00038e00e739b333332c8000f0f0ff8e00e739b33f3f3cf7bb
  | 2, 1 => 0xffffff8e00e739b3ffffffffff000003f03ffffffc0000000000ff00038000003983300320360a000000003f000003fffc003f00000003ffc0e739b3fffffff6aa000003ffc0e739b3fffffff6aafffffc003fffc67c00000009f5f0f0e38e00e739b333332cb6aa
  | 2, 2 => 0xf0ffe38e3fffffbfffffefbffe000003fffffffffc0000000000ffffff8e00e73fff33332cb6affffffc0000ffc00003fc0000f0ff0003fffffffffc0000000000fffffc003ffffe3fffffcf3ffcfffffc71ff18c64c00000000000000000000000003ffffffffff
  | 2, 3 => 0xff00ffffc00001c03c3c30c7330000000000e7383333300036a0000000003ffffffc0000003fff00000000000000000000000000ff00ffffc00000003c3c30c00000f0038e00e739b333332cb6aa0f000071ff18c64cccccd34000000003ffffffffc3ffffffffff
  | 2, 4 => 0xff000000000000000000000000ff00ffffc707c1c03c3c30c73300ff000038f83e3fc3c3cf38cc000003fffffffffc0000000000fff0e3ffc0e739b3fffffff6aa0ffffc003f18c64c0000003fff000003fffffffe3fffffffc000ffff03ffffffffffffffcf3ffc
  | 2, 5 => 0x3ffffe3ffc03c03f0cf0f0e00000e70003fffc0036a0000003ffc0000003ffffffffff000000003fffc00333300036a0ff00038e00e739b333300036a0ffff038e00e739b303030c3088000003f03f003fc3fc03f03f0f000003ffff003ffffc03ffff0f
  | 2, 6 => 0x3ffff18fffccccfffc95fff0003ffff003fc00000000000ff0003ffc00001c000000000000000000038f83e3c0000000000ff0003ffc707c1c03c3c00073000000071ff18c64c0000000000ff00038e00e739b3300320360a0000000038f83e3fc3c3cf38cc
  | 2, 7 => 0xfffc0000000003ffffffffff00ff000038ff3e3ff3f3cf3eec00ff00003ffffe3fffffcf3ffcfffffc0000000003ffffffffff00fffc000000000000000000000000000000000003fffc003ff000fffc0038f83e3fc3ffcff8fc000003f03f003fc3fffff03fff
  | 2, 8 => 0xff000038f83e3fc3c3cf38cc000003ffffffffffffffffffff000000003fffc003fffc003ff0fffffc0e00e7003003300c80a000fffc0038f83e3fc3c3cf38ccfffffc003ffffffc0000003fffff0003ffffffffffffffffff0fffffff8e38ff3fbff3f3efbeee
  | 2, 9 => 0xfffffc003f18c000cccc000950000003f03f003fc3ffffffffff0f0f1c71ff18c64c0000000000f0ffff8e00e739b333332cbffff0ffff8e00e739b333332cb6aa000000003fffc003ffffffffff00ff03f03ff83fffffc3ff3fcff0f0e3f000003983fc03f0360a
  | 2, 10 => 0xfffffc003f18c64c0000000955ff0003ffffffc1c3fffc003ff0ff00e3ffc707c1c03030208622ffffffffff003fc3ffffffff0fff000000000000000000000000fff0e3ffc0e739b333332cb6aa0f0f0071ff18c64cc0c0c3084400fffc0038f83e3fc3c3cf3fff
  | 2, 11 => 0xfffffc003ffffffc0000000000ffffffffc0003ffc0000000000f0f0e38fc0fff9bf33ff2ff6fafff0e3fffffffffffffffff6aa00fffc00000000000003ffc00ff0f0e38e00e739b3ffffffffffff00ffffc707c1c00000000000fff0e38e00e739b333332cb6aa
  | 2, 12 => 0xfffc003fffc003ffffffffff0000038e00e739b333332cb6aaff00000000e700000000000000fff0e000000000000000000000f0ffe38e38ff3fbff3f3efbeee000000003ffffe3fffffcf0000ffffffffc0e739b3ffffffc00000f0e00000e7000333332cb6aa
  | 2, 13 => 0xff0003ffc0003ffc0000000000ff0003ffffffffffffffffffff00ff000038f83e3fffffcf3ffc0f0000003f18c64c000000000000000071ff18c000ccccd34950f0ffff8e00e739b33333fff6aff000038e00e739b333332cb6aaff0003ffc707c1c03c00300703
  | 2, 14 => 0x3ffffffffffffffffffff0000fc00000000003c3c30c733ffff000038f83e3fc3c3cf38cc000f1c0000000000ccccd34955f0f0e38e3ffff9b3ffff2cbffa00fffc000000000003fc0fc0f000ff03ffffffffffffffffffffffffe3fffffffffff3f3efbeee
  | 2, 15 => 0xfffc00000000000000003fffff0003f03f003fc3fc03f03f0fff0003fffffffffffffff03ffffffffc00000000000000000000000003ffffffc003ffffffc000f0f0e3ffffe73ff3ffffffffaf0000000fc0ffc03c03fc0fc0f0f0f0e3ffffffffffffffffffff
  | 3, 0 => 0xff00000038f83e3c0000000000f0ffe3fff8ff3fbffffffffeee00ff03fffff83fffffffffffcfff0003f03f003fc00000000000ffff03fffffffffffffffff8cc000003ffc707c1c03c3c30c733fffffffffffffffffc03f03f0ffffffffffffffffffffc003ff0
  | 3, 1 => 0xffff03ffffffffffffc3ff3fcffffffff03fffffc3fffff03fffffffffffffffffffffffffc00000fffff03f003fc3ffffffffffff0003fffffffffffffffffff0fffffffff8f83e3ffffffff8ccfffffff03ff83fffffc3ff3fcffff0e3ffffffffffffff2cbffa
  | 3, 2 => 0xfffffffe3fe73ff3ff33fcbfafffffffffffffffffc3c3cf38ccffffffffffffc003fffffffff0ffff0000000000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa55b7ffff6b7fd7ffffffff0fc80003ffdbef5a95555545120055aa49b6fffffebffffd453ff0884493ffd24a5217ffffffc000558801b6fffffebd555545120077bb6f64bfffedebfffeb03fff2010238009213983300320360afffffe492494a56aaaaabaedff
  | 0, 1 => 0xffffffffffffffffffffffffff221127f03f213fc3fc03f03f0ff0f0e38e09e739b333332cb6aaffddb7fff6def77fffffffed0f44224924bfffc883fffc003ff0cc66dbffffffda97fffffffff0cc66dbffffffda97fffffffff0aa55b7ffff6b7fd7ffffffff0f
  | 0, 2 => 0xaa77fe4900000142aaaabaedff44224924bfffc883fffc003ff01188009278f83e3d414145100055aa49b6fffffebffffd453ff04020410409e7088333300036a0ff8803fffffffffd555545120055ff49b6fffffebfffffcf3ffcddcc93fff6def63fffffffc000
  | 0, 3 => 0xcc66dbcf2df79893bbbbbefff0aa55b7cf2d633dd3bbbbbeff0fff8803fffffffffd555545120011ff009278f83e3fc3c3cf38cc442249042df78883bbb8003ff0779926402494a56aa802b02d0f55aa49b6f6def63ffffd452df0221127c02d213dc3b803b03f0f
  | 0, 4 => 0x221127c0092139c3b803b03f0f77bb6c002db5ade80000003fffc864d3ffdbef5a97fffffff6a0558801b6fffffebd55554512004022490409e70883bbb8003ff0221127f03f213fc3fc03f03f0f000001b6db6b5a955555451200a854b3ffdb6b7b97fffffff60a
  | 0, 5 => 0xffffffcf2df7bdfbbbbbbeffff0077fc0000000002aaaabaedff379b2c002410a568000000095f44224924bfffc883fffc003ff04020410409e7088333300036a0ff8803fffffffffd555545120044224924bfffc883fffc003ff011ff009270d8363fc3c3cf28cc
  | 0, 6 => 0xfaf0f7cf09e739f333333cf6abfffffffff6def77fffffffedfff8f4f3ffdbef7bb7fffffff6aa884493ffd24a5217ffffffc000ee00ff6d8707c1c03c3c30c733f0f0e38e09e739b333332cb6aa44000124bfffc8815554001200bbddb6db4000377c0003ffc00f
  | 0, 7 => 0xf88003ffdbef7bb5555545120055ff49862df7bcbbbbbb8e3ffcf8c493ffdbef7bb7ffffffd200ffffff4d2df7adebbbbabaffffee77ff6dbfffedc3fffebaffffa050a38e0963399333332cb60af080038e09e739b11111041200ddeed80fc0dec03c03fc0fc0f0
  | 0, 8 => 0xcc0003ffffffda955555451200442248003cfc8803ebe8003df0221127f03f213fc3fc03f03f0f1188009278f83e3d414145100050f0418609e738b333330c36a855ff49b6fffffebfffffcf3ffc221127d009213fc33003f0360f070b0c00241084480000000955
  | 0, 9 => 0x186096318911111041200ffffffcf2df7bdfbbbbbbeffffaa55b7cf2d633dd3bbbbbeff0fff8803fffffffffd55554512000f0f1c71f618c64cccccd349553399240000002568000000000f4455b524bfffc8815556bad20f884493ffd24a5217ffffffc000
  | 0, 10 => 0x77fc0000000002aaaabaedffffaa4b6dbfffedebfffc003ff0aa55b7c92d213dc3baabbaff0f0f080071f618c64c4444410000aa55b7ffdb6b7fd7fffffff60f221127f03f213fc3fc03f03f0f5080018609e738b11111041200bbddb6db4000377c0003ffc00f
  | 0, 11 => 0xf5f8e38e2df7bdbb33332cb6aa518801b6fbff7ebd5555451200884493ffd24a5217ffffffc000ff8803cf2df7bdf91111041200aa55b7df49633fd73333fff60faa55b74d2d632dc3bbbabaff0f11fffc9278f83e3febebfffdff221127c02d213dc3b803b03f0f
  | 0, 12 => 0xf0f0438e09e739b333330c36a8ffffffcf2df7bdfbbbbbbeffff11f8009278f83e3f43434d3088faf7ffcf09e739f3bbbbbefffffff8e3cf2df7bdfb33332cb6aad0c0838e09e738b333332c9200ffffffc92db5bdebbaabbaffffaa55b64924002542aaaabaed0f
  | 0, 13 => 0xf8f4f3ffdbef7bb7fffffff6aa11ff009278f83e3fc3c3cf38cc50f441b6dbef7ab7ffffcf36a8ffffffffffffffffffffffffffffffffffffffffffffffffffffff8802492494a5680000000000ff88036dbfffede955540012000077fdb6db6b5a97ffffffffff
  | 0, 14 => 0x221127f03f213fc3fc03f03f0f55aa48000094802800000000f055ff49b6f6def63fffffcf2dfcd0f0c38e09e738b333332cb6a8f0c0838e09e739b333332c920011aa009278f83e3fc3c14538c0d8f4d3ffdbef7ab7fffffff6a8a80003ffdb6b7b955555451200
  | 0, 15 => 0x5080030f618c60c4444410000118801b6fbfb7ebd5555451200ee00036d8707c1c0141400020011fc009278f83e3fc3c3cf3088f0f0e38e09e739b333332cb6aaffffffcf2df7bdfbbbbbbeffff1199009278f83e3fc143c5380cf5ffeb8e2df7bdbbbbbbaebffe
  | 1, 0 => 0xffffff6dbfffedebfffebaffffd8c493ffdbef7ab7ffffffd200aa55b649000001400002bac00ff0f7ff8e09e739b3bbbbbeffff55aa48000094802800000000f0ffffffffffffffffffffffffffaa55b7ffff6b7fd7ffffffff0f00000030d20842044444410000
  | 1, 1 => 0x4422489264949216aaa9452df0884493ffd24a5217ffffffc00055aa4924bfffecabfffc003ff0ff8803fff6def77d5555450000508001b6dbef7ab55555451200077ffc002410844aaaaabaedffea20f74d09e709c3333030f6a3f0f0038e09e739b313130c3288
  | 1, 2 => 0x402041249bef4883fffc0036a0ff8802492494a5680000000000aa00b64900000140000030c003558800002494a4280000000000118801b6fffb7ebd5555451200ffffffffffffffffffffffffff55aa4830d29cc22c44444100f0779927f03fb5bfebfc03f03f0f
  | 1, 3 => 0x2077ff8009213983baabbaffffc060c38e09e7189333332cb6a0f0f0e38e09e739b333332cb6aaffffffcf2df7bdfbbbbbbeffff558801862df7bcb91111041200050f0830f618c60cccccc30954779927f6fffffffffd57f53f0fffaa4bfffffffffffffd453ff0
  | 1, 4 => 0xfffffedb7cfcbf7febebfffdff55ff48002494a42aaaaa8a2dfc4477fc0024948002aaaabaedfff8f403ffdbef7bb7d7d7cf328811ff009278f83e3fc3c3cf38ccee77ffffffffffd7ffffffffffcc66dbfff6ded217ffffffedf044224924bfffc883fffc003ff0
  | 1, 5 => 0xffffff6dbfffedebfffebaffff4422480024948002aaa8002df08f4c93fff65ad65fffffffc0004077fd0409e70883bbbabaffff55ff01b6fffffebfd7d7cf3accf0a0438e09e739b333310436a0faf5f7cf2de73df3bbbbbeffafffcc93ffffffffffffffffd200
  | 1, 6 => 0x36d24a4214455445000011dd00924000363c0003cf000cfb8803df49e73ffd1111451200f0f2eb8e09e739b3bbbb2cbffaee00936d8707c1c03c3c30c200ff88b7fffffffffd555575d20311ff009278f83e3fc3c3cf38ccf0f6fb8e09e739b333bb2ef6fa
  | 1, 7 => 0xffaa4bfffffffffffffd453ff0fcf6fbcf2df7b9b3bbbbbefffa55fffdb6fffffebfffffffffffffffffefbffffdfbffffbeffff0077480000000002aaaa8a2dfcffa8434d2df7adeb33300036a0fcf6fbfffffffbb7fffffffffa11ff009278f83e3fc3c3cf38cc
  | 1, 8 => 0x8877ffffd24a5217ffffffedffdd8803fffffffebd5555451200ddeed80fc0dec03c03fc0fc0f0221127603f212dc3fc02b03f0f99ff93fffafa7e3ffffffff8cc8866dbffd24a5217ffffffedf0ffaa4a492494a56aaaa8002df0ffffffffffffffffffffffffff
  | 1, 9 => 0xf58803beffffffbd5555451200ff8803fffffffffd555545120011aa009278f83e3fc3c14538c08c469bfff65ad217ffffffc95000000030d20842044444410000ffcc93ffffffffffffffffd2000077fdb6db6b5a97fffffffffffbfdf7cf09e73dfb3333bef6af
  | 1, 10 => 0xff9927fffffffffffd57f53f0f4020418609e7189333310436a055ff48927cfcbe3febebcf3dfc04020820b618c000cccc000950fbfdf7df49e73fff3333fff6afff8803c92db5bde910010012000a051471f6084644ccccd3490555aa48927cfcbe3febe9453df0
  | 1, 11 => 0xf8a043ffdbef7bb7fffd4536a0f0f0e30c09e729a3333228b6aaf8f7ffffdbef7bb7fffffffffffffffff93fb5bfebfeabfaffff55f841b6fffffebf77774d36a8884493ffd24a5217ffffffc00011ff1c9278f83e3fcbcbdf79ddff8803fffffffffd5555451200
  | 1, 12 => 0xf0f1c61b618c448cccc924955fbf8e3df49e73fff33336db6aa0f0a0871f618c64ccccc410950ffffe3cf2df7bdfbb3b3aebeee11cc009278f83e3fc3c3cf1000fff9e7cf2df7bdfbbb33bcbfafffddb7ffffffffffffffffff0f00000092400012140001450000
  | 1, 13 => 0xaa0003ffff6b7fd55555451200bb8803fffffb7ffd555545120011ff009279f93ebfc3c3cf3acc51ff41b6fbff7ebfffffcf3eecfff8e3ffffffffff77776db6aaf8f4f24900842122aaaabae4aaffcc93fff6def77fffffffc00066336ff4bfffffc3fffff03fff
  | 1, 14 => 0x77fc30d2084206eeeefbedffddffdbfffffffebffffffffffc11ffb49278f83e3fc3c3fff8cffcf6fbfffffffbb7fffffffffa77ff6ff6ffffffffffffff3ffff0f0e39e49e73bb733336db6aa00000000000000000000000000aa55b76dbf6b6dc3fffebaff0f
  | 1, 15 => 0x11ff01b6fffb7ebfffffcf3fccf5faeb8e09f7b9bb33332cb6faffffffffffffffffffffffffffffff03ffffffffffd7d7cf3accf5f8e3beffffffbf77776db6aaf98803fffbff7fbd5555451200221127f0ff297fc7fc47f13f0f00071c30d2084204ccccd34955
  | 2, 0 => 0xffffff6dbfffedebfffebafffffffaebcf2df7bdfbbbbb2cbffa221127f6ff6b7fd7fd57f53f0f55ff49b6fffffebfffffcf3ffcf89023ffdbef7bb7fd57f5360a66336ff03fb5bfc3feabf03fffffcc93cf2df7bdfbbbbbbed200f0f0ff8e09e739b33b3b3cf7bb
  | 2, 1 => 0xffffffcf2df7bdfbbbbbbeffff778803f6fffffffd5555451200ff9823c92db5bdeb300320360a00000124bf6b4883fffc003f00000001b6db6b5a955555451200884493ffdb6b5a97ffffffd20057ab4c002494846800000009f5f4f2eb8e2df7b9b3bbbb2cbffa
  | 2, 2 => 0xf5ffebbeffffffbfffffefbffe000001b6db6b5a955555451200f3f9e78e09e73dfb33332cb6afddeed80d80dec02803fc0ac0f0ffeedbfffffffffffffffffff0fffffffffffffffffffffffffffffffe79f69ce76eeeeefbedff00000000000000000000000000
  | 2, 3 => 0xaa00fe4900000140282830c53350a0418609e738b333310436a000000000092108800000001200cc66da4924948002aaaabaedf0ee00ff6d8606c1403c3c30c53310f0018609e338b313130c32880f0c1071f618c64cccccd34000ee77ffffffffffd7ffffffffff
  | 2, 4 => 0xff9926492494a56aa802b02d0faa00b76d830341c0141430c203bbffb6db7cf83f7febebfffdcf118801b6fbfb7ebd5555451200fffcf3fffffffffffffffff6aa073b6c00241084480000002dffddcc93fffffffebfffffffd200ffff4bffffffffffffffcf3ffc
  | 2, 5 => 0x559901b6fffffebffd57c53f0cf8f4f36d9bef69a3fffebaf6aa884493ffd24a5217ffffffc00044224924bfffc883fffc003ff0ffaa4bcf2df7bdfbbbb9043ff0ffff03cf2df7bdfb93938e3accee77fff93fb5bfc3feabfaffff221127f27f213fd7fc03f53f0f
  | 2, 6 => 0xb2d20852144445450000ff8803fffffffffd5555451200aa000249000001400000000000558800927cfcbe3d4141451000ee004b6d8707c1c03c3c00073000000030d20842044444410000ff9927cf2df7bdfbb913b43f0f1188009278f83e3d4141451000
  | 2, 7 => 0x55b400000000000002bac00f55ff49967dffbebffbfbcf3ffc11ff01b6fbfb7ebfd7d7cf3accfffffe492494a56aaaaabaedff0077fc0000000002aaaabaedff0022480000000002aaa8002df011ffd89278f83e3fc3ebcff8fc22336ff03f213fc3feabf03fff
  | 2, 8 => 0xddffdadb7cfcbe3febebfffdfc442249b6ffffda97fffd453ff0000001249b6b48815554001200ddeed80f00d6803803b80ec0f011fffc9278f83e3febebfffdff3399240009212de8000000120fffddb7ffffffffffffffffff0fffffffdf7dffbffffbfbffffff
  | 2, 9 => 0xfffffe69b69ce56aeeeebaedff221127f03f213fc3fc03f03f0f0f0f1c71f618c64cccccd34955f0f3ef8e09e739b333332cbffff0f7ff8e09e739b3bbbbbeffff44224924bfffc883fffc003ff033ff27f27ff93fffffc3ff3fcff8f4f3f91ba53ba3feabfaf6aa
  | 2, 10 => 0xfffffe492494a56aaaaabaedffee224b6dbfffc9c3fffc003ff0ee00e36d8707c1c03434208622ffffffffffffffffffffffffffffcc92492494a56aaaaabac000fff8e3ffffffffff77776db6aa0f0f0071f618c64cc4c4c3084411ff6c9278f83e3fc3c3cf3dff
  | 2, 11 => 0x77bb6c002db5ade80000003fffbbddb6db4000377c0003ffc00ff0f0e38ec9ef79b733772db6aafffcf3fffffffffffffffff6aa0055b400000000000002bac00ff0f0e38e09e739b333332cb6aaee00ff6d8707c1c03c3c30c733fffcf3cf2df7bdfbbbbbbef6aa
  | 2, 12 => 0x4477fd24bfffc883fffebaffff8040838e0963189333332c9200ff88034d2df7ade91110001200fff8e2492494a56a222228a4aaf1ffe39e79ff3fbff3f3efbeee55cc01b6fffffebfffffcf1200ffffffffffffffffffffffffff4070e10409e70883333228b6aa
  | 2, 13 => 0xbb8802db4000377c0001450000ff8803fffffffffd555545120011ff489278f83e3febebcf3dfc070800002410844800000000000c061871f618c204ccccd34950f0f5f78e09e739b33333bef6aff080038e09e739b11111041200ee00276d8707c1c03c14300703
  | 2, 14 => 0x884493ffdb6b5a97ffffffd2000000fc0000000000282830c533ffff02db7cfcbf7fc3c3cf38cc00071c00000000008888924955f4f2ebaebffff9b3ffff2cbffa0066d8000000000002a80ac0f011ff01b6fbfb7ebfd7d7cf3accffffe3fffffffffff7f7efbeee
  | 2, 15 => 0x336c00000000000000002dffff9927f93fb5bfebfc03f03f0fffbb6ffffffffffffffff53fffbbddb649000025680002bac00fcc4493ffffffda97ffffffd200faf5f7ffffef7ff7ffffffffaf00000006c04a40140154050000f0f0e3bedbef7bb777776db6aa
  | 3, 0 => 0xff8802db7cfcbf7d4141451000f9fff3fffbff7fbffffffffeeebbffb7fffffb7fffffffffffcfff8803f93fb5bfe95401401200ffff93fffffffffffffffffacc00000124830340801414000200ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 1 => 0xffff27ffffffffffffd7ff3fcffffffffdbfffffebfffffaffffffffffffffffffffffffffffff2277fff03f213fc3feabfaffffffeedbfffffffffffffffffff0fffffffffefeff7ffffffffdfffffffffb7ffdbfffffebfffffffffaebffffffffffffff6dbffa
  | 3, 2 => 0xffffffff3ff7bffbffbbfeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff02492494a56a82828a28cc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 404 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 404 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 404 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 404 then wireAt i else 0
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
  | 5 => 20
  | 6 => 273
  | 7 => 1209
  | 8 => 801
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdf4018cadc2062abc9a6ce1abc1262a6b2784fc1a4866b62a0adf1939143d135847a83f380d72cd578744d2b748acfda5870fdef4377a4c23ec5180a33af4c6524dd62ff14e564010a2af0e003d300a4
  | 6, 0 => 0x3d18ce7a3a81153239f884fc37dfaaab37c30aa63614d811360f2ad5350d72e833c7ddec32e24493313500033046035d3036dd682f2692c02f09cac42cebedb02c24cb70288c86e525b109ac2545907b23eb25be23c6a39c21d857e720a4387220a123182017a50c200535281fed9b801f059b2a1e90e9901c0e6c1f1bf957501b5216c41abe8bf519dbbd3519c98ed2175dd6de1730328c16fa998515dfaf1d14e5a7af14b1784312d65d2412cae0dd1243ec570fd792e90f8c32a00ee9d9000dc1fa3a0bfb55720b539faf07c75d57076ad29f06d0265c0606771005b6353105616661049e69dc03fd8a5d037eaeac02e6a90b01ca70310143d8e00016276d
  | 6, 1 => 0x7a4276a177b75f5f761fd34a75d8d16b7557dab8739c1f547131d7d3711539bd6c874a056c79dee46a7c3bdc6998740d6931a243692d667168fe834168c891ae685587ef66b9731465dad68363daface63c3c50c63964fd26244c95c61deddc7612ed11b610397c9609c057b5f923f9e5f12440a5e127c7c5e08a6b75cb35fba5bb3103d5b1f440b5ac8fa97595a2da6587ee7a8583554085738497b56bd98f55693248355bfdfbe556dc4ff52a3d7fc527fe7d050594dd34fe7f9924f4d01084f4093164cfe34a34b3336d2488e11b246b721224549bb5f43d1ee9643ce403940f7fddb40d428f23f4140cb3f3b7f4c3eef01013ecba0d43e67ae4e3d6d536d
  | 6, 2 => 0xb618cca7b5979071b5969121b55bddd2b3393c30b1375680b0e97c85b025bb01ae5fe4c3ad970ceaad56a50dad0f8022aa9c4fc7aa80b562a840591ca80c5703a78f433ea4272d22a3413d32a0afffcba0951ecfa05a13529f197dcc9dc332a19cb5ef6e9b8d484a9b5d29f39b0b0f349abaa060993439e698fab0dd989be86c9886ca1197a6ee9097652a6596d51bef96873ca295f6980895bfcc63954ff07592f5a67b92f0970f922ed9d591e1eea19049f0bb8f2fbcf48f025e688ccb40548bddada98b55c5b68a70f65a8832b5d087bc4de687a639c6810595d980fef78a806e566f7f42b90e7f379dc57f05f3117c1d81f77b6fb8f27b344a767a82e5ef
  | 6, 3 => 0xef71a2d3eef4141feed8d220ee4f43edee0a8a7eed6113afec8e6bc5eb0a96ceea4bf5e1e98d8234e8a7d9c6e81e9c74e6ccd720e694a8dae56902a1e4c582d9e3e5d85de3d551d3e2e1d854e1e681e0e1be42e8de52d896de16083bdcafa99fdc38ad68dbc91447db32b517d8d8de04d88de144d7005af5d6666a29d4bb8226d28e2789d26c3992d1d37df3ce0d8d77cd2d96a8cca6a222c9359501c8764b6ec5d1e4c3c51bcc4bc32d2159c20b2596c0e8ebeec084c02bbfdbeaf8be3e6094bcc88c6fbbec721bbbdc953bbbd026cabb0c2a20bab5029dba78e074ba3e9c41ba278a0db979a5dab941d72eb8e95d0eb8775904b77db34eb74318d0b65ab9e9
  | 6, 4 => 0xff04f37fff03d85efe30f604fdcb68d2fbdd7372fbb616dcfb2a693efa1040bffa0fdd23f7d9616af79c4ca6f746fe09f67313e6f4b08a03f1dbaab7f1cdf9aaeffff00a
  | 7, 0 => 0xc51f0e90c1a8ae60bfb55720be626c50bcbc8620bc71b850b35b8ad0a91bd830a8910280a885b390a74d4000a6e173a0a448bfe0a27a3d709d6dd5909717e6809700b8f09380fd408aec6690868d31f0845c539083b5b85080ed280080d9ecc07778738076ca8b5072f7f9a070f914506a082a006702c4b0613389005f4b6be05a3fcfc05433d89053fd13904c274a2048be2330484cc9b0439375004330b8f04311bd203d4191c03b660130352193f0313303702f837d302f1115b02dd727602d6b59702af43b602a5da0702884e510285c8da027125bd0218019b01f65bcb01efe8a70150beaa00e40cbc00e3454100ddacaa00c659e6005a07ef002483ea
  | 7, 1 => 0x175808f016d9da4616a9a7d6168e6279167f33641666cf1b166259e6166030cc1645f606162a77ff16182717160187df15f3103d15b587c9153e33c3153bfe3615230a39150a994a14c20e4a14a27132149189b61467593813ba68ce13b0044513978aee134c178f12f79db512d02cad129c1f4f1297dbf8126d9114124f981e124b489e12456c1d12373fbc12344f2212244500120d0f3e11baf47f1164664f1105c6a510cb24df1099bed010215d4f101631ce0f9bb3750f69f3ba0f6354fd0f616f0a0f5ad0bb0eda3acc0eb85e880e9bbe830e18e35e0de89fb60de4d43d0dac57240d9376f60d3721ed0d1898a10cebf57e0cd2b54b0cbe7aec0cb1ef6c
  | 7, 2 => 0x2490f636245271392420b68e23abc9a623aa1506233fc4e722ee6797227764612273fc40226f8be622508b892233433e222cbc99220beaaf21e0260021b8a3e121abed41218f833b21517fac212d350220f3be7620e5525020b904b8208cfc25207271d8205b4efb203dc7d2202c095d2014f6c61fbbfa2b1f8e29041ef4430f1ef403fe1ea2922f1e6fda161e502afe1de50b0d1d9d66c01d8b96251d0e8a871cf51ab41cbc460c1caf01861cadccc41c4848351bf5e1041bcad3701b61e0a31b37b0251b2719851b0398801ad7126d1aaaa2731a8ed1bd19fed26a198d37cb195744361931313f19011df918cccf8b18c949bb1874ded01823ad1117d0b1b8
  | 7, 3 => 0x2f2ce4cc2e5e87332e51cea52e44bd4a2e1821642d964cd22d7b1db32d7556fd2d62ead42d121e5d2cd9ad822cbaca252cb24ee02c668d972c2916912c0bc31d2bf013192be875e42ba205482b92157d2b6264c42b57d14a2b4fb9e82b03cfe62ab129b72a9d14172a97ccdf2a6e6cd029ea602029b90324298748792966e865295b615629440cf728e171ee28a985ec289062e128727a44285c4dd92856dfbd28370b722829122c2822d25f27e6dd35279ce962278a8ea827658a0527568a0e274d159f26cf67d326bde4b62690bff9268b581726897c5b265d7657261946f325c1039625463403252993fe252081eb250a137524e315d324d1ae5b24a7126b
  | 7, 4 => 0x3f0ca2f23ed82e5f3ecf1afe3ecaee313da1925e3d6d90453cbf393b3ca71c6e3c4c93663c323fe83c0990d83bec50183bcbb1963b6b59533b61e9e63a6769953a61730f39b5888339886664396b9b11393e29753899c02a37ffac033798d13936e9b4de369c324d3668303435e429ae35a094a8357ec45635179ab534c7b03434bb0118347febe233e5cd2933af252d33a2557d33a1d4ea3397d08533689a1a3347b6d5332ccb8f3315346132efd1de3283065332607e9c3221f1273204fa4d32041ec831fa49f931d426d331b117213164e7e8313877ee3104722e30f2eb1130e893b330be633530b39345306c4876300dcf042fce003c2f547a8d2f360500
  | 7, 5 => 0x4f44c51f4f27baa24ee0995c4eddeff44e50438c4e04f6154dd37e114d74e13f4d51e2714d3882744cfe34a34c9a39c54c7868a14bb054c54ba9c4c84b5f02b54b49022a4b04e2a14af6c6034af18d1d4add0e754abd17144a386e6c4a01ee404974c047497468f2496f4bf4495d7fa1494dc8ea492d72574910dbce48eba98648d1af47485aadf047e3e39a47d57f0b47cdac8a47bb4e754793b53d479248a7477d641f4763d51246a7880d46549cd245d98c7f45c7f056458999a04567e38b45553f88449cab7f4424224d43f26a5243f0fb0443c02be143b7b70342d148494238d4a84128b85840fe280f4088dc534062af31405f465d40383abf3fd7371e
  | 7, 6 => 0x5d1c4c325c6f06355c13339a5bc1c96e5bb5aa935bac8a5f5b5bdba75b4549cd5ae63bb05ac8fa975a82492a5a7d058d5a659f515a53194659f5a74759a76ea15991bd9f58da27b558a719bf5878fb0557e3f66c577cac46575cff3e57070c4f56d087e556b5173b56b3e7e056a319c95688b65756689e2a56650c995663235b564a25305612c54055e5f96d55deb7e255cf124055ae46e15578dbed556012295542dcad54ff0d66548765b65476faa3544eb8ef53fe50225377a57c5356e150533d8a4952f635d452e892b3525c0700522f72ed52122e8051f7152151b27c0b51313968510967b850ffbcde5041eb22503ffe96501cef1150163bdf4f92cc6e
  | 7, 7 => 0x6b956cd36b7f01cc6b2975c86b04a4196af397156aef6af06ac5e3956aa09af06a9486996a24140c69840b4f6946f39b6931a24368825ff86881a6626849dfc267fe6ecb67fe436467f50e07679e9220679d2e7c6770f19467506bad673ef0156730136c66e9ba7566b7ffca66afd555662b619065a3f96a6501cb2c64e7d4c564e4a61b64a3f812642f99e063e0daa363afd80563336e2663175b5762fb681962d1bbfe62ccf2c462c2cbd062369c91623591a86200f11861f83a5461b2090b61434150610723526105ed175fe8db155fd6dc105f9283995f58cc9f5f57bf115ef28c9d5ec9502f5e849fe05e7a48b85e21f32a5ded0e415d448e255d2738d7
  | 7, 8 => 0x78975718787a557c7843119677e95b6577c7038b77658d67774daf85772f27b17703b2f776cf6a3a769cd141768628ac767a75a5763e52c0762e75cc75d3785875ae762f759330d27567283f7528379b7516bf6674f0820b74d787c874be6d9474b289687497e3b5746f70fc74379a20737fb8a67352e45773254b117318b35072bf372772312b04719afeef7199e6aa7165625d713db18571023ca770abd6ca70833a4e7047e4446fe36aab6f73b4f66f61bd9c6ee49ddb6e3170506e295eb96e1c139a6e0f47026e05440d6def1a866d33b51a6d2f510b6d0f56f16cf2dada6cdea6076c951aa06c8eccdd6c73f33e6c71e16c6c6df3a36be9d66b6bb9b00a
  | 7, 9 => 0x860a47fc85caad4c85c6cf2f8561294c85325e86848f9194846c584a846045eb844e15b2842f58ea842ce8478422344c83fc51d983bdb7d783a36f53839770f68395fa128386b1e28322bf5c8321d070830c633483085bea82f8317e82649a2081fd568a8159c9f08114bdd580b0623380761e008055fccb80295af1800163fe7f34ac6f7f16c98d7eda0b387ed72b9e7e92f75d7e6a77537e5bc93b7e36f1407e0913087dc3de7e7d996a0c7d7fd5b67d4fed507d31c4957d1e32a57bf5e21c7b6994847b4e07a07b3f20127b34023b7b2cdee67b286e4b7acfe91f7a4dbe1a7a2aab227a0bed5879fe75a079739b3679666fff793f034479368b1578c3b678
  | 7, 10 => 0x95981966943f0d86940676a093d1fa3b93cb9c5e92fa430d92f58e7692e3cdbf92e0b0df92ce3a7a915194519126458f9117501e9113a2ba9110daea90faa97290f27a0090c20f4b9085ce4d9079741d90264962901e67d38ff2cada8ff1716e8fe92bad8fe4f7088faa386b8f7116658f5dd3288f58542e8f0439188eec82708ec322f78e51afca8e1bccad8da15e9c8d9f7cfb8d8fe7568d4c72af8d31ab898d2c73ce8c4d99088b7232308b313f378adf24788ac96ee18a9398608a6c67b38a11f00d8a11c34589e0356289a81592896d434e896c9c9e89187f71886bb654881bae0988100a5d87ef607b879cb8be86d476138698f625868b433b864f6fe9
  | 7, 11 => 0xa4a9a228a43b884ea3f25576a3cd5518a323c780a2b7fc6fa22264b1a16d9a7da1501271a11191f4a10f0647a0c97d86a09fc588a06e0add9f8d96e79f73db939f6208409f215fbd9f0c4dd99ee8402f9e9ddfd89e9bcccd9e57715f9e54c8589dede79d9dbfc3e49d950c5d9d693aad9d3f32d69d3b690a9d2030b59d1992669cde526c9c05d7fc9bf35a899b86401d9b7335b09b6fb6219b6496b69b0e5f319abd2e659a9a9c9d9a552cae9a10188b99f4be9d99cef8a799a5bbee998be164996a544a9966416899410154993a630598f0df7498aa0e7c9876011e983f724e97b27a7e97acbdb1979656a29787e530976f108396e1ddd596d51fb796cecf1f
  | 7, 12 => 0xb17be717b16a8b51b0a24d24b03d9177af48b1b9af2ac814af104157aedc33f9aec2a81daeac7f4fae737e3dae610e59ae5f719fae42d19aadc0bf04ad8b5bf0ad4d2290ad3007c6acfb07d1acf5c393acc4bd5cac9d4b7eac5bd2c7ac52b293ac523555ac39bebeac393ab1ab8d39dcab6fb49cab658904ab54532fab4a57d0ab3111f6aad7c162a9adeff5a9979555a8f8dfb4a8dc3fafa877353fa84df81ca84c7657a8256803a7df69cca7dcc229a7a52599a78f433ea76b286fa70ff54ba6f27098a6b6a45ca6672961a626a7f1a5efcd55a5cb811ca5bea8d7a5b7b460a5b70c88a5b5c75aa58c0bbda55672b6a53e5d47a4e4364da4cde5cda4b191ba
  | 7, 13 => 0xbd5007a4bd343ab3bd0f724abcec0093bc72706dbc62989dbc59c526bc4c6bdbbbf9b445bbd24414bbb0548ebb9e36b6bb9b624dbb4add57bb3418a8bac6fd98babe8c3aba80a4a1ba4f1eabb9ff9acbb9b1511cb9a197a3b99d2edcb966b376b89c9b0fb805080eb7ae08a2b7a1f54db78e6097b7885b87b777c4cfb7599c14b754e947b745e89db72f2cf1b725aa10b71603e4b6fcb986b6aefbcdb6a008e4b5f12616b5ece8e1b5c738d6b5a4d64fb5a40fa5b59331ccb5179399b4eb239fb4cd11d0b40ce2ddb398956eb363f10bb34a013ab3467aafb3116145b30ac071b2e5cbcfb2df2d80b2de4f3db2d23b4ab2a1d77eb28fc41bb20c4066b1aaa775
  | 7, 14 => 0xca4e20e1c9f72772c99f36c0c97b1a82c96dabebc963e4c0c8a0bafdc871f6cbc8677298c861f688c7f61b65c7d6cdfec799ca83c76058dbc7560acdc74bd66fc730266bc71ad989c6c25750c657596fc61e73d1c5f7f547c5c0a6e7c5c05a0ac5ba0898c5ae8edbc53766f3c4d5dc71c4a1cf13c470b142c45af3f8c43be9b6c439c78cc3e9993ec3a8c66bc3376a2fc2d8d9ffc2aac395c24e5a2fc1e6d52bc1b2fdc6c19019f2c16ce0f6c1609695c1384c06c1275bc5c11c134cc10ff2eac07bc497c059c81fc047c27ec041c7fec03691f8bf9f569dbf9eb5febf2d29afbf071140beb67797be7605d9bdbd99c6bdb777b3bd816734bd67066dbd59cc46
  | 7, 15 => 0xd90dbaecd8c49050d8c02ba6d8b3a6c1d85fe81dd7e537bfd7bdf7b7d7b0b789d7607f91d7547389d73a597fd72c570dd72631afd712cfadd70bc4e8d6cf9d79d6cee20ad633f60ad621e117d6076318d5c22955d59440b6d512fa53d4a41cafd4a27a0dd42cda16d3eace02d3d70b50d3c8e790d3984e2ad3847fa5d2f06e18d2d8e48bd260198fd25b7666d22c0c31d22a196ad1b12bfdd17678aed14c61b5d10900abd0e8f49cd04278c0d02833bacfb91ec9cf8fac33ce860bb7ce143b7dcdd1fc9ccda85886cd9d19fccd955fcccd679067cd277a05ccf611f9ccf5bf5accf54431cceb452accc3877fccb0796dcc56b154cc478247cbc0b069cb761153
  | 7, 16 => 0xe3e75bade3d9d697e3d48edae2bad37ce2997e16e2269ec9e21090ece1a2fbf1e193e6c9e144e1cae1366727e119059ee0de1dfbe0dbc101e02ea024e01c9ac7e0183b01dfc62042dfc005fcdf2f56a6df0df2f6deea97d0de83f0e0de635fcdde495e59de1a2cf5de096a95dda8da39dda7b50cdd8c6fafdd5737c6dd0386cadc9f5b07dc8ee90edc8733d7dc3d052adc2f9540dc1e7956dc185a64dbef145fdb8b9fa6db8a3933db8828b0db57c61adb424db0db33a2eadb126aabdad63e3adac79d07dabf9265da970990da7d8061da576289da3f81b9da222d67da208f12da17b84ada0b0183d9ec8cf9d9c529f5d969bdaed92f797bd9245769d923dff9
  | 7, 17 => 0xf2c921e4f2a33805f29d48ebf295e96df28d37f9f264f621f1ee5b8bf1e57f38f16413b5f10f8f43f0f93e04f0efa983f0e53804f06e3af4f04df056ef5f70faef1d2838eefdf988ee9f484bee6744aaee667abeee630395ee5db8d9ee587d50ee1c3b25ee0f2c2aed6e1d3bed6113afed36b700ed10be9eecfb6a2aecc76811ec9982bdec953893eb9028f0eb8a2c20eb7388ebeb6727f9eb5b6847eb31f22aeab87239ea86bbddea6f674aea010cc7e989b9d4e8e23e30e8bdf12de8b96856e888e5d8e87895c6e84f7ceae78dad32e776ca17e73c13c8e6dac0d9e6bd7ad1e6912d39e618b202e603d098e5eb0704e5d3c32de59422ace519b546e40ca985
  | 7, 18 => 0xffefecafff8e117aff8db104ff7013abff6babe3ff653ac2fefc7330fee7ce0cfee3b517fed01455feb05e48fd5d2f32fcef2995fc5978d2fc38c45cfc10bd4efbb3eaeffb7b65c8fb4fc4e3fb1d43cffb16ef62fb0763e3fad5b815faa06856fa82cad5fa747ee5fa51a22ffa4d8e88f88a04c2f884a177f8534844f7b57b24f7af1987f7aedcd5f7a09d8df7893fa2f7826cdbf6fc0241f6d0cfe9f6a8dd66f6819ca5f664d10bf5e3b212f50fd292f4d1d0f1f4a87c20f494a606f47418e3f4737d4cf436afb4f4264e6df3d228a1f3ba0ee0f3b2c976f31cbe89f312f003f2d47587
  | 8, 0 => 0x11f2fca41133706110fb98ac0fc3b1df0f3fa5900f3ad1d20f3808bd0f1efb710f0eb80d0ebf39420e5a47ce0e0815b50dcb36fc0d35e4690d1f0d050ce9471e0cd5cba30c8c6ab90c773f860c6477820c51f0e90c0d30c80bfe0a830b0609310a944c7d0a7c280e0a7b81a90a79ceff0a7084620a39349c09d68ccf09cffd8209b19a350958a75708f35af2089092cb0833f0810816e3da07db97c807c4f17b074f518406eb5efe069910f8068a02260611f02b05dedabf0542e9eb053879fc04f8aa7204f0cf2c04d926380449746d03b7b653033360f9031a46c502c61e3b0225911702211b0c01dbcf08011ae94c00e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x2835eea3281f543527b71d742795f4ba2788a41f2739bf71254a64ef24ebbc02247c3e7f2406283b23d66c0123c8f7f123771c9923511c7e2337f35b22a83ace227957f72227758f20fe59dd20e98c79209f677720413c611fbbfa2b1f521a9e1f3737ef1f233dd11e6c691a1e4504de1dedaf2f1d29cf891d12c60c1cca14431c4f9d401bfa5e071b23c1681aea0a4d1a8a871e1a19358c19cec221194af0fa1884162217beeb921795e897168f19c11674c53815ecdf7b15d5932115837862152eeb8e1526407d14675938143b447a13d5d67113a6229013753dcd13741cbf136e7e0313172ba712dcf80212afea6012859ef0120d0f3e1207000811f56dd8
  | 8, 2 => 0x3c82caf53c5a87423ab903833a5d6d8d3a4adc8f39def1f939b9f00639b588833958a0f3394fb8b4392c4c5d38e13390386f3fd637db8c59375cae6736b8da2f36703f8936650291360b263135758c3a353ad8eb351a71ab34fa3e9534f24128343d60ba3380ffa732ebe777326090e2321af59831e4c1ee31caa44b3157935130f8a768307e3de22f6adf782efa42272ee480802ed6cecf2eaf12402e8161812e5ad0f42e4d59812dc2dfc42dbc729b2d8ab2772d85324f2d616a342c6d94d32c6412602c54b4db2c1b908a2b6edaf12a92cbe42a709c152a134ad929c14690299e18fb298a64c929874879294880552946da27292cd5a028c93b4a28c7ba93
  | 8, 3 => 0x4f23b3f54e456e254d8b8bdc4d654bd94d625a1e4d1f0d0a4c976bcf4c197ce34beff0934b8bd0864a558d76498946894982a83a4979bcf24881287348729a8748262bfc4824f9f147e83f48477d573b475dbbe84732c7a14719203d46710d20460f7327455186bb451cc42c44fac76444bce07c44a1f91243ef3faf4328eb0143007ac442f46acb42a966054273a13c426ce24241f729fd41bedf3841a5e610416d3a7641579f7d4127055141082a1640fbaa51404f1c0b404bf199403b100f3ff68f7c3f3c68383f2f8ff33f22939f3f2081f13ef803273ebff62d3e95daab3e5686343dd5d1c13d79f0be3d5b38783d4653de3d421e443cecc7523ceb4816
  | 8, 4 => 0x642c250c640b0b2163e72fb763e0daa3638ebfe46379968f632cf89862e4a824623d59bb616e6cfb615fcb71611f4c95606bdc575faa0f485f41db0e5f0aed525f0070025efc72495e7a48b85e46c38d5dfdfb1f5df314645dd3a1255d9313835d16d8ca5ce185ba5c4f4d0e5c0969285bf1e6dd5b79572b5b642e405b4549cd5b0107145abc8ed05ab1743c5a9e160e5a718fc25a04d7e259e10fc75985c23758d9d417586cdc5d582c6ced57fb0ff157b36da457071c3856f6dacc56cab36255ca6f1f55b0691a55432b305531749d547a381d53e616ec53a138d5536d36bc52d9dbb35288adbf520cb61851e8ca485169f3c250a4bc874fb656414f47666b
  | 8, 5 => 0x7432ac4a73ff13d173f5bfea73d8428573c806ee737eae2a72de8bd972973ea3726882b6724be98d723112c2722f1a60716e180b712eded371219ea570c409cc709f29e0709007b3706ee542701cc08b6ffb47d66ff842d26fefbffa6fe334a96f18262b6efb5b9c6e1c139a6dc9ac696db13d6a6d9071996ce1db266caaddd26ca5b7746c7230226c21c35c6be59fe46bdfc9916bd100ab6b6945db6aa615616a49ed7c69a020e96992b6f7698745fb696c7d4d68f2e2c168cac957689a8b93687be4eb686b79bd67fd978d679d2e7c67226952670c27f9668492776673a3f3661c891c65a9e554659bd6d4658d4dec6589e6d0657e3cb1653f8376650d0185
  | 8, 6 => 0x86ca8c49866a8faf85e9baae85a5fba685618e7785096e75848e7339847d64f5845f52cd84515c62834f78638338b34d82d244e08245fc6c81a96b4a80f86743808328c3805cdfa1800163fe7fd0a08c7f3218677eb1fcf27e6dab6a7e66cd0b7e1a41d17df89e587ddf8e827da9a8a77d8efbe07d7af2fe7cd1c3137c5139427c493b477c35fc257c29ac4f7be7163e7be224367be06ce07b9511f57b42f7367b34b1e67b0689127b0410d47a7d51517a72d5957a4f051779eed83c796de2c779026b7678cb407b789c2ad6781b5a2d77cb5356775fe21d7703944876f5200b769239d87610422375835276757993917506df3b74a06e04744b2fc67433b9e7
  | 8, 7 => 0x9f0c4dd99eb0b8559e7fde839e57715f9e2ebeaa9d9b0b2d9d99e6009d7dd3be9d5b548d9c702a6a9c2db8489af4a6149a6fb1559a24df7599e605dd99601a5b980b9786971576b396f806e596d0746a96207c3895f6170295a5e4029575775e94964da393ed392e92e0a5cc92b76c1d922391349222e770920cf37f90ca03d590bdf7528fd5b8278fac9e2b8f50254b8f07ff298ebcff4e8e6174548e53f6198e51afca8dbb17a38d9f7cfb8d7050208d6ad0bf8d4cfa1f8c564a1f8bfe1f158bf9ac1f8bd5dd3d8abc432d8a80765f89e55ab8896c9c9e896c6154891d8b73890870db88d9bf0888d05816888cc9de87d44ae6879cb8be878bfb77873abcfc
  | 8, 8 => 0xb30751c1b2fefee4b2f317fab2b08fa7b1c03c6db12b8a76b0def860b0ba412eb0a24d24afe6373aafb0ccd5af890e33af18598aae42d19aadeac070ade478c5adb40031ad5b52d7ad4d2290ad2b887fac905a35ac590283ac4113c9ac36fad4ac0707d9ac03c689aba72f48ab8343f3ab658904ab31a285ab24231eaae6729eaa8f5ebaaa179779aa0ea173a9dcb0daa9167427a8b166afa87d0737a854886da8249728a7d86a90a7d6ccb2a7b6a8d1a7b45779a787170ba729c84aa6ccf1cda6c36e48a5bb94fba595d4a4a570bcdca4bc5e18a4b1058ea4a1cf37a31aba40a2856c09a1f93924a1d9244aa11191f49ff6a0259fe86e8d9f796eda9f665d63
  | 8, 9 => 0xc78ef939c749d4ecc6961c3bc665ab70c65c11b6c5abd254c57106b6c56e85b2c5535e2bc50159e2c4fea445c4724e40c439c78cc401c7bcc3fbbc62c3c94e1ec3951c46c31a71ffc319c056c30c1d85c2f82f95c2938dd3c2838668c25b793ec1c961a3c1c7c6d9c1a17268c188a4c0bf932072bf604b5fbf203be4bf043721beaa9bedbe46a967be447e4cbe3cff8dbe137c31bd919daabd343ab3bd29a123bc61b383bc493651bbe65413bb004d94baf6b536bac7e909bac266c8ba6412eaba193071b94a71c2b91526ddb8acea46b8a6039ab883a0bab77b7096b7304f88b6b87180b6074455b5f3d32ab54ee1f2b4bc9425b428e0a8b398956eb359fd8c
  | 8, 10 => 0xdf632782df3590d5dec9a6b6ddcd7784dd4e61d9dcdb46dbdcae7700dbe4cf51dbadbba2db9620ccdb8f2f5ddb22e5a3db194a79dac79d07da3e4308da3bba91d9d02d79d98aad38d96314cbd94d664ed8bf007fd8a058a1d886ad6cd85dc771d7cb2525d70629ebd6d9413cd5a17579d56e1b5dd4a43cbbd4950c5cd3c19d67d33ae6d7d3261dd9d2ffd68cd2ef6187d2ef3c3dd292fa8ed170931fd0a04b2cd037d80ccf2bfc21ce88a557cd2c68a3cd221a8ccd12eb77cd087d4bccf611f9ccaea0ebcbf8a2e1cbc2a3a1cb644391cb4cccc0cb1b126ccaff024acacc134fca247a61c9eba3e0c9dc7472c9c5b1c5c8d4d1d4c88e04d1c7b2b977c7a1eb60
  | 8, 11 => 0xf5fca222f589f083f50052a3f4ea3e47f4d53b27f4873ac1f42190f3f3f7ad9df3b5d1abf383df66f3481209f2d2750bf29d48ebf2721ab8f1b3c92ff1585dc2f110d2ecf0fa02bdf0ec9208f0ca0198efa70086ef83ac5cef56e089edd61869ed4cb68ced407379ec87022dec4d3744eb94363ce9c11186e9b49d18e9b0e5b2e98d012ee955a311e90c618ae8b5a93ae8518078e7919837e7484ecae6c5ad87e682d354e646e807e642a797e605e7c2e5ca1755e5b9d19ce5b3348ae4f1973be4c3df4fe48b24f7e39c45fae2b31bb3e2699555e24d3f82e1daa23be1b418c1e18cd7c5e079795be052c65fe02ff8c6e0183b01dfdc66f4df7e4a35df752a01
  | 8, 12 => 0xffdc5800ff42f187feb4916afe9888c1fe2600bafe120a71fdcbb131fdae81a5fcd07d12fc5f5fe7fc519ce6fc481500fbb7c077fbb07c3ffb8c9ad2fb7f6cb6fb7dff07fb692170fb443382fa8ae9a3fa15893bf98822def9305a69f8213c27f7e43a7df7cc7253f7a2ccccf6ba45b7f6b1a46cf6775773f65a6128f649ea54f6288c93
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47dec9a6b6cd087d4bc2f82f95b2f317faac905a35aa179779a31aba409222e7707b9511f56992b6f75c4f4d0e586cdc5d475dbbe83f2081f1343d60ba2eaf1240227957f715d5932113753dcd12859ef0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x62141204003601520400460c1206000000000700000121010000108106dd1601530600000c010100000c510500265002050026015204006314120400000061010000002101000000e101000000a10100460c5204004010420400000411010046015204004614120400411002040046081205001601520600000000020000000000000000000300154c02010000000001000008010200000c01000035041201
  | 1 => 0x210400000c01080000040106000001610400000c01040000015104000001510600000061040000000004000008110500000c51040000080106000000c10400000000080000016105000000a105000000e106000001210500000161060000002105000000a106000000e10500001001050000104104000000610600000c110600001001040000000006000000e104000000a10400000000050062115206
  | 2 => 0x610500001441040000100106000000210600001151060000085105003644020600000c51060000012106000001210400000801040000141104
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4082810204000001010200001810404080
  | 6, 0 => 0x1e1488020047811c1c681020c6090a0c18b141c0050c244070e04386
  | 6, 1 => 0x24185870a008870c18a060e1c68c022078c0c143010e044930210903
  | 6, 2 => 0x245418f1e0401b30680811e04c810e0c398005c10226184961400015
  | 6, 3 => 0xc00e01360408316083980604a950628087284c38f2c3c0931218381
  | 6, 4 => 0xc701011204e0f1e04681063c30f021c7981e604800e147810a18b10
  | 6, 5 => 0x2180801a2030e0e6c280121448f0600303261410724407892a44480
  | 6, 6 => 0x363069c0204c001200f06123ca80261c0031200a9120040923a0441b
  | 6, 7 => 0x604186060ca810c040001a00c080e3c49d1e0409d00802910214f89
  | 6, 8 => 0x928084210240a8f0c142871218a89
  | 7, 0 => 0x521941306689860c713860c183240e4d32548043062e911924218922
  | 7, 1 => 0x6c01864cd19a564c83316084c2f06b832d0cb0c21480d5862e486aa
  | 7, 2 => 0x70457a106dd50606c082a6e0c1b76c34306386c0a10cd551158190a5
  | 7, 3 => 0x3891e0364b81911e8da837af01bb06198864c859a1441d0ba72dc306
  | 7, 4 => 0x6c8e030c19a835a9df9c644033942d52100214dbe0c0d135066c1b0
  | 7, 5 => 0x84d9db50d053af0c1da03561988680fda8f30843062e403213689286
  | 7, 6 => 0x6418baf500da42421a1ba52850b67a85631060cd860e18e0304d9305
  | 7, 7 => 0x58c108306c4b07300cc06483c69078b9cbb62b8c2684c12074291bb6
  | 7, 8 => 0x52a90ab0e3440642691981a90b920619c862004d3a8709bae06718b8
  | 7, 9 => 0x22dcaa85d080866019906203430682848a90c19baa42d9a930669083
  | 7, 10 => 0x62dd10606dc1b24eddb840cdd10384858860c90686430c33162e94a5
  | 7, 11 => 0x6c1da8324dc18612bc18d2adcd800c041890c4468f5a8411850706b1
  | 7, 12 => 0x5cee134380c42406182868a1c686527082526c62242e188836e188a6
  | 7, 13 => 0x2ec81ad50a5824260c9910c1c7b754181860cb23120edc292100e0b9
  | 7, 14 => 0x20e83a17419b3726841030670b830c703134b1d09024c8c210e14821
  | 7, 15 => 0xcddda290e41b51a1ce01060d495428cd830691b8348d9faa008c1c8
  | 7, 16 => 0xed41910cd8b9b0c6c3120cd03bf480c32e49050868c0c3150c0e19a
  | 7, 17 => 0x36cd706420d6441a70d061ac5503360c18768340015618306744daa2
  | 7, 18 => 0x48900210655b0322f19110c1919178ad9036018c2484803030ce2103
  | 7, 19 => 0xc18bae548c1a14a724a1520c3012260c036c21bbc0cad0b8860cea1
  | 7, 20 => 0xede4aa060c31c645cc060cedb216cb92a13884db56f2512106183bf
  | 7, 21 => 0x486909300d8bbc76192a15cb4311626d0900c1c930120d0c206dd221
  | 7, 22 => 0x6c54c3506a898538b9e3c0619a03360d61206fe4036e8430672a9d03
  | 7, 23 => 0x7a18329640c09c0c840326d041ca6f052217a0418356183214219813
  | 7, 24 => 0x7079a9b0c70bb748360835c0dc0376180866edd406620c3356e181c4
  | 7, 25 => 0x908e08326451ab58c83360c91fb86ea0bc3208e12e640c1866e84323
  | 7, 26 => 0xa18330860c1a4547120648b880134d523248b0483626d703600e3a5
  | 7, 27 => 0x6850ba304838612941c9061c3ab0c18181380d09c5c1a42b0cc8321
  | 7, 28 => 0x43101850e0c31256e41930c1923c5819c1342850830c301888848837
  | 7, 29 => 0x761848306e841c62181b148c8183781c3c6868548630ecd3c5a35807
  | 7, 30 => 0x2f041bd1a189860695127380dbab380db065a350c110c46c10615091
  | 7, 31 => 0x6e19c3214d5ba81270321360c1930c9d09b54186c95c4542c2218312
  | 7, 32 => 0x46701c848848af360418652190c9431c4860cd43b176a1e1b4445606
  | 7, 33 => 0xcb4286040dd06350898374921ad48a48b773081a14c199065ad0930
  | 7, 34 => 0x226c30638690bd48a84987e603054311d17826da860c1c3837835c80
  | 7, 35 => 0x62ad2076ef03837add8a10c0c335800c31030190864215b0338194a8
  | 7, 36 => 0x1e70324064d53220ec30136d4b838485097610c92e0c0c3860c70186
  | 7, 37 => 0x236e18c2192c2086240d2218471c03063d625061a1b1
  | 8, 0 => 0x380d0a4485c1a1420d530420c321481922406343324291bc3432df93
  | 8, 1 => 0x69032148850a1540d4834835d83060d8b706921b748dc83793201a1
  | 8, 2 => 0x62fc1a10c0db860641223886d0a16e91b916e0d0ad060d0b86edd4a4
  | 8, 3 => 0x6e8522148dd7214d2d20606952036e35e83560c1a942190b6061dda1
  | 8, 4 => 0x6e186a406d01b806852210e924b70cf10b76eb9baa6e85b836e45b98
  | 8, 5 => 0x6859034905a210d083c842190c822b4da1428508348f10a37edc306
  | 8, 6 => 0x7110866e0dba46cdd22106a920306dd42548852036e850834819203
  | 8, 7 => 0x711bb70cadb83072db2106851ae780c30606913a4060e20342e1ea4
  | 8, 8 => 0x504032642924a40c850b66e901b7430528360dd0b70c9c1b70691fab
  | 8, 9 => 0x6901a1428562d70e4e2a42fcba15c850bc0c15ba1065d0c96ede5a4
  | 8, 10 => 0x74dc337070512142dc18360d9b83420c1830cc01a1461832c0e190ad
  | 8, 11 => 0x6dd22144dd2bd1a0dc2190dd42148ddea10eb920306192033884303
  | 8, 12 => 0xc9033778190a15e841a40ce9b918ed968342181c3488d0a70c19203
  | 8, 13 => 0x42912030c0c1a17285c834a4c32f06c90ae629121242850c44c918c8
  | 8, 14 => 0x59094b706a10b76e9018548850b76ef01b748860836e0dac45685222
  | 8, 15 => 0x48a0383421969144dd2130c0e1c136492217419206929122b0c85483
  | 8, 16 => 0x6e9132f6e196b158850835e0c1b7060c1b706d1aa16e9cba18c0e483
  | 8, 17 => 0x720d0a4420dc9b064ce3542903830e85ba106ddd2624c21064291e98
  | 8, 18 => 0x432c18642ed093460e5b74419a8306483216e8430306f41b74219206
  | 8, 19 => 0x6dd0c3426d0a46e5d20342a9083300d0b76edd0b763095244891083
  | 8, 20 => 0x4219ba13685b8342c0321429122106910a158190a16e0dd37430d234
  | 8, 21 => 0x840dba448413a16c18bab6e865877485db66e4cc350e850a486a429a
  | 8, 22 => 0xc0c3216a9e421480c18330c03b14c0c32e5e0d606420d7064819ba1
  | 8, 23 => 0x6412374235a21431122c4884186420d2244cee1215e90b83720c337
  | 8, 24 => 0xc0c1a46e915832e0c93748458a142852244819b83521833072dda21
  | 8, 25 => 0x6
  | 9, 0 => 0x912376e91ba106910a1420c1a106912036e850b7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 2 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 3 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 4 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 5 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 6 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 7 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 8 => checkCutEntry dom_109 roots_109 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 38 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 38 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_320 : ∀ i, 320 ≤ i → i < 322 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 320 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 322 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320)))))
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
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1109 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 1104 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1109 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400)))) (range_split (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544)))))) (range_split (range_split (range_split (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)) (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672))) (range_split (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816))))) (range_split (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880)) (range_split (range_split z7_896 z7_912) (range_split z7_928 (range_split z7_944 z7_960)))) (range_split (range_split (range_split z7_976 z7_992) (range_split z7_1008 z7_1024)) (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 (range_split z7_1088 z7_1104)))))))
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
private theorem z8_592 : ∀ i, 592 ≤ i → i < 605 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 592 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 605 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432)))) (range_split (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 z8_544) (range_split z8_560 (range_split z8_576 z8_592))))))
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

def target (x : Fin 7 → Bool) : Bool := (340282366683253975643865972768564576256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105366__k11_aux

theorem PEqualNP.Outside.V_meta_105366__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253975643865972768564576256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253975643865972768564576256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105366__k11_aux.upper, PEqualNP.Outside.V_meta_105366__k11_aux.lower⟩
