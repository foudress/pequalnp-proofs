import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101129__k11_aux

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

def dom_112 : Nat := 0x10001000100010001000100010001
def goal_112 : Nat := 0xffffffffffff0000ffff000000000000ffffffffffff0000ffff000000000000
def roots_112 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_106 : Nat := 0x505000005050000050500000505
def goal_106 : Nat := 0xffffffffcc00cc00cc00cc0000000000ffffffffcc00cc00cc00cc0000000000
def roots_106 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffffcc00f0000000ffffcc00f0000000ffffcc00f0000000ffffcc00f0000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffffffffffa0a0ffff000000000000ffffffffffffa0a0ffff000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffffffcc00ffffcc0000000000ffffffffffffcc00ffffcc0000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xffffa0a0ffffa0a0f0000000f0000000ffffa0a0ffffa0a0f0000000f0000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xffffcc00ffffcc00f0000000f0000000ffffcc00ffffcc00f0000000f0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffffff0000ffff0000f0000000ffffffffffff0000ffff0000f0000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffffeca0ffffeca0f0000000f0000000ffffeca0ffffeca0f0000000f0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffeca0eca0cc00cc0000000000ffffffffeca0eca0cc00cc0000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffffa0a0ffff0000f0000000ffffffffffffa0a0ffff0000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffffcc00ffffcc00f0000000ffffffffffffcc00ffffcc00f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffeca0ffffcc00f0000000ffffffffffffeca0ffffcc00f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_112
def pairsG : List (Nat × Nat) := [(16, 48), (16, 80), (32, 48), (32, 96), (64, 80), (64, 96)]
def r1sG : List Nat := [16, 16, 32, 32, 64, 64]
def r2sG : List Nat := [48, 80, 48, 96, 80, 96]
def mpG : Nat := 0x3f
def pool6G : List Nat := [35254171619376]
def xsM : List Nat := roots_112.map (· &&& dom_112)
def goalM : Nat := goal_112 &&& dom_112
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xca5d4b37
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4000400000000000400040000000200000002000000020000000200010001000100010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 113 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc0f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2d5fa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_112 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_112 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_112 == dom_112) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_112 goalM u ys) : RunD dom_112 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_112 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_112 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_112 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_112 roots_112 goal_112 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_112 goal_112 := by
    have h0 : isConstB dom_112 goal_112 = false := by decide +kernel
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

end S_112

theorem low_112 : Lower dom_112 roots_112 goal_112 4 := S_112.noCircuit

namespace S_106
def pairsG : List (Nat × Nat) := [(10, 42), (10, 74), (32, 96), (34, 42), (34, 98), (40, 42), (40, 104), (64, 96), (66, 74), (66, 98), (72, 74), (72, 104)]
def r1sG : List Nat := [10, 10, 32, 34, 34, 40, 40, 64, 66, 66, 72, 72]
def r2sG : List Nat := [42, 74, 96, 42, 98, 42, 104, 96, 74, 98, 74, 104]
def mpG : Nat := 0xfff
def pool6G : List Nat := [72713968953952]
def xsM : List Nat := roots_106.map (· &&& dom_106)
def goalM : Nat := goal_106 &&& dom_106
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6ef1555f
  | 4, 0 => 0x52bf0afa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x50000000500000005000000050080800000808000008080000080941400000000000014140000000200000002000000020000000200505000005050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 107 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331b07c003f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bafd52bfd6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_106 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_106 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_106 == dom_106) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_106 goalM u ys) : RunD dom_106 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_106 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_106 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_106 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_106 roots_106 goal_106 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_106 goal_106 := by
    have h0 : isConstB dom_106 goal_106 = false := by decide +kernel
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

end S_106

theorem low_106 : Lower dom_106 roots_106 goal_106 5 := S_106.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(10, 42), (12, 28), (14, 30), (14, 46), (16, 48), (18, 50), (20, 28), (20, 52), (22, 30), (22, 54), (24, 28), (24, 56), (26, 30), (26, 58), (32, 48), (34, 42), (34, 50), (36, 52), (38, 46), (38, 54), (40, 42), (40, 56), (44, 46), (44, 60)]
def r1sG : List Nat := [10, 12, 14, 14, 16, 18, 20, 20, 22, 22, 24, 24, 26, 26, 32, 34, 34, 36, 38, 38, 40, 40, 44, 44]
def r2sG : List Nat := [42, 28, 30, 46, 48, 50, 28, 52, 30, 54, 28, 56, 30, 58, 48, 42, 50, 52, 46, 54, 42, 56, 46, 60]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [41876168776752, 24250025652252, 41841942343722]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555555500000000aaaa0000aaaa000154015401540154028282828282828284444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000003ff0f03c0fce03ce0db32d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffeab9ab7ff6f4bd4fce17ce5db32d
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 6 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S_62.noCircuit

theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x220022002200220022002200220022, 68, 69), (0x300030003000300030003000300030, 65, 69)] (by decide +kernel) (by decide +kernel) low_112

theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404040404040404040404040404, 40, 42), (0x5000500050005000500050005000500, 34, 42)] (by decide +kernel) (by decide +kernel) low_112

def isoMv_93 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_93 : Lower dom_93 roots_93 goal_93 6 :=
  lower_iso isoMv_93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62

def isoMv_94 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_94 : Lower dom_94 roots_94 goal_94 6 :=
  lower_iso isoMv_94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62

def isoMv_124 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117

namespace S_95
def pairsG : List (Nat × Nat) := [(5, 69), (7, 71), (10, 74), (11, 75), (12, 28), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (16, 80), (17, 81), (18, 82), (19, 83), (20, 28), (20, 84), (21, 29), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 28), (24, 88), (25, 29), (25, 89), (26, 30), (26, 90), (27, 31), (27, 91), (64, 80), (65, 69), (65, 81), (66, 74), (66, 82), (67, 71), (67, 75), (67, 83), (68, 69), (68, 84), (70, 71), (70, 78), (70, 86), (72, 74), (72, 88), (73, 75), (73, 77), (73, 89), (76, 77), (76, 78), (76, 92)]
def r1sG : List Nat := [5, 7, 10, 11, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 64, 65, 65, 66, 66, 67, 67, 67, 68, 68, 70, 70, 70, 72, 72, 73, 73, 73, 76, 76, 76]
def r2sG : List Nat := [69, 71, 74, 75, 28, 29, 77, 30, 78, 31, 79, 80, 81, 82, 83, 28, 84, 29, 85, 30, 86, 31, 87, 28, 88, 29, 89, 30, 90, 31, 91, 80, 69, 81, 74, 82, 71, 75, 83, 69, 84, 71, 78, 86, 74, 88, 75, 77, 89, 77, 78, 92]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [29752367075356, 80354796784208, 77060556801360, 29786727138588, 73732091301962, 73732158410821]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x5988b2a4
  | 6, 0 => 0xb6d73b3083d52acc20ec9bd02045feb6
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f0aaaaaaaa00000000aaaaaaaa0f0f0f0f000000000f0f0f0fffff000000000000ffff0000ff00ff0000000000ff00ff00f0f0a0a000000000f0f0a0a0cccccccc00000000ccccccccffffffff0000000000000000
  | 0, 1 => 0xffff000000000000ffff0000000000000000ffffffffffffaaaa00000000ffffaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x3716a06943716684371064316506
  | 7, 0, 0 => 0x4371606
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0f80007f87f31c0736666566b1f07fff80780c000007ffff800ff0007f8007fc00000007f866300e7c7878678efffff80000000
  | 0, 1 => 0xfffff800007ff000007fffffff1c0737ffffe6b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe8f912aff87f33c2f36666566b1706ed500780c9294afffffab0ff4247faa87fca8b912aff86f345e7c7878678efffffd5557d4f
  | 0, 1 => 0x6d6b50000054f000002aaa82b0bebfbfffffefb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdc0183aa981c673a0c971c4e08bdcc87
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xd
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000aaaa0000aaaa, 68, 69), (0xf0f00000f0f00000f0f00000f0f0, 65, 69)] (by decide +kernel) (by decide +kernel) low_106

namespace S_125
def pairsG : List (Nat × Nat) := [(5, 69), (12, 28), (13, 29), (13, 77), (16, 48), (16, 80), (17, 49), (17, 81), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (32, 48), (32, 96), (33, 49), (33, 97), (36, 52), (36, 100), (37, 53), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (64, 80), (64, 96), (65, 69), (65, 81), (65, 97), (68, 69), (68, 84), (68, 100), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (76, 77), (76, 92), (76, 108)]
def r1sG : List Nat := [5, 12, 13, 13, 16, 16, 17, 17, 20, 20, 20, 21, 21, 21, 24, 24, 24, 25, 25, 25, 32, 32, 33, 33, 36, 36, 37, 37, 40, 40, 41, 41, 44, 44, 45, 45, 64, 64, 65, 65, 65, 68, 68, 68, 72, 72, 73, 73, 73, 76, 76, 76]
def r2sG : List Nat := [69, 28, 29, 77, 48, 80, 49, 81, 28, 52, 84, 29, 53, 85, 28, 56, 88, 29, 57, 89, 48, 96, 49, 97, 52, 100, 53, 101, 56, 104, 57, 105, 60, 108, 61, 109, 80, 96, 69, 81, 97, 69, 84, 100, 88, 104, 77, 89, 105, 77, 92, 108]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [45188581969968, 83671487172636, 23284294639664, 80458043641925, 22180442231088, 40773356116016]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 2
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xab927ca7159f1e9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccce2222222222222222222222222222222cccccccc00000000cccccccc000000033332222333322223333222233332222cccc0000cccc0000cccc0000cccc00033003300330033003300330033003300c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0xf5a39ac6886
  | 7, 0, 0 => 0x2b4706
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | 7 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffff1c1ccccce38cd0000ffff000001c1cccccffffd00000000ffff0ff00ff00fc00ee0e0f0f003f0fffff000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55556db563c3ccccce38cd9292ffff492507d7dddddfffff49495555ffff6ff00ff00fc90ee4e4f0f027f0fffffaaaa924a9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 5 => 1
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x3bcbf8aa
  | 6, 0 => 0xce189fc0c3e03a50aa938d8773bf584e7330ab094f5118b4328aca9e27f2bb88
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x7c6d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 1 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 2 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 2 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 0 = true)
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
def pairsG : List (Nat × Nat) := [(10, 42), (10, 74), (12, 28), (14, 30), (14, 46), (14, 78), (16, 48), (16, 80), (18, 50), (18, 82), (20, 28), (20, 52), (20, 84), (22, 30), (22, 54), (22, 86), (24, 28), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (32, 48), (32, 96), (34, 42), (34, 50), (34, 98), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (40, 42), (40, 56), (40, 104), (44, 46), (44, 60), (44, 108), (64, 80), (64, 96), (66, 74), (66, 82), (66, 98), (68, 84), (68, 100), (70, 78), (70, 86), (70, 102), (72, 74), (72, 88), (72, 104), (76, 78), (76, 92), (76, 108)]
def r1sG : List Nat := [10, 10, 12, 14, 14, 14, 16, 16, 18, 18, 20, 20, 20, 22, 22, 22, 24, 24, 24, 26, 26, 26, 32, 32, 34, 34, 34, 36, 36, 38, 38, 38, 40, 40, 40, 44, 44, 44, 64, 64, 66, 66, 66, 68, 68, 70, 70, 70, 72, 72, 72, 76, 76, 76]
def r2sG : List Nat := [42, 74, 28, 30, 46, 78, 48, 80, 50, 82, 28, 52, 84, 30, 54, 86, 28, 56, 88, 30, 58, 90, 48, 96, 42, 50, 98, 52, 100, 46, 54, 102, 42, 56, 104, 46, 60, 108, 80, 96, 74, 82, 98, 84, 100, 78, 86, 102, 74, 88, 104, 78, 92, 108]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [48439921106986, 41877111853104, 77060542962768, 48473641201692, 83623754227786, 37495302396976, 77129262443104, 24250025652252, 83658552266780, 41841942343722]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 5
  | 6 => 32
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xbea146236313682b57afe04053f045694ef65483
  | 6, 0 => 0xe7bafe93dbd81d71d53f521eccbbaca8b89e9900b8114d91adb1ba19abe7c392a3f439e9913b3ad78a80f07c5e2e1a3a511fe7ae4d1af1494683e52e44f65daf437cc8c93a9f44d435b991902f2285752ef312842cc3c1982b9afc0525e0acf8233de51b1ef64d291991586416bd8a3611c399500794ed70052925b2047586ce
  | 7, 0 => 0xfb022fcef1c05751ef1d8f74d37497c9c9dcc0d19ea5623e989b57018ed5037683f0f7ea63fab46e635d6ed1606222844900c2cb3b20f4e134e3af2317d70c3014e06d2401993be9
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a155555555400140015555555540014002aaaaaaaaaaaaaaaaaaaaaaa8000000055555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000140014001400140014001400140014002200220022002200220022002200220055555555555555550000000000000000
  | 0, 1 => 0x2222222222222222222222222222222354015401540154015401540154015402222222222222222222222222222222200000000050505050000000005050505aaaa8888aaaa8888aaaa8888aaaa8889414141414141414141414141414141400000000000000002aaaaaaaaaaaaaaad5004400550044005500440055004400
  | 0, 2 => 0xaaaaaaaaa0a00000aaaaaaaaa0a0000001540154015401540154015401540154282828282828282828282828282828280000000555555550000000055555555aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a000015554000155540001555400015556aaaaaaaa82828282aaaaaaaa828282800001111000011110000111100001111
  | 0, 3 => 0x2aaaaaaaaaaaaaaaaaaa80002aaa800055555500555555005555550055555500aaaaaaaa88888888aaaaaaaa8888888955555555540154015555555554015402828000028280000282800002828000055554400555544005555440055554400
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x920d0a5024831054041a0e05018830814a4188206
  | 6, 0, 0 => 0x5c837340c0891cd90180922c6e5301241a9b66000831040a01b9b5a0181320dcd0301241b84d60248e5364c08906e7818041b9500300c41b9a062906e1340e04906e53d8041b9ac03008b1a1406
  | 6, 0, 1 => 0x11635580c0d106a081804536d20301241bb2d62906ecb40e04906e505804729f2030123729b462906e5040e02606e50180020d0a02808e5064060106e3840c08916370181120db603006e3b6806
  | 7, 0, 0 => 0x11ca6c80c020dca7818041b9b5036883729a070106ecb40c458dca681c041b9410313a3729a072706e5340e08906e68180920dca6b6c83729a072906e5340e41b8ea681c041b94d03008b1b9406
  | 7, 0, 1 => 0x41a9b6030083709a06
  | 8, 0, 0 => 0x83729a06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 39
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffe3e003f0f38003fffc0003cffffffff0000000003fffc0000000000000ffff03800380000003c00000000e000effffc000000000
  | 0, 1 => 0xfc63fc631c7313f003f003f003f039c039ce38cec707c0003f03c3039c039cffffef8f838f800fc3c0000fffffffffc00000003f003b
  | 0, 2 => 0xffff03f0000ffc0ffc0ffc01c1f1c1ffc0f0ffffc0003fffffffffffff03f0f3fffffffc0003fe3e0ffff03f0f3f18ff18c00004
  | 0, 3 => 0xffff0000ffff03f003f003fffff039cffffe38ceff003fffff003f0000000003f00000000003ffffb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff3f2b7fafbcb4bfffdb6d7dffffffffdb6fce494bfffd2495149294929ffff33820382009243c24842484e080effffe494a492a2
  | 0, 1 => 0xd863d8631c7313f213f213f243f279c279ce38cec30340002402826fbd6fbdffffff8f838f809fc3c00006dad6db575b211b213f243f
  | 0, 2 => 0xd372ffff6ff5740dec0dec0dbc01c1f1c1fd80f0db6b40002db6aefffffffffffffedb5adb5800033f3f2ffff6ff5f6410a410800000
  | 0, 3 => 0xffffdb7bffffbbf6b7f6b7fffffb7deffffebadeffb5bfffff6d7f4120412027f031b6b5b6b7fffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 30 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 30 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 30 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 30 then wireAt i else 0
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
  | 5 => 18
  | 6 => 68
  | 7 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc3959bf0bcd2ef22a7d938749ff7da719dcd79c591e12b098a80f07c7de765da64be12cc5ce239c156a0342a3f7d44293c3d55713ad8948233c9960d1c97668e0e3bda59093034d4
  | 6, 0 => 0xef1d8f74e42f692ee40e2048df64ab5bde792616dbd65e39d7e219fbd7dcbb9cd3864eabd37497c9cbfd79a1c9dcc0d1bc5ec00fbc2eda11b9965a73b6958f96b05481f6affe837ba7c69533a44baa91a419e321a1ca295c989b570189e759d38870eb76855425c683f0f7ea8329b9df7ebd19ab78a8109f74da41bc72d87951721a0e6b6a12ba9467b02c59672c3e1666e4770a64bac1cc60d0e217609abe926062228459c88df7572f81a651a432014900c2cb47d0e34d40b4aaa738ed4b973238b51c2c20693b24038aed20b6c2f51ef183e11d37a65c17bcb809162fb28f14e06d2411d0d4880e5f896b0b71c0cb07abe1c701e0ab3201993be90114de3f
  | 6, 1 => 0xfba11f5bfb022fcef696dadaf1c05751
  | 7, 0 => 0xffa47019ce630649c4b9451abe7047f6afb03a38a6db651591edaff87d931250743552236b3ea21160b05f565f44859745cf79b544996c48407e18382ebb9d352cdfff6127880699183a16db112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x14010008203004060081800028020200008208080001000041040600808410180206000082080c0101
  | 6, 0 => 0x200008000080000000070040c0001000030000a000000001000030000800010000100002000060000400020000400002000000001000040000000000000080001000040000c000080005
  | 6, 1 => 0x20000a0080800030000200004000100002000000000000008000300005004000001000010000400008000080003000020000800018000200004000040000000030000400000000000001
  | 6, 2 => 0x600008000180003
  | 7, 0 => 0x60000c0002000000000a0000400028000300004000100000000000000200008000080000000040000c000100000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_106 roots_106 5 s ws hint
  | 2 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 5 => checkCutEntry dom_94 roots_94 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(5, 69), (7, 71), (10, 42), (10, 74), (11, 43), (11, 75), (12, 28), (13, 29), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 48), (16, 80), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 48), (32, 96), (33, 49), (33, 97), (34, 42), (34, 50), (34, 98), (35, 43), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 42), (40, 56), (40, 104), (41, 43), (41, 57), (41, 105), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (64, 80), (64, 96), (65, 69), (65, 81), (65, 97), (66, 74), (66, 82), (66, 98), (67, 71), (67, 75), (67, 83), (67, 99), (68, 69), (68, 84), (68, 100), (70, 71), (70, 78), (70, 86), (70, 102), (72, 74), (72, 88), (72, 104), (73, 75), (73, 77), (73, 89), (73, 105), (76, 77), (76, 78), (76, 92), (76, 108)]
def r1sG : List Nat := [5, 7, 10, 10, 11, 11, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 44, 44, 44, 45, 45, 45, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67, 67, 68, 68, 68, 70, 70, 70, 70, 72, 72, 72, 73, 73, 73, 73, 76, 76, 76, 76]
def r2sG : List Nat := [69, 71, 42, 74, 43, 75, 28, 29, 77, 30, 46, 78, 31, 47, 79, 48, 80, 49, 81, 50, 82, 51, 83, 28, 52, 84, 29, 53, 85, 30, 54, 86, 31, 55, 87, 28, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 48, 96, 49, 97, 42, 50, 98, 43, 51, 99, 52, 100, 53, 101, 46, 54, 102, 47, 55, 103, 42, 56, 104, 43, 57, 105, 46, 60, 108, 47, 61, 109, 80, 96, 69, 81, 97, 74, 82, 98, 71, 75, 83, 99, 69, 84, 100, 71, 78, 86, 102, 74, 88, 104, 75, 77, 89, 105, 77, 78, 92, 108]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [42979992149040, 80329531088970, 73766518149189, 29786727138588, 41877061587248, 83680077107228, 83654207490588, 49543677370410, 73817857607008, 48473658044700, 29752367075356, 71627426114144, 49595115982876, 42945765716010, 77129277195616, 83675682260252, 25353849024540, 29752367079452, 42997172018224, 73732158410823, 38600001474608, 73732362414666, 42946657935402]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 9
  | 6 => 137
  | 7 => 518
  | 8 => 367
  | 9 => 36
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xeeea63c9d356aade97f680cd6fd5a79257f92ff1526b671525975ce91f4070e1185f3ed4
  | 6, 0 => 0x717ed2f86f3533fc6bc3b4a36abb9b606a05849065e9648f659cfbd35a75ad3758cde0935867eb1e56635e3a55c0d6e35397cc1e514490d850c1143e500d76f44945f1d6478a9e5746eba7dc469df1b042bee8c341efd6283dbe216e3d971e883b8f33c438bd23263701c37135ac618c337b22f330de242f30d8569630ad07582ec17a0f2d0dbfb12cf927352abbfa672a23d2fb27ec9db927a21e8626d3a1a92500dc122230056d215b8af12119b53a1fce050f1ad8c3a31a9ca9d2190d476518d08fb716f2102014676c1d1227029f11dc836c101026180e47d33e0dfd540b0cd4f38d0c28f2e30bb430b00b3dc79f09679c880679224c025df75d021bf887
  | 6, 1 => 0xeeb89c54ebf91efbe704dad0e5ec4b12df9a211adcd1d533db3b7b18da3d1e22d7cfcc18d75a203ed4ffd644d22b5e40d12d4ba0cf44b7efcd57534ac97823e9c8ae851fc564f4c9c50810aec4778308c38748c0c3529e5dc260a681c1cf1e82c0c74db5bf197659bb591ff6b96108cfb746f5c4b718cf6ab57adba9b367c663b2f29eecb1dda340b19bac48b0e7239dac0054b3a551b534a11821d49d7ed92d9ca1469196aa3f2395d93f93942e0aa4903026ef8d3f885f8b6da1058b6885af892a8a558649b84d858dde8384c117d7849ab8868266cddd8065bf2d7c8fc5cc7950d1e778ad0dbe77590df4757cb6ad7532377a74540fe973d91cf272c421ce
  | 6, 2 => 0xff7a7b64fcfa5a9efa01b442f8d48060f8111cecf6d445f7f5b6d2f2f5782c85f198fd24
  | 7, 0 => 0x2014f6c61fdd55ed1eeae19e1c98c68b1c9097a41c4519d01b4e9a2d19fed26a19e806531960133a193f4ae4188ddd57186ae17d179f56e0162a77ff1610978314415da41385109f124b489e10c61fff10856c47107ee145106f59aa1055792e0ff44ca10edc26a30ea5a4eb0e68cf550e586b1a0e150fb00da8d0900d9a904f0d07549a0c902a490bfe21200befe3130b4e86960b47ee570b37ca880aec1de60ac3c2f00a899ff40a7c97ac0a35e04f0a2be99009c30b57089a90f10891d3ec086cb65f08224db208188a6807e64fbd067fba6506477c680588ff1304d477b602c735ee02672f5d025a1f4102225ac90217f6ea00e6e354008f0d73002c6138
  | 7, 1 => 0x3a04e49639ac2e7f3944da0538087fa7353188ad34dbcbf634b07cb8347ab70e346607f8343c0d4d33abf1fe339b81943315346132c67f74328181fc327dfa05325632be31fd01b231a9ccd5318250eb313c68f530fc9c9530ce41f730c187482f3605002f324b102ea2529b2cd75c972cc663a72caedf972c9b14692c1954252bf013192bba257a2b92fb262b895bc02adb17f52ad8a0572aaf751729c92c4f2909426c28e7344628c575b7286a1f7327daf61927d81af0275bfc03274327e32736b71326fe791626d3a1a92634f4c4252cdb81251ff9a0250f809b249642cc23ec7f8923daaaca2304fb0d22d2918722b8d0112224a6842192358f20a80a58
  | 7, 2 => 0x5462dc1653387eaa52b2bba4526a3fa452411d3d51ea0e2251b39943515f6346510786b5508fed595053c1a2504b4d284fdab0ff4fabcb124f594f494f2f8ef04e2736234de81f684d65dc454caf214f4c1887cc4b6671c54b526d134aa167104a77870c498ee983498c6bec496638ed491cf7d248c46ed548471d1647fa2491478ac8f9478a9e5747424c904523356844d9a7ee43f6006e43bbf7bb436df6ca434e2aa442a4456942a3cf6d428bfec1421faba541c196ce417fc09441774a6940a42f694094529b404389863f8ec7693f77786e3f674cd43e9ab4e33d87d9ec3d6d90453d3f3b3e3ced208a3cc78af23c5f2e903b997b553b41eb9b3a8e2688
  | 7, 3 => 0x75997a1073cf131873c50db8739859d47279e44271fc54b271f18ee771be8363716ac3be711b939b70e098dc708c04e0705eacfd703d20ac6fdf303b6fcc1afd6facc9a36e93a4626e6c0d696b5863be6b12ba756a43689a69fd81c768fe19c468ced8fa67f9d05c67f50e0766e948406641906a63face0463b00b98630a18df62fa3f296278937c62551a0361e3f17d61d0533a60fa863460c25929601e4982601b9ea35ed23b835ec9502f5e5638f35e248cf35c6f06355c03a08b5bf9ce315bf8e8495ba7b3515aaa0b0859f6191759e6eac6593190ac58b6388d5706c12f56fc613d56f3dd4b563011c755e5f96d5595cf545592c8a4551d04a654c4899e
  | 7, 4 => 0x965f42d89659883f95ffada995d7360a952370f793ff3e459329b468926503fb91d2904991c74ca491a1805b90fe0fbe9046f121901c17b58ffa59268fe027e38f7116658f6852a28f4736618f0fd9888ebddac68e756af48deca7278cd964bb8a5080b98a4ac10c8a36db318a222c1b89b5f810883da61f883a1e28880cee86875bae1686e9adc2867a5c8e8659c031859514ce8469348d845e76be83bc0cd48395fa12828287ca826b03ba820eea9381d05a278150ff1981039ef480fa3ff2806b993a801b1e797ea358697e0913087d7fd5b67cff4c067cae5f377c8fc5cc7c53cc3e7c0960437bf4613e7a9de77479f31e1879c0691e79802c0d796d353b
  | 7, 5 => 0xbb83c426bb424277bb1f6992bae25455bac8d4ddb9a207dcb8e87cb2b7bd2ff4b7b5fe2fb6fcd834b6f6144cb6925245b68e32b8b633bef0b5e996d6b5b8f130b55bb435b54488cab50cda0bb49bca52b3c3315ab2b322e4b2b0923cb24dfd10b20a6775b0281313aee0abfdae725cb0ad0468fbac9dfb1eac9d4b7eac5bd2c7ac574cb8aba21d90a6c3aad8a674345ca5fdff43a5eb437ea500c3e0a323c780a2feb719a2c6791ca257ab6aa1e14259a0c97d86a0c03e8aa098f66ea03c146b9f7181e09e36d2649e0341399b92527f9afabf3e9a8db0ae9a3e723999ed0e1c99dcb4f398bf734198935c5e984822e49831800497826af9971b8fdd966ae86f
  | 7, 6 => 0xd6eabb9ed62b2b33d52311f0d43a9942d40d082cd4035e0ad3c5372bd3678eead34d1e49d1a91410d15ac8aad140e82ed0f9b3c2d0e504acd045cd86d0298d22cf007eb0cefcf6b9cd7b9949cd54f7cccd12cf75cc669e25cbdc9702cbaf31f0cb761153cb628f66cb214f4fcaf15b03ca3efc4eca3a0df8c945605bc92ddc4bc8df6f7dc8df542ac87af868c83d4718c7fd67a1c7f9e1a0c7508212c72e71cbc6d7b7bec6a2402cc67ed741c620ae6ec5b7c08ec56630fac45e17b7c4198dc8c3529e5dc3246cf4c2cf61aec1dda3bfc17e92afc1773b38c138de42c0659019bf83f7c1bf198673be901873be4ea189be459940bc6486b8bc5c52a1bbc3745a
  | 7, 7 => 0xfba767a1fb0084e5fa979d7ffa06cc4ff8db5caff8876c37f7d4f535f7215584f67c62adf62f1631f5353541f4c404daf44badfaf4041af7f264f621f154f514ee8de4b7edb1d2a7eb935a2deae0e860ea3b46d8e9f0726be9d2a346e956365ee7c907a3e7962871e5d83bd8e5d3c32de5abbc3ae4d20265e3452758e2279065e1a4f3d6e1a2321ce0a04c60e02fe6a6df75648adf565032de50faa1de409382de3f65c5de02e232dd4c2fc8dd455094dd416c6add2b985edd17d239dccb7daedcc2863adcc11cffdc40dd8fdc33cd8bdc198727dbe64988db7d4b5cd9ec8cf9d9c529f5d967179bd9521e35d7f90f4ad7c0e84fd7b888aed75e0c44d715d519
  | 7, 8 => 0xffcb5020fe50734cfd942647fcf7da3dfcc1acf4fc160255
  | 8, 0 => 0x34a6bbf3348ca9593415ef493380ffa732d3b4783271372f326090e2316461b03158e5f730bd70412eeb9d9e2ecb0af82e8161812e4ff8b42dba14ed2d137bb42c6d94d32ad6a3842a23fcd82a134ad928e43b1e28d33cda25eb3ab625050bbd24582c8423d4433c22643afd211ed87820d44a151f5f298b1cf51ab41c8ec7671c4397801a69146e19056fde1827512417f479d31783eafc1634e8be15ecdf7b14e4c63813e03d4013525e141297dbf812034bf410cf47f71063e3d8100ddd37100673930f6354fd0f4b63b70c3965cf0b006cfe0a1fa6d60861fe1d072f7f9a066f95b704782a1602c61e3b02794b7801fbde780163536b00672439001a2430
  | 8, 1 => 0x5ed814615e76f40d5e46c38d5e10b92b5dd1ec855d220a4f5cf92bd15c09abb45b104e755b0a368f5a659f515a3189ca59f6191759ad0f6d59287c4758afec95582b812f57273c375627727b555817c95464510052ffcd5b52f4ce4052c743405287781552307e335193eedc5148bef54fd860234ef8d9b44d2c78994c5c6bea4bda97b44bb054c5488128734763d5124747e7a847311ff74729fcca46a7880d454ab35b451304ac44a1f91243a7e3b54210a9cf416b83fa4129e34b40cb005240bb73743fa2db913ea9d6383e70b6583d6ce5633d6725923b20111c39a231d33969f3d638b598033758d8c136703f8936703943360b263135ca05f6351f4ba5
  | 8, 2 => 0x8379858d82912c53815e91d780761e007e439ce07e29b6107e29734e7dd906fd7dc3de7e7dbe67387caee35a7be224367b6994847b4f81ea7a4a86af796de2c77845acd6781bbe8877a9b5ef7718055975f5044775ae762f7551ef9774e40e3c74a65cec73e2a59b73d65445739aba4d737e3fee736600f47289c442728000f8726fb1a8709007b3702538916f3bee466e6463096ddf9bf86ddf391b6ccea5ed6af684036aad1ab569a020e9698745fb691c354e67fe436467e462e8679d2e7c67887f6666a00faf65c297b665a3f96a65a07173641f14036342d33f62fb68196256236e6252acaa61c4ca096170563460de9ed75fe8db155fdbcaf95fd15705
  | 8, 3 => 0xb12b8a76b0a24d24ac857047abd6dc81aba938e9aba72f48aaab0016aa2928b5a8a06769a8836763a7699ab9a69ea38aa50c4a0fa43e0b09a3a5a005a2dc573ea23a47c4a22ad984a12d1aaea1227608a01ea3699fdffdca9dbed3489d4346a79c8471599c702a6a9b35b8879ac5a49b9a24df759a1ae87b99f35381999d40fd9917c9339856c76d980b9786973ed327971b78fa95b644f093ef512a9247594f92251e76913ca0a8913b183990bb5efa9016997d8f76f72b8e53f6198e158a828d0962348c39ef2c8c2c63ac8bf9ac1f8bd8affb8bd5dd3d8b0f80e88a59084f890870db887fc317869920c38679d8ee863e8dca85d3cf8784554d618429fe23
  | 8, 4 => 0xdf7e4a35df632782df333469deea97d0ded08536dd836026dd2676c2dc63cb42dbfc84aadb9cc1d4db6181a4db194a79da117184d92f797bd90dbaecd909a4cbd8bf007fd8233b4ed76b586dd7575791d744e4e4d6324223d53e2f9dd3e2b5f8d303e22acf7e006acf2a06eacc5e2bf6cb9ed109cb61fcc4cb53f772cb29cfb9caa8a944c8f9ad78c5abd77cc57e8c6bc4d96a24c4c3a943c33e8f23c2e1d632c2938dd3c2797b39c1c7c6d9c1666d39c15b53dbc01f313fbf6fd654bf45b7d7bf05185fbceb6dddbcd86f7ebc61b383bb004d94bad1e529ba7e2584b8a6039ab7f3667ab7304f88b6e81122b6cc9902b6b87180b2eae545b2de2e72b1f214e7
  | 8, 5 => 0xffa1947eff8781e4fea82cddfe9888c1fe1aa226fcfd74c7fc53be82fbd7cab9fb8c9ad2fb615ed6fa3b72c5f80e543ff7e6fda7f7705476f5d284e5f4e5aef1f43ab31cf3af6996f2d80fa1f1551f9cf0c136c1efd70c9eef56e089ef463ff4edc89cd9edaebc5ded529dd5eb6e52dfe956365ee7ab016fe7489cb8e715d5c7e6f73c5ce6666fb2e5d309aae5439b84e4ee52bee3db6be9e27ec387e25122e0e17f6a1ee144e1cae06c94e1dffc3c88dff6d8e6dfc0728cdf80c0bc
  | 9, 0 => 0xf4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2c45d8fa7b777c4cfb398956eac905a35aa83b7fa904481bd867a875885e9baae7be7163e6992b6f751755fe34d8b8bdc4328eb013d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe4227957f71acd78dd1467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffffffff0f0f0f0fffffffff0f0f0f0ffffcc00ffffcc00ffffcc00ffffcc00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffffffff0a0e0a0fffffffff0a0e0a0ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffffffffffa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0f0a0e0a0f0a0e0a0f0a0e0a0f0a0e0a000000000ffffffff00000000ffffffffffffcc00ffffcc00ffffcc0000000000ff000000ff000000ff000000ff000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff000000ffffffffff000000
  | 0, 2 => 0xccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaffffffffffffffffffffccccffffccccffffccccffffccccff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f000f000f000f000cc00cc00cc00cc00cc00cc00cc00cc00fffffffff0f0a0a0fffffffff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 0, 3 => 0xffffffffff00ff00ffffffffff00ff0000ff00ff00ff00ff00ff00ff00ff00ff0000ffff0000ffff0000ffff0000ffffffffaaaaf0f0a0a0ffffaaaaf0f0a0a033333333333333333333333333333333ffffffffaaaaaaaaffffffffaaaaaaaa5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5f
  | 0, 4 => 0xffffffffffffffffffffffff00000000ffaaeeaaffaaeeaaffaaeeaaffaaeeaaaaaaaaaaa0a0a0a0fffffffff0f0f0f0ffffffffffaaeeaaffffffffffaaeeaaffffffffffff0000ffffffff00000000ffffffffffffffffffff0000ffff0000ffff0000ffff0000ff000000ff000000ffff0000ff000000ffff0000ff000000
  | 0, 5 => 0xa0a0a0a0a0a0a0a0f0f0a0a0f0f0a0a0000000000000ffff00000000ffffffffffff0000ffff00000000ffff0000fffffc00cc00fc00cc00fc00cc00fc00cc00ffffffffffffaaaaffffffffaaaaaaaaffffffffffffffffff000000ff000000ffffffffa0a0a0a0fffffffff0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 6 => 0xffff0000ffffa0a0a0a0a0a0a0a0f0a0f0a0f0a0f0a000000000555555550000000055555555fffffffff0a0a0a0fffffffff0a0a0a0ffffaaaaffffaaaaffffaaaaffffaaaa000033ff000033ff000033ff000033ffffffffffaaaaaaaa000000000000000000ff33ff00ff33ff00ff33ff00ff33ff
  | 0, 7 => 0xffff0000ffff0000ffff0000ff000000ff00cc00fc00cc00ff00cc00fc00cc0000003333000033330000333300003333ffffeeaaffffeeaaffffeeaaffffeeaaf0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0f0f0e0a0f0f0e0a0f0f0e0a0f0f0e0a0ffffffffffffaaaaffffffff00000000000000000f0f0f0f000000000f0f0f0f
  | 0, 8 => 0xffffaaaaffffaaaaff00aa00ff00aa00fffffffff0f0f0f0ff00ff00f000f000ffffcc00ffffcc00ff00cc00ff00cc00ff00ff00ff00ff0000ff00ff00ff00ffffffffffffffffffff00ff00ff00ff00ffffffff00000000ffffcccc00000000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffffffffffffaaaaffffffffffffaaaa
  | 0, 9 => 0xffccccccffccccccffccccccffccccccfffffffff0f0f0f0fffffffff000f000cc00cc00cc00cc00ff00cc00ff00cc00000000000f0f5f5f000000000f0f5f5fff0000ffff0000ffff0000ffff0000ffffffcc00ff00cc00ffffcc00ff00cc00f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffffffffffffff0f0fffffffff0f0f0f0
  | 0, 10 => 0xccccccccccccccccccccccccffffffffaaaaaaaaafafafafaaaaaaaaafafafafff00ff00ff00ff000000000000000000ffffffccffffffccffffffccffffffccfafaaaaafafaaaaafafaaaaafafaaaaaccffccffccffccffccffccffccffccfffffffffffffffffff0f0f0f0f0f0f0f0ffff0000ffff00000000000000000000
  | 0, 11 => 0xcccccccccccccccccccccccc00000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffff00ffffff00ffff0000ffff0000fffffffffffffffff000f000f000f000ffffccccfcfcccccffffccccfcfcccccfc00fc00fc00fc00fc00fc00fc00fc00cccccc00cccccc00cccccc00cccccc00
  | 0, 12 => 0xff00ff33ff00ff33ff00ff33ff00ff33afafafafafafafafafafafafafafafaf0000cccc0000cccc0000cccc0000ccccffffff00ffffff00ffffff00ffffff00fff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000fcfcccccfcfcccccfcfcccccfcfcccccffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 0, 13 => 0xff00ee00ff00ee00ff00ee00ff00ee000f0f0f0f0f0f0f0f0f0f00000f0f0000ffffffffffff0000ffffffffffff000000005555000055550000555500005555ffffff00ffffff00ff00ff00ff00ff00cccccc00cccccc00cc00cc00cc00cc00fffffffff0f0f0f0ffff0000f0f00000ffffffffffffffffcccccccccccccccc
  | 0, 14 => 0xffffffff0f0f0f0fffffffff0f0f0f0fffff0000ffff0000ffff0000f0f0000033003300330033003300330033003300f0f0f0f0f0f0f0f0f0f00000f0f00000ffffccccffffccccccccccccccccccccccccccccccccccccffffccccffffccccffffccccffffcccc0000000000000000000000000000000000ff00ff00ff00ff
  | 0, 15 => 0xccccccccccffccffccccccccccffccffffff3300ffff3300ffff3300ffff3300ffffaaaaffffaaaa0000000000000000aaaaaaaaaaaaaaaaaaffaaffaaffaaff00ff00cc00ff00cc00ff00cc00ff00ccff00ff00fc00fc00ff00ff00fc00fc00ff00ff00ff00cc00ff00ff00ff00cc00ffffffffffffffffff00cc00ff00cc00
  | 1, 0 => 0x33333300333333003333330033333300fffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f00000000000000000cccccc88cccccc88cccccc88cccccc88ffffcc00ffffcc00cc00cc00cc00cc00fffffffff0f0f0f0ffffffff00000000ccffccffccffccffcccccccccccccccccccccccccccccccccc00cc00cc00cc00
  | 1, 1 => 0xcccccccccc00cc00cccccccccc00cc000000ffff0000aaaa0000ffff0000aaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffffffccccffffffffffffccccafafafafafafafafaaaaaaaaaaaaaaaafffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000
  | 1, 2 => 0xaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffccccccccccccccccccffccffccffccfffffffffffff0fff0fffffffffff0fff0ff00ff00f000f000ff00ff00f000f00000000000000055550000000000005555fffffcfcfffffcfcfffffcfcfffffcfcffffccccffffccccffffcccc00000000
  | 1, 3 => 0xffffffffffffffffffffccccffffcccc0000333300003333333333333333333333333333333333333300330033003300fffffffffafaaaaafffffffffafaaaaaffffffffccccccccffffffffcccccccc0f0f0f0f0f0f0f0f0f000f000f000f00ffffeeeeffffeeeeffffeeeeffffeeeeffffaaaafafaaaaaffffaaaafafaaaaa
  | 1, 4 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0f0f0f0f0f0f0f0f0f0fff0fff0fff0ffaaffaaaaaaffaaaaaaffaaaaaaffaaaaffffffffffffaaaaffff0000ffff0000ff00ff00ff00ff00ff00cc00ff00cc00ffffffffffffffffffffffffff00ff00f0f0f0f0f0f0f0f00000000000000000
  | 1, 5 => 0xff00ff00ff00ff00aaaaaaaaaaaaaaaaffaaffaaffaaffaa000000ff000000ff000000ff000000ffffffccccffffccccff00cc00ff00cc003333333333003300333333333300330000ff000000ff000000ff000000ff0000ffffffffffaaaaaaffffffffffaaaaaaaaaaaaaaaaaaaaaafafafafafafafafa
  | 1, 6 => 0xffffffffffffffffffffaaaaffffaaaa000000ff000000ff00ff00ff00ff00fffffffffffffffffff0f0a0a0f0f0a0a0aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbfffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00ffafafafafafafafaf0000000000000000ffffffffff00cc00ffffffffff00cc00
  | 1, 7 => 0xfffffffffffff0f0fffffffffffff0f0ffff0000f0f00000ffff0000f0f00000f0f0f0f0f0f0f0f0f0f0fffff0f0ffffff00ff00ff00ff00ff00ff00f000f0003333333333333333333333330000000000000000000000000f0f0f0f0f0f0f0fffffffaaffffffaaffffffaaffffffaaf0fff0f0f0fff0f0f0fff0f0f0fff0f0
  | 1, 8 => 0xffffffffeeeeeeeeffffffffeeeeeeeeffccffccffccffccffccffccffccffccfffffffff0f0f0f0fffffffff0f00000ff00fc00ff00fc00ff00fc00ff00fc00aaaaaaaaaaaaaaaaafafafafafafafafffffccccff00cc00ffffccccff00cc00ccffccccccffccccccffccccccffccccaaaaaaaaaaaaaaaaaaaaaaaaffffffff
  | 1, 9 => 0xf0f0f0f0f0f0f0f000000000000000000000000000000003333333333333333000000000000ffff000000000000ffffffffffffffccffccffffffffffccffcc000000000000000000000000ffffffff0000000000000000f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc0000000000000000ffff0000ffff0000
  | 1, 10 => 0xffffffffffffffffffccffccffccffccfffffffffafafafafffffffffafafafaffffffffffffff00ffffffffffffff0000ff00ff00ff00ff0000000000000000fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffffffffff00ff00ffffffff000000000000ff000000ff000000ff000000ff00
  | 1, 11 => 0xfffffffffcfcfcfcfffffffffcfcfcfcffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffffffffffffffffffffffffaaaaaaaafffffff0fffffff0fffffff0fffffff0ffffffffffaaffaaffffffffffaaffaa0000ffff0000ffff0000000000000000fffffffff0f00000fffffffff0f00000
  | 1, 12 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffffffffff0fff0fff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xf0302010d5000201100c0050011030201005000f030201105000f0302010e50002010d0c005030b0a090500600080706050050004030201005
  | 6, 0, 0 => 0xf0302140e126000306200905006001f03021012006000310171e1d00600031c02171e006000f03140e171d6000314101b1d00600031c02141b006001a03060a09006000f03021417196000f03021417186000f11030214176001603020109006000003020110005001103150214006000f03021312056
  | 6, 0, 1 => 0xf02140e170c60003062a0905006000214101b0c006001a0301091d006000f29030214176000f031410171d6000f031c021417600020109050c006001a03020128006000306021305006001127021417006000f03022601096002503021417006002403020109006002322140912056000306210905006
  | 6, 0, 2 => 0x33302131200600070302010500600031312051d006000f021410170c600030a09053200600030201090031600150214100c006000f03020905306000f0302142f1760022140917052e60003140917052d600022c09050c006002b232214091762703060a0905007000210171e0c006000f03021410126
  | 6, 0, 3 => 0xf030109051d600021417180c006000f0302010528600030201053800600231409170537600032601091d00600021312050c006000f03021436176001103021412006000302010935006000703022c05006003403021417006000f03060a0905600072322141705600030602141000600110314171d006
  | 6, 0, 4 => 0xf25030214176001a2322140917600000302010d00500033302093000600022601090c00600030905301d006000315020110006001a03020109006000f0302143b17600080702120500600030602143a00600031410121d00600031c021412006000739021417006000f0333020109600160f030201096
  | 6, 0, 5 => 0x302431012006004202010905006000f0302140e1b6000f07030201056000f0302144117600070302260100600020905300c00600400302010900600033f091205006000703023e0500600030214103d00600021410120c006000f020109050c600033c060a09006001410171d0c006001a03022c09006
  | 6, 0, 6 => 0x48232214170560002140e170c00600030247091200600031502101e006000302461205006000f03020109056000f031502140e6000703020530006002903021417006000302450905006001a030213120060003020917054460023220917051e600060a09050c006000f03020e171e60023221409051b6
  | 6, 0, 7 => 0xf03024d0905600030214174c00600034b091705006000f1a030201096030b021409050070002143b170c00600034a020905006000f03150214106000703060a0500600330201090c006000109051d0c006000f03022c0905600030214170549600020105280c006000f030210171e6000f030214101b6
  | 6, 0, 8 => 0x31502010d00600033c020109006004e03021205006000803060905006000703330201006001a0302093000600070301051d00600110302171e00600110302141b006
  | 7, 0, 0 => 0x1a03021409520070000030109051d00600035402010905007004003150214090070002145309170c00700020952051e0c0070007031502051e007000302015109050070003021409120031700000302010528006001a0302140109007000f030214090e177001a03221409175070016070302141700700032202010905007000703024f1405007
  | 7, 0, 1 => 0x7035a02140500700033302141b280070003590917051d007001a030214093d0070003140958051d00700400302141017007000302140957050070003330243091755700030214172835007000f07030214051b700000333020109006000314051b281d0070003024313120500700110333021417007000302140917560070003430917051d557
  | 7, 0, 2 => 0x2145e17050c00700021409175d0c00700033314091b1d007000f400302140917700020a0912050c00700031409171d350070003330217281e007001f030212052800700000302143b170060003155c140905007000302095b1205007000f07030217051e70003330259091700700031705281e1d00700033302140958007000f0306021409057
  | 7, 0, 3 => 0xf03026362170570002146109050c0070003330209121e007001a030214411700700030912051e1d00700154202140905007000f0703150214057000f03021409101770023021409120500700030214175638007000302140912350070002601409170c007001f0333020912007000f030214095f05700033309171e1d007001f030912051d007
  | 7, 0, 4 => 0x703021453170070007030252051e0070000020109050c006000f03330214172870003330214173800700160f03021417287000302010968050070003150267090500700033302010917007000f03141705281d70002140917660c00700031417051d38007000f0302140905657000315022614090070003010917051d00700036402010905007
  | 7, 0, 5 => 0xf03331409171d700030209171e6c007000302141205380070003021417056e00700160f031409171d7002303221409170570002590917050c007001a0302091b1e007001a0302430912007000214051b280c0070003026b09051b007006d030214101700700030214091b6c0070003026b096a05007000302691417050070002430917050c557
  | 7, 0, 6 => 0xf03140912051d7001a030214097300700031502260109007000f0372021409057000703020a120500700330214091b0c00700030201090500717000302091705705570003221409051b50700033302141012007001409051b1d0c007001f030201090500700021705281e0c0070002096212050c007000f0302141205287000333026f0917007
  | 7, 0, 7 => 0x3140905751d0070015021405280c007000703026014170070002140917052e007001a03024f140900700330209171e0c007000f03330214091270002141317050c007001409051d650c0070007030214175d007002b030214091700700160f030214091270003220917051e507002b2302140917007000917051e1d0c0070002147417050c007
  | 7, 0, 8 => 0x31502790905007000703021461050070002010917050c007000f1a030214091b70003027801090500700151409051d0c007000f77030214170570040030214411700700640a0917050c007000f031502010905700030209051e3d007000f0302141017007000333021409750070007037614170500700020912051e0c007001a031502091e007
  | 7, 0, 9 => 0x807021417050070000070302010500600033c060214090070033021410170c00700037e02140905007000302140912007d700070302141766007000f1a030209171e70003021409177c0070003150209057b00700000302144117006000f02141705280c7001103021409170070015330214090c007000f03021409176c7000703027a1705007
  | 7, 0, 10 => 0x315020905300070039030214091700700070302621205007000306021405280070007031c021417007000703025917050070003020981051e007000f33021409170c7000f03021409800570003026709053d00700160f021409170c700030214097f05007000f030214010905700030243095805007000f140917051d0c700070302431705557
  | 7, 0, 11 => 0x3021409058700700070317051e1d007000f03021409053d70003061409051d00700080302091205007008603021417058570007033302141b00700033302140984007000f02140912050c700072302141705007000f1a031502140970003021409830500700400302141728007001a820214091700700070314051b1d007000f0302140952057
  | 7, 0, 12 => 0x7030212051e00700031409171d8e007006d03021441170070000030201090500600021409170c007d7000f038d0214091770002140905750c0070027030214101700700030214518c17007008b030201090500700030214178a280070089148817050c0070040031409171d0070007033302171e00700070314051d6500700030633021409007
  | 7, 0, 13 => 0x3020973051e007000703153302140070094030293170500700000f0302140e1760003021409179200700070302011705007000391020109050070007031514051d0070000030214101b006000390021409050070003330214095f00700400302140912007000703640a1705007000314095f051d007001a030209521e007000f030214098f057
  | 7, 0, 14 => 0x703980214170070003021409179700700030214099605007000f07033302141770003021409950500700160f07030214177001a0302145e17007000f07031417051d7000003022c090500600030622140905007000f03021417662870016030209171e007001a03020a09120070000030210171e006000023221409170560016030214091b007
  | 7, 0, 15 => 0x1a03021461090070016031502140900700033302141228007009c030214091700700030221091205007006d0302010905007009b0302141017007000f07030214120570003141205281d0070006021409050c00700000315021410006000f030209051b1e7000302200912050070003021417059a00700039902141017007000f0302430912057
  | 7, 1, 0 => 0x1a030259091700700a10302091205007001a0302141b280070002145117050ca070002140910170c007001a030243091755700039f0201090500700001a03020109006000315020105280070003021409059e007000f03024f1409057000703021417007d70003021409059d00700000f030214101760003331409121d00700070302140575007
  | 7, 1, 1 => 0x141705281d0c0070003020917a41e0070003022a091205007000f0302010905007001a230214091700700031533020109007001a0314091b1d0070003a3021409170070002636217050c007001a030217281e007001a03020962120070003150109051d00700030243141017007000f03150209051e700031502a2090500700039f02140905717
  | 7, 1, 2 => 0x331409171d0c007001a03150214280070003140980051d0070003021409126c007000f030214a809177001a030214a7170070003140109051d007000f03021409a6057000315021410170072703020a091205008001a0302141317007001a0314091d650070033021417280c007001a0309171e1d007001a030214741700700030214a51705007
  | 7, 1, 3 => 0x30214095d1b00700033302140952007001a030201091700700140912051d0c007001a031514091d0070003140952051d007001a03640a091700700030214461705007000703060214050070003021405283d00700033302140980007001a030209121e007000333021401090070002141205280c0070003026b09120500700030602430905007
  | 7, 1, 4 => 0x30209171e0031700070302141017007000f1a031409171d700030214091b003170003025e17051e007000302140905ab00700030209175d1e007000302091205aa0070003330214093d0070000030213120500600a90302140917007000f1a030214172870033021409120c00700031409051d3d007000302145e051b00700032214091205507
  | 7, 1, 5 => 0x31502140900317001a0389148817007000f1a03021409127270302096212050080011030214101700700026b0917050c00700021409176c0c0070003330214098f007000f0302145309177000f03020952051e70000030214171800600001103021417006000314098f051d0070015020109050c0070027030201090500700030214ac0905007
  | 7, 1, 6 => 0x309051b1e1d007000f0302ae1409177000f03026014091770003430912051d007000306020109050070023021409051b0070002140952050c0076d27021409120500800030214091b350070007033314171d00700030243120528007001a0302140975007000f03020a09120570002140109050c00700030a091705ad0070022140917050c507
  | 7, 1, 7 => 0x9b030201090500700030214511017007000309051e1d650070003150243090555700b00302010905007000f0302af0912057000703330214120070000030226010900600033302091b1e00700032202141017007000333024309120070023020917051e0070007031412051d00700021409053d0c00700030209171e35007000f030214098c177
  | 7, 1, 8 => 0xf03020109056000302140917b40070003150214093500700b303020912050070016031409171d00700070315020105007000302091205b20070003150205281e007000f0302140917667007702141705380070000031410171d006000315025909050070000031c02141700600030214172800b17000f030214610905700160302141728007
  | 7, 1, 9 => 0x4e0302141705007004803021417050070003153302091e00700030217051e380070003330214101b0070048230214170500700000302141012006000f0302590917057001a0306021409007000703026b1705007000f030214095805700031509051e1d0070007030214176c007000f030214051b28700030214051b3800700030267091705007
  | 7, 1, 10 => 0xf030917051e1d7000f0302147417057000f03330214091b7000703021401050070007032214170550700160f030214091b70003330210171e007000f03021409173570002141766280c00700030243010905007000f031409051b1d700030214b510170070016030214091200700070302931205007000f03021705281e7000f0302096212057
  | 7, 1, 11 => 0x7030214053d007000f03150214052870003150214053800700000302090530006000209051b1e0c007000333021409a6007001a0302145117a07000703021452050070002430912050c00700031409a6051d007000f03330209171e7000f1f03020912057000f0302141317057000f031409051d65700160f030209171e7000302091705b6007
  | 7, 1, 12 => 0xf030201091705700030214091b007d70002140973050c00700070302bc1705007000302140905bb007000f03151409051d700030214106817007000f03640a0917057000302141705baa07006d0306140905007001a03026362170070003b902141017007000f03020912051e7000302b817051e0070003b70214101700700036402141017007
  | 7, 1, 13 => 0x3c202140905007000f033302141017700030209171e007d70016021409170c00700024f1409050c00700030209c1051e007000302140917c0007000f031533021409700030243098f05007000f030214170538700bf03be14170500700030214bd17050070000021410170c00600160f03150214097001a031417281d00700030209120570007
  | 7, 1, 14 => 0x31502c40905007000f020917051e0c7001a031409121d00727030602140905008000003060a09050060003330209521e007000f021409051b0c70003021409053d0070007030201090500700030952051e1d007001a030214122800700031409170537507000302140917c300700150209051e0c007001f03021410170070003020917057b007
  | 7, 1, 15 => 0x1a03026b09170070040030209171e007000f15021409050c700031409171d003170003020109053d00700000302140e170060003060209051e0070040030214091b007001a031502010900700070302141756007000f030214090575700070302051b1e0070003021417280031700070302431205007000f0389148817057001f0306020905007
  | 7, 2, 0 => 0xc50302141705007000302145e12050070003021409125d0070007030214730500700030214090532007006d2722140917057
  | 8, 0, 0 => 0x2c6140917050c00800000302140973050070040033302140917008000322021474170500800270315021409050080002140917051e0c00800000703021412050070000030209051b1e00700000302430912050070003890214091205008000302140917053d00800070302141705380080000070333021417007001a030214091700508001a03150214091700800070302140a1705008
  | 8, 0, 1 => 0x7030214621705008008902140917050c008009b03020917051e0080007036402141705008000003150209051e007001a03021409171d0080003640243091705008000f0302140917052880003021409170538008000f2703021409170580000160302140917007000003024f1409050070003540214091705008000302140917053700800000003021410170060007030214881705008
  | 8, 0, 2 => 0x6d033302140917008000703021417051e0080023030214091705008006d03140917051d008000302430917051e0080003021409731705008009b031502140905008000302431409051b008006d0302141705280080003640214095805008001f030243091705008000803021409170500800000f03020917051e7000703021417050055800000f03021409051b70007030214681705008
  | 8, 0, 3 => 0x1a031409171d007001a030263140917008000314c90917051d008000f0302c8140917058006d03021409120500800c71a03021409170080003020917051e00508000315020917051e008001a03021451091700800070302c614170500800001a0302141728007000f9b03021409170580003021409051b00508009407030214170500800000f0315021409057001a032202140917008
  | 8, 0, 4 => 0x94030214091705008006d032214091705008000f030243140917058000f03140917051d008008607030214170500800001a030214091200700070389021417050080000030214530917007000003020952051e007000f03021417052800800030214091705ba0080002140917050c00a080003330214c90917008000f03021409ca170580003150243140905008001a0302140a0917008
  | 8, 0, 5 => 0x3021409170031700000302601409170070003020917051e1d00800000302145e170500700030214091705cd008000f030214091205008000f031502140917058000003021409175d007000703020917051e008001a0302140988170080003021409051b1d008000003020a09120500700cc030214091705008000703021409051b00800030214091705cb008000f033302140917008
  | 8, 0, 6 => 0x38902145117050080007030214170500a080000030214091766007000302142a091705008001a03021409170055800000302146109050070027030214170528008000214c90917050c00800030243140980050080007031502140905008001a030214096817008001a030214096217008008603021409170500800a1030214091705008001a0364021409170080000030214098c17007
  | 8, 0, 7 => 0x3026b14091705008000302145109051b008000f0302140917051d8000322020917051e0080000030259091705007000f02140917050c00800030214091705ce0080000030214051b28007000f07030214091705800270333021409170080000030243091705557000322021409051b00800000003020109050060003150214010905008270302140a091705009002703140917051d008
  | 8, 0, 8 => 0x31409051d6500700030214091705ad008001a0302c61409170080000030917051e1d0070000030214741705007000003330214091b007000315021409053d0080000230214091705007000302510917051e00800000302140917350070000031409051b1d0070027030214091205008008b030214091705008000003021705281e007001a03021409171e0080000030209621205007
  | 8, 0, 9 => 0x3150263140905008000003640a091705007001a0389021409170080003150214510905008000003020912051e007009b03021417052800800d10302140917050080000031502140528007000315220214090500800039102140917050080003140917051dd00080003021417052800cf82703021409881705009000003330209171e00700001f03020912050070000030214131705007
  | 8, 0, 10 => 0x33302141017007000f030214510917058001f036402091705008009b030214096805008009b03330214091700800000f03021417052872703021409621705009000003153302140900700000302141705380070003993302140917008000f032202140917058009b03140917051d0080007030214c917050080000030201091705007000003151409051d0070003541502140905008
  | 8, 0, 11 => 0x343140917051d008000302096817051e00800401a03021409170080000021409051b0c00700030214d3091705008000364020917051e0080003021409d21705008000f07030214170500800000f033302140917700030243141705280080000160f03021409177000f0302140a091705800000f03140917051d7000f030263140917058000364021409051b008000214091705280c008
  | 8, 0, 12 => 0x302140917007d70003024314091205008001a030214091700a08000315140917051d0080000030214090575007000f0302140988170580003641502140905008001f03020917051e0080000038914881705007000f030214af091705800039f0214091705008001f03021409051b008000315021417052800800033302431409170080000020917051e0c00700000f0302140912057
  | 8, 0, 13 => 0x7030214931705008000f030214096817058000f030214096217058001f03150214090500800d50302140917050080003021409120500508000f03640214091705800031502140905005580003020917051e00d4800035c0214091705008000015021409050c00700b303021409170500800030214091705b2008000315021409680500800031533021409170080027032202140917058
  | 8, 0, 14 => 0x7033302140917008000243140917050c008000007030214051b007000389020917051e008000f1f0302140917058000703140917051d008000315021409051e008000389021409051b00800da1a03021409170080003140917051d00d98000315021409050071800d8030214091705008000703021417052800800000f02140917050c7000302d71409170500800d61a0302140917008
  | 8, 0, 15 => 0x30214511705a070000030214091017007000f0302c6140917058000302140912051d00800030214091705700080002140917050c00508001502140917050c00800dc1a03021409170080007030214091205008001a030214c909170080000400302140917007000f0302140917051e8000007030217051e007000003060214090500700031502c61409050080003db0214091705008
  | 8, 1, 0 => 0x70302be141705008000314510917051d00800000333021417280070003020917051eaa008000333220214091700800000f0703021417057000003141705281d007000322140917051d0080003dd02140917050080003021451170528008000f038902140917058000703021417050085800000302636217050070003220214170528008000f1a03021409170080000070315021405007
  | 8, 1, 1 => 0x302e014091705008000003140912051d0070003021451091205008001f030214098f0500800df07030214170500800de03021409170500800000302141205280070007030243141705008000003331409171d00700033302631409170080002140917051d0c0080003220214091205008008b031502140905008000363140917051d00800406d03021409170080003330214510917008
  | 8, 1, 2 => 0x364140917051d008000003021409176c0070003021468170528008002202140917050c00800df03021409170500800001a030214091b007000077030214170500700000315020109050070003640214170528008006d03020917051e008001a0302140917280080007030214170500508006d03021409051b008000703150214170500800000333021409120070003911502140905008
  | 8, 1, 3 => 0x322140917055070002140a0917050c008001f0302141705280080000140917051d0c007000263140917050c00800030214095b1705008000314096817051d008006d0315021409050080003b93302140917008000214510917050c0080003b73302140917008000364330214091700800001a030209171e007000002141705280c007000003026b0917050070003024314131705008
  | 8, 1, 4 => 0x39f150214090500800001a03150214090070003150214c909050080000030214095205007000f6d0302140917058001f03140917051d008000f03020917051e008000703021417051d00800033302140917005580003640214091205008000033021409170c00700bf070302141705008000f03021409051b0080003140917051d0055800000302140109050070003330214096817008
  | 8, 1, 5 => 0x27030214095f05008008203021409170500800033302c614091700800bf0302140917050080003c6140917051d008000f03150214090500800000f1a03021409177000214098817050c008000f030214c90917058000333021409171e008001f03021409120500800031502010917050080003140917051e1d008000003021409053d007000002140912050c007001f033302140917008
  | 8, 1, 6 => 0x7031417051d00700070302631417050080002140917050c005580000030214176628007002703020917051e00800e20302140917050080007030214511705008000214096817050c008000214096217050c008006d270214091705008002703021409051b0080007032202141705008001a030243140917008006402140917050c0080003e10214091705008
  | 9, 0, 0 => 0x302140917051e0081f030214091705008030214091705005580002140917050c0070302140968170500803021409621705008036402140917050080302140988170500800030214091205007000333021409170070302140a0917050080003140917051d00703026314091705008030214510917050080003021417052800703220214091705008
  | 9, 0, 1 => 0x3024314091705008000f03021409170579b030214091705008000315021409050070003020917051e0070003021409051b00703021409170528008270302140917050080f030214091705008001a0302140917007030214c90917050086d03021409170500803021409170500a0800070302141705007038902140917050080302c614091705008
  | 9, 0, 2 => 0x302140917051d008070302140917050080302140917050050803150214091705008
  | 10, 0, 0 => 0x30214091705007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 76
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf01fc003fffffffc003ffc03fe18000000000000001fffffffff8f03c00f1ce38e338ce38e38cce36600000007fffffff80071c007f8300000003fffffffc000000000000000000000000001fffffffe0000000000000000000fff00000fc79fffffff80000000000000000000
  | 0, 1 => 0x3fffffffffffffffffff80000001f81ff800001ffe01ff0c0000000e00e3000000e3800ff07fffffff800000007fffffffffff0000000000000000000000000000000000000000001ffe000000003c07f000fc0ffc00000fff00ff8600000007ffffffffff800000000
  | 0, 2 => 0x1e3f80003f0fc3f03f03c3f1f07801e39fffffffffffffffffffc0078fe0000fc3f0fffffffffc7dffc00007ff800007ff800007ffcf01fc003f000000000000003fe00000000000000001f8000001f8f00000000ffffffff000fff00e3060000000700718000007ff807183
  | 0, 3 => 0xffe00003ffffffffffc00003ffe000ffffe001ffffe001ffffe000ffffffffffffffff00000000fffe000000071c719c60007ff807183ffe1c07fffc0f03c0fc0fc3c0e087801e39ffffffffc71c7199c6cffffffff03f003fffff000ff0079fffffff8ff8e7fffff8007f8e7c
  | 0, 4 => 0xfffffffffffffffc0000000000007801e39c71c6719fffc7199fefc0000000ffffffff000fff00ff861e0078e7fffffffffff1c667fbf00000003fffffffc000000000007ffffffe00000001fffffffe0000000000000000000fff0000000000000000000000007ff800000000
  | 0, 5 => 0x38038c000003ffc038c1fffffffe00000001fffffffffffc0000000ffffffff00000000fffe0000000000000007e0000007e3c0f003c73ffffffff8e38e3338d9fffffffe00000001ffe0000000000000000ffffffff000fff00ff861fc07ff81f801fffff8007f803c
  | 0, 6 => 0x3fffffffc00000003fff80000001f81c6000001c7001ff0fc3ff0e3000000001c71c7331c9800000007fffffff80071c0071830f003c738e38ce33ffffffff8d9fffffffffffffffe00000000070c3c00f1c00000000000000000001fffffffffffffff8007ffff81c3
  | 0, 7 => 0x3ffc000000000000000000000001f8000001f8f3ff8701ffff03c0f0000000003821e0078e71c719c67fffffffffbf000000038038c0000038e0038c180000001c01c6000001ffe01fe0c3c00f1cffffffff0000000000001fc07ff800000007ff8007f803c
  | 0, 8 => 0xf003c738e000003ffc000038d8780fe001ffe0000000000001ff00000000000000000fff00000fc79ffc00000007ffff8007ffff8003ffffffffffc00003ffc00003ffe00000000001f87e00000000000000000000fc0ffc00000fff00e3061e0078e7ffffffffffffffff1b3
  | 0, 9 => 0x1e3f80003f0fc3ffff03c3f1f780fe001fffffffe00000001ff00000000000000000fff00000fc79fffffff800000007ff8007f8e7c001ffffc003fffffffc000000018000000000000001ffe00001f8f3c07f00003f003fffff000ff0079e03f8007fffffff8007ff807fc3
  | 0, 10 => 0x1e3f80003f0fc3fffffffffff87f01fffc71c6719fffc71ffc6ffff8000000000000000000000001fffc7f07fffe1f87ffffffffffe0f003c738e38ce338e3fff338d9800ffffe001ffffff81ffffff8ffffffffffc0ffc00000fff00ff86000000000000000000000000000
  | 0, 11 => 0x1e3f80003f0fc000000000000780fe001f81ff800001ffe01ff0c3c00f1ce38e338ce38e38cce367ffc0000000000007fffffff8000fffffffff000000000000003fe0000f1fc0001f87e1f81fffe1f8fbc000000fc000000fc000000fff80000000000000007e07e0787e3c
  | 0, 12 => 0xffe1c07fffc0f03fffc00003ffe87f01fffc7fc67fffffc71ffc6fc0078fe0000fc3f000000000fc7dffc00007ff800007ffffffffffcffffc003fffff003fffffc03ffff8000001f800000000000001ff000078fe0000fc3f0fc0ffff0fc7c1e0078e71c719c67fff1c6671b3
  | 0, 13 => 0xf0000038e000003ffc00003fde07f01ffe00000001ffe001fe00000000000ffffffffffffffff0001e1ff8718e38e639800000000e4cffe00003ffc00003ffc00003ffe0000000000000001f8000001f8f3c07f00000000000000fff000001fffffff8007e1f87e07e0787e3e
  | 0, 14 => 0xfe03fffffffffffffc003fc01e0000000000000000001ffe000003ff80000fff0000003f000000381e03f800000000000007ff800000001e3f80003f0fc3f03f03c3f1f000f1fc0001f87e1fffffffff8f80078fe00000000000000000000000000000007ffff8007ffff8003
  | 0, 15 => 0x1ffffc003f0fc3f03ffffff1ffff00001ffe00001fffffffe07003c00f1c000000000000000000001e0078e71c7fffff1c7fffff1b3001e3f80003f0fc0003ffffc00178000001ffe00001f8000001fff00000000fff00000fff00000fc79fffffff800000007ff800007e3c
  | 1, 0 => 0xffe00003ffc000000fc0fc3c0e07ffffffffffffffe001ffe01ff0fc07f000000000000000000000000000780000701c07e07e0787e3e0000000000000003f0000003f1e780fe001fffffffe000000000000007ffff000fc3f0fc0fc0f0fc7c003c7f0000000007e0000007e3c
  | 1, 1 => 0x3f0fc3f0000003f1e07801e39fffffffe00000001c6cc3c00f1ce38e338cffffffffe36600000007e07fe0000071c007183001e3f83fffffffffffffffff1f07f01fffc71c6719c71c7199c6cfc07f000fc0ffc00ffffffffff860000000000000000007ff800000
  | 1, 2 => 0xf003c73ffffffff8e38e333fff800ffffe001ffffff81f81e1f8fc0078fe0000ffffffc0ffffffc7fffff8007fffffffffffff807ffff0000003ffc0000000000003fe0787fe1c600000000000000003933c07ffe0fc0ffff0fffffffffffe003c7f00007e1f8000000000000
  | 1, 3 => 0xfffffffc003f0fc3fffffffff1f7ff0e03fffe0781e07e07e1e0707ff8701ffff0000003f0000003801e0078e7ffffffff1c7ffe671b3001e3f83fffffffff03f03c3f1f07f01ffe07e00001ffe0000000f03c78ffce38ff3fcffffffffff7e1e0078e71c719c671c7ffe671b3
  | 1, 4 => 0xf0000003f03ff0000038e003fe1800f0000001f8001f81f8001f8fbc07f000fc0fffff000fffffff861e0078e71c719c671c7fffff1b30f003c7000000003fffffffc0007ff0000000000001ffe00001f8f3ffffffffffffffffff00000fff9e03f80000000000000000000000
  | 1, 5 => 0x3ffc00003ffc00003ffe07801e39fffc6719fffc7199fffc007ffff000fffff000000000006003c7f0000000007ff800007e3cffe00003ffc0f03c0fc000000e00000000000000000001ffffe00003c00f1cfffffffffffe38cce3661e0078e7fc7ffc671c7ffe67ff3
  | 1, 6 => 0xffffffff8e38ce33ffffffff8d9800ffffe001ffffe001ffffe000ffffffffe00e3000000fff00e3061e0078e7fff1fc7f1ff1fe7f1f3f0000003fffffffc00000003fe0000ffffe00000000001ffffe000c3f80fff0000000000000000000000000007ffffffffff800007e3c
  | 1, 7 => 0xf01fc003fffffffffffffffffe18000000000000000001ffe000003c07f000ffffffff000fff00ffffffc00007ff80000000000007fc0ffe1c07fffc0f03c000000000000000000007e007ffffe001fe00f3ff80f1cfffe338cffffffffffffe03f8007e07fe000007ffffffc3
  | 1, 8 => 0xf1e3ff3fffffffffe3fe3f3fdfffff1fc1ffff87e1ffff81e1fffbc07f000ffffffff000fff000001e0000007e0000007ff800007ffc0f003c738ff8cffffff8e3ff8df80000000001f87e1ffe00001f8f00078fe0000fc3f0fc0ffffffc7c1e0078e71c719c67fffffffffff
  | 1, 9 => 0xfe03ffc000000000000000000000000001ffe0781e07e07e1e0707fffffff0000000000000000fffffffc7f07fffffffffffe0787ffe0000000000000003fffffffffff80000001f81ff800001ffe01ff0fc07ffe0fc0ffff0fc0ffff0fffe0000000000000007fffffff8000
  | 1, 10 => 0xffffffffffff0fc3ffff03c3fff7f8ffe39ffffffffc71fff99ffcfff80000fffffffffffffffffff8003ffff80000000000000000000fffffffff03fffc3f03fffc3ffffffffffe00000000001ffe000003ff80000ffffffff000000000001ffc00007ff80000000000007ffc
  | 1, 11 => 0xf01fff83fffffffff03fffc3ffffffffffffffffffffffffffe0003ffffffffc0ffc00ffffffffff87ffffffffffffffff1c71c6671b3ffffc003fffff003ffffffffffffff01e39fffffffffffc7199fffffffffff0000000000000000000000000007fffffff8007ff800000
  | 1, 12 => 0x7ffffffffffffffff81f81e1f8fbffffffffff00000fffffffffff9ffffffffffffe007fffff807fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa9fe65bfffffffdb6fffd57febb2b64cd2db6dab6bfffffffffbf07c09f1ce38e338ce38e38cce367f52eccb7fffffffb6df7daaffd78891224bfffffffd2492495520a2224489292492a4bfffffffe4b0195902206db24090fff24900fdf9fffffffc924952549249255492b
  | 0, 1 => 0x1b6db56d5b6db6d55b6a09012209d81de800493df601df0dc819104ec0e7000249e7900ff86eeddbb6800000005b6db6d55beb656c99a5b6db56d76db6dbff61e2220000092400001ffe492004b03c87f104fc0ffc00249fff00ff8799a24497ffffffffffb6daab6d4
  | 0, 2 => 0x213e3f80927f0fc3f03f03c3f1f0f813e39df7def7bdf7df7bbdfdd95fafe96dbfd7f5fffffffffdfdffc81107ff920487ff924807ffcf21fc413f02da000926db403fe19092044049248121f8048001f8f36a6f996ffffffff6dbfff55efaea41588274075a00124fff8073c3
  | 0, 3 => 0xfff52acbffffffffffdb6d57ffe000dfbbe001b7ede001b6dfe000eeeddbb6b6db6ada00000000da7eb415c8a75d75bd6b6dfffaaf3d3dec1c07f6d80f03c0fc0fc3c0e0cfc9bf3dffffffffd75d75bbd6dfb7f6efb13f10bffdb6104ff10795bea77d8bf8a5ffedb0007f8c3c
  | 0, 4 => 0xffffffffffffffff6db6dbff69fbfb33e79df7ce739fffcf399fffc6809914efbef7bd6dbefb55efafffeefdf7fffffffffff7deeffffccd9b36fffffffff6db6dbfd20a7fffffffb6db7edfffffffff6fad112244949200000fffb6daa2580888000024924a92fffb6daa92c0
  | 0, 5 => 0x12024413a03ad000927bec039e19993264800000000492492016fad112244924924090924924aa4828c248110364920487e4924807efcdfdbff7fffffffffefbefbffadbffffffffb6d25495fff6db556fae6a4d996ffffffff6dbefb55efae1bc077d81f801ffedb0007f803c
  | 0, 6 => 0x924902400000000120a09012209d81ce000493cf201df0d81b206100000000145145221491b526ccb7fffffffb6df7daaf7d75f4afd77aebadeb7ffffffff9f9cd49b32d2492549400000000040e7e4df9e92492a4a8208208882473537eefc926dfb78006db7f8103
  | 0, 7 => 0x4448912524925497fffffffc96030920440db648121fb649201fbf26a050169240280a000000000202feddfbef7df7bdeffffffffffff52024413a038c0009279e4039e1b9076209d81de800493ffe01ff0f7f6ffdfffffffffdb6db6ffca6e0ac033480000000492000550028
  | 0, 8 => 0x5f4afd77aea88a23ffedb6ab9f9fd4ff32dfff6d5b4db76da01ff5d95b26696db24090fffb6daafdf9ffc811049224a92c922492ac928ffffffffffedab6bffedb6abfffc4489125fffffffe924924aa9053486f104fc0ffc00249fff00ef87bfb7feffffffffffffffffff7f7
  | 0, 9 => 0x657e3f81b6ff0fc3ffff27c3f7f7d4ff32dfffffffedb7ffeabff5c84902206db24090fdb24900fdf84ac8334800000004920005508284453665924a4a92bffc92400961b2b20440db6dab6bffedb6abfbf3c87f10491b929b549292455922ffdbfeefffffffffffffffffffd7
  | 0, 10 => 0x213e3f80927f0fc3f27f27c3f7f0fb13efbc71c6719e79c71ddc6efff9022092400000924000009251fffd7f4ffffebfafffffffffffe5f0afc73ae3ade339e7fff339f9909ffffe493ffffff81fedfff8ffffffffffe4ffe4ab6dfffaaffd6889122480000000492492550000
  | 0, 11 => 0x213e3f80927f0fc3603603c361f7b2fea9bf81ff8016dbfff55ff0d7d2bf5de38e338cf3cf3ceee367ffd9334edb24a92ffffffffdbe8fffffffff92da92adb6db6abff5b09f5fc0db7fafebfb7fffebfbfbcc90220fc924090fc924900fff84258330124b60d87e07e0787e3c
  | 0, 12 => 0xffe548dbffc9a26bffc92403ffe8ff13fffc7fc67fff7dc71ffc6fc84d8ba0249b42d000000000d87dffd9334fffb6adafffffffffffcffffcc93fffff243fffffc03ffff9020001f804800049249201ff0184fafe06c9fd7f0fc9ffff0fdfcbe84f8e75d719c67fff3ce673f3
  | 0, 13 => 0x7f640883bec90243ffc92403ffe06f01df606c006dfb6c001fe00a33366cdbffffffffffffffff6da9416a0510a28a429000000000c0cffec99a7ffc90243ffedb6abffe10960cc049248121f8168141f8f3ea7f996db6dbf6f6dbfff55b787fffffffdb6ff5fd7f27f27d7f3f
  | 0, 14 => 0x8df13befffffffff6d924bfd21e2224489292492a4bfffffffe4b037b00000db60000003f009000381e43f8826c06de00124fff805bc3657ebfa4927f0fc3f93f93ebf1f109f1fc0db7fafebfb7fb7ebfbf995fafe900090240924924aa9054000000000024a928002492a8000
  | 0, 15 => 0x213effb4927f0fc3f03f93ebf1fef644893b6c92a4bfffffffe4f017d2bf5d82082208924924aa82463e04f8e71c75bd6f1c75d6ef1b3001ab72400365d940036dbfc0017dd20441ffe48121fb649201fff3b790220fff24090fff24900fdf9ffffffffffdb56d7ffdb6d57fff
  | 1, 0 => 0xdec080276d8050140fc0fc3c0e07fffffffffffffffffffffffffffea7f99692492a4a000924009206425c7b0124f61d87e07e0787e3e656c99a492490243f92d92abf1e7d4ff32dfffffffe925b6cabb45c84fffff249febfafc0fe4fafc7e427c7f0124da1687e05a0507e3e
  | 1, 1 => 0x21342a80927f0fc3f01b0143f1e4dc9b72d6db6d5b40000000194dc7c09f1cebaeb7adefbefbdde7e724268827e07fe0010475d007583edffbfeffffffffffffffffff7f0ff13fffc79c679de79c71ddc6efd97f54dfd2ffd25ffffffffff86801100024024a00124fff8012c0
  | 1, 2 => 0x1f027c739e79ce738e38e333adb909fbfec493fd7f5f81f81e1f8fc84f8fe0249fd7f5fc0fd2f5fc7dffffddb7fffffffffffffaafffffa840003ffc90241b6c92403fea1012004000000000000000002023ddfffedfdbffff5fffffffffffecafd7f4b6dfebfaedb6db7fec3e
  | 1, 3 => 0xfffffffffffffffffffffffffffcd40a02db6c0781e0360360a07077b0701fdb60280a03f02d0a0383bf37fcf7ffffffff7dfffeef7f7a9bf3fcbfffffffff4bf4bd7f1f06f01df607e005b5b6c0015400f1fdfbffdefbff7fdfffffffffffebe15f8e75d75bd6f7dfffeef3f3
  | 1, 4 => 0xf2174413f03ff000927bec03fe1909f0640493f8121f81f8001f8fbc87f104fc0ffd25249fff55ff863e15faef1c75bd6f1c7df7ff1b3dfdbff7f6db6fdbffffffffe9f1fff20441ffe48121ffe49201fff3fffffffffffffffffffffffffffe43f88248049400000492004903
  | 1, 5 => 0x1b6c90241b6c92401b6a0f813e39df7ce739df7cf399dfdc004d99600092a4a000000000006cafd7f4b6dda1687ffdb6d57efedec1004b6d80f03c0fc06c140e00004489200092a4a001b6dfe00037f4df9efffffffffffefbddefee3e04f8e77c77bc673cf7de677f3
  | 1, 6 => 0xffffffffefbeffbfffffffffdfd8009b32c001b7ede000924aa000fffffffffa4fbe4ab6dfffaaf7d63e04f8e75d71bc6f1df1de6f1f3fa95224bfffffffdb6db6d57fea00056a9a0000000000124954000c7f89fff8248224a924820aa8257dbea5597ffffffffffb6daafefc
  | 1, 7 => 0xfedff77ffffffffffffffffffeba004400092492a4adb7ffeaa4b03c87f104fc9ffc90249fff00ffafffc81107ff920487ff924807ffcdec1c07f6d80f03c0d80d83c080800000000360036a924000aa0053ffbbf7dfffef7bdffffffffffffe43faa6fe07fe92924fffffffc3
  | 1, 8 => 0xbfbf7ffbfffffffffebfebf7fdfffff1fc1ffff87e1ffff93e1fffbea7f996ffffffff6dbfff55ffafeec81107ed920487ff924807ffc1f027c738ef8cef7aeb8e3778dbb2ba1540db7fafebffedb6abfbf084fafe9249fd7f5fc0ff6fffc7c3e04f8e71c719c673cf3ce673f3
  | 1, 9 => 0xde03bec0900092a490002a8014000000009240280a0360360a0300cc9932400000000000000009257fffe7f97fffffffffffedfafffe00000000000000009249240096000000000d80da800492db600db03ccfffe4fc9ffff0fc9ffff0fffe000000024924a92b6db6daa92c0
  | 1, 10 => 0xffffffffffffafebffffb7ebfffffcfff3dffffffffdf7fffbbffdffff6efbfffffffffffffffffff80037eef80049525000492550003fffffffffb7fffebfb7fffebfffffffffffb49b7c956dbfff556fafffd4ab2ffffffffdb649255da7977481105b692048000000006d3c
  | 1, 11 => 0xfbbfffdbfffffffff6ffffd7ffffffffffffffffffffffffffffffffffffffff6fff6fffffffffffd7ffffffffffffffffdf7df7ffdbfffffddb7fffff6d7ffffffffffffffbbf7dfffffffffffdf7bbfffeeeddbb692492a4a00000000925791334497fffffffb6dfffaab6d4
  | 1, 12 => 0x7ffffffffffffffffedfedfffcffffffffffffffffffffffffffffffffffffffffff6d7fffffd57fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 227 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 227 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 227 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 227 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
  | 5 => 17
  | 6 => 209
  | 7 => 1034
  | 8 => 796
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xffd25eaeee9caaabc08a453fbd5649c3b4a556e7b45ad7b4b1a52444a1dc55e0999bce9a986ce9de96be500d80bda2777f5aaef638b90de133ba131e2d111c020679224c
  | 6, 0 => 0x594449a45904213b55cbd7e4522f31d8522984ad5083e005501591da4e386a314dc8ac184d5bede64ced89d04c1e56634b215ba6496d4e5e483f27024553050343f26e0742a3cf6d4271aa5e4080aec23fc3b7183f97e6ae3a3960c1385bb93037b4486c3201b01f2b80620d2815dec5276bfe29270de5dc27005a8625cc47cf23ea92ea1fe90a291f0ccd771f0cba6a1ec24e441d1310e81ae76c3e19f6e21c1955578f16fb0d95146826e9140b889b116b5093113fef401063e3d80fbb9c320f8157ff0c6625ca0c2121de0aca6ca00a7c97ac0a54f5ba09a55b3008c8048308224db206e8a88605501046035738af02d4606e02672f5d008355ae005b6673
  | 6, 1 => 0x9fd635639f2052209dba640d9ac1c56d9ab03fc999985de698bf73419885fcd79726d068963ab99993a1d7ad92c21d3e92ac5d1e925b8a38925612df90f88c028dc1fc258d9e0afb8d30c7088c437bc18c01536a8b2321d28b0fa574879e9e5384bb55a88376d487831ea0a882cf677e7f5fc3277f0910167ea6a0ab7d1c8d747cabaf8879c0691e769b4f5c7616a272707101a56ebecaeb6e5aeb4a6d83d3dd6c91fec56c71cddb6a244b0c692a902068ced8fa66f10473669359e8656fa268640458fa63deeadd63b00b98638b36cd61e3f17d6122093c6107f1bb60373c28602e463a5fac076c5f4eb9445db26cf05c6927465bb5afe75ac5dacf59f61917
  | 6, 2 => 0xea3b46d8e5ecfd0be54dfe03e2745f99dfddc4d5dfb59b5edd7bb09ddd416c6adb7cd0cedb144c5fda96cdfcda45e8f9d9b677add5f02a92d59388a9d43a9942d43a26a9d20ac0fad0dcdb7bcfffe8aace3879c2cc73b203cc619cbdcb536e11c942c7bfc8d5fc1fc867bfcfc6e0eadbc5254724c32072d0c30b506dbe7160bbbe459940be358edfbe20813cbd1d87e3bb8bb71eb969c0a9b8a8cc47b7bd2ff4b4dffc9cb3b288cfb2edadf2b26dc776b111f61fb09363f8af740a71af593605ad6915cfaaca58e6a80e7f00a740c8eaa6b78b98a6b3a0d2a5ff904ba52d97fea474b013a3742cd4a3208471a31f2859a2cc6d9da1e14259a1ad76c4a0e0c2e9
  | 6, 3 => 0xfd4a4709fb64793afad1b6adfaa0481ef99e8831f9906da7f8fe0bb0f8876c37f5ee9596f4adc735f354a8e6f20f6635f0d00408f02aeceaeff55513ee0a9ba3ec46a98f
  | 7, 0 => 0xf9bb3750f950e8e0f6354fd0ea00bde0e262e370e0131d90dfd8ba00da73adf0d69f8b30d1410b50cf334f70cea597a0cb37f490c9058320c51f0e90c18f2de0c0c0fe80bead1950b6c7e5f0ad0f4b90a44ae240a3974680a05f65d098a7c4108ff05a5089add6408426d4b0821da9d08083b18079c6dbe0703f3cf069a9c1e06702c4b066f95b7064302cb062a64c90609641005f4b6be0593684105362ebb04c274a204bc78390453a7160439375003b4ae7b03864bf003490a2402d6b59702bf725f02af43b602a5da07029cf2ff0285c8da01d9bbc601c0a2e70184448501701e9d01520e14012c01f600e34541009b16de006f4674005a07ef002483ea
  | 7, 1 => 0x1bd7173a1b8667f21b5765041b24cd6d1afada881acd78dd1abab82519f6988819edad7f1939f47c1931313f190d62d619011df918bd794218b82046188e966b1874ded0185335d21823ad111813dd12180efdfb175808f0173526841727759e16d5794f166030cc163e723d1626f0081615c02c15c963171588fb13157da31b154ba2b4152e337514be8abf149189b61467593813f3707213cca60e1381e6ae13525e1412e3be4f12d65d861297dbf81296e734126ee6ee12373fbc120d0f3e11ef46d711a83f7a11523d8b1145afce11279cb4111f022811136d49111164b51101aadf10d0e7411063e3d8105fae6e1057d59a102d92940ff995ac0fee75f9
  | 7, 2 => 0x2b03cfe62afbaad22a529f2e2a01efe629ffda8d29e348752993a3d4295b615628d8d74b28d519c928a985ec28727a44283e128927dfe2bf277ca5ed26b72d6c2686edaf2680b93b2671e171265d76572627623e2604191425f32dae25ba81a224f5ea6824dbb8c024d1ae5b24c450b424b64aa32490f636236cd5f9231042d72303c0fb22ee679722901f1222776461223b4133221d024921418647213c928e2116864820ae55402095c482208cfc252086e9f02078c91f205b4efb200418631ff503dc1f83d1e61f4709081f3a81811e89ccb61e502afe1d9db5ae1d74b63d1d5524821cf129dd1caf01861cadccc41c8d0fad1c1b4f211bf5e1041bf30c73
  | 7, 3 => 0x3c018eec3be0fc763bb7bdcc3b8dcaae3b801cbc3b71b4d33b3596cf39f0f12a398a6ff0396f1cf43969f3d6395d73d2393e297539170b0e39023eba38fe7c8638fddc8d389ff0523846089137ffac03373c43c536ee023836e9b4de36c9134d3679b01d3652973f35d2ac5935bae4a1357a787a3535c065351f4d2534c1eb7a34b1ebf23449c641342ef2dd33eb103533a2557d338ca33333575cb833472065326cc3e332607e9c31b8a78d31a30c9730e893b330be633530ba657c3065364c3061e1e030166e862f8cbdb42f30353c2e8bd2fe2e31ebd12e2d98992e2c747f2d72c6fd2d5eedfb2d3c4e342ce16d0d2c76e7bc2c0bc31d2b775dd72b46e281
  | 7, 4 => 0x522f31d851755fe3511fbe8b50d6549e506bb8a3505c8c79504582965025c54b50163bdf4ff47d504fe731ea4fc893494ec417a04e821ad14e50438c4e04f6154deb255e4d7ce0cc4d3e1ed84cf7253d4cdeec904cafc42b4c940c4e4c350c634bfa48af4bf6ce9c4b38e61c4ad913654ac9785c4abd17144ab6d73b4a50ca2947a1cc1a4763d512468d3aa14634331746168c2a45e4475e45c7f0564592b56e4547f2e4446036eb444e344d43a0ca5043a04d08429614b6426a4032421ddd7141c1df4a4183e57e4128b8583ffaff393ff50f153fe06fdc3fc48e663f9cedd33f0ca2f23ec585cf3e7a741d3e795b943d8789693d72fa5c3cd24bcf3c766e51
  | 7, 5 => 0x603cf8c2601d7ba95fd6473d5fc444005fc39fa05fc198275fa7f56b5f57bf115f543a115f153dc55ef28c9d5ece81bf5ec9c80b5e91c3d35e84028c5e21f32a5e0501665ddd122b5dd98a345dbc1f765d9ce0895d81b6995d448e255d2738d75cb9cc0e5c8581a55c19f3645bc1c96e5b3480da5ae63bb05ac05dc05a3f1ea55a25d2055a04f2b759fde2ca5913636a585f81d55821f3d6580a6fc657b392b157b36da457896fd057070c4f56b3e7e056a734f0569aa0ae567c598e56650c995627727b560b054655d15a345578e8285525312454eb3cb654d37ec054d1cc6654ab2a7e548765b65442c47553e2c52953997d0452ffcd5b52648b82522f72ed
  | 7, 6 => 0x716dfdb3715db38f70abd6ca709b34bc701f894c7005a04d6fc629b76fb786d66f7b38ca6f187a5d6eb3f09e6e0aa3406df680d76de78ef06d95e93e6cf2899a6cdf75ad6cadcb4a6b9f19b56b7f01cc6b7413c26b04a4196aeacc3e6ac2dd036ab67ff26a96cf486a5d6d8d69d17f0b698a190868c92074683c854e681828b067e462e8679e9220679d2e7c678eeb5e67887f666770f1946763b81267506bad6748e19f673ef015672a9d2f669d7bca669befb8665459e06643be06662ec6246604f7c465a0717365392d3d6507beae64e4a61b63e0daa363522ea462fb681962d1bbfe62ccf2c4628166f9627e365561dfb50661b2090b60bb53d56073d743
  | 7, 7 => 0x82649a208234875f817ed132815f16448159c9f08141899c80d89b0680b0623380945194804fcc11800a23d07ff959547ff077797fefb15a7fbbfeb07f570ff07f48c0817f16c98d7ecf9d797ebd748f7e8f65687e36f1407e1641fe7d56581b7caee35a7c8e66227c69a8ba7c6316e47c09507f7bfef9227b4e07a07b2246947af61b537a94adbc79a807f8798b868078bfda4378af36c178975718786a8f5f7827639376ec3a3b769aab27768856e2768628ac767826f976721e157664c19b76547652761865427567283f754e146e7481677e744c28c07447234b73a2ad457332ee947318b35072226be571e9d2a171e3825271aa5069718f5416718e1014
  | 7, 8 => 0x9393c6f59254013c919a97cf91755c6c91594fe8913fc5b29113a2ba90fc68cc90faa972904d26f9903084ac901e67d39004c8ca8f212ce38ef38f198edb3c378e441ff08e112fb38d391bff8d38fc838d0962348c7cc56f8c2acdd78befe1b18bd8affb8bd3b9018b4cafeb8b02c9b08b00c48f8abe55c88a7e0f9d8a6c67b389a8159289943981898c180c897e9e5c897430fa8959ec9e883825e4883188d2881bae09880948ff87ef607b87af6dbb8739ef8786edd94586d2dcde86a4b7d68698f625867a8758864f6fe9864a17618639d35d85c4ae3284fdf8bc84948c63848f9194847892e48411c8bc83e2b03383bdb7d7836a643882aa160b826b8893
  | 7, 9 => 0xa5151a39a4dddfcfa4cde5cda4b936b7a4a0d751a46a0129a43e0b09a3c54633a30fcab5a2d4b0bba2d128c4a2a598a9a21bb82fa20951b7a17419bfa16d477ca02cd5eda02c1f6a9ff356169f6208409f473ef19f0120089ef5815a9ef1b5419ee8402f9d8085719d693aad9d577f529d46d0fb9d4562d09d1992669d020e569cc227399c7723ca9c5430949c1426b59be8896a9b69b2ca9b680f909b0e5f319b02a3d69a552cae9a1ee6d7998be1649966336f993a6305992ff8b498ede31198c5d58397bb0c7997acbdb1979656a297457b0a974009a19726d06897258909971bbe4996e4dc7b9667385795e2726695e0fb9794fe1ff993e5cbe993dbdd18
  | 7, 10 => 0xb2df2d80b2b73e45b2ab3aa7b2451aecb22f5b1eb1d7143db1c5f320b0c05a58b0b93c27b0a24d24b096b845b050b63ab032b5edb0040d53afba7b93afa095e0af1f112caef18a41ae59e497adf88a58adcb1738adc5e907adc0bf04ad89a750ad7b7eb6ad2eddccacd920eeacc4bd5cac942925ac82173dac2d09c9ab96218aab951a5aab6b9f0dab4a57d0ab1e6490aa85986baa393c06aa2b2da8aa1d5a1ca9ff5d3ea9f54c86a9de97f6a9be5ca7a93d9ef2a908566ea884c648a84df81ca84c7657a8338574a7e08a16a7bc976ba7a4d5f3a76b286fa7699ab9a7243d11a6f0d00ba6eefa16a696b787a6746854a668c145a60b2c13a5df2d46a56f79fa
  | 7, 11 => 0xc132c639c10ff2eac0c41093c047c27ec03691f8bfe9d392bfdf6843bfdddbd3bfb81cb6bf40bc43bf08a825be7605d9be3befbebdd1ba64bdc5b450bda6d551bd8f8998bd816734bd67066dbd343ab3bcb499b3bcb49530bc9c0c5fbbc864ccbb77a7e4bb3418a8bb08f23ebace1b3bba97ccefba8ea619ba1050b3ba0d184db9b84eddb971657ab95c4acbb9375b9fb90d6e09b89a4bd5b88be143b83022a8b80069d2b7d46b43b7abe818b777c4cfb7599c14b754e947b739b4d9b6fad843b6a4277fb62bb33ab5a4d64fb58526fbb5582c3eb5371cfab48a66c7b42c08acb42bb93eb428baa5b3dc40a1b3d4c4eeb3b074f7b398956eb30c7f63b30afdea
  | 7, 12 => 0xd14ba1afd146d3add12d17d1d10cbcb7d108534dd0dcdb7bd088a228d02833bacfd9e847cfb91ec9cf765337cf1008b0cefc612cced9670aceaf8706ce6bcf8ace46616dce143b7dcdf784aecd77485ecd726d92cd679067cd3d5fe9cd1875e1cc7f1d10cc63f5ddcc57ed5fcc1bceb9cb37e1d1cb159846c9e68fbfc90df1b9c909674cc8b0bf57c8a83902c819e380c7a5f6c4c784c775c7185bc7c6ac3bd8c65c40bac639282cc627700cc61d2677c5ff39a1c544ca0dc506b13dc45d8fa7c3ec82f8c3c6c763c3781d1dc31e5a8dc31dbbbfc30144a4c2cd0c77c2aac395c244f79fc219e298c1ef4465c1d7e215c1ae50e5c18604b2c1609695c15ab574
  | 7, 13 => 0xde0c226bddbebd3bdda7b50cdd6b91dedd1950dedca9fd68dca588b8dc9f5b07dc8abbcedc71d6f2dc31a644dc2f9540dc185a64dbf5f780dbef145fdb8b9fa6db640746db57c61adb43e105db321b75db126aabdae8fa02dac79d07d9e22a7dd9a827dbd969bdaed90dbaecd8efed87d8c261dad8c02ba6d8ab8c6dd860e58bd8571898d83d9c09d7f98b4dd7ecf42ad79fc674d74b9fccd72631afd723b091d7081d77d6b81969d633f60ad56c63b2d55bd06cd53f86afd53e2f9dd4f9c91cd4dee52ad4b8aee9d48bc19cd46a395dd42cda16d411b917d3e2b5f8d39c51fed3984e2ad39206b0d2abcf64d29b90dad28a48fcd234f3ead168923cd14c61b5
  | 7, 14 => 0xedfc3668edde4b17edd4fa86edaa811fed861738ed0e748aeca9b022ec953893ec649995ec18f9fbebea2dceebadf43beba38b26eb8d1f50eb5b6847eaff7cbbeab87239ea4cc358e9c52779e97086a6e95de944e941e931e8d49d57e7e545a2e7ce666ee776ca17e73c13c8e5d309aae56d3d5be5661d35e54b256de4d7559fe485ba91e47c4251e42b15fce4205b86e3e115d3e3d9d697e2e238b9e24d3f82e23d0160e2134819e1db0a1ce18f4f1fe17f25fde16ec25ae13de105e0f8803fe0c069efe07e1902e0277a65dfe41a30dfc0728cdf6f9a27df2f56a6decb254cde98d7abde842ec3de6f41cade6cf44bde5dd1ffde5c4386de4dad80de495e59
  | 7, 15 => 0xfcef2995fccf5712fc5978d2fc09642efbc92630fb70e3a1fb58285ffb3c0fc5fb10c087fafe024efad175befaa06856fa88a085fa0e9511f9dc8960f9b12052f93ef3d4f905cab7f8718d19f82972b5f8029c7af7ea53a7f7daad3ff7d7dc52f7aedcd5f75ce064f6be1b59f6819ca5f665e77af64e45d9f59009adf4eb92e3f4e6690cf4e3d6c4f4d3bca8f4cd8230f4bd442bf4ba130ef494a606f48dc47df4328f65f42e624af4216b0bf3e928d1f3e0c51df25056e8f1d41850f1c5bab3f0f52b22f0efa983f0e7b5d2f09c7637f08ed00df05a6807f043c8f6efabf436ef9d6152ef2bee39ef22cc38ef189e53ee9f484bee99326fee5c41c7ee573222
  | 7, 16 => 0xffdf9f6affa51c9eff68985bfed01455fea8ae78fe9888c1fd9c6aa0fd3b8b21fd2993cefd1e2335
  | 8, 0 => 0x13172ba71306919e12afea60127e08431203cd3d11f56dd811aa665d11984aaf1134d98b10fb98ac0fd78a7a0f597a970f3fa5900f3ad1d20f0eb80d0e0815b50d82bce40d0d0f390c773f860c5d09e50c0d30c80bfe0a830b0609310abeb7b10a944c7d0a7c280e0a7b81a90a6e173a0a4627ff0a2c156509de22d109362f25091c8009090539cd0833f08107db97c8076dbcc5074f5184072b442106f85203069910f8068a022605dedabf05576b58053879fc052a6dd704d9263804c06354048b09aa0449746d039fa6b503976f44036a1861030b9f2e02b2e7c0029f3d0301dbcf08018e46f8011ae94c0109c30d00e490f200e34df100ddf2a300274461
  | 8, 1 => 0x2603f20d25cf8ed2254a64ef24ebbc02247c3e7f2456a3632406283b23d8dc0a23c8f7f1237cdf7523771c992374e4992337f35b22cbe4a522a83ace224ab55921d1e5fa2192b39b216a7a5e20d53b2f209f6777207f553120413c611fdf7d941f598dcd1f233dd11f1de2f31e9031351e52e8751e4a28f41dedaf2f1d6cc1251d29cf891cb620801c4f9d401c21cf931bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51ab270b81a80a4a91a19358c19cec221198c7073194af0fa191da05118f6971718d249fc1884162217beeb92179e92531795e897168f19c1165c071915c9f8f41526407d144d75e413d5d6711398ef5013741cbf136fccfe133beb48
  | 8, 2 => 0x3ac240543ab903833a93fdb63a909cad3a5d6d8d39a40a08394fb8b4379bce51378e462f37839df3375cae673674907336650291357b370535758c3a353ad8eb351f28e734f24128340a2dc333fa8a6f330faf923281b02f3242a89b322fe9df321af59831cd2cc23157935130f8a7682efb36e42ee480802e5e87332e5ad0f42de250752dc2dfc42d85324f2cb507312c54b4db2c3f58a52c07c3d52b7606152b6edaf12b6a57012b61d0852b1fd4852adb030f2a7f57d22a709c152a4383fa2a03bd0c29c14690299e18fb298a64c92946da27292cd5a028f77bf628c93b4a27dc96a027b71d742770017727335ae826e82b0126516308263c19f42629e4ba
  | 8, 3 => 0x4f3dc68f4f23b3f54ddd2f934d654bd94d1f0d0a4c976bcf4c3413564c197ce34beff0934b8bd0864b7de2204a65ae6f49e3d24e49ae78a44982a83a490f85aa48c49ed0485d335648262bfc47aa8650479eb2bf4732c7a14719203d462e36a1460f73274601619d45c4a49d455186bb44bce07c4424224d43007ac44231548841bedf3841a5e61041579f7d4127055140fbaa51404f1c0b404bf1994005044c3ff68f7c3fb6052e3f6bf1183f465bba3f3c68383f236fb03ef803273e95daab3e8e344a3d5b38783d4653de3d421e443cecc7523ceb48163cd658e83c82caf53c72e43a3c5548163c47a3c83c1a0eb13bef7fd43b7a38d33b6203c23b44520b
  | 8, 4 => 0x650d018564fe0ced64981988640b0b2163e0daa3637cf86f632cf89862e4a824623d59bb61cbcfb861ba2ea661aab76f619d587e61437d3a611f4c9560e283725faa0f485f0070025ec4e5225dfdfb1f5df314645d2251fb5d17cb925d16d8ca5cd9d4965ccd19515c84385a5c2d31435b642e405abc8ed05ab1743c5a9e160e5a07587a5a04d7e2595bcad858d9d4175863acf85843cc14583a9aa157fe302e57b36da457071c3856f6dacc56d70d6f56cab36256bc14ea55b0691a5566f34b54faa4b654b439e8547a381d5408293353f686ff53af9a6d536d36bc53580fea52d9dbb35288adbf5259d3f651e8ca485169f3c25146eedb4fb656414f47666b
  | 8, 5 => 0x767fbeac7656ba3b765248257610422375a3384475835276757c98e975799391749a9120744b2fc67433b9e77432ac4a74202eff740f0c9873f2d57473f1f2d173c806ee737eae2a731551ac730253f4723112c2722f1a60712eded371246430709f29e06ffb47d66ff842d26fe334a96fc605806f96aa0c6efb5b9c6e9f6f316def1a866dc9ac696d7021b16ce1db266ccba2d86c6fb5386c3fb0cc6c2af9786be59fe46bdfc9916bd100ab6ba28d866b6945db69f7689d6990f250697b9b7e696c7d4d6929973568cac957689a8b93686b79bd67c38335670c27f9668492776673a3f36633c4bb661c891c65bf9eef65a9e554658d4dec6589e6d0657e3cb1
  | 8, 6 => 0x88f3d1a288d9bf08887d9a7e87eccaff87d44ae6878f7c00878bfb77873abcfc85a5fba685618e7785096e7584cb225e847d64f584515c628338b34d8335bccb8324efd282f60cfb82af41db8245fc6c81c436db81825f168160916381544ac580f8674380bf2f29805cdfa18059a252800163fe7fdacc907fd0a08c7fb76cb07f4e6f717f3218677f19460a7eb1fcf27e66cd0b7e22d36f7ddf8e827d8efbe07d7af2fe7cd1c3137c5b23ec7bf5a68f7b71e4607b34b1e67b0410d47a915ed17a7d51517a73dcc57a72d5957a55ec8979eed83c79eac4a479e4cdcf79413ee278bbf1df789c2ad6781b5a2d7761408c775fe21d7703944876f5200b769239d8
  | 8, 7 => 0x9ed6f20d9ea809f79e80c2f39e7fde839e6b37349e5286c59ddc40279d99e6009d7dd3be9d74f3089d5b548d9cc2dcc39cacdeca9c2db8489b2729919af4a6149a6fb15599e605dd99601a5b9953801d98a02c33988a940b98183d3a97ac1cb997a08bf0973ed5bb971576b396bfd52d95f6170295a5e4029575775e94ba15be9422854893ed392e936e5d7d92e0a5cc92b76c1d924c0e4491b43b41916cbbed90bdf75290af3f80904481bd8f50254b8f2bc7448ea617348dbb17a38d8d8c8c8d7050208d6196138cf9d90f8cf5db518ca08ee28c564a1f8b313f378af104c38ad60a1f8abc432d8a80765f8a4c21108a31c075897f98c8896c6154891d8b73
  | 8, 8 => 0xb5c96880b428e0a8b3a73663b36f1e86b359fd8cb3030af2b1b9b89cb1835a13b0ba412eb08cb4d5b07cfb78afe6373aafb0dd90af18598aaed3962eae97cbcaae42d19aae0840e0adeac070adb40031ada8e087ac905a35ac36fad4ac0707d9ac03c689abd1ae2faba80171ab8343f3aa8f5ebaaa0ea173a9dcb0daa9873909a9167427a8b166afa87d0737a86d7689a854886da8249728a7da70eca7b45779a7a52599a787170ba7451c10a7325707a6c36e48a641cd3da6132c8fa5e1048ba595d4a4a570bcdca4c972f6a4219285a3bc95ada2bcd0bba2856c09a2801d8da1f93924a1798e48a0879d3aa0580e3a9fe86e8d9f9d36f59f7083209f665d63
  | 8, 9 => 0xc85c2247c8200e9bc8056c20c7b2b977c78ef939c74fc98cc749d4ecc6961c3bc5d12534c5abd254c57678aac4fea445c4724e40c401c7bcc3c94e1ec397ce49c35c2706c31a71ffc30c1d85c25b793ec24ca125c24a4dcbc2054b3fc1c961a3c1a17268c1905420c13ca045c1162fb5c0b1d38bc0277fcebffa6377bf932072bf344d4bbeaa9bedbe9151c1be46a967be3cff8dbda79e73bd29a123bccc0212bcb2b5c1bca76cc7bc96a868bc493651bc2f8825bbec2fc5bbe65413bb73ec4ebaf6b536bac7e909ba9d028bba6412eaba5dd02cba193071ba1050b3ba0fad65b95c4acbb95728e1b94a71c2b917cd8fb91526ddb8e99161b8d96746b5f3d32a
  | 8, 10 => 0xe11b01c6e0d994a5e079795be052c65fe02ff8c6dfdc66f4df3590d5dde4342cdcdb46dbdcae7700dc11c6f9db22e5a3da3e4308da3bba91d9ce1a0cd980a4dad965f631d8a178c2d8a058a1d85ec19bd7202886d702bf77d64c5e49d6069045d5a17579d5785759d56e1b5dd4950c5cd4029aa7d3261dd9d2ffd68cd2ef3c3dd2e7ae7fd2cc32a8d2239776d18f0176d170931fd12c9509d0c5d5bfd0a58c92cf2bfc21cee4c0d7cdfdc547cd8669b3cd75390ecd1d64afcd087d4bccf611f9ccc2315bccb1442eccaea0ebcb56f0a8cb4cccc0cb22ca65caea6e3dcaada87dca61dc07ca5fb61aca247a61ca0f6bfbc9723d2ac93813c2c8df9adec88e04d1
  | 8, 11 => 0xf50052a3f4eb2b32f4ea3e47f4d53b27f4c26ffbf4a87c20f42ebc7ef3481209f2d76f2bf2d2750bf2cdd8a2f29f9c74f29d48ebf16dda4df110d2ecf0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbfefced22eefa70086efa22a00ee9ef714ee7ae469ee43f5cfed4cb68ced407379ed235708ecd2ff23ec49cb77ec02065ceb9a0147e9ece1f0e9c11186e9b0e5b2e98d012ee955a311e945017fe90c618ae8b74285e8083267e7b46f4be7a23e5ee7919837e71ca81ee646e807e5e6e061e5b9d19ce5b3348ae59bb07ae591dc4ae57b7d34e567925ae548998ee4f1973be4c3df4fe48b24f7e3e7eb29e39c45fae2b31bb3e2699555e1daa23be1b418c1
  | 8, 12 => 0xff4ee851ff42f187ff1600c5fe4a5a22fe120a71fe02d276fdcbb131fdae81a5fd3f6a72fcd07d12fc481500fbb7c077fba678c4fb7f6cb6faea3f8cfa8ae9a3fa551912fa15893bf9305a69f921b10ff83aaf27f8213c27f7e6f7f4f7e43a7df6b1a46cf65a6128f5fca222f589f083
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4dac79d07d292fa8ecd087d4bcbc2a3a1c2f82f95be137c31b2f317faaa179779a31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d475dbbe83f2081f13dd5d1c1343d60ba19d9378515d5932113753dcd0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4103000000000080000100400000008020000130082020000002080000000000040000008200000000000100000020800000831080800000000020000000001000000208000000010400000000820000020c4202
  | 6, 0 => 0xeab1060982800000000040000010205c8304123050000000000000000204080000000002000004010000000620810000031040800c620a40800000081020f3106098280000100418006201c40a00621012040031008902000001004180000000000804148430500000260810000000000400000000020061095207000006208100000000007102a98260a84200123050000000000000000104002cc418260b88038c1305
  | 6, 1 => 0x800000000000000000003c8604c830500000620810000000000000c212a40e0000000006c401c6098280000000004000000000c00000000010f310609828018c414810000000000388038c1305e41820a9828000000001800000082000000000000c420a60982e2006304c142cc418260a000000000100310809020000000000c000000000c0000000001641b2401828018c41481000c218240e0000004100
  | 6, 2 => 0x80016310814000000000c95620c1305000000408100188404810000000820000414c420500000000030000000000000c620a409c83041230500000000018000000001800c218240e0000000000e4182091828018c41481000000000040000004103003080b102b20d9200c1538c098860a006210120400000000008000001040c00000802000000000001403084a9828000001040000000000020063105204
  | 6, 3 => 0x421000b18280000000007906082460a00000c41020000000000f2195414c14000008020c8046484305e43026418280000000004000018820588414c130500000200800000000000400000000028061095305c2b106098280000000005aa8c9a860a000000000100000040810009840481000000000068062105305c420a60982b5588304c140000008200006210120400000000006200e304c1400c218240e8420115305
  | 6, 4 => 0x3188290280188404810000001020400621012040b310609828000000000c000009820400620c1205403084a982800000000040000008200000000000300000200830000001040000000000020000000001000000000180000000010000008020c000000410000000020800000000000138c098860b88414c13050000000001800000000040000000000000000000600000000030009840481000621aa40ad5464d4305
  | 6, 5 => 0x640838000000000500ca90860ac836480305003108090227181310c1400c420240800048c4205c40aa6098280000000005aa8c9a860a00610c1207003188290220184254c140000098204000000000300308609038000031040b90c099060a0000000001000000208007988304c1400c620a408000000410000000000018000000001800000000020000004103000000000080000000007108a98260b88414c1305
  | 6, 6 => 0x30f31060982e5588304c17100318260a00000000010000000000f3195414c1400c202c40a000000000100000020800018c4148100000000002000000000000010621010000000000000000000080000000005
  | 7, 0 => 0x18000025441c0000000002002000e2050020a0b10280000038414000000000200000000000000000000800000000140000000000000000000100000000040000000000800000000020000000001001300110280105028814000018220e000000000300000000038000000000c00000000060000012104000000000200000000010000000000400000000010010082902800800188140000000002000180e205
  | 7, 1 => 0x3001053048140000000004002000e20500000000048001a1548140000080200000000a10700000000030000000000400000000060000000009003080b10280000000004000300440a0000000000000000000080188304814000000000000604c8205000006208200000000000000000000600620c1205001a86a90280000130408000008020c003041220500000000008001935081400000000080000040106
  | 7, 2 => 0x8288380002058814000010820e00000c110700000000028000000002800000000000000000002000000b0828000e05881400000000060000000002000000000180119018814000001c20e000580e205000aa6290280000000000000000000600164d420500000000010000000000000c418240a00000000080002c0910280000000028000018820a000000000400000200800000a30481400000000000063105204
  | 7, 3 => 0x80006048814000020a20e0036480205000000000000080058814000a82440a0000000002000006208200000020410000000000c00028162050000000000000000104000000028208000004c1020020a0b102800000000280000000000004140220500000000010018045481400000000000000084107000000000080006048814004c9a840a000000000000000000030000000000000c42024080000000006
  | 7, 4 => 0x32051028000001841c004012a40a000000e10700000090820000000000c000702440a0000000001000000000100000510410000000000c000291520500000000018018430481c004281c40a00000000040000000004000000000100000000004000010910700000000008000040441000c218240e0000000009000000000000188304814006a1aa40a000091520500000000008000e0488140000024208004140a205
  | 7, 5 => 0x6088380000310410000019020e0020012205000000000400000038410000000000c000000000a0020a6090280000000004000001c20e000189520500000000028000000000c0000000006000000000a0003460902801191548140000000000000000000a000000000000000018410006082c40a000000a107000000000080080048814000018220e000000000300000620820000e048814000002c20e0000000002
  | 7, 6 => 0x180000000004000000000e00620c120500000050820000000000c0000000006000000610700000000008000000001c008282c40a000640a20500000090838000a048814000000000a000000a10700000000020000000001c00000000000000012105000000000280000000020004a81c40a00000000000022a6090280000000010000000000e000000000a0018a621028004103881400001882040061095205
  | 7, 7 => 0x80320814000020220800038d5205000000b083801050548140000000000000000810400000000010000005041000000000060000012104000000000180184354814000001c20e000285520500000000008000000000000000000060000000002000006408380080254814000000000a000010510400100421028011505881400031aa40a000000000000000000000000032041c00010aa40a00000c4104
  | 7, 8 => 0x800000000040000000003000000000400055304814000000000800201052050020a071028000a00881400401aa40a0000004100001004a90280000000018000000001400000c4104000000000500000028410000002420e0000000002000000000080080038814008a98840a00164d42050010a09102800000000240000000000000000e10700000000018018c414810008281c40a000000000a
  | 7, 9 => 0x3106090280105038814000000000e000000e10400000000038000040441c000000000600000000000000c0910280099350814000000420800604c8205000aa0b1028018830481400000000020000000002000000000480000000028000000000800000061040012a091028000003841c000c9a840a00000000060022a421028005404881400c098840a004140e20500310609028004104881400000000100000101107
  | 7, 10 => 0x40b1028000000000c000101c40a0000000006000000000100006028814004010840a0000012107000000708280105018814000118a40a000000000100310609028018430481c00c420a40a00350d5205000000308280098104814000702440a00000c410400014609028000000000c000018820a00654c4205000000000100000000000000300440a000000000300100829028000000000800c418240a0000000001
  | 7, 11 => 0x34609028008042481400c212a40a00000000050010a82902800180388140000008200000000000000000000050000000000000010aa40a000000000000000000010008004881400000000000000000001000140b1028000a03881400c21aa40a0000105104000000000180000000018008281c40a0000000005000320510280054154814000000000a0000016107002326a1028000a314814000018820400048d5205
  | 7, 12 => 0x8488380000000018000000000c000000000100000070838000000001c008c90840a0000000002000000000280000000000000000000c002000a205000000b0820000000000c000000000c000000000300100829028000000001800ca98240a00018c120500000000000000000001400000802000000000002000142a90280000000014000000c20e00058c420500000828838000000000000c418240a0003880205
  | 7, 13 => 0x2326210280000000004000b18a40a000000000000000000018000000000c000000000000154c1205003108090200188304814004202c40a0000006104000000000200006058814008292a40a000001610400034829028010515081400c418240a00000000020020a2090280000000000000b18240a00038c120500000000030000030441c000000000400000000030000000001800c8324814000001c20e0000000001
  | 7, 14 => 0x20a6a9028000001841c000000000600610c1207000000000500002048814002a82c40a0000105107000000000100000000018000c81440a004140e205001284a9028000025441c00c620a408000381220500000000018000003841c000322a40a00000000090000080882000000000200000022208000580e20500000848838000000000000ca01c40a000000e10400000000010018830481400000000060000000006
  | 7, 15 => 0x500188304814000000000000000000000000005083800c5310814004019040a000000610400000000000000003841c000000000800000000010000000003800000000180000000010000000000a00100829028000000001c000020a208000000a104000000000500000000018000500440a0020095205000000b0828000a04881400c620a40a0020016205000000000480000000004000001420e004540e205
  | 7, 16 => 0x280000000008000000000200604c820500182091028000000000400c418240a00000000010000000001000000000100000000000000001610400000000010000004841c00002022080000101107000000000180000000014000001c20a00064d4205000000000400000000000000000000600164d4205000000708200000048410004c00440a0020115205003084a90280000000000000018220e00620c1205
  | 7, 17 => 0xaa0710280016048814000002c20a0000105104000000000500000000028000002c20e000000000000000050820000000001c00c098840a0000000000000000000100184354814000000000800028c120500000000008000000000c000000000200000c4104000006a082801894148140000000002000000000700000000038000000000c0000010204000000000600000000010000001841400001882080000000005
  | 7, 18 => 0x82882000d920081400400aa40a000000000100000000030000000001800000000060000000001001302090280000058410000000000400000000060020a011028000600881400c418240a000000000400000000030000a058814000000000a002509520500000000030000002841000c418240a00000000000001c829028000040441c0000000008006210120400000000040000040441000000000000000816205
  | 7, 19 => 0x100849028000000001000c212a40a000600e2050002c6090280188404810000000000e000000000000000030820000a03881400c21aa40a0000004100000000508200000000008000502a40a00000081020000064083801193508140000000002000000000200000000018000004841c000101c40a000000000a000000000280000310414000000000a0000000006000000000100105028814000301440a0020084205
  | 7, 20 => 0x1000510280000048410000501c40a000000000a000000000000000000020008298240a00000000030000c6090280000000024000000000c00000000010000020080001883048140000000000000000000200000000038018430481c00000000040065105205000008288380002038814000021a20a00000000020000000004000000384100000000002000000000600000000010018430481c0000000002000000000a
  | 7, 21 => 0xc0b10280006038814000000000e0015412205003084a9038001a41481400c4202408000000000a00000000018000031041400c418240a000640a205000000000300000000028000718240a0000000001000000000000085210814006082a40a00000000080032a8290280000404410006419240a00000841070000000004800180388140000000000000000000000000620810000000002400000000040000040106
  | 7, 22 => 0x20a2a90280188304814000c01c40a0000000001003188290200016038814000000000a00038c1205000008088200000000000002a80c40a0002812205000000000280000000004000a82c40a000000000100000000000000000000400000000060000000001000000000080000000028000000000000000c41040032a42102801883048140000000008000010510400000640838000600881400000000080041416205
  | 7, 23 => 0x100071028001603881400000000040000000003000000000280000000008000000000000069052050000082883800000000240000010204000000000100100629028000030441c000012a20e0000812205000000000100000018410002a81c40a0000000005000000000000000058410000002420a00000000040010003102800000000040000000000000000000a000006408380080320814000000000e0000000009
  | 7, 24 => 0x130011028000000002800c418240a0000000000000000708200000000018000000000600028122050031080902000c531081400400aa40a0000000000000246210280000100418004290840a000000000700000000000000001841000000000040000000002000006408380000000008000102440a000000000000000000010000000001c000000000200620c120500000808838000a048814000001c2080020016205
  | 7, 25 => 0x82883800993508140000000006000000000200000000030018830481400000000020000006107000004208380095008814000002820800000000060000062082800004044100000000010003041220500000828820000002841c000000000a00464062050020a621028000005841c000b01c40a00000c4102000000908200054154814000000001400620c120500000000048000025441c00c098840a0000000006
  | 7, 26 => 0x1008a9028000030441c00c418240a0000109107000000000180016048814000002c2080003812205000004208380080210814000000c20e000000000600318829020000031041000000142080000000005000002608100098104814000020a20800000000020018a091028000000002800c418240a00000000020012a05102800c1048814004298240a0000000001000000000400084048814000302440a0025095205
  | 7, 27 => 0x32051028000040441c000002c20e0000016104000046a9028000040441c00000000060000000001000140710280016048814000010820e0000000007000aa0910280000000020000001c20e002141620500000000028000000000c000000000c0000000006000000000280000018410000000000a00464d42050020a421028000002841000000000040063505205000000000000000000004000101c40a0000000008
  | 7, 28 => 0x70820000000000c000000c20a000000000a00000000000000005841c000000000c00000000050020a0510280000000018000000000200068c12050000080882000d9200814000000000000028d52050030860903800953048140000000006002001220500000000018000000000c00000000040020109205000000000100181414814000c01c40a000000a1070020a01102800c1104814000000000200000c1107
  | 7, 29 => 0x31882902000c1354814004010840a0000000003000000000000000310408000000001200058062050020a01102800001004000000000006000010510400308609038001a414814000000000a000004c102000000000380188304814000000000200038c12050012a0b10280000100400000000000c00000c41040000000001000c8324814000b08240a0000000003000000000280000404410004001440a0000000001
  | 7, 30 => 0x30010531481400000000040000000006000008088380000310410000002420e0000016104000000b0838000031040800000000000021484205003108090200016038814000018820400000c810700000000028000000001400000000000000000003000000000080000000020008281440a0000000001000006408380000000028008298240a000000000000000000018000000000c002a0aa40a0000000004
  | 7, 31 => 0x2801051548140000024208000540e20500000050820000000001800c620a4080002812205001000b1028000032041c00caa0a40a0000012107000000000000000000000000000000400000000040001c0110280000000018000000000800614c12050020a0b10280000000008008281c40a000000a1040000c0710280002048814000b1aa40a000000000600000000050000605481400000000040000040106
  | 7, 32 => 0x2c20a0000000005000140110280105008814004012a40a0000006105000000000100180254814008298240a000380a205
  | 8, 0 => 0x8088380000000010000000000e0000000006000000000200000000014000002c20a0000055105000000708280000028414000000000c000008410500000000028000041441c000000000e000000610500000030828000000001c000000000800000c110500000828828000032041400001aa20a0000101105000000708280000304414000002420e0000105105000000000280000000014000000c20a0000000001
  | 8, 1 => 0x308280000200414000000c208000009510500000000030000000001c000001420a0000000002000000000500000000010000020220a0000080105000000000380000000014000001c20a0000000004000000308280000000000000002c20a000000000100000000038000004841c000002420800000c8105000000000380000000008000001c20a000001610500000070828000021441400000000060000000004
  | 8, 2 => 0x80000210414000002c20a0000101107000006a08280000008414000000000c00000000060000060882800003104140000000008000000000000000000010000040441000000000060000000002000000a882800000384140000000000000000000000000000050000000001c000001c208000000000400000000018000000001c00000000080000000004000008a8828000005841c000018220a0000080105
  | 8, 3 => 0xb08200000000024000002420a0000000005000006088380000000010000000c20a00000c110500000000018000000001c000000c20a0000105104000000000380000324414000000000c0000002105000008288380000200414000022a20a000000000a000000508380000000004000010a20a000009510700000050828000000000c000000000800000c110500000000020000040441c000000000c000000000a
  | 8, 4 => 0x50000000001c000000000e0000105107000000b08200000304414000000000600000c910500000000010000041441400000000140000000008000006a88280000008414000002420a0000015105000004a0828000003841400000000040000000005000000000300000048414000002420a000000000200000000020000000001c000002c20a00000151050000042082800000000240000000000000000a105
  | 8, 5 => 0x4088280000000028000000c20a000000e10500000000030000000000000000000080000000000000000000380000048414000000000a0000000005000000b08380000028414000000000a0000000005000000b08280000000010000002c20a00000d5105000006088280000200414000000000e000000000000000070828000000001400000000060000000004000008488280000414414000001420a0000000001
  | 8, 6 => 0x10000000001c00000000040000000007000000000300000038414000000000e00000000000000000002000000000280000000002000000000200000000010000000001c000000000a0000000006000000000500000000018000000000e000000a105000000000380000414414000000000e000000000300000000020000040441400000000120000000003000000b08280000000008000010220a00000c1105
  | 8, 7 => 0x708280000214414000000000a0000000004000000508380000000000000012a20a0000041105000002a88280000018414000001c2080000000002000008288280000414414000000c20a0000080105000000000200000000028000000001400000d510500000030820000000001c000000c20e0000000000000002a88280000414414000018a20a0000000006000000000280000058414000000000c0000080105
  | 8, 8 => 0x400828000000001c0000000008000000e10400000828820000003841c000020a20a0000080105000000708280000008414000000000c000010110700000000010000000002800001a820a0000000002000000308200000304414000001420a00001051050000000001000000384140000000004000000000400000000018000001841c00000000080000000002000000000300000038414000019020a000000a107
  | 8, 9 => 0xb08380000000014000020a20a0000000007000000000280000000004000000420a0000016107000000000180000150414000020220e0000000001000000000200000058410000001c20a0000000005000006208280000048414000021a20a000000000300000000008000000001c000019020e0000000000000000000200000038410000000000e0000000007000000308280000000000000000000600000c1107
  | 8, 10 => 0x908280000000010000001c2080000000003000000000180000000004000001c20a0000015105000000000100000210414000001c20a0000000002000000508200000000010000000c208000000000400000050828000041441400000000040000105105000000000300000324414000001420a00000061050000000002800000000100000000006000010510400000000018000000841400000000020000000003
  | 8, 11 => 0x380000000028000018220a0000000001000004a88280000000014000000000c000000610700000000038000000001c000000c20a000000000a000008688280000000010000021220a00000c1105000000000000000404410000002420a000000000200000000008000000001400000000040000012104000000000380000000010000002420a0000000006000000000380000000000000012820a0000016104
  | 8, 12 => 0x200000058414000000000a0000000007000000000180000104414000000000a00000c1107000000000380000058414000000000e000000000400000000010000003841c000000c20a000000000a000000000380000000008000001420a00001051040000007082800004244140000188208000008410700000000020000005841c00000000000000000004000000000180000414414000002420e0000000007
  | 8, 13 => 0x708280000214414000002c20a0000000006000000508380000454414000000000e0000000000000002a8828000000000c000000000c0000054105000000000280000000014000000c20a0000016104000000000000000000008000010020a000000000300000400828000000000c00001aa20a000010910700000070838000003841400000000080000081105000000000280000000004000002420a0000105105
  | 8, 14 => 0x30000000001c00000000060000000007000000508380000000010000010020a000000a105000000108280000414414000002c20a0000000002000000000000000414414000000000e0000002105000000000200000000014000000000600000000020000000002000000000140000000008000001210500000000038000031441400000000040000000002000000000500000200414000019020a00000c5105
  | 8, 15 => 0x30000000001c0000000008000000000a000000000300000304414000000000200000161070000000002000000000100000000000000005510500000828828000000001c0000000014000000e10400000000018000004841c000018820a000000000400000090828000000001800000000080000105107000000000480000000028000000c208000000000300000000018000000001c000001420a0000000007
  | 8, 16 => 0x100000250414000002c20e0000101104000000b08280000008414000020a208000000e10700000090828000000001800000000080000016105000002a0828000015041400000242080000015105000004208280000000008000000c20a000000610700000000010000045441400000000140000000007000000308380000324414000020a20a000000a10400000208828000000001c000002420a0000000006
  | 8, 17 => 0x80882000000284140000000008000001210400000000018000000001000000000140000000004000000b08200000000010000018820a000000a105000000508280000000014000018820800000000090000000003800000000000000000002000000a104000008488280000018414000018220e0000002105000000508280000008414000020a20a000000000300000000020000030441c000001c20e0000000005
  | 8, 18 => 0x18000000001400000000080000006105000000508280000404414000000000200000c1105000004208280000000010000018220a0000000004000006208200000000008000000c20a000000000300000000000000000000c000020a20e0000000001000000108280000154414000000000e00000811050000000003800004144140000000002000010d105000000000180000304414000000000e0000006105
  | 8, 19 => 0x828828000000001c0000024208000000000700000050820000000001000000000040000000005000000000300000058414000002c20a0000000007000006288280000038414000000000c000000000400000608828000010441400000000040000000002000000000100000028410000000001400000161050000007082800000000080000000004000000000a000000000100000414414000000000c0000000007
  | 8, 20 => 0x10000000001c000000000e000000000100000000010000000001c0000188208000000000200000050828000000001000000000080000095105000000b08280000000010000000420a000000000500000400828000040441c000000000c0000000002000000108280000304414000000000c00000161050000040082800004044100000000004000000000000000000018000000002800000000020000012107
  | 8, 21 => 0x38000041441000000a820a00000121050000000001800000000100000000000000000000200000000000000001841c000018220a000000a107000000308280000000004000000000a000000000100000000008000000001400000000020000000007000000000300000350414000000000800000c1105000000000380000000018000002420e000000000a000000b082800002504140000000004000000000a
  | 8, 22 => 0x80000414414000000c20a0000000002000000000180000214414000020a20e000000a105000000000180000000010000022a20a000000000000000030838000041441c000000c20a000000000700000050828000000000400000000060000000004000000000200000154414000000001400000161050000060883800000000040000000010000000000300000090828000003841c000000420a0000000003
  | 8, 23 => 0x380000000000000001c20a000000000500000400828000002841400000000060000000007000000000200000008414000021a20a00000c1105000000000380000254414000000000a00000c4105000006288280000000008000000000e000000210500000050820000030441c000020220e0000000001000000000380000000028000001c20e0000000007000000708280000304414000002420a000000e105
  | 8, 24 => 0x38000000000c000000000c00000c4104000000000000000350414000000000e000000a107000000000200000104414000000000200000000000000000000000000584140000000004000000000700000000010000000001c000000000600000c4105000000000100000000010000002420a000010110400000050828000000000c00000000000000012104
  | 9, 0 => 0x38000000001c0000000008000000000500000000028000000001c000000000a0000000004000000000280000000014000000000e0000000005000000000280000000014000000000a0000000005000000000280000000014000000000a000000000500000000020000000001c000000000a0000000007000000000200000000014000000000a0000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_106 roots_106 5 s ws hint
  | 1 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 3 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 4 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 5 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 6 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 7 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 8 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 9 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 10 => checkCutEntry dom_62 roots_62 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 137 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 137 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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
private theorem z7_512 : ∀ i, 512 ≤ i → i < 518 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 512 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 518 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))))))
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
private theorem z8_352 : ∀ i, 352 ≤ i → i < 367 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 352 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 367 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 36 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 36 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938371985970688735523635200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101129__k11_aux

theorem PEqualNP.Outside.V_meta_101129__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938371985970688735523635200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938371985970688735523635200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101129__k11_aux.upper, PEqualNP.Outside.V_meta_101129__k11_aux.lower⟩
