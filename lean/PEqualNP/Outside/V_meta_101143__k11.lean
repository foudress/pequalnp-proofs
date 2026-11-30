import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101143__k11_aux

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

def dom_90 : Nat := 0x50505050000000005050505
def goal_90 : Nat := 0xffffcc00ffffcc00cc000000cc000000ffffcc00ffffcc00cc000000cc000000
def roots_90 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0xffffee00ffffee00cc000000cc000000ffffee00ffffee00cc000000cc000000
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffffaa00aa00000000000000ffffffffffffaa00aa00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffffffcc00cc000000cc000000ffffffffffffcc00cc000000cc000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffffffee00ee000000cc000000ffffffffffffee00ee000000cc000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffffaa00faf0f0f000000000ffffffffffffaa00faf0f0f000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffffcc00fcf0f0f0cc000000ffffffffffffcc00fcf0f0f0cc000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffee00fef0f0f0cc000000ffffffffffffee00fef0f0f0cc000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_90
def pairsG : List (Nat × Nat) := [(10, 26), (10, 74), (16, 80), (18, 26), (18, 82), (24, 26), (24, 88), (64, 80), (66, 74), (66, 82), (72, 74), (72, 88)]
def r1sG : List Nat := [10, 10, 16, 18, 18, 24, 24, 64, 66, 66, 72, 72]
def r2sG : List Nat := [26, 74, 80, 26, 82, 26, 88, 80, 74, 82, 74, 88]
def mpG : Nat := 0xfff
def pool6G : List Nat := [72645249473104]
def xsM : List Nat := roots_90.map (· &&& dom_90)
def goalM : Nat := goal_90 &&& dom_90
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1b8d032e
  | 4, 0 => 0x7723a8c5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x500050000000000050005008080808000000000808080941400000000000014140002000200000000000200020050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 91 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_90 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_90 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_90 == dom_90) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_90 goalM u ys) : RunD dom_90 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_90 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_90 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_90 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_90 roots_90 goal_90 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_90 goal_90 := by
    have h0 : isConstB dom_90 goal_90 = false := by decide +kernel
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

end S_90

theorem low_90 : Lower dom_90 roots_90 goal_90 5 := S_90.noCircuit

namespace S_91
def pairsG : List (Nat × Nat) := [(9, 73), (10, 26), (10, 74), (11, 27), (11, 75), (16, 80), (17, 81), (18, 26), (18, 82), (19, 27), (19, 83), (24, 26), (24, 88), (25, 27), (25, 89), (64, 80), (65, 73), (65, 81), (66, 74), (66, 82), (67, 75), (67, 83), (72, 73), (72, 74), (72, 88)]
def r1sG : List Nat := [9, 10, 10, 11, 11, 16, 17, 18, 18, 19, 19, 24, 24, 25, 25, 64, 65, 65, 66, 66, 67, 67, 72, 72, 72]
def r2sG : List Nat := [73, 26, 74, 27, 75, 80, 81, 26, 82, 27, 83, 26, 88, 27, 89, 80, 73, 81, 74, 82, 75, 83, 73, 74, 88]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [73749072779856, 27536248164378, 73774973734985, 79212506061386, 20939094446106, 72645263182160]
def xsM : List Nat := roots_91.map (· &&& dom_91)
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1780b259
  | 5, 0 => 0xc662b21daed408767e8536527597e9686d99fa224abce66939366dbb
  | 6, 0 => 0x7083f37a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0ff000f00000000000f000f00a0a0a0a000000000a0a0a0a30303030000000003030303f0f0000000000000f0f0000e000e00000000000e000e00c0c0c0c000000000c0c0c0cf0f0f0f0000000000000000
  | 0, 1 => 0xe0e0e0e000000000e0e0e0ef0f0a0a000000000f0f0a0a0000f0f0000000000000f0fc000c00000000000c000c0000f000f00000000000f000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x36c105b36105615a05369505315805736155365405
  | 6, 0, 0 => 0x361505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 92 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffff01e07c66ccb3c3f861003ff0001807c780f3dff8000
  | 0, 1 => 0x3f67df19bffcffe007c00003c3f87e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1545755ea7ce6ccb343d061957ff5355aa7d785f3dffd575
  | 0, 1 => 0xff6fdfbdfffdb54005528553c2a8560
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x585c41f5
  | 5, 0 => 0xb34348108281f2797083f37a314a379c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_90 roots_90 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_91 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_91 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
  scr dom_91 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_91 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_91 roots_91 goal_91 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_91 goal_91 := by
    have h0 : isConstB dom_91 goal_91 = false := by decide +kernel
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

end S_91

theorem low_91 : Lower dom_91 roots_91 goal_91 7 := S_91.noCircuit

namespace S_121
def pairsG : List (Nat × Nat) := [(9, 73), (16, 80), (17, 81), (24, 88), (25, 57), (25, 89), (32, 96), (33, 97), (40, 104), (41, 57), (41, 105), (48, 112), (49, 57), (49, 113), (56, 57), (56, 120), (64, 80), (64, 96), (65, 73), (65, 81), (65, 97), (72, 73), (72, 88), (72, 104)]
def r1sG : List Nat := [9, 16, 17, 24, 25, 25, 32, 33, 40, 41, 41, 48, 49, 49, 56, 56, 64, 64, 65, 65, 65, 72, 72, 72]
def r2sG : List Nat := [73, 80, 81, 88, 57, 89, 96, 97, 104, 57, 105, 112, 57, 113, 57, 120, 80, 96, 73, 81, 97, 73, 88, 104]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [79272903008344]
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
  | 0, 0 => 0xe0c7391c36b500ffc000f83e000631ff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe4d7393c76b592ffd049fa3e245631ffadef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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

theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050505000000000505050500000000, 64, 96)] (by decide +kernel) (by decide +kernel) low_90

namespace S_123
def pairsG : List (Nat × Nat) := [(9, 73), (10, 26), (10, 74), (11, 27), (11, 75), (16, 80), (17, 81), (18, 26), (18, 82), (19, 27), (19, 83), (24, 26), (24, 88), (25, 27), (25, 57), (25, 89), (32, 96), (33, 97), (34, 98), (35, 99), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (56, 57), (56, 58), (56, 120), (64, 80), (64, 96), (65, 73), (65, 81), (65, 97), (66, 74), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (72, 73), (72, 74), (72, 88), (72, 104)]
def r1sG : List Nat := [9, 10, 10, 11, 11, 16, 17, 18, 18, 19, 19, 24, 24, 25, 25, 25, 32, 33, 34, 35, 40, 41, 41, 42, 42, 43, 43, 48, 49, 49, 50, 50, 51, 51, 56, 56, 56, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67, 72, 72, 72, 72]
def r2sG : List Nat := [73, 26, 74, 27, 75, 80, 81, 26, 82, 27, 83, 26, 88, 27, 57, 89, 96, 97, 98, 99, 104, 57, 105, 58, 106, 59, 107, 112, 57, 113, 58, 114, 59, 115, 57, 58, 120, 80, 96, 73, 81, 97, 74, 82, 98, 75, 83, 99, 73, 74, 88, 104]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [73886745577824, 73775376392272, 56260906076698, 79350464077897, 72783239006544, 73908220416096, 27673604673593, 73775510605897, 27673687117850]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 6
  | 6 => 45
  | 7 => 24
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf859bdfeee5bf29bcc3568ec9f0d1e51950f52ee3f6a54c2
  | 6, 0 => 0xff3c51d0fe6b19b2f73a998af6b6c764f3ef82caf36f0619e9f1b767dedcc2c7de82192ddd4895a6d80c29a9cf9e9a57ce0e5e46c7c87d5dc5a0cef4b82792ccae29c769a8d83e359edcd3239662dc618e2dc6118c6510fe87f63b4c821714f27ea131737335fce15ebc9a965a50490052ff57d24d73d595435caf9d42d941753db772c03cf7e42b3a6bb22335912fb028ca75452807da851f5beff418a6fbb80868e51506af3784012ff42d0103a953006bb0cc
  | 7, 0 => 0xda6193ead717d1f4cd1a0691c8bc1351a097e20392263c0990717f2f7dacd9be61c9809d60128e28595bf14b41e4e9c03f074be33a0d165439f6e67134901c96344d270631d42deb202033551a1e1dce17019fdc0d8d18330d6fd83d05e26ce3
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0fe000e000e000e000e000e000e000e000000f0f00000f0f00000f0f00000f0ff0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c10f010f010f010f010f010f010f010ff0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a3030303030303030303030303030303f000f000f000f000f000f000f000f00a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f00f000f000f000f000f000f000f000fc000c000c000c000c000c000c000c00a000a000a000a000a000a000a000a00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c
  | 0, 2 => 0xf000f000f000f000000000000000000f0f0f000f0f0f000f000f000f000f00f0f00000f0f00000f0000000f000000f000f000f000f000f0000000f00000050005000500050005000500050005005050505050505050505050505050505e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ee0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c
  | 0, 3 => 0xf0f0c0c0f0f0c0c0c0c0c0c0c0c0c0cf0f0a0a0f0f0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0f0f00000f0f0000f0f00000f0f00000000000000000000c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ff0f0f000f0f0f000f0f0f000f0f0f00f0000000f0000000f0000000f000000f0f0f0f0f0f0f0f0f000f000f000f00
  | 0, 4 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0af0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a1010101010101010101010101010101f0f0f0f0f0f00000f0f0f0f000000003000300030003000300030003000300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1c40ca254428914051031880147103182510608501440c20405
  | 6, 0, 0 => 0x1035023c061c43423c5610328f2c061033424c0610335238061030892c0610335120060040c608051034460806103342300610334938061c40cd442610335008061033ce2c06103346080610308c2c06
  | 6, 0, 1 => 0x10335b3c0610d08914061c40c23cb61023cb14061036cf2c0611a6423c061c40cd3ce61036023d7610d3ce14061035823c060040ca240510334a48061034422c061030922c0610334a240610d5423c06
  | 6, 0, 2 => 0x103342880610d44214068433423c061031823c061c40cd092610334f800610d092140610335f3c06103342780611d3423dc61c40cd28f61c40cd089610d28f1406
  | 7, 0, 0 => 0x40cd28f01840cd4423c070040cd089018010308f2c0610334808f01c40cd08f01c710390d08f01c40cd08f14071c40cd08f01c40cd6423c070040cd3ce01840cd08f2c071033423c05dc46833423c0710360d08f01c40e33423c07
  | 7, 0, 1 => 0x1270cd08f01c01c40cd08f60043423c501847433423c0710334298f01c010335108061250cd08f01c01033424806
  | 8, 0, 0 => 0x1033423c06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fffffffff0000007e0e01ffffe007ff001f0001fffff00000001ff800ffe00fc03c78c079effffff81f1fe0fffe000000000
  | 0, 1 => 0xe383366ae659f03fc3873f861f001c07f0f81f0ffe3fe6fe7f90ffe3f80f07e0000000780001e000000660e019fffe3c78c079e
  | 0, 2 => 0xf000000000000f001c07f0f81f0001c0000f800f001c0000f800f001c01901806f1c7cc99519a60ff83f7eee7df0fc03c7ece79f
  | 0, 3 => 0xfc03c78c079e0e383366ae659ffffff800ffe000000000000000ffe3ff8f07fef001ffff0ffff0001c0000f800ffffc07f0f81f
  | 0, 4 => 0xfc1fff8cfffefffe3366ae6590e39ffe6afff9ffc1fc7fcff9ffe39f37fafe5ff007c081118200001fffff0000f001c0070f801
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd52a06a8a3248d57e0ea9fbb6c0055f00158925fffff40004493ffaa0ffea2fc0bc78c2f9ecdb72a81f1560ffff2ad5f9575
  | 0, 1 => 0x1e387366ae659d03f43873d061f249d57f0fa9f1fbe7be6fe7790db62a80f05602240947802a9e120851660e219ffffbefdfbfff
  | 0, 2 => 0xf249005509015f6dbffff0ffff4493ffaa0ffeaf249d57f0fa9fe041841901886e1c78c99519a63ff8ff7eeefdf3fc8fd7ecef9f
  | 0, 3 => 0x6fd3bef8cbffe5ebb7be6af779fffffffffffff44932a80095602ff6bef8f2ffef6dbffff0ffff4001d52a0fa8afffffffffffff
  | 0, 4 => 0x6fd3fffacfffeffff7bf7ff77d5ebbffeeafffbffc9fd7fcff9ffe79f77fafedfc007008111020cdb7fffffd560d00941070d001
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 40 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 40 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 40 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 40 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 12
  | 6 => 39
  | 7 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xffe27e84e8157fb2b9dd3565b0e225b277ddf83770b711245a82bd512f6a5b2b29beccfa28ca75451e91588a1afb8416
  | 6, 0 => 0xee0e3d00df94ea2fda12d7e8ccdeb539c2e0e9d6c19369e0bcde4446bad819c4ba12d2b8a98cc057a22e638c998fa110931a93be92fbb26a87ed1f4e84574ada83d3314b7d0f120e7a82c5b97373bd0362b20a186191650a60d528e8579063e251714676500367114f22d4904819b5bd3abcca7a37abcd0531c799aa2adad744291c484a263001381a3dec7615e7169a145d3e5b10c68f3a06381e05
  | 7, 0 => 0xe388f41bdaef8eb2ce6c705ec8901368b313b80cacf257f69c90aff18dcd670d8048d7967d4e94aa60d528e85f6186d85ae762a9569c0c2d4e9cd5044b992bdd418bafcc2a4cf9df2748436a23b408a911d9147d01e41728
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1004000040100001004025041201842008040040100001004080040100001004000040100941048040040102
  | 6, 0 => 0x2000000080000000000000000000000000000000041101000000080000002000000000000002000084040000000000000040000001002104040000000001004080080101000000000000001000284040000002000000000000000000000080041101000184040000000000000040000002
  | 6, 1 => 0x200000000000000000048404000e101000000080040100
  | 7, 0 => 0x1000000040000001000000040000002000000000000002000000080000001000000040000001000000000000001000000040000002000000040000001000000080000001000000040000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 1 => checkCutEntry dom_91 roots_91 7 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 30 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 45 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 45 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 9 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 9 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (9, 73), (12, 44), (13, 45), (13, 77), (16, 80), (17, 81), (20, 52), (20, 84), (21, 53), (21, 85), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 36), (32, 96), (33, 37), (33, 97), (40, 44), (40, 104), (41, 45), (41, 57), (41, 105), (48, 52), (48, 112), (49, 53), (49, 57), (49, 113), (56, 57), (56, 60), (56, 120), (64, 80), (64, 96), (65, 73), (65, 81), (65, 97), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (72, 73), (72, 88), (72, 104), (76, 77), (76, 92), (76, 108)]
def r1sG : List Nat := [4, 5, 9, 12, 13, 13, 16, 17, 20, 20, 21, 21, 24, 25, 25, 28, 28, 29, 29, 32, 32, 33, 33, 40, 40, 41, 41, 41, 48, 48, 49, 49, 49, 56, 56, 56, 64, 64, 65, 65, 65, 68, 68, 69, 69, 69, 72, 72, 72, 76, 76, 76]
def r2sG : List Nat := [36, 37, 73, 44, 45, 77, 80, 81, 52, 84, 53, 85, 88, 57, 89, 60, 92, 61, 93, 36, 96, 37, 97, 44, 104, 45, 57, 105, 52, 112, 53, 57, 113, 57, 60, 120, 80, 96, 73, 81, 97, 84, 100, 77, 85, 101, 73, 88, 104, 77, 92, 108]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [76042887767136, 71576455827529, 76077447340112, 45205693670457, 83683834415440, 76042887308384]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 5
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcfb3ffd483e6a0367bed1e395966fb200cb82668
  | 6, 0 => 0xd61221bdce189fc0ab927ca771b4b8c95ee3a7ef4eda1aad328aca9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc0000000000000003333333333333333c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333000000003333333300000000cccc0000cccc0000cccc0000cccc00033333333333333333030303030303030880088008800880088008800880088033333333333333330000000000000000
  | 0, 1 => 0x22222222222222222222222222222222cc00cc00cc00cc00cc00cc00cc00cc01111111111111111111111111111111144cc44cc44cc44cc44cc44cc44cc44cc0003333000033330000333300003333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x435905451805351705643515432105
  | 6, 0, 0 => 0x4b5c8063b5c706643b5c6043510543b2c06435c10643b5a06
  | 7, 0, 0 => 0x43b5c06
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
  | 0, 0 => 0xffff00007ffff0000fffffffffe3e0000078f3b0000ffff800000000ff007ffc0ffff000078f3b000000e066034ffff000000000
  | 0, 1 => 0x39c1ce666cb6fc00e0f87f03cfc63e31999349ffffff1f99fcbffff00ff8003f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6dad000055ae400006d6aaa51be3e0452af8f3b9252ffffaa51b4929ff407ffc0ffffd7bffdfff248428e066034ffff929555ae4
  | 0, 1 => 0x279c3ce666cb6fc84e8f87f03cd863c31999349db7bd71f99fcbb6d600bf8003f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 5 => 2
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc12affff2193d6c7
  | 6, 0 => 0xc3e03a5073bf584e13568186
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2008040100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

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

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
def pairsG : List (Nat × Nat) := [(4, 36), (6, 38), (10, 26), (10, 74), (12, 44), (14, 30), (14, 46), (14, 78), (16, 80), (18, 26), (18, 82), (20, 52), (20, 84), (22, 30), (22, 54), (22, 86), (24, 26), (24, 88), (28, 30), (28, 60), (28, 92), (32, 36), (32, 96), (34, 38), (34, 98), (40, 44), (40, 104), (42, 46), (42, 58), (42, 106), (48, 52), (48, 112), (50, 54), (50, 58), (50, 114), (56, 58), (56, 60), (56, 120), (64, 80), (64, 96), (66, 74), (66, 82), (66, 98), (68, 84), (68, 100), (70, 78), (70, 86), (70, 102), (72, 74), (72, 88), (72, 104), (76, 78), (76, 92), (76, 108)]
def r1sG : List Nat := [4, 6, 10, 10, 12, 14, 14, 14, 16, 18, 18, 20, 20, 22, 22, 22, 24, 24, 28, 28, 28, 32, 32, 34, 34, 40, 40, 42, 42, 42, 48, 48, 50, 50, 50, 56, 56, 56, 64, 64, 66, 66, 66, 68, 68, 70, 70, 70, 72, 72, 72, 76, 76, 76]
def r2sG : List Nat := [36, 38, 26, 74, 44, 30, 46, 78, 80, 26, 82, 52, 84, 30, 54, 86, 26, 88, 30, 60, 92, 36, 96, 38, 98, 44, 104, 46, 58, 106, 52, 112, 54, 58, 114, 58, 60, 120, 80, 96, 74, 82, 98, 84, 100, 78, 86, 102, 74, 88, 104, 78, 92, 108]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [83683382532688, 77180936660064, 77146442310752, 72782755798608, 77181268680784, 77026314309706]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 4
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdff304f586337dfe2c504aa71f42181b
  | 6, 0 => 0xef1d8f74e20f5ce8d37497c983f0f7ea521328574900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab414141414141414141414141414141400002aaa80002aaa80002aaa80002aaad5555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000155555555555555554141414141414142200220022002200220022002200220055555555555555550000000000000000
  | 0, 1 => 0x2222222222222222222222222222222354015401540154015401540154015402222222222222222222222222222222211551155115511551155115511551155
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x436805743615461505432105
  | 6, 0, 0 => 0x4a6950643a290643a6b0643a61060436105743a696
  | 7, 0, 0 => 0x43a6906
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
  | 0, 0 => 0xffffffffff8f800001cf8f3ffff00ff8003fc0003fffe000000000ff007ffc03fffc0001cf8f3000000e00003b3fffc000000000
  | 0, 1 => 0xfc63e319fc6447f00383e1f00fc039c1ce6039bbbfffffc7ffff13
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d6ab5a9df8f8114abcf8f3b6d600bf80036e494bfffe848534929ff407ffc93ffff5effefdfb248428e0148bb3fffe4a5529588
  | 0, 1 => 0xd863c319e86447f213a3e1f22fc279c3ce6179bbb6def5c7fadd13
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa74de4d5
  | 5, 0 => 0xb4fa291e91f92c136a1b29a2070f7c04
  | 6, 0 => 0xc9dcc0d177c76deb54c670e014e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x8020100404000040101
  | 6, 0 => 0x200000000080001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_90 roots_90 5 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (6, 38), (7, 39), (9, 73), (10, 26), (10, 74), (11, 27), (11, 75), (12, 44), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 80), (17, 81), (18, 26), (18, 82), (19, 27), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 26), (24, 88), (25, 27), (25, 57), (25, 89), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 36), (32, 96), (33, 37), (33, 97), (34, 38), (34, 98), (35, 39), (35, 99), (40, 44), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 52), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (56, 57), (56, 58), (56, 60), (56, 120), (64, 80), (64, 96), (65, 73), (65, 81), (65, 97), (66, 74), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 73), (72, 74), (72, 88), (72, 104), (76, 77), (76, 78), (76, 92), (76, 108)]
def r1sG : List Nat := [4, 5, 6, 7, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 25, 25, 25, 28, 28, 28, 29, 29, 29, 32, 32, 33, 33, 34, 34, 35, 35, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 56, 56, 56, 56, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72, 72, 76, 76, 76, 76]
def r2sG : List Nat := [36, 37, 38, 39, 73, 26, 74, 27, 75, 44, 45, 77, 30, 46, 78, 31, 47, 79, 80, 81, 26, 82, 27, 83, 52, 84, 53, 85, 30, 54, 86, 31, 55, 87, 26, 88, 27, 57, 89, 30, 60, 92, 31, 61, 93, 36, 96, 37, 97, 38, 98, 39, 99, 44, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 52, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 57, 58, 60, 120, 80, 96, 73, 81, 97, 74, 82, 98, 75, 83, 99, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 73, 74, 88, 104, 77, 78, 92, 108]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [47403807417401, 83688381042761, 25354388523546, 73886713783392, 83627799550538, 83748510584905, 61698485068857, 56200036358713, 77060556671312, 31951542569498, 73852820021321, 78284859199584, 78190267224137, 78164363462992, 73774909955664, 77146459022688, 78285092053072, 78284859197792, 24250581862682, 56260972597274]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 9
  | 6 => 116
  | 7 => 634
  | 8 => 422
  | 9 => 31
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfd9e7c4ef1449640cc656ab0c5cf05479165d60381a21e5d6da8dabd6308e56a11351a05
  | 6, 0 => 0x8a8dd6408a36234e8544d8c5840fdbd57bcac8437b86bf1a7b5e8ff676f7e018762dc2567425986d731f87ec6e5000eb671a0b626074ea465a74356b595950375773bc6555a53a40538e239150fff0a74f828ed94b0544ed4aa5fac04a722e7149cd028448d366fe4868b76b473306074196e167415916683f9476383f402c803bc2e1743b690aea3a57c290396809fe391df0e837a523913701c37135ebd3072f71d9be2b753b55277a4f47274d429d2727332c243a27932354b5091ed3bd641dd83e531cace82d1a841f601a3c22a317e2cd7f161cb83710ee93a10d3414a00c934a670b39fd0f0aa64aaa08842f7207bd220203ecc98903e290e403990816
  | 6, 1 => 0xfdb41875fcaec494fbb7a578f9317988f8d22f5bf7ffa172f5d78a13ee32b426e9943796e7856df9e704dad0e67dd622e65e68b6e547572ee52320afe0839c8de01c8683dd065181da04e15cd5b4700bd2093998d147a49ed03ec016cfbca1edce05a414c9439cb4c5d69b55c5329ceac51a61c8c2d6224fb96108cfb461ca33b2bfa1f8b275d869b1658d21aa2e45fca9abc2c1a8cc556ba725475ea62c569aa3e6d9daa2c12fcca053715a9fd797259f43e4c09cae58909836a22c96498f35944033fb9323081f8eb71af38a93721a
  | 7, 0 => 0x1e6a2cb51e4bb9171e40eba91d0e612b1cd5ccc51caf01861cadccc41c9097a41c1b4f211baa94c31b7e49071b6db82a1b4ae3291ab62af81a034a5019f6988819e80653185335d2178e88c9174672a6163e723d15e7beba15670eae150e0c8d14415da41385109f13675ed81361064e12b5d2ba11cf74ed11523d8b113ef71311279cb4101631ce0f6354fd0f3ec5f50e7de2730e7231730bf89b9b0bbba5cf0b4e86960a8559900a3cd92909fcc312091053d108ff05a50891d3ec087b508f0853a23f0845c53907afb533067e8d7006477c68062a64c905d2bf3e04311bd202f577bf02c62f3202608f5601da584001c8edaf01c0a2e70151c799010903cc
  | 7, 1 => 0x36269e4a360c2dc635f7c69d3588fc953506e00b34b1ebf2340361eb3352c39633153461328181fc325632be31fa49f930c18748301648c82fce003c2f4d42ca2f3605002eda1ce62ec2fd5d2ea2529b2e7661542e2d98992e1b1a982e0a8a5a2dd1e7c02d8fa4172d2404f52c98fdbc2c4f33532c46766c2bb276332b743f682b6f5f9a2b57f9062b4bddb42aff62512a5c92ff2a2a827c29ffda8d295b615628fb3b4428c575b72829122c27d81af027951007277ca5ed274327e3272ca48626b72d6c25c134f62525f79c24ee0a3e24dbb8c023d7209d23b3352e2303c0fb221dd0b421be36b520b904b820a5f121208cfc252086e9f02006dc451e6fda16
  | 7, 2 => 0x5462dc1651477d60510786b5509dcead504b4d284f2f8ef04e070daf4d5727714c940c4e4bec6c984b526d134b4a51b34b0544ed4add0e754a77870c496638ed488435bb48471d1647bfe5134776b23b46a7880d467e62884634331745f52fd445c2158345b375a54546a41044f1f742446036eb44557dd6444e344d4409e929434e2aa442fa3255426a403241fd432741d446444073459e3e4151ca3dc8c2183d6d90453d1c2b093cf23fa03c766e513c510c743c40632e3b8dcaae3b41eb9b3af7f12a3a04e49639f1c69a3969f3d638b4604b382f996a38087fa737dc438737af075b37a11a9636ee023836ae2358367e9fd23652973f364a8554363581d9
  | 7, 3 => 0x6b12ba756add04ea6ac05b686a7ae5b86a5d6d8d69d17f0b6937a9b7691a65c768fdd11e68e44eaa67c2474e67ba188f668de60a665459e0655ca04e650594a464ef114763f7f80762fb681962fa3f2962b8b0a9629e2581627dd0fd6279d816620cfb826200f11861b207b26143415061072352603d677f600c5bfc5e7a70745e0501665d94d62e5d94d46e5d8657255d6411ef5cf5910d5ca815a85c7a160f5c5e381e5c539b3d5bfa40e15bf9ce315bae00af5b31c2cf5ad0cdec5a5319465a25d20559ddbbe25975ea4d5913de8958b6388d5830b5a357bbc010576a25dd571f670657105f8756b5173b564e7ebe54ff352254ff0d6654f92f2554ab2a7e
  | 7, 4 => 0x8698f62586721e108664e40f8644c27a860989d7853f3a018496e31e84948c638490354684518e9283e2b03383b573f682f8317e82649a208255a15a81c1eef58168d1ec80980f6f7f570ff07eeebb767ec36c387d99c96b7d475ee27c0960437be512117b92d5907b4e4f277b2ffd067b2246947b0f8c157ab4ac617a9af9cf79f31e18799459167904585c78bfda43788f0fd9776d562d775bb9297708dc6a76f2570576e2099a769aab27768628ac76030299757b23f47432816e7415c864718f5416713c407e708c04e07043eebd700a19c56f0d31046e93a4626e6c0d696dff6f096d9b5d6c6d6ce8176cf2dada6c64bf5c6c57eac56b7f01cc6b2975c8
  | 7, 5 => 0x9dbfc3e49bab27c59b0d9c679afabf3e9a8db0ae9a53094c9a3e72399a3c82d0998c1a00984e9bcb98018b66979656a297258909971b8fdd96ec295d9678a54e966ae86f965f42d8965daa8995d7360a95a69de2954ffe079506cb2f94f3e29e94b4569093ff3e4593fd4e3493e397569334d6a192ec477e9248a43491b3dd8a90996e778ffa59268f4736618ef542b48ec9f3768d96acd98d4c72af8d44168d8d3ef1a38d32f1478ce6217b8c8f94688c4661908c1bf0918bbf66068b1613538b00c48f8ac96ee18ab0e49f8aa1595189c1a697896d434e890cbe7488dc4f8288db1f0e88c2b6ca88ba372488aa60cf881bae0987bd0df28739ef8786e9adc2
  | 7, 6 => 0xbace1b3bba8d4357b9b17a84b98d5ddfb94cd0e8b8d1f8d6b89a4bd5b8327a40b6925245b5a4d64fb55bb435b5438b37b4a4765bb48743cdb3d61c99b3a34628b2cbb00fb2b322e4b2b0923cb23aac22b2115aa0b0c05a58b0b93c27b083ae49b05ddf64b0040d53afdf39f1af78afc3ae322b3fadf88a58adc0bf04ac9d4b7eac5bd2c7ab951a5aab915a7fab40e85faaf7b587aa1d5a1ca9ff0213a92d13a9a90929b3a872fa8ea8093000a7a2c918a699e0a7a681b707a5eb437ea537e67ba4d55030a4baddcea3c7c2c5a3120dc9a2d4b0bba2c6791ca26cdf26a0df0324a0c97d86a048c014a02c1f6a9f73db939f6208409f22f3a69ef5815a9ef1b541
  | 7, 7 => 0xd3a72901d39c51fed399a2cbd3984e2ad2deebe0d28a48fcd276c351d275bea4d2665c2ed202a09cd1b12bfdd0cf9e62d066fb3cd0563805d030d76ad0298d22cfb91ec9cf007eb0ce860bb7cdd1fc9ccd2dcdf1cc88d239cc57ed5fcbbc089fcb214f4fcad6874bcad31befca7772ebca4f3315c9b8d592c909674cc871f6cbc813aa97c7e75edbc7d6f5bac7c56163c7b4df4bc68a8c53c67ed741c59b4121c5330afec498f55ec3aba13ac3931b8dc301a6c2c30144a4c244f79fc22e55eac1d7e97bc18604b2c15ab574c0b3447cc047c27ebf845bb6bf6b2baebdef8dbabda6d551bd8f8998bcb12837bc90b55bbc53f60abc003497bbd88bbfbbd46856
  | 7, 8 => 0xe7e1bd1ee7c94e67e7962871e776c717e6d22a40e6609b19e635674fe5d3c32de5d309aae4fa7372e47c4251e3adb03fe36d6b55e2a5312be2446f84e0f8803fe06c77bfe03b31cce03222aadfdd4bbcdf90994cdf6f9a27df565032df2f56a6de98d7abde50faa1de35afadde1a2cf5dd1950dedd191330dd18b4c9dc414afbdc40dd8fdbbbd8b2dbb49797dbb46fdbdb57c61adb503990db2d59dedb2135beda89dfb6da78f9f4da706628da17b84ad9ec8cf9d98405e5d90dbaecd8b84927d8284862d7c20fdfd7c0e84fd79fc674d796074cd74b9fccd739dc77d6e674d7d63f6ad4d5e3a73ad46da0e1d44b26c6d43ee6d4d411b917d40d082cd3a750bd
  | 7, 9 => 0xff7f6ccdff487173ff2af262fe8e9fb3fe5d0d34fe50734cfe2f1eb1fd9c6aa0fd9b6b34fd942647fd58f673fd3d3e3efd3cf676fd3b8b21fd022995fcd36892fb9fd784fb86f4e9fb694212fb1b8d44fb0291e7fa6d2ca9f9deadd5f9573119f8f912c3f7bb82e7f71b6b13f6be1b59f59009adf5353541f4d3bca8f2e64f6cf24af6c2f22a0267f223f13bf222443af117b025f0b3f493f0a226bdf072fefdef11549cedb1d2a7ed853575ed36b700ecf1a046ecb5f98eebbaf719eaec18d4eab159a1ea9cd0eaea3b2c37ea1e3f88e9d2a346e98a8d23e95de944e9035520e8ba2248e89db55b
  | 8, 0 => 0x2993b03c28e43b1e28d33cda277001772629e4ba256d6e30252c39f925050bbd243a279323d4433c23c8f7f122643afd224ab5592192b39b211ed87820d44a151f598dcd1f233dd11ebe6d631d6cc1251d2594431cf51ab41cad04911bfa5e071b7a5e6c1afe2ed51a8a871e191da05119056fde18d249fc179e92531634e8be15c9f8f41566e6f21519c45213e03d4013b9b2991398ef50127e084312034bf411aa665d1158271b1134d98b10cf47f71088948f100673930fd78a7a0f6354fd0dac57240d7d6c860d1f0d050ca67d530c96cc030a7c280e0a6e173a0a1fa6d6072f7f9a06313f6305133d1404372296030b9f2e02c61e3b029f3d0301dbcf08
  | 8, 1 => 0x47aeab8247aa86504763d5124747e7a847311ff74729fcca46a7880d44cc331244a1f9124464ac9d426ce2424210a9cf41f8ce144162137641579f7d4129e34b3fa2db913f3c68383ea9d6383e8e344a3e70b6583dc259163c6a999e3bef7fd43b5e58883ac240543ab90383399a377a3969f3d63958a0f337db8c5937839df335c8138a3532c137351f28e7340a2dc333fa8a6f33c660013380ffa7331bd8e232d3b478326090e2321af59831e4c1ee31b11721316461b0315b8c38315793512ecb0af82e8161812de250752d8fa4172c6412602c07c3d52b7606152b6edaf12b61d0852b57d14a2b1fd4852adb030f2a4383fa2a23fcd82a134ad9299e18fb
  | 8, 2 => 0x6e6463096def1a866ddf391b6db13d6a6ccba2d86c3fb0cc6c2af97869a020e9691a3e0b68cac95767c3833566a00faf66337e2b661c891c65a9e55465a3f96a657e3cb162fb6819623d59bb61c4ca0961705634615fcb7160de9ed75f9c88fb5ed814615ec4e5225e7a70745e46c38d5e10b92b5dfdfb1f5d220a4f5cf92bd15aa50f235a7855765a659f515a4f1bf45a3189ca58afec9557fe302e56cab36256bc14ea555817c953f686ff53af9a6d536d36bc52d9dbb3528823fa5287781551e8ca48511cac5650af687a5030d8994fb656414f3dc68f4ef8d9b44ed5f4fa4dc8e0544d5b0f1f4c5ed48b488128734875c714485d335648262bfc47e21397
  | 8, 3 => 0x916cbbed913ca0a89016997d8f9c8d7d8f7e85b78f76f72b8d8d8c8c8cf9d90f8cf5db518c39ef2c8bf9ac1f8bd8affb8af104c38addefd28a59084f8a4c2110897f98c888e39233887fc317878f7c00869920c386870b918679d8ee85618e7784554d618429fe238379858d8319792382af41db82912c5381a96b4a81a0fddb81825f1680bf2f2980761e008059a2527e6cc9217e29b6107be224367be06ce07b71e4607b6994847a915ed17a72d5957a4a86af79eed83c79eac4a47824a817775fe21d77180559768084537656ba3b75a33844756a51b375460ab473f2d57473d65445739aba4d712eded3709007b37014b70e6fbcfbd86efb5b9c6e99fac6
  | 8, 4 => 0xc1905420c1666d39c0b1d38bc007f3c7bf344d4bbe3cff8dbe388ac1bc61b383bbec2fc5bb73ec4eba5dd02cb917cd8fb91526ddb8a6039ab861b16fb77b7096b55cf615b54ee1f2b523ad4db4e46663b359fd8cb2aee19fb21132e4b1b9b89cafb0ccd5ae320383ad512624ac857047ac6a2aeaabd6dc81abb18747aba938e9aba72f48aaab0016aa913bfaaa048108a9167427a7325707a69ea38aa51d260fa3bc95ada2856c09a22ad984a01ea3699f7083209c702a6a9b2729919ae477109a6fb1559a1ae87b99f3538198a02c339856c76d97c1956c973ed5bb971b78fa971a6f7596bfd52d95f6170295b644f09575775e93ef512a936e5d7d92251e76
  | 8, 5 => 0xe5439b84e4ee52bee3e7eb29e3db6be9e1b418c1e17f6a1ee0ad28e6e02ff8c6e0197569dffc3c88dff6d8e6dfed4645df7e4a35df632782deea97d0de635fcdde1a2cf5dde4342cdd999779dd32efe1dd2676c2db9620ccdb9571fcd9997548d96314cbd90dbaecd8bf007fd866e599d7dd553cd7575791d66298f4d5489e97d4a1fb70d4289873d4029aa7d395ba5ad3261dd9d2e7ae7fd00e7b05cfe6e6c3cfe6bf07cf7e006acd75390ecd6a2309cd1adb1fcb9ed109caada87dca6f605dca247a61c9723d2ac8f9ad78c8b37184c7d6cdfec749d4ecc57e8c6bc567de5cc4c3a943c35c2706c2935bcdc25b793ec24ca125c217ba22c2054b3fc1c7c6d9
  | 8, 6 => 0xff8a339aff42f187fea82cddfe1aa226fe02d276fcfd74c7fbd7cab9fb615ed6faea3f8cfa3b72c5f9305a69f855826cf7705476f65a6128f5d284e5f52ca743f4c26ffbf4a87c20f42ebc7ef21c8b79f16dda4df1551f9cf0c94cbfef83ac5cee43f5cfedaebc5dec02065ceb6e52dfe9b0e5b2e98d012ee9699c09e90c618ae8b74285e86d6cd7e7b46f4be7ab016fe5d309aae5443967
  | 9, 0 => 0xf4ea3e47dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2be137c31b777c4cfb398956eaa83b7faa11191f4904481bd7be7163e6e80cff66aa615615e7a48b84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272a92cbe41acd78dd12859ef0120d0f3e0a79ceff06b831c8
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xee00ee00cc00ee00ee00ee00cc00ee00fffffffffffffffff0f0f0f0f0f0f0f0ffff0000ffff0000ffff0000ffff0000ffffffff00000000ffffffff00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ee00ee00ee00ee00ee00ee00cc00cc000000ffff0000ffff0000ffff0000ffffffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffffffffffffffffffffffffffffff0000ffff0000ffffcc00ffffcc00cc00cc00cc00cc00aa00aa00aa00aa00aa00aa00aa00aa00ffffffffffff0000ffffffff00000000ff00ff00ff00ff00ff000000ff000000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 2 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0ff000000ff000000ff000000ff000000ffffff00ffffff00000000000000000000000000000000003333333333333333cc00cc00cc00cc00cc00cc00cc00cc00ffff0000ffff0000ffff0000cccc0000ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffffffffffffff00000000
  | 0, 3 => 0x11ff11ff11ff11ff11ff11ff11ff11ffff00aa00ff00aa00aa00aa00aa00aa00aaaaaa00aaaaaa00aa00aa00aa00aa00ff00ff00ff00ff00cc00cc00cc00cc00ffff0000ffff0000000000000000000000000000ffffffff00000000ffffffffffff0000ffff0000ff000000ff000000ffffffffff00ff000000000000000000
  | 0, 4 => 0xff00ee00ff00ee00ee00ee00ee00ee00ffffccccffffccccccccccccccccccccff00ff00ff00ff00ff00ff00cc00cc00eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffffffffcccccccccccccccceeeeeeeeeeeeeeee0000000000000000ffffffffccccccccffffffffccccccccffffffffffffff000000000000000000
  | 0, 5 => 0xee00ee00cc00cc00ee00ee00cc00cc00eeeeeeeecccceeeeeeeeeeeecccceeeeff00ff00ff00ff00ff00ff00ff00ff00ffff0000ffff00000000ffff0000ffffee000000ee000000ee000000ee000000cc00cc00cc00cc00cc000000cc000000fef0fef0fef0fef0f0f0f0f0f0f0f0f0cccccc00cccccc00cc00cc00cc00cc00
  | 0, 6 => 0xff00ff00ff00ffff00ff00ff00ff00ffffee00ffffee00ffffee00ffffee00eeeeeeeeeeeeeeeeeeeeeeeeccccccccff00ff00cc00cc00ff00ff00cc00cc00ffffaa00ffffaa00aa00aa00aa00aa00ffffffffffff00000000000000000000ffccffccffccffccccccccccccccccccfff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 0, 7 => 0xffffee00ffffee00ee00ee00ee00ee00fef0f0f0fef0f0f0fef0f0f0fef0f0f0ffffffffffff0000ffffffffffff0000aa00aa00aa00aa00aa00aa000000000000000000000000000f0f0f0f0f0f0f0fffff0000ffff0000eeee0000eeee0000ee00ee00ee00ee00ee000000ee000000ccccffffccccffffccccffffccccffff
  | 0, 8 => 0xffffffffffff0000f0f0f0f0f0f00000eeeeeeeeeeeeeeeecccccccccccccccceecceecceecceeccccccccccccccccccffffffffffffffffee000000ee00000000ff00ff00ff00ff00ff00ff00ff00ffffffff00ffffff00ff00ff00ff00ff00eeaaeeaaeeaaeeaaeeaaeeaacc00cc00aa00aa00aa00aa00aa000000aa000000
  | 0, 9 => 0xee00ee00ee00ee00000000000000000000ffff0000ffff0000ffff0000ffff00ff00ff00ff00ff0000ff00ff00ff00ffeecceecceecceecceecceecceecceeccffff0000ffff0000cccc0000cccc0000ffffffffee00ee00ffffffff00000000ccffccffccffccffccffccffccffccffffffffffffffffffffffffffcccccccc
  | 0, 10 => 0xff0000ffff0000ffff0000ffff0000ffffffee00ffffee00ffff0000ffff0000ff00cc00ff00cc00cc00cc00cc00cc00fefefefefefefefef0f0f0f0f0f0f0f0ffff0000ffff0000ee000000ee00000000000000333333330000000033333333ffffffffee00ee00ffffffffee00ee00ffffffffffffffffee00ee00ee00ee00
  | 0, 11 => 0xffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffffffffffff00ff00ff00ff00ffff0000cccc0000ffff0000cccc0000ee00ee00ee00ee00cc00cc00cc00cc000000ffff0000ffffffff0000ffff0000ff00ff00ff00ff000000000000000000eeeeee00eeeeee00ee00ee00ee00ee00
  | 0, 12 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffeeeeffffeeeeeeeeeeeeeeeeeeeeffffeeeeffffeeeeffffeeeeffffeeeeffffffffffffcccccccccccccccccccc5555555555555555555555555555555511111111111111111111111111111111eeee0000eeee0000eeee0000eeee000033333333333333333333333333333333
  | 0, 13 => 0xfffffffffffffffffffff0f0fffff0f0ffff0000ffff0000f0f00000f0f00000f0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffaaaaffffaaaaffffaaaaffffaaaaff11ff11ff11ff11ff11ff11ff11ff11cccccc00cccccc00cccccc00cccccc00ffffeeeeffffeeeecccccccccccccccc11001100110011001100110011001100
  | 0, 14 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000aaffaaffaaffaaffaaaaaaaaaaaaaaaaeeffeeffeeffeeffeeffeeffeeffeeffeeeeeeeeeeeeeeeeee00ee00ee00ee0000ffffff00ffffff00ffffff00ffffff00ff00ff00ff00ff00ffffff00ffffffffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffff00ffffff00ffffff00ffffff00
  | 0, 15 => 0xaa00aa00aa00aa00aaaaaaaaaaaaaaaaeeeeee00eeeeee00eeeeee00eeeeee00fffffffffff0fff0f0f0f0f0f0f0f0f0aa88aa88aa88aa88aa88aa88aa88aa88ff00ff00ff00ff00ff00cc00ff00cc00cccccccccccccccccccc0000cccc0000ff00ee00ff00ee00ff00ee00ff00ee00cccccccccccccccccc00cc00cc00cc00
  | 1, 0 => 0xaaffaaffaaffaaffaaffaaffaaffaafff0fff0fff0fff0fff0f0f0f0f0f0f0f0aaaaaa00aaaaaa00aaaaaa00aaaaaa00ff00ff00ee00ee00ff00ff00ee00ee00ffffaaaaffffaaaafafaaaaafafaaaaaffaaffaaffaaffaaffaaffaaffaaffaaffffffffffffffffff000000ff000000ffffccccffffcccc0000000000000000
  | 1, 1 => 0x55555555550055005555555555005500ffffffffeeeeeeeeaaaaaaaaaaaaaaaaffff0000ffff0000fff00000fff00000aaffaaaaaaffaaaaaaffaaaaaaffaaaa000000000000000000ff00ff00ff00ffcccccccccc00cc00cccccccccc00cc00aaaaaaaaaaaaaaaaaa00aa00aa00aa0055005500550055005500550055005500
  | 1, 2 => 0x33003300330033003300330033003300ffffffffffffffffaaaaaaaaaaaaaaaaffffaaaaffffaaaa0000000000000000000000000000ffff00000000ffffffffccccccccccccccccccc0ccc0ccc0ccc0ddccddccddccddccddccddccddccddcccc88cc88cc88cc88cc88cc88cc88cc8855555555555555555500550055005500
  | 1, 3 => 0x33333300333333003333330033333300ccffccffccffccffccccccccccccccccccccccccccffccffccccccccccffccffaaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaaaaaaaaaaffaaffaaffaaffffffffffccccccccf0f0f0f0c0c0c0c000005555000055555555555555555555ccccccccccccccccccccffffccccffff
  | 1, 4 => 0xffffffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00ff0000000000cc00cccccc00cccccc00cccccc00ccccffffaaaaffffaaaaeeeeaaaaeeeeaaaaff00ff00ff00ff00ee00ee00ee00ee00eeeeeeeeee00ee00eeeeeeeeee00ee00000f000f000f000f0f0f0f0f0f0f0f0feeeeeeeeeeeeeeeeeeee0000eeee0000
  | 1, 5 => 0xccccccccccccccccccffccffccffccffff00ff00ff00ff00aa00aa00aa00aa00ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3aaaaaaaa0000aaaaaaaaaaaa0000aaaaffff00ffffff00ff00ff00ff00ff00ff0000ff000000ff00ff00ff00ff00ff00
  | 1, 6 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaaff0000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffff00cc00ff00cc00ff00cc00ff00cc00aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ff00ff00ff00ff00ff00aa00ff00aa00ffff0000ffff0000ffff0000ff000000
  | 1, 7 => 0xffff0000ffff0000aaaa0000aaaa0000ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff00000000333300003333333333333333333333333333333333333300330033003300f0f0f0f0f0fff0fff0f0f0f0f0fff0ff33333333333333333333000033330000ffffffff00000000ffffffffffffffff
  | 1, 8 => 0xfffffff0fffffff0f0f0f0f0f0f0f0f0ffff0000ffff0000ffff00ffffff00ff000000000000000000000000ffffffffffffccccffffccccffffccccffffccccffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa00ff00ff00ff00ffffffffffffffffff00ee00ee00ee00ee00ee00ee00ee00ee33223322332233223322332233223322
  | 1, 9 => 0x3333333333003300333333333300330000000f0f00000f0f0f0f0f0f0f0f0f0ffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffffffcfffcfffcfffcf0f0f0f0f0f0f0f0ffff0000ffff0000ffaa0000ffaa0000eeeeeeeeeeeeeeeeeeeeeeee00000000ccffccccccffccccccffccccccffcccc
  | 1, 10 => 0xff00ff00ff00ff0000000000000000ff00aa00ff00aa00ff00aa00ff00aa00fff0f0f0fff0f0f0f0f0f0f0f0f0f0f055445544554455445544554455445544fffffffffcfcfcfcf0f0f0f0f0f0f0f0000000ff000000ff000000ff000000ffaaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa022002200220022002200220022002200
  | 1, 11 => 0xffffffffff000000ffffffff00000000cc00cc00cc00cc00ccccccccccccccccff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ffffffffffffff00ff00ff00ff00ff00ffffffffffffffffeeeeeeeeeeeeeeeeff00ff00ff00ff00ff00ffffff00ffffffffffffffffffff00ff00ff00ff00ff
  | 1, 12 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000ccccccccccccccccccccc0c0ccccc0c0aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0fffafffafffafffaf0f0f0f0f0f0f0f0fffffcfcfffffcfcf0f0f0f0f0f0f0f0ffccccccffccccccccccccccccccccccff00ff00ff00ff00ff00f000ff00f000
  | 1, 13 => 0xccddccddccddccddccddccddccddccdd0000ffff0000ffffffffffffffffffffffffffffcccccccc000000000000000000ff00ff00ff00ff00ff000000ff0000aabbaabbaabbaabbaabbaabbaabbaabbffffffffeeeeeeeeffffffffeeeeeeee000000ff000000ff00ff00ff00ff00ffffff0000ffff0000ffcc0000ffcc0000
  | 1, 14 => 0xffff0000ffff0000ffff000000000000aaaaaaaaaaaaaaaaaaaaaaaaffffffffaa00aaaaaa00aaaaaa00aaaaaa00aaaaffffffffffffff00ffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000ffffffffffffaaaaaaaaaaaaaaaaaaaaffffff00ffffff00ffff0000ffff000011331133113311331133113311331133
  | 1, 15 => 0xff00ff00ff00ff00f000f000f000f000ffeeffeeffeeffeeffeeffeeffeeffee55555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaffffffffffff00ff00f0f0f0f0f000f00000000000000000000000ffff0000ffff0000ffff0000ffff00ffffff00fffffffffffafafffffafaf0f0f0f0f0f0f0f0
  | 2, 0 => 0x3333000033330000333300003333aaaaffffaaaaffffaaaaffffaaaaffffffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffeeeeffffeeeeaaaaaaaaaaaaaaaa55555555555555555555000055550000fffffffffffffffffff0fff0fff0fff0
  | 2, 1 => 0xffffffffff000000ffffffffff000000ffaaffaaffaaffaa0000000000000000ffccffccffccffcc000000000000000000000000000000005555555555555555ffffffccffffffccffffffccffffffccccccccccccccccccffffffffffffffffffccffccffccffccffccffccffccffccffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 2, 2 => 0xffffffffffccffccffffffffffccffccffff0000ff000000ffff0000ff000000aaaaaaaaaaaaaaaaffffffffffffffffffaa0000ffaa0000ffaa0000ffaa0000ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaff000000ff0000000000000000000000ffffffffffffffffffffaaaaffffaaaa
  | 2, 3 => 0xffffffffff00ff00ffffffff0000000000330033003300330033003300330033ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaafffffffffffffffffffffffff0f0f0f0fffffffffffffffffafafafafafafafaffffffffffffffffffffffffff00ff00000000000000ffff000000000000ffff
  | 2, 4 => 0xff00ff0000000000ff00ff00005555000055550000555500005555fffffffffffffffffcfcfcfcfcfcfcfcffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffcccc00550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaaffffffffffffffffffaaffaaffaaffaa
  | 2, 5 => 0xffffffffffffffffffffff00ffffff00ffcc0000ffcc0000ffcc0000ffcc0000ff00ff00ff000000ff00ff00ff000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffff0000ffffffff0000ffffffffffff0000ffffffffffffffffffffffccffccffccffccffffffff00ff00ffffffffff00ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40900c22005080100a0601283c0805018094080e0183418a0b05018120850200c0e010028100a0601001408050180800a040180802005
  | 6, 0, 0 => 0x4008050304c18c0002014061111889800210200c2201003000081601824102060001406090f86800c000201406130f001800040280c261d003000080a03024101b6000100a030887000c000203806130606d8000309830021a00300008190182410186000100a170882400c00020580c0904055800040280c22140030001e0402818260c6
  | 6, 0, 1 => 0x3c08030882402c00020280609040c9800040280c223100300008051804c18006000100a03088bc00c00020b4062e00801800041680c12081630100a06088ac12007000100a031503000c0002014521104801800040280c500c00300008050189c4c006000100a250189000c00020140611048018000b0280c220900300008190184412006
  | 6, 0, 2 => 0x100a11048ec00c00020140c090f80180004018e82209003000080e1680c1a086000100a031c82400c000201406090f801800040280c223800300008051b80c120860002c14030482000c00020d8062b04801800040304c1801003000160e1685c12086000100a2d030d400c0002014680308801800040280c26330030001e040280c22236
  | 6, 0, 3 => 0x100a031a90c00c00020640613060018000407108062604300008030888c02006000100a031382400c00020145a0320801800040280c544000300042040281822006000100a031f82400c00020147c1104801800040285c260c003000160e1681812086000140c130606800c3d0200c222b04801c000f0280c22090d300008050184c78006
  | 6, 0, 4 => 0x4008050180800c000201406280e8018000f0200c260c00b000080501844920060012008050184400c000280c22230d0018000f020145a031ab000080e01844121b60000c22090086800c00080145a47048218000f020140c1104b0000805018448c006000100a030891400c00108100a030f8018000b0280c260c0030100a030891012007
  | 6, 0, 5 => 0x100a030894800c5102014062b04801c00040280ca00927b0000805018444c006000100a300882400c000200c1208270018000f0280c260c0d30002004028b40c356000100a030683000c0002014260c1d801800040280c120826b0001e040280c121f6000100a032607000c00080100a0608825800040280c224b00300094050184412006
  | 6, 0, 6 => 0x1006111c00400c000201406112d801800042d0b4060904300008190302410596000100a032c02400c0002014680326001800042b80c120800300008560184412006000100a032a83000c0002014a81104801800041680c6a010030000805030444600600010242d0189000c00020182209008018000401844a6090030001e210201406116
  | 6, 0, 7 => 0x100a5c0184400c000201406230f8018000503044121a00300008030487c02006
  | 7, 0, 0 => 0x100a2d0199812007000100a2d180241800700010ca2d0198412007000100a2d01990100070001406490410c34007000105a030998c020070002c0a2d0189012007000100a5d1802410597000100a2d03024c4007000100a033084412007000100a03048203e007000100a2d0193046007000100a03061808600700010be0304820bc007000105a190189012007000100a5d0184c18007
  | 7, 0, 1 => 0x2c5a03048200200700010d82d0198412007000100a2d0189810007000100a3401824180070002c0a2d0189810007000100a2d0182466007000100a031208c86007000100a6b0189012007000105a033502002007000100a0309830001b7000100a2d019a410007000100a2d0189818007000100a2d01824d0007000101c2d01824ce1b700010ba0304820025970001006240490c02007
  | 7, 0, 2 => 0x2c0a2d0184c10007000101c2d01824103270003c08051680c18607000105a060483002007000100a4201824c6007000100a0304820e4007000105a190184c100070003c08051681812637000145a170482034007000145a03049c43400700010e01601890120070003c08051680c2209700010de2d3702410007000100a060418086007000100a5d0184c10597000100a2d3682410007
  | 7, 0, 3 => 0x100a790189012007000100a2d019e0c60070003c082d0189012017000145a032602434007000100a2d0189062007000101c2d01824c61b7000100a2d019dcc00070001006130410c02007000b406093180434007000100a03049d886007000100a033a924860070003c08050182418437000100a2d019d01200700040080516824103b7000100a2d030981000700010e00304820e6007
  | 7, 0, 4 => 0x2c1c2d0182410007000100a2d019f812007000100a2d3e82410007000100a2d2a02410007000145a030998c34007000100a2d1a00c480070008408050184410007000100a2d01924c6007000106c0501844120070003c08051680c48237000100a03049f086007000100a030983002007000100a03049dc86007000100a7b0182410007000100a2d0304c18007000100a2d019e818007
  | 7, 0, 5 => 0x100a2d4181812007000b432030482034007000100a03088ac12007000100a820184412007000105a8101824101b7000100a2d0b824e2007000145a033502034007000100a2d0188c108070003c08051680c127f7000100a4201820c0007000100a0a0182418007000100a42018a0100070003c0805168181060700010e0160184c1000700014ba0304820345970001406240490c34007
  | 7, 0, 6 => 0x101c2d01820c01b700000080503044120060002c5a160182410007000b406083000434007000100a2d031e810007000105a0304a2402007000100a2d01a20c0007000100a030882400227000100a2d01a1cc0007000100a0a0182410007000100a2d01890700070001006240882402007000100a860482086007000105a0304a1402007000100a8401890120070003c08050302410437
  | 7, 0, 7 => 0x100a2d018251c007000105a03120e812007000145a060483034007000111a2d0302410007000100a2d0184d0a007000100a033c02086007000100a032483086007000100a2d0182518007000101c0304820861b70000c120821804340070003c082d0184c10017000100a0304a2086007000100a030482116597000100a031204446007000100a2d01a28c60070004008051681812637
  | 7, 0, 8 => 0x100a2d01a6010007000105a030425c02007000100a2d1202476007000100a032482086007000100a2d018252c957000100a0a0302410007000145a030482128007000100a2d0324c10007000100a2d01a4812007000100a2d0324410007000100a2d0184d12007000100a2d01825200070003c08051680c127c70003c08051680c12777000100a2d018251e007000101c050184c18007
  | 7, 0, 9 => 0x100a2d0182536007000f4200516818120870003c08052100c12087000100a2d0b8241800700040080516818106070008408051680cc4007000100a160184c180070000008030983002006001c02c030482034007000100a2d4d024100070003c0a2d01890121a7000100a2d0182532007000100a0604a1c86007000f408050184412007000105a030499c020070001406130410c34007
  | 7, 0, 10 => 0x100a03088243e0070003c5a0304820021a70003c08051680c128870003c08051680c12877000100a2d01824e20070002c0a2d0b82410007000100a034502086007000100a2d019d4120070002c0a2d01824e20070004008050302410437000105a09040ec020070003c08050184412087000100a033198086007000100a2d0302538007000100a2d0184cce007000100a062482086007
  | 7, 0, 11 => 0x100a2d018213e007000100a2d03024e20070003c0a2d0184c101a70003c08050184412007000100a2d01834100070003c08051680c92087000100a2d0982076007000100a2d019e8ce007000100a2d01898c6007000100a030498886007000100a034f020860070001406240882434007000000805018243e006000100a2d18024c60070003c08051680cf0087000100a2d01a7410007
  | 7, 0, 12 => 0x3c08051680cc6607000105a060498c020070008408051681848007000105a190182418007000145a030425c34007000105a030882402007000100a2d019a818007000100a0308824004f7000100a2d01a8012007000100a0a01824ce00700010242d018241000700010e0050184c1800700010ba190182410597000100a5d0182418597000100a42018243a007000101c4201824101b7
  | 7, 0, 13 => 0x3c080501824c64370002c0a2d0182418007000100a032804412007000100a030983000597000100a2d18020c0007000100a2d01a9012007000100a035182410007000000a030983034006000105a030618002007000100a2d0188c10227000100a2d01a88120070003c08051680d14087000100a2d01844460070004008051681812777000100a2d0313012007000100a2d0482142007
  | 7, 0, 14 => 0x100a061202486007000145a09040ec340070002c0a2d0182410007000100a031302086007000f4080a0182410007000100a2d0304cc60070029c08050184c18007000100aa60184c10007000105a035282002007000100a2d018252c2270003c08051680c12627000100a300482086007000100a2d019e8c60070001006090610c02007000100a2d019250e007000105a190182410007
  | 7, 0, 15 => 0x100a2d01abc100070004008050184412007000100a0a01824c6007000100a03098215c007000115a03048215800700010e016019a810007000100a2d5582410007000105a190302410007000100a030983086007000100a6b0182410007000100a2d031a810007000105a0304aa802007000105a031208c02007000100a030482152007000100aa80182410007000100a5d0302410597
  | 7, 1, 0 => 0x100a2d0195410007000100a2d018256e0070003c080501820c0437000100c090410c02007000100a0308824c4007000105a03048216c007000100a2d018256a007000100a2d01ad010007000100ab301824180070002c0a2d0302410007000100a2d0302564007000100ab10182410007000105a0604180020070000042040280c2200600011602d018241000700010e0160182418007
  | 7, 1, 1 => 0x100a2d0182176007000100a2d5d02410007000100a0609820860070003c08051680c4c087000145a060498c34007000100a033d02086007000100a2d019a90a0070003c0805168c012087000100a2d0182172007000145a030882434007000100a032498c86007000100a5d01825125970003c082d0182418017002e008051681812087080100a0a0182410008000100a0a0182480007
  | 7, 1, 2 => 0x100a034398086007000100a034882086007000100a5d01824101870001406090610c340070003c08051680c260c70004008051680c6a007000100a0a01820c0007000100a2d0182178007000100a420189012007000100a790182410007000105a03049f00200700010e0160302410007000105a03049dc02007000145a0306180340070003c08051681848097000105a190182512007
  | 7, 1, 3 => 0x30808052e80c12087000100a2d018312e0070012008051680c48007000100a0312025820070003c082d0302410017000145a031208c34007000100a2d0182180007000100a2d0b824c6007000100a420189810007000100a0a018a810007000100a2d0184cee00700010ca05018441200700010d82d018257e007002f808bd1680c12087000101c2d01890121b7000b406240480434007
  | 7, 1, 4 => 0x101c2d01898101b700010e016018250a007000100a2d6382410007000100a2d03025120070001006110482002007000100a2d01a70c0007000100a061204412007000118c2d0182410007000100a840182410007000100a2d0302410c57000100a2d030250a007000100a2d018909200700011882d0192c10007000100a2d01825860070001084030482002007000100a0304a3086007
  | 7, 1, 5 => 0x100a2d6582410007000100a420184c10007000105a033c02002007000140c090410c340070003c08051681826087000001e040280c22096000100a0304a708600700011942d0182410007000100a030888c100070003c08051680cf4087000100a2d01b2412007000105a0304a2002007000105a0304a1c0200700010d8050184412007000100a2d01b2010007000145a060418034007
  | 7, 1, 6 => 0x101c2d0184c101b7000100a2d019c4c00070003c08051680d22087000b406130400434007000100a5d0184412007000100a2d0184d10007000100a2d0184d0e00700040080516818480970003c0a2d01824181a7000105a032482002007000100a2d6682410007000100a2d0189096007000105a031d02410007000100a03088252c007000100a2d6602410007000100a2d0483076007
  | 7, 1, 7 => 0x100a250182410007000105a1901824c60070003c0805018250e437000100a170482086007000100a2d018219e007000100a2d019a8c6007000100a03049c4860070000008050304c18006000100a033a824860070008408051680c98007000100a2d03024ce007000100a5d01824c6597000100a2d048219c007000100a2d0b820c00070003c08050500c12087000100a2d030212e007
  | 7, 1, 8 => 0x10841601824100070003c0a2d03024101a7000100a0326024860070003c08051680c129c70001006093190c020070003c080501924104370008408050189086007000100a2d01a5da0007000105a03450200200700040082d03024100170002c0a2d01824c6007000101c2d019e8101b700010e0190182410007000100a0308824001b7000105a033198002007000100a5d0182410157
  | 7, 1, 9 => 0x385a0304820341b7000100a030998c860070029c08190182410007000145a0304a2034007000145a0304a1c34007000100a5d01820c0597000100a2d0188cc4007000101c0a01824101b700040080516818260870001406110482034007000100a2d03025a2007000f408050184c180070001032030482000597000105a0304988020070001484030482034007000100a03120243e007
  | 7, 1, 10 => 0x100ad60184c100070002c0a2d01820c0007000145a032482034007000100a2d018904c00700010320304820860070003c08051685c12087000100a033502086007000100a2d1809012007000100a2d6a824100070003c08051680c12717000100a2d01825a8007000100a2d6982410007000105a1901820c0007000145a033c0203400700010e01601824c6007000102c0304821a4007
  | 7, 1, 11 => 0x37408056e00c12087000100adb0182410007000100a2d01b68122270003c08051680c98097000100ad90182410007000100a2d03030c00070003c082d01824c60170003c4204028b4062470002c0a030482086007000100a0304821b0d770001006083010c02007000100a030882402007000100a2d0304412007000100a2d01890a4007000100a2d019984c007000100a0324a1c86007
  | 7, 1, 12 => 0x37c0a2d01824100070001406093190c340070003c08051680c266370003c08051680dbc08700010e01601820c0007000105a061202402007000105a6d0482002007000100a2d0302410157000145a033198034007000105a031302002007000100a060483086007000100a420b82410007000102c0304820001570003c08050184c18007000105a300482002007000100a4201824e2007
  | 7, 1, 13 => 0x100a2d01824ec007000100a2d019d4920070003c082d0c80c12087000100a2d2a09012007001440805018441200700084080501890220070003c08051680cd408700010140304820001b7000145a030498834007000100a2d1804c100070003c08050189012437000105a030983002007000100a2d0309046007000101c2d0b824101b7000101c2d01824e21b7000100ae00302410007
  | 7, 1, 14 => 0x100a2d01a24c00070003c0803048208601700011d02d0182410007000100a2d01a14c0007000100a2d7382410007000100a2d01825cc0070003c16051680c12087000100a2d03394100070003c082d01820c0017000100a2d03025c8007000101c050184412007000100a2d7182410007000100a2d7102410007000100a2d01b8410007000100a2d0198d2e007000100a2d01a2938007
  | 7, 1, 15 => 0x100a420182418007003b8080e1680c12087000105a060982002007000100a0304a2486007000100a160184412007000100a2d0188c10ed70003c080516818120c7000100a0304821d80070000008030882402006000105a033d02002007000100a0304a1486007000100a2d018243e007000100a0a0189012007000100a2d01825d6007003a808050184412007000100a0304821d2007
  | 7, 2, 0 => 0x2c0a420182410007000100a2d03024f80070003c08050184c10437000100a5d019e010597000100a2d03024ee0070003c0a2d01824c61a700011e2160182410007000100a2d01825e00070004008050184c180070000008050184446006000100a2d01bbc10007000100a2d0498c76007000100a2d0182410207000400a2d01824103270001406083010c340070001084190182410007
  | 7, 2, 1 => 0x145a0313020340070001014030482002007000105a19019e010007000100a2d019e018007000100af30182410007000105a03120e002007000105a034882002007000100a2d01825e4007000145a300482034007000100a030487018007000100a810182410597000101c2d01824181b70003c08700b00c12087000b406090600434007000100a420182410007000100a2d4302410007
  | 7, 2, 2 => 0x100a2d0192418007000100a2d2382410007000100a5c1680c480070001006094390c02007000100a2d7c02410007000100a030425c86007000100a036402086007000f5ee2d01824100070002c1c2d01824101b7000100a2d01825ec007000145a061202434007000100a2d018250e007000100a2d0199cc0007000105a0304bd402007003d008160182410007000100a031212486007
  | 7, 2, 3 => 0x105a0304a70020070003c080501890220970001006490410c020070003c08051680c12857000100a2d0418076007000100a2d0189028007000100a060882410007000105a0304821f41b7000100a2d0192410007000100a2d018243c007000100a0a0184c10007000100a420302410007000100a030482182007000105a0304821f2007000145a030983034007000100a030499c86007
  | 7, 2, 4 => 0x100a0a019e810007000100a2d01a2818007000100a2d7d8241000700040080516818120c7000100a2d031e01000700010e0050184412007000100a09040ec86007000100a036d04412007000100a2d0b89012007000101c2d03024101b70003c0a2d01820c01a7000b40c0904004340070003c08051680c12897000100a2d0302510007000100a2d030250e007000100a0309a1c86007
  | 7, 2, 5 => 0x29c080501844120070003c08051680c12677000105a1704820020070003c08051680c10977000105a03049c402007000100a2d0b89810007000145a060982034007000100a2d01898e2007000100a0308824005970008408051680c22007000000a030882434006000145a033d02034007000100a2d0184d38007000100a2d0312410007000100a2d01890380070003c0a0304820861a7
  | 7, 2, 6 => 0x100a6b01824c4007000100a2d0322810007000100a5d0189012597000100a2d019e11200700084082d0189002007000100a2d0182604007000100a2d0182602007000100b007f82410007000100a2d0318cc0007000100afe0184412007000100a2d01825fa0070001414030482034007000145a034882034007000100a2d01825f8007000001e040280c260c6000100a2d01a7810007
  | 7, 2, 7 => 0x100a031228c12007000100a060498c86007000100a2d01890462270001406094390c34007000105a032602402007000100a2d0b84c100070041408050184412007000105a030482209037000100a030882486007000100a2d0184ce2007
  | 8, 0, 0 => 0x805168c012080038000805410b406240480200004028b42c030483001000000105a0304830020070029c08051680c129c00400008051680c124b0400200000078100a2d01824c6e00028b406090410c3400800000080501820c0430038004204028b406240400200004070145a030483001000020145a031204412008000100b081680c120800400008051680c12088380200021020145a030498c01000020b406098302002008
  | 8, 0, 1 => 0x100a2d01824100086c0000004028b4061306001c0004070145a0604820010000784008051680c12088000100a2d01824110c0040002004028b406093b80200004029745a030498c010000242c0a2d0182410008000100a031202410430040000004028b40c2404801c010a020145a030482001000020145a0304821f4008000100a2d0189012001140000b091680c12080d002000ea020145a030482001000000100a2d0189810007
  | 8, 0, 2 => 0x10d805018241043004000080516b700609040020003d020145a03120240100002014ba030482000598000100a2d0b0181208004000000f020145a0304181c0000020b40c090400400e00020145a030498c001b800010d8051680c106000400008c4028b406093180200004028b40609040021d000020145a03048220800800084080501824104300400008821680c12080080200004028b406090400065000021c00a5d0182410008
  | 8, 0, 3 => 0x100a2d0188c120c00400008052e80c12082180200004028b406260482001000078100a2d0189012088000100a0304a5810430040000004028b40c1304001c0004380145a03048300100002014ba2d01820c00080000000040280c22090030000870028b4066a0400200004028b406090436001000538100a5d0182410008000100a2d01a5810600040000805410b40613040020010f020145a0304820010000003c08050182410437
  | 8, 0, 4 => 0x3c4204028b4060904400008051680c10600006e000b8020145a030482001000000100a0a0182410007000100a2d0182418002cc0000805898b406090400200004890145a030482001000020145a030482001118002f81e04028b4060904400000051680c120c0d001c0004028b406090414801000024400a2d0182410008000100a2d01b6812080040001604028b40609040020003d020b406090400401000022b45a030482002008
  | 8, 0, 5 => 0x100a031204412080040000870028b40c09040020000f021b00a2d01824110008a83c08051680c12088000101c051680c12670040000805410b40691040020000f020157a2d0182411000078100a2d0189012008000f408051680c260800400008050182410430006e00004028b40609318040100002016282d0182410008000000805018250e4300380008c40280c120821802000a7020145a030483001000020145aa60182410008
  | 8, 0, 6 => 0xf4080e1680c120800400008058b0b40609040020000f02014ba2d0182411000020145a030482000d780003c082d0182410010040000805848b406090600200004028b40c0904000b3000078100a2d018252c088000000a2d03024101a00380008057f0b406090400200004028b406090400101000020145a06118241000800000080501924104300380008051680c12085700200004028b406090610c0100002a085a030482034008
  | 8, 0, 7 => 0xf4082d0b00c1208004000080e028b406093180200000020145a170482000e00020145a0304822300080003c08051680c26080040001e04620145a030482200000020145a03049c400e00021c00a2d018250a008000100a2d01820c00100400008051680c12080025600004028b4066104820010008b8100a2d0182410008000100a2d03024103b0040014e04028b40c090400200004028b432030482001000020145a03048218a008
  | 8, 0, 8 => 0x105a031c0241001004040080e028b406090400240004028b634060482001000000100a2d0193012007000100a2d0b00c126300400000041680c126300801c0119020145a0304820010000008408051680c48007000100b091681812080040002004028b406240480200004028b40c6e04820010000201406090410c02008004140805168181208004001ba04028b40609040020000f020145a030482037000020145a060482086008
  | 8, 0, 9 => 0x100a160182410002cc0023604028b40c09040020000002014ba0304820b2e00000100a031202486007000101c051680c106000400020041680c12080080200000020145a030998c00e0002014b82d0182410008000100a2d0182410000c4000080516a04060904002000040290806090400037000020145a0304c181000800010e0050b00c120800400008050192412082180200004028b40624049880100002014ba2d019e010008
  | 8, 0, 10 => 0x10be051680c1208004000000b028b4060904001c0004028b42c030418001000000105a0304180020070004008051680c260800400008051680c2209040020011d020145a030482001000538100a160182410008000100a421680c12080040023804028b406090400200000020b432030482000e00078100a2d0182410018000101c050182410430040018404028b40609040020000f028b406090406801000020145a030482028008
  | 8, 0, 11 => 0x8050184c104300380000051680c12630d001c011f020145a030482001000020145a030482000228000100a2d01824111e004000082d0189012080080200004028b406230498c01000020b40609040055800800000080516818120c00380008051680c12082f00200004380145a030498c01000020145a0304821a400800010ca051680c480900400008050b00c12082180200004028b406090e020010000001006090410c02007
  | 8, 0, 12 => 0x100a0304821b0430040004204028b40623040020003d020145a030483001000020145a030482000158000100b201680c120800400008051680c48094b0020000402a085a060482001000538100a2d01824c60080003c080e028b4060904400042041680c1208008020000402bdc5a03048200100000010e0160182410007000001e04028b4062404b80008051680c48230400200004028b4060931800b3000021b00a2d0189012008
  | 8, 0, 13 => 0x100a2d01820c0002cc000082d018252c080080200000028b406083006800e0002016122d01824c600800000080501890220900380008700280c1208218020000f020145a160182411000020145a030482244008000100aad1680c1208004000000f020b4060904005c010a078100a2d0182411000020145a030498c8600800010e0051680c1060004000086c1680c12080080200121020145a03048200100002014ba2d0189012008
  | 8, 0, 14 => 0x100a2d0184d2c08004000080516c940c09040020000f020145adc0182411000920100a2d01824100080001246051680c12080040007a04028b40c0904002000a7020145a0304180010000201406090410c00598000000a0304820861a003800000f020145a0309821c00042e8b406090400401000021b00a2d018252c00800010d8051680c260800400008050188c12082180200004028b5ac030482001000020145a0312024001b8
  | 8, 0, 15 => 0x414080501824104300400008f1028b406090400200004028b406090449c010000000008050184c18006000100a2d01824112600400008c4028b406230400200105020145a030418001000020145a030418086008000105a030482002000dc00008052e8b406130400200004620b406090400401000000100a2d018212e007000145a0312024101a0040001e04028b4060906002000a70201406090410c01000020145a0313020001b8
  | 8, 1, 0 => 0x100a2d1a00c1208004000000f028b4060904069c000402ca45a030482001000360145a0304820340080003c08051680c460904400008051680c480900802000b8078100a2d01824110007a0100a2d018241000800000080516824103b00380008058480c12082180200128020145a030482001000020145a0309820001b8000100a2d018250e080040001e04380145a030482200004028b4063104820010000201406090410c00d78
  | 8, 1, 1 => 0x145a030482034000dc00188051680c12080d002000041685806090400037000000100a2d0184412007004a8082d0182410010040001f05020145a03048220000f020145a030482087000080100a2d0182418008000100a2d018e01208004000080e1680c12080006e000052e8b40609040680100007a9c08051680c12088000145a0304a58101a004000082d0182410010040e0000f020145a0304820b3000078100a2d0302410008
  | 8, 1, 2 => 0x100a2d0b00c480900400008051680c12085f80200010020145a060482001000000105a031202402007000100a2d0500c1208004001d404028b4062404802000000201406090610c00e006e83c08051680c12088000100a2d0182410620040000004028b4060c30001c0004070145a031202401000078100b091680c12088000100b091680c127c00400008051680c26080080200000020145a060498c00e00020145a030482116008
  | 8, 1, 3 => 0x100a2d01824e2000dc000080e028b4061304002000041685806090400401000108100a2d0182418008000100a2d01924104300400008054100c12082180200000020145a060418000e000201406090410cbc008000100a2d01824107300400008051680c1208560020000402a085a0304180010001e8100a2d01824c600800010be05018241043004000080e1680c12080080200000020145a031208c00e00020145a0304a1c86008
  | 8, 1, 4 => 0x100abd1680c120800400008051685806130400200000020b406130400400e00020145a061202410008000001e04028b40609063800082d01824110400802000a7020145a034502001000020145a067f82410008004ac08051680c12080040000865028b406090400200004378145a060482001000020380a2d01824101b8000100a2d0b82410000dc000000402818120821801c00be020145a030482001000028b406090400434008
  | 8, 1, 5 => 0x100a2d0189012002cc000080e028280609040020000f02015042d0182411000000145a031202434007000100a2d018265808004001dc04028b406090400200021020145a060482001000021745a190182410008000100a5d1680c120c0040007a040280c1208218020000f020145a030498c01000021c00a2d0189012008000100a2d01b6848090040007a04028b406083000200115020145a030482001000020380a2d019e810008
  | 8, 1, 6 => 0x8051680c128700380016051680c12080006e0000402bf85a031202401000020145a0604a5810008000105a031182410010040000805168c0120800166000000201406110482000e00538100a2d0189012008000100a2d0182418000dc000000402908060904001c0004380b406090400401000023100a2d0182418008000001e04028b40c090438001c051680c12080d00200004360145a06048200100002016002d0302410008
  | 8, 1, 7 => 0x3c7a04028b406090440014e041680c12080080200004028b4060904001db000078100a030482086008000100a2d9680c12080040000870028b406130400200105020145a03120240100002014ba2d0182410598000100a2d0189012430040001e04028b4060830002000041680c120800800b300002014ba2d030241000800000080e1680c12080db8000a2d0b00c12080d002000001680c12080086800e00000100a2d0182510007
  | 8, 1, 8 => 0x8051680cc66000380008051680c120c0080200004028b406090400207000538100a2d0184c1000800414082d018241001004000082d018241043008020000402cb85a030482001000940100a030482086008000100a2d0302410000dc0000805018250e082180200004028b4061304000b3000023100a2d03024100080004008051680c126300400000051680c26080d001c0000020145a032482000e00020145a031218412008
  | 8, 1, 9 => 0x145a0311824101a0040007a10028b40609040020012a020145a030482001000080100a2d01820c0008000100a2d5980c12080040000004028b4060931001c0070028b406090406801000021c05a160182410008000125e051680c12080040020a04028b406094b00200105020145a030982001000000100a030498c86007000100a2d0184c10430040000010020145a0604821c0004029745a0304a2401000024245a030482002008
  | 8, 1, 10 => 0x4028b40c090400401000020145a032482410008000145a030482034002cc00020040280c12082180200004028b406093882001000240100a2d0182410008
  | 9, 0, 0 => 0x100a2d030241000702015042d0182410008000100a2d018241800702016122d0182410008828100a2d0182410008020145a030482086008538100a2d0182410008020145a030482000598000145a030482034007020145a031182410008021c00a2d0182410008000100a2d0184c10007020145a160182410008000105a030482002007020380a2d0182410008000100a2d0189012007
  | 9, 0, 1 => 0x20145a030482002008020145a0304820001b8023100a2d018241000802014ba2d0182410008020145a0304a58100080003c08051680c12087021b00a2d0182410008108100a2d0182410008020145a031202410008000100a030482086007000100a2d01820c0007080100a2d0182410008000100a2d01824c6007078100a2d01824100081e8100a2d0182410008
  | 10, 0, 0 => 0x100a2d0182410007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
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
  | 0, 0 => 0x7fc000000001fef87ffffffe000000007e0ffc0ff83c0000000fffe00003ffffff8000000000007fffffffe00000000000f0ffe00000000000fc1ff81ff07800000000003fe000000000fc783fffffff0001ffffc0000007fffffffffff80000000000000000000
  | 0, 1 => 0x3ffffffffffffffffffffffffffffffc00007ffffff0000000000000001f80000000007e3c000000000000e3801c7000038d9000000003ffffffff000000000007f800001e00000007ff00000000003f07e00fc1f83c0007e1e7e3d801c738e071ce3999c738ccb8d9a
  | 0, 2 => 0xf0ffe00000000000fc1ff81ff0780000001e00000007ff000000003fc00000000000000000000000000000000781f03e1fffc0f0c0e13000000000007e0000000001f8f000000001fffc0000000fc3c0000000000000001ff0038e00007fbe1fffffffffffffffe00000000000
  | 0, 3 => 0xfffffffffff803ff1c7fffe01078000000000038e0071c0000e364000000000001c70038e000071b21fe000000000fc0000000003f1e00000000000000000000000000007ffffffe000000007ffffffffffc0000000f00000003ff800000001fe0000000000000000000000000
  | 0, 4 => 0x7fc00e380001fef8007e0fc01f83f078000fc3cfc7b3fc00000f001ffc000000007e3c001ff3fe07fcff9f9c73fcfbfdfefffffffc3f07e0f0001f879f8f6007fcff80000000000000000000003f07e0ffffffffc007e1e7e3d9fe0000000000000000000000000
  | 0, 5 => 0x7fc000000001f8f0007fcff81ff3fe7e000fc3cff7fbfc00000f001ffc03ff80007ffe000000000000ffffe0000003ffff0000000000000000e38000000000000000000000000000000000003c3ff800000000003f07fe07fc1e00000000000fc0000000003f1e0
  | 0, 6 => 0xffffffc007ff00ffe0001fff800000001fffffe007ffffffff7c003fe7fc0ff9ff3f0007e1e7e3d800000007800ffe000000003f1e00000000000071c00e380001c6c80000000000000000000000000003fff07e00fc1f83c0007e1e7e3d9ffffc00000000001f83ff03fe0f
  | 0, 7 => 0x7fc00e380001fef8787ff000000000007fcffc0ff83c0000000fffffffffffffff8000000000000000e38000000000000000000003ffffffff03e007e00f8000000001ff0000071cff3e0000000000000000000038e000000001fffffff87e0ffffe003f0f3ffff
  | 0, 8 => 0xfc1ff800000007fcff81f83f078000fc3cfc7b003f07e00fc1f83c0007e1e7e3d9fffffff800000001c700000000000fffffc3ff800ff001fffe0007ff800001e003ff807ff0000fffc0038e71c0e39ff3300000007e3c00000000000000001c7000000000
  | 0, 9 => 0x7f8000001fffff80000fffffffc3fc000000ffe003fc007fff8001e01f83f007e0ff9e1c73f0f3fdfc000000003f000000001f878000000000001ffffffff80000000000003fffff0ffff83fc007ffffe3dffffffffffffffffe003f0f3f1ec
  | 0, 10 => 0xffffffc00000ffffe0000000780000001fffc00007ffffff0000000000000001f80000000007e3c1e1ffffe000000001f83ff03fe0f0000000000000000e38000000007f81f03e000000007ff03c30384c0000000fffffffff8e00007fbe1fffffff8000ff801c700003fdf0
  | 0, 11 => 0xfffffffff800ffffffffe0007800000001ffc0000000ffff00003ffffffff001ffc03ff80007ffe000000007fff00000003f0f00000000000000007e0000000001f8f07ffffffffffc00007ffffff00003fc000000000000000000000000000000000000ff801c700003fdf0
  | 0, 12 => 0xe39c7038e00000e39c6640000007fcff81ff3fe7e71cff3eff7f803fe7fcffffff3f3ffffffffbfc01f83f007e0fc1e0003f0f3f1ecff1c638fc718e3331c6399a3932ff803007e00c01818e300c10080400000000ff8000038e7f9f00001fe07c0ff81f03e1fffc0f0c0e13
  | 0, 13 => 0xfffffffffff80000fffffffff0780000000000000007e0ffc000003fffffff000000003f07fe07fc1e01c738e7fffe3999fffffff8d9aff00600fc01fff03ffe0183fff8800000001f83f000000fc3cfc78003fe7fc0fc1f83c0007e1e7e3d9fe0000078000060038c00000200
  | 0, 14 => 0xe39c7038e71ccc00000000000007ffffe1c738e6671ce332e366803fffff0fffff3ff8e7fffffbfe01ff3fe0000ff801c700003fdf0fffffffc3fffffff001ffffffff807ffffe1fffffff800ffffffffc038e71c0e39c73338e719971b35fe000007fffffe01ffffffffff0
  | 0, 15 => 0x38e71ccce39c665c6cd000000001ff3fe0071cff3eff7c3ffff800000000003f07fe07fc1e01c03800700e3981c7380c38d98ff000003c007e000ffe0001f8f0007e0fc01f800000000fc3c000000000000f001ff003ff80007fbe001f83f00000fc0000000003f1e0
  | 1, 0 => 0xfffffc3fff1cffe39ffffc6cff87ffffe000000007e0ffc0ff83c00000000e39c70038e719971b2000000007800ffe01c700003fdf000e39c7038e71cccff9ffe5c6cd7ff1ce39fc73ffe67ffe332fffebffffffff00000003ff80000000001f83f000000000000000000000
  | 1, 1 => 0xff000003c718e3331c600003930007fcff81c738e6671ce332e36680000000f00000003ffffe00000001c738e07ffe3999c73ffff8d9a000000003ff800ff001fffe0007800000001f83f0780000000fc780038e71c0001c70038e000071b21fe0000078001c60038c00007260
  | 1, 2 => 0xff000003c0001f00ffe000007087ffffffe1c738e6671ce332e3668038e71c00000000000000000001fffffff800000001fffffffffff00fc1f800007e000001f801f8f67ffe0fc1ff83f1f80e3fc3cfcfb003807000e01f83000070187e3d1fe38c71f8001c60038c00007260
  | 1, 3 => 0xff000003c0f81f00ffe07860708007ffffe1f83f078000fc3cfc7b003fffff0fc1f83c0007ffffe3de0000000071ce3999c7000038d9000e39c703fff1cffe39ffffc6cf807e0fc000000000000fc00fc033fc718e3f1c638ccc718e668e4ca01f83f007e0ffffe003f0f3ffff
  | 1, 4 => 0xff000003ffffffffffe0001fff87f800001e003ff8000000000000003f07e00001f83c00000007e3d801c738e07fce3999c73fcfb8d9aff0000000007fc00e380001fef8000000001ff3fe7e71c0000ff7c000007ffffffffffc0f801f803e001ff3fe07fc00001c73fcf80000
  | 1, 5 => 0xfc1f803fffe0ff001fffff8f7ff80000000038e0071c0000e3643ffffffff001fffffff80007fffffe000000000ffe000000003fff0ffffe07c00000000fffff87ff0f8071ce381c738e660000000e366803fffff0ffe003fc007fff8001ffe000007800ffe01ffc0003fff0
  | 1, 6 => 0xfffffc38e71cffe39c665c6cffffffffe0003ff800000000fffc0038e71c0e39fffff8e71997fffe01fffff87e0fc1fe003f0f3f1ef00000003c007e000ffe0001f8f00071ce381c70000071ce332e302bfc00000f001c7003ff800071b2000000007fff00001ffc00000000
  | 1, 7 => 0x38e00000e39c664000000000001fffffffffffffffffffc0000000fffe00003ffffff80001fe07c0ff81f03e1fffc0f0c0e13ff03e07fc0001f00ffe00000708787ffffe000000007e0ffffff83ffc0f81ff03e00003ff81e18000000000007fffffffffffffffffff
  | 1, 8 => 0xffffe00000000000fc1ff81ff0780000001fffc007ffffffff0003c0000000000000003ffffffffffe01f83f07ffffc1e1ffffffff1ec00e39c7038e71ccce39c665c6cd007ffffffffffffffffffffffffc03fe7fc0ff8003f0007f9f0001dfe0700e781c03e19ffc0c080e12
  | 1, 9 => 0xff000003c0f81f0fffe0000070807800fffffffffff81f003f007c3c3ff800000000003f07fe07fc1ffffffff800000001f83ff03ffffffffff8000000000fc1ff81ff0780000001fc7000007ffe3320000003fe7fc0ff9ff3f00000000000001f83f007fffc1e0003fffff1ec
  | 1, 10 => 0xfffffc000000000000000000000000001e0038e007ff0000e3643c3ff800000000003f07fe07fc1ffe3807078e01c66038c70307264f0ffff8000000000fc1ff81ff07807ffffe0000007f80000000003c038e71c0001c70038e718071b340000000000003801c7000000c10
  | 1, 11 => 0x3ffffffff00000000000000000001f83f078000fc3cfc7b3fc00000fffffffffffffffffffe00000007800ffe01ffc0003fff0ff000003c007ff00ffe0001fff87ffffffe1ff3fe7e71cff3eff7fbfc00000f001fffffff80007fffffffffff87ff001fe003fffc000f
  | 1, 12 => 0xf0ffe00000000000fffffffffffff8e31c7e38c719980000000000003f07e00fc000000007e1e7e01801c738e071ce3999c038c038c0afffffc7000000000fc1ff81ff07f87fffc0000000007e0ffc0ff83c03f07e00fc1f83c0007e1e7e3d9fe00000780000001ffc0003fe00
  | 1, 13 => 0xfc7f8c3f1fe0f3001f9fbf8f6fffffffffffffffffffffffffffc03f07e00000000000000000000001fffff87ff00000003fffc000000e3fc7c38ff1ccfe39c7e7c6cd807fcff9fffffffff1cff3eff7f803fffff0ffe003fc007fff8001e00000007fe000001ffff0f00000
  | 1, 14 => 0x3fff80000000000000000071ce381c738e667ffffffffffc038e71c0001c73338e000071b35fe000007ffffffffffffffffff0ff000003c007ff00ffe000000000071ce381c738e6671ce332e366bfc00000fffe00003ffffff80001fe07c0ff81f0061e38c0f0c0203
  | 1, 15 => 0xff00000000000000fc00001ff007fffcff9fff3fffe7ffff3effffbfc00000f1c638c00718e668e4c001fffff871ce3999c73ffff8d9fff00000000000000fc00001ff00000000000003ffff8000000ffffffffffff0fffffffc007ffffffffe1fff8e000000001f83ff03fe0f
  | 2, 0 => 0xff03e07c00001f0f00000000709fffffffe1c73fffff1ce332ffffc038e71cfffffffff8e719971b35fffffff8000ffffe0000003fffffffffffc0000000000000000000007fcff81c738e6671ce332e366bfc718e3f1c600000718e6680001ffffffff800ffe01fffff03ffff
  | 2, 1 => 0x3ffffffffffe000000007ff1ce3800000000000000000003fff07e000000000000000000000000000078e31c66638c73347265fffc1f83fffffff0ffffffffffe007e0fc1fffffffffffffffffffffff07e0ffc1fffc3fffe1e7fff801c738e7f1ce3999fff8ccb8d9a
  | 2, 2 => 0xfffc1f83ffffffffffff879fffe00000001fffc00007ff000000000038e71cfffffffffffffffffffe00000007f1c00001fff8cc8000000fc1f83ff07e0f0ffff879f8f67ff1ce39ffffffe67fffffffffe8000000000000000000000000001fffffffffffe3999fffffff8d9a
  | 2, 3 => 0xff000003ffffffff000000000000001f03e007c000780003c30000c03f07e0ffffffffffffffffe3d801c738e7fffffffffffffff8d9afffffffffffffffffc1ff81ff07fffffffe1c738e667fcfff2ffe7fffffffffffffffffff80007ffe1fffffff8000000000000003ffff
  | 2, 4 => 0xfffffc00000000001fffe0007ff8e31c60000719980000001c997fffffff0fc1f83c3f07ffe7ffdfffffffffffffffffc738ccb8d9affffffffffffe0f0ffffffff8f6000e31c6038c00198001ccd00017ff8e71cffffffffffff1997fff5fffffffff1cfff99fff8ccbfffa
  | 2, 5 => 0xffffffffffffff00ffffffffff800000001ff8000007fffc3c000000000000f001ffc03ff800000001ffc738e071ce3999c738ccb8d9affffffffffffffffffffffe00007fffffffffffffff8000000ffffffffffffffc1fffc3fffe1e7fff801fffffffffffffe003fffc000f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x33248490d247fc0065a4829fef87fffffff96dedbffff2ffebffd7d1124a49fffe92003ffffff921411124a497fffffffe9212501260ff0ffe00109292555fc1ff81ff07999242486923fe0073d2414ff7c2eedb5b600016dffc0000006debffffffffc4929255524a4aae4950
  | 0, 1 => 0x1db6b6d556dadaa8db57ffffffffffff6d557ffffffb67c199b4b69ada5f8002dbdb5ffe3c022410820a08e3801c7080438d90ccdb7b6fffffffffdb5b7d69307ff924249e9236d007ff2414b67c08bf07e02fc1f83c092fe1e7e3d823c738e0f1ce3999c738ccb8d9a
  | 0, 2 => 0xf4ffe9272db92555fe5ffd7ff07a2000001e92124007ff241424283fdb6b6d892524802494955c92a00000000280d01a0a92005000603222404809207e00024a4829f8f022249493fffd24007ffffff24280cc921243491ff0039e920a7fbe1ffffffffffffffffb6b6faf6f5f
  | 0, 3 => 0xccdb7b6f2db803ff185b7d60107aa90420928238e0079e2010e3640458630c1c31c70038e511971b21fe490925240fe4016dc9053f9f04449292624900000925255600003bb6d6da000000005b7b6bfb67c11124a49fdb492003ffdb5f92141ff6dadb44929255524800024950
  | 0, 4 => 0x77248492d247fc00f7e4829fef8337e9fd35fcbf0785b7febffc7b3fc92124f491ffc03ff920a7ffe067ff3fe1ffcff9f9cf7fcfbfdfefffffffebf97f2fab6ffd7ffcfe19ffcff812424854410922a92542abf97f2ffffffffdb6febe7efdffffffffc4929255524a4aae4950
  | 0, 5 => 0x22240480d247fc0065a4829faf019ff4fe87ff3fe7e32dfd3cff7fbfc92124f491ffc03ff920a7ffe08892524c49224aab24a4aad260f00000000d2424800e7a4828485011120240490360001252414b4783cfff924424b6d557f87fe07febe44d81b016c0fc000496d0f3f1e0
  | 0, 6 => 0xdb7b6df6d36daa6db6d7edb503bb6d6dbfffffe007ffffffff7c0cffe7fc3ff9ff3f39eff9f7fbfd54480907a48ffe00db49053f7e05569ad3674d71c00f3d6577c6c8666dbdb7124a495549292ab00003fff27e4afc1fcbc2dbfe1e7f3f9ffffc926125b6eabfcbff03ff5f
  | 0, 7 => 0x776dadb6f6d7fc00f7f6d7ffef8787ff000edb5b6aaffdffd4ffabf336dedbfffffffffffffffb6d5e22410820a08e380186000030d1000000000d242480001a00280050222494937ff924007bfffbf24280cc921243491b60039e920a5b3e177fdbfb17e0feffe497f0f3ffff
  | 0, 8 => 0xccdb7b6f2dbdb7fffe5ffd6db0799ffcff85fc3f87c535fe3efe7f0cff27e42fc1fc3c29afe1e7f3f9fffffffdedadb555efedafed9f000db7b6c2db800ff001b7d60007ffb6d6dbfb6bff807ffb6bffffc0cf9e73c3eb9ff3339ef39b7fbf422410820a08c3001c7080428990
  | 0, 9 => 0x3324849000049000820000124a85db6d6da16dedb80000dbebdbd43fc92124824b249564924a0492be67f93f21fe8ff9e1cf7f0f3fdfc44492926bf924000b6ffd7e48505ddb6b6dffffffffe584940dbd7c8bfdffb2feff83fc92fffffe3dffffffffffffffffffffffffffff
  | 0, 10 => 0x4492524bd24248ffffe48284857bbb6d6dbffff6c007ffffffb67c19890120a481f8002db920a7e3c1e7ffffe25b5b6bfbfc3ffabff5f44492926f6d24800f7f6d7e48502a80d01a00000000492028302042eedb5b6fffffffffbeb6aa7fffffffffffdedaffd55efedafffdf0
  | 0, 11 => 0x44db7b6ffffa48ffffffffe48578024949216dc0000000dbeb00003ffffffffdb5ffeabffdb5ffffe000901207fff49000db7f5f090a0332484909207f000a6a4829fcf85ddb6b6cedb76d5536d6d54b67c3fc92124800124802490000492a066db1b61ed8ff801cf6d8fbfdf0
  | 0, 12 => 0x11e39c7078e61888e39c66544c83bffdffb7ffbfe7e7bfffbfff7f9dffeffdffffff3f3ffffffffbfdddfeffdd7f2fe5f56dffafff1ecee1c638f8718e3331c6399a3932e6003007800c01818c200c10080401242483ff8920039eff9f12141ba07c0fe81f03e1fb680f0c0e13
  | 0, 13 => 0xfffffffffffffffffffffffffffa224949396dc00007f2ffeb24003efffdb6424b6dffff07fe07febeabd77aeffffeb999fffffff9dbaff24e49fd25fff03ffe49abfff8913606c05f83f000125fc3cfc781dffeffdafe5fc3e2dbff5fff3f9980000060000060030800000200
  | 0, 14 => 0x11e39c7078e71cccc318645868d08fdffbe3e7b8e7771cf3bbe3668cffffff3fffff3ff9effffffbfe67ff3fe1ed8ff951cf6d8fbfdf0bbfffffc2dbdb7ff001b7d7b7af806dbdb616dc92ff800dbeb4983d57aef5d9f3dc7333cf79ddf1b35fedb5b6ffffffe01ffffffffff0
  | 0, 15 => 0x1120841058671c44e38c221c6cd19b6c6d87ff3fe0073dff3eff7c3ffffdb6cb6f6dffff97fe07febe23c13820f08e3981c7380c38d98ff248493d247fa00ffe4829fcf8117e0fc05f836050125fc3cb4781dc92124f491ff003ff920a7fbe045f83f016c0fc140496d0f3f1e0
  | 1, 0 => 0x11fbff7c7dff1cffe39f7f7c6cff87ffdb696dc92fffe0ffebff83c458630c1e39c70038e719971b2176490927a48ffe01df49053fff055ebbd777dff1cccffdfff7cecd7ff3ce79fd73ffe67ffe736fffebffffffffdb5b6aabffdb5fdb3e0cdfa7f4c4929014124a4aae4140
  | 1, 1 => 0xee14428b8718e3331c618883932ddffeffd3e7bcf7771cf33af37691124a49fffe92003ffffff9214023d77ae8fbfe3999c73efef8d9a000000000928005500092800007915a0b405f83f0781256c14fc7b0478e71c1c31c72238e511971b21dc0801070401c60038c10107260
  | 1, 2 => 0xdd00801340401f00db4000007087fffffff3e7bcf7779ef3bbf376957aef5d892504222494955c122066490920000000004949052d9f022fc1f80bf07e0f024bf879f8f6777e0fc1df83f1f81e7fc3cfcfb08b907202e81f830092f21a7e3d1dc38c71f0c21c64438c52347260
  | 1, 3 => 0xdd01a03740f81f00db407860708117fbff65fcbf07d125febffc7b08bf4fe92fc1f83c092ff5ffe3d8234528a0f1ce3999c7184438d9a11e39c7079ef1cdde39d6e5c6cfd57f2fe596dedbffb60fd68fdd3ea8510a260c238ccc3086220e4ca45f83f017e0fcbea497f0f3f7ef
  | 1, 4 => 0xffb6d6dbffffffffffedaa9ffffff924249e923ff806da0000dbd408ad05a02481f83c092920a7e3d8abd77aedffeeb999efffeff9dbaff248492d247fe00f7e4829fef819db4b687ff3fe7e73d6d14ff7f800006db3db4922a806801f8014067ff3fe1ffcdb151cf7fcfad9f0
  | 1, 5 => 0x22fc1f80bf2fe0f524bfaf9f8f7ff9242492823cf0079e2010f3743fedb5b6f491fffffff920a7ffff76490920000b6e0000000036f50f5ffe03509292555fe5ff87ff0f88d14a283c738e662084100c3469136dedb8b6e003fe496df58001f76490923a48ffe00db49053fff0
  | 1, 6 => 0x11f3de7878e71cffe39c665c6cfdddb6b6c0002dbd50000000dbd40478e71c1e39cf7778e719975f3e45fcbf917e0fc1fe497f0f3f1ef66240483d247e800ffe4829f8f008f1ce383c738e6671ce332e366bfc92124f491f7803ff920a7bbe08892524ffff49001ffffffc90a0
  | 1, 7 => 0x444929267cf20800f3de776404022249493fffdb6aafffffff6dabc000000076da92001b6b6aa12141320580b280d03e1e92005000e13dd03e07f40d01f0adb405060708787ff492849492aafe0ffebff83f740f81fd03e0682b6d01e1810211124a497fffffffedb5b551b6af
  | 1, 8 => 0xffffedb72dbdb755fe5ffd7ffafa2249493fffd242afffffff242bc000000000000000092920a12140cdfa7f4fffffd1e1ffffffff1ec55e39c7278e71cccf3dc665c6cd006dbdb6fffdb6ffb6dffff6dabc036c6d80b68003f0006d950001dba0700e681c03e19b680c080e12
  | 1, 9 => 0xdd02c05b40f81f0fdb40280070985800b6c69236d5500d0014007c3f3ffedbcb6f6dffff97ff5ffc1fe7ffc92212524aabf83ff03ff5fffffff932d2db7f5fe5ffd1ffafa2249493ff7924007fff7bf24280cffe7fc3ff9ff3f30c6d956dabc45fa7f497f7fc1e0497fffff1ec
  | 1, 10 => 0xdb7b6c249000aa001255600002a904209e923ae007ff2414e76c3d3ff800c24a49557f97fe07fc1fdc3807070e01c66038c70307264faffffcb2dbdb7fffc1ffd1ffa7804929240000007f80000000003c478e71c1e39c73338e719971b34220100208080380186000000c10
  | 1, 11 => 0xcc92524bffffffffdb492809307911202404d83f0281256c14fc7b3fc92124f6dbffd57ffb6aa7fffe00000003a486da00db49051b6a0fffffffff6d7ffaafff6d7ffff87fffffff7ffbff7f7bfffbfff7fbfc92124f491ffd57ff920a7fffffffffffc5b7925ff24b6fae495f
  | 1, 12 => 0xf0ffe00109292555fcbffa9ff57f70e31c7c38c71998c218c9189148bf07e02fc1f83c092fe1e7e3d823c738e0f1ce3999c638c8b8d1afffffcf329adb7ddfe5ffc5ffaffb7fffd396ded2faff2ffebffd3d9bf07e0afc1f83c2dbfe1e7e3d9fe490927a48ffe01ffc9053fff0
  | 1, 13 => 0x22fc7f8cbf1fe0f324bf9fbf8f6dddb6b6cedb7ffffb6d6d54ffffeabf97f2892524aa80048144828001b6f6d85b7001540036fac000011e3fc7c78ff1ccfe39c7e7c6cdddffeffdfffffffff7dff7effffc0249492024a003fc0024a00001e8892524fffa49001ffffafc90a0
  | 1, 14 => 0x44492927fffa4800db5b7d6000008f1ce383c738e6673de736e76e8468a5141411c73338e100871b35fffffffffffffffffffffffffffff248493d247ff00ffe4829fff86efdffbf3e7bcf7779ef3bbe366bfdb6b6dffffb6803ffffffdb3e19806c0de0170061e3080f0c0203
  | 1, 15 => 0xff2484930005b700fe44801ffa87fffcff9fff3fffe7ffff3effffbb830861e1c638c00718e668e4c023d77ae8f1ce3999c73ceef8d9affb6d6db2dbdb7fffe4da81ffaf80000000000092aa80000004983eeedb5b6024b6dffc0024a06debfebfffaee5b7a6bbbfcbffafff1f
  | 2, 0 => 0x9902c0580000170f00000000709ddfbef7c3c73dffff1ce332fbf7e67cf79efffffffffae75b975f3ffffffffc492b6fff24a4aaf6f5fbbb6d6d8000492aa000000124a83bffdffb3e7bce7679ef3bbf376bb8718e3e1c630888718e668a0c1fffffffffffffffffffffffffff
  | 2, 1 => 0xcc92524bffffffffffedaa8db57fff3ce7910424944492822292543fff27e4890124a82494814492a0000000030610c22218431103225fffdbfb7fffffff0ffffffffffe117e0fc0ffb7f6fab6dfd7cfdfbffff27e4ffd1fffc3fffe1e7fff8abc738e7f5ceb999fff9cdb9dba
  | 2, 2 => 0xfffedfdbffffffffffffaf9ffffa2000001fffd24007ff6d5424280478e71c7efbdf777bef7bb77f7e88821047f5c49001fff9cd890a066fc1f83ff47e8f0ffff879f8f67ff7defbffffffe67fffffffffe9100000080000000249000000001ffffffffffffbdddfffffffddfa
  | 2, 3 => 0xffb6d6dbffffffffdb49281b7af8001b036005c000780003c30000fbbfdffbffffffffffffffffefdfbbf7fefffffffffffffffffbfbfffffffffffffffffff5ffd7ffafffffffffbeffdfffffefffbfff7fffffffffffffffffffffffffffe664909200000000000000024950
  | 2, 4 => 0x4929240000000000125560000550a214400005199800000018917fffffffefeffdffffbffffffffffffffffffffffffff7befefefdffffffffffffffafaffffffffcfe000c3186028c001980018c900017ffdf7beffffffffffff7bb7fffffffffffffdefffddfffdefffffa
  | 2, 5 => 0xffffffffffffffaaffffffffff822240481ffa124007fffc3c242833000000f491ffc03ff920a36d41ffcf39e4f1cf3d99e7b8ccbcddafffffffffffffffffffffffffffdddb6b6dffffffffa484940dbd7fffffffffff5fffebffff5fffff911b6f6dffffffffe9236fad260f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 304 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 304 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 304 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 304 then wireAt i else 0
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
  | 4 => 3
  | 5 => 10
  | 6 => 135
  | 7 => 605
  | 8 => 572
  | 9 => 31
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf95e653a7cfa20bd653d62b5
  | 5, 0 => 0xd5746910cd4c6be4a98dc8d09d7f7c2691d10ac850e827673e2b62e6392b695f266ea4de02ad6a95
  | 6, 0 => 0x7ad77274786b840b77cc19e672e207f4716d82d06eadc2756c57eac567a0e497647c726063582ed2634b91c960aec6035eb0be4f5cb45a425ba0f1df58b8397f582bea79568c11c8562609d555c880e75192a1695100fc8c4ffc6e7e4e30a5f04b00159846f2ac1644834b1340cf6af03c8f49153c378abc3935735736f6ec143607c31f34beb43032c2659e2f7f51f92eda1ce62bfe4a912ae3a6f126ba059f2595c21123d299f7221e16f920a96d1b1f858fe91dde851e1d7b9eeb1d01f6281adf24fd19221f3315a4d42714c9010b1478414714418c8913d034a80b2cbf2908ecaf1308e454a40808b99c0808b1a806e46e1a04eb2c550208112301f1e327
  | 6, 1 => 0xf0833a0bed5a7233ed1aa20cecc9848feaafa2a4e9c1e7f7e6e74d4ce639d85ee5c6bb20e52b74cae42fb8f1de77ab42dd4e67a4db8943b5d5e3a73ad2665c2ed1690022d0d524d2cf2a8f44cd89d0c1cbd52115ca132439c75fffb4c3390253c214bec5c1886fbfbf814107bb02cd47ba5d81d2b9ac421ab6290aa3b5cd12b9b2f695dbb04f315cafa17c8aaf9662beaf1ebb04ad655439ac7093ecac702f36ac21df0fa9626fbaa8044e5fa3460f3fa1744eb6a16a29099abcffb89988c66b96a5ab398ffe184d8f9c8d7d8e43bce68d96acd98d6c38678bf312b18952fa68869a36df835c683e81b83c2281073a1180a79a677e91d7b17e54bd807c578070
  | 6, 2 => 0xff2d3127fb607e37f51ee0b1f47bb444f3765b33f151f458f117b025
  | 7, 0 => 0x193f3be61931313f19011df918c6294d1885cd54174f322d16d9da4616d5794f166030cc165ad6cc14f5d95e1447746a13d5607813b0aa69137d159a1268faa01264e6ce12344f22120d0f3e11a581a2113bba2e1137c7761116a9fd10f3b68d0f544ec70f1ed3770e150fb00de4d8cc0cd582ae0c72c9d30c3825710b6c7e5f0b1545f70ac65b250aacf1fd0a448bfe0a35e04f09892a5e0975d7d209380fd4085c46f507b708d807b3f6a5076ca8b5071d76d30703f3cf06eb86ba06ce89bb06b831c80650a42c04bc7839049c212e045d2b9c038237f102d6b59702c0323a0285c8da02039a1e01dfc60501a020d901701e9d0076f4bb006f4674005c8f53
  | 7, 1 => 0x30be63353065364c2f2ce4cc2eecde952e08965c2df7d7e62d7e1fcd2cf997152cc663a72ca043cc2c9b14692c8b66352c70379f2b92157d2b6264c42b4d2cc72b03ffa72abb74782a9d141729ec03e729e3487529689b07291c79c229118cb7291181a328e7344628b0749528a985ec285c4dd928370b7227b0a8062795f4ba2709a5b42701554826dddf6726bde4b62604191425ba81a2251c5765243a279323f4142323daaaca23a2aace234d7525233bb58922bcc22e2277646122508b8921a1d7c62158a4ee20e5525020cdd0011f83d1e61f5c86281f0d534a1ed3e9f51d6f7c091ca899fe1c4c32e51bb37d8c1acd78dd1a65eb411a5d32e519edad7f
  | 7, 2 => 0x4dac8f334cdeec904cb95b1f4cafc42b4c83a5fa4bd466e34b9e033e4af7ca634a6df79349dd75b748eba98648d1af47480d3d3746fa7c9546f2ac1646aed44446a5bd274643079e4594ea5f452fd3f844faaab5449cab7f44376a1543f8f18042bf322f428bfec1421ddd71413e9ec7412ec8844128b85840d937ca406abf2a4062af313f61959f3e1efc143daeaf7e3da1925e3cef233b3c58ab683bee5ee53b989cbb3b93fa653b801cbc3a7aec1c399419c3395d73d239023eba390150a338a4140a3862d51738468b1c380da3c337e6f41937246ae43559675b347febe23449c6413407c4b8337f06c1325712c73235ea0d320592b631b1172130fe9cc5
  | 7, 3 => 0x6bd1049d6b3c4b4b6af397156a70e46969a0eef06991849b6884795d67789f8c6770f194661557ee65da72736522b22b64e7d4c5643646576412c20e63e0daa3637407306349f90962aa4577610fe1e66105ed1760f11f4260d2c7b5603392ad5f1c13215ed797795ed58aa55e7a48b85d557ca95d2738d75bc405825bc1c96e5b5bdba75ab5f5015a9d9cf05a82492a5a6ac51a5a3f1ea559dc7d0d58b8397f58a55eeb588f44ed57b392b1577cac465756bf365738a9f556be6d8f56a319c955e266ec5560122955440f9952d7e4e852bede4352a1ccf6527c34605275974e5197cd39512b010a5100fc8c5030d8994fe4f54c4f794c924edfaee24e350ad1
  | 7, 4 => 0x86d4761386916997868b433b85caad4c85c7d2a285325e86851d46a4848f9194847892e48406884283f258eb83b3d10983517c85817ed1328159c9f081531d5e80b06233804fcc11800721cb7f16c98d7eeb25197e6cc9217e36f1407dd215f67dd0fff87d0305217cf7ad927ca86bcf7c27f26a7c06d0a07b63ff1f7b4e07a07b3c6fc47b2cdee67a4dbe1a79473eb67923b56e78c7996a784b8d6c774daf8575e9fdec757ec6317516bf6674ef8f1a7431651f73f1e25e734c64ea73196ec2727c2282722a6edb716ac3be70ce1c107063380a7047e4446fea429c6f8b23cd6f4873c36ee49ddb6e80cff66e6463096e295eb96cf2899a6ce9a7256bdbbe3f
  | 7, 5 => 0xa5034202a1ff4b3ca1b8e86da13f0550a11191f4a0d8e4b1a0c698b29fe893649f0120089e26c4749dede79d9da4174a9d8d93ed9d1992669cde7fe29cdb8c079b3ca8279b0f7f179ac3053b9a552cae99ffa31e993a630598f0df7498a714d89661c83b95d1348a95ccbce59575ff729574a010956f33f7954e69d1946084ed93e0da41936f509292821036927c3e88923e8a8f92146cf39113a2ba90f27a0090662afa901c17b58ff1716e8f9cdb348f0439188ef38f198e9fe9448e441ff08df2c8258de4625f8da15e9c8d61ca3b8d38fc838d1b7e4b8bd8affb8aa6c8a88a8258948a6c67b389e6000689a8159287ef607b878ee184875bae168715f0ed
  | 7, 6 => 0xbefa140bbebb03bdbeb18fb5bea80c7dbdf350febdd7fd38bdd59133bda4d002bc09c92fbbf85d47baa2c51eb9e16fceb98de3f4b84044e4b8160f6db7d46b43b7ae08a2b777c4cfb7599c14b7103733b678c9cab6149251b5f12616b5c738d6b532e75fb5179399b40f1e9bb3f28450b3e0c6e7b3ce7facb3ac6aadb398956eb3532f07b33107d2b2df2d80b2ab3aa7b21132e4b20d161fb1a2db02b17be717b0545d2cafe2b6a0afa095e0af4220a6ae532b4aadcc983aad6f768bad5428b2acb83545ac5b9d1fac52b293ac262f19ab339e1aaa66fef0aa06d6bfaa048108a9de09e9a8e27163a89574a1a711bd3ba640357ba639e012a6292400a5b70c88
  | 7, 7 => 0xdac3ef8bda9c6c3ada328475da222d67da208f12d8faaf55d84c0d0fd6cb5601d62ee011d600ba5dd5f04245d5c22955d4fca1f7d4f9c91cd4a27a0dd3e96be5d3cffe8dd3ce8abdd3c8e790d3885ee8d3014440d2fd7436d2db0576d24c4994d2239776d1534cfad0e5cc5ed04b88d9cffa1899cfd87c68cf478ec4cf188632cf1727f4ce7c4248ce2483ecce143b7dcd3d5fe9ccd5d24dccbd058bccab3dd9cc3ff22cca3f3f93ca3e3972ca2fd9bfca0ae725c945605bc89ee897c861f688c844c555c7e56ff2c768761cc715877cc6bcdc0bc6adc326c59c36dbc56630fac49e94e4c45af3f8c219e298c1ab411ac0f5b577c07bc497bfcc71d9bf9eb5fe
  | 7, 8 => 0xf6934b7bf55246cef54faaddf5240c81f496adaaf494a606f48dc47df4737d4cf473714bf4328f65f1ee5b8bf1707b7cf12a388cf0af8180ef538f17ef189e53ef085f30eefdf988eeb3e26fee587d50ee573222ee0f2c2aed42f901eb4ed34ceab87239ea86bbddea151f54e969a5c0e963a711e7e545a2e62ddff3e5d574bbe58477b0e4951a20e485ba91e441dd62e402a23ce3d9d697e35cd5d9e2e25028e2d2a4e7e1db0a1ce1ab3b5ce1a61f3ee0ec539ce02ea024e01c9ac7dfcc4edcdfa6d682de8292f4de6cf44bde635fcdde4dcd44dda7b50cdd8dea65dd8c6fafdd12088cdcc38cc9dc1e7956dbef145fdb8828b0db26c5cddb126aabdae8fa02
  | 7, 9 => 0xfff9a920ff79cee1fe8fa683fe4ead68fd5d2f32fd3d5f87fce2295cfc868856fc792c06fc5b1017fc5978d2fba02968fb9b0fd5fb7b65c8faa06856fa009b7ef9ff19d6f9c1622cf9bc3bd3f9b12052f94dc031f8a1eedff8718d19f822de5cf7ec2881f7aedcd5f78595cbf77e567bf7470b40
  | 8, 0 => 0x194af0fa188bc8eb17beeb92168f19c115ecdf7b15d17287158378621526407d1472a59a13d5d67113741cbf133beb4813172ba712afea6011f56dd810fb98ac107bd7e20fe2df3e0fc3b1df0f597a970f3fa5900f0eb80d0f011b9a0dcb36fc0cd5cba30c8c6ab90c773f860c6a0e1c0c5d09e50c0d30c80bfe0a830b0609310ab35a530a944c7d0a7b81a90a39349c09d68ccf09b19a350958a75709362f25090539cd08f35af208acfdab0833f08107db97c807c4f17b0706b2c406eb5efe069910f8068a022605dedabf053879fc04782a160428183103b7b653039fa6b50335e21d0286ed47022591170151f42a011ae94c00e34df10028e6e600274461
  | 8, 1 => 0x3c5a87423a5d6d8d39b9f00639b58883394fb8b438e1339038b59803386f3fd63828b640378e462f375cae6736b8da2f36703f8936650291360b263135758c3a3517af4534fa3e953415ef49337f06c13281b02f3242a89b30f8a7682ee480802ed6cecf2e4d59812dc2dfc42dbc729b2d85324f2d0125432c70379f2c54b4db2c1b908a2a709c1529c1469029488055292cd5a028c111d3281f543527b71d742795f4ba2603f20d254a64ef24ebbc0224792cd824582c8423d66c012337f35b22a83ace22081eaf210bef7d20d53b2f209f6777207f5531207588741e6c691a1e1533201d12c60c1cca14431c4f9d401b23c1681a69146e19cec22119adf713
  | 8, 2 => 0x58d3deb9586cdc5d5843cc145709eed657071c38566fec9355ca6f1f55c416e9554b873754faa4b6547a381d53a138d552f4ce4052c743405259d3f65146eedb4fd860234f67b15a4f47666b4f23b3f54db846f84d654bd94d1f0d0a4ceeee9e4c976bcf4c197ce34beff0934b7de22049f6a9c149c077444982a83a490f85aa48c49ed04824f9f1479eb2bf4732c7a146f7d7e646710d20462e36a1460f732745f21165455186bb454ab35b44fac76444bce07c43007ac44273a13c4231548841f729fd41a5e610416b83fa4127055141082a1640bb7374404f1c0b404bf1993f236fb03ef803273edd560d3e95daab3d6e44253d5b38783d4653de3d421e44
  | 8, 3 => 0x749a9120744b2fc67433b9e773f5bfea7238ba20723112c2716e180b7124643070c409cc709f29e0701cc08b6ff842d26fe334a96fdfd4706fc605806e9f6f316ddf9bf86dd143dd6d7021b16ce1db266c3d4dd16bdfc9916ba28d866aad1ab56990f250696c7d4d6905f1de6845dcd767fd978d670c27f9668492776633c4bb65cf86ba658d4dec6589e6d0653f8376650d0185642c250c63e0daa3637cf86f63794d07632cf898630cd1b062e4a8246256236e61aab76f61437d3a611f4c9560e283725fe8db155faa0f485f09e6af5f0070025e76f40d5e0bf0d65d2251fb5cd9d4965ccd19515c84385a5c09abb45b104e755abc8ed05a07587a58d9d417
  | 8, 4 => 0x8ad60a1f8abc432d8a31c075891d8b7387d44ae6878bfb77873abcfc86ca8c49866762fa863e8dca8635074885096e75848e7339847d64f584515c628335bccb82b4986e8245fc6c81c436db811449ba80f8674380a4cea9808328c38080963d805cdfa1800163fe7fd0a08c7f4e6f717f3218677ee8f9c37eb1fcf27e66cd0b7e439ce07e1a41d17df89e587dbe67387cd1c3137c5b23ec7c5139427bf5a68f7b4f81ea7b34b1e67b0689127b0410d47ae5581c7a7d51517a73dcc57a00961c79e4cdcf796de2c778bbf1df789c2ad6781bbe887761408c7703944876f5200b769239d8767fbeac7610422375ae762f7583527675091c447506df3b75001a6b
  | 8, 5 => 0xad2b887facade3f4ac88f15aac0707d9ac03c689aa8f5ebaa9dcb0daa90c755aa8a06769a87d0737a854886da8249728a81a4110a7d86a90a7d6ccb2a7b45779a7451c10a729c84aa6cdad9ba6c36e48a6132c8fa4b1058ea2dc573ea2801d8da1b8c0b1a12276089fdffdca9f665d639e87d3649e6b37349e57715f9e2ebeaa9d99e6009d7dd3be9d74f3089d5b548d9d4346a79c5f7a039af4a6149abe4f1999e605dd9953801d980b9786971576b396d0746a95ccbce595a5e40294ba15be948b205493ed392e92e0a5cc92b76c1d925af4c5924c0e44923e8a8f90bdf752904481bd8e6174548dbb17a38d6196138c564a1f8bfe1f158bd5dd3d8b313f37
  | 8, 6 => 0xccaea0ebcbf8a2e1cb644391cb4cccc0cacc134fcaa8a944ca61dc07c8df9adec88e04d1c8200e9bc8056c20c7b2b977c7a1eb60c74fc98cc65c11b6c5b466f5c5abd77cc5abd254c57106b6c550af1cc4fea445c401c7bcc397ce49c33e8f23c31a71ffc2838668c1c961a3c1a17268c15eef32c01f313fbf932072bf258e37bf203be4bf043721bda4d002bd930d4dbd919daabd29a123bceb6dddbcb08eaabca76cc7bc2f8825baf6b536ba7e2584b94a71c2b8acea46b7f3667ab6e81122b64c94f2b4ca53c9b4b78cccb3a73663b36f1e86b2eae545b1c03c6db1969067b1835a13b0ba412eafe6373aaf29480eaed3962eadeac070ade48d5aadbaaf93
  | 8, 7 => 0xe6004226e5e6e061e5b9d19ce5b3348ae59bb07ae4fa4eb6e4f1973be45009ede2b31bb3e2699555e1f7d916e1daa23be11b01c6e052c65fdfdc66f4df752a01df333469ded08536de2301cddcdb46dbdc73032bdb9cc1d4db22e5a3da3bba91d9ce1a0cd98aad38d980a4dad965f631d962ace9d92f797bd8a178c2d8a058a1d7a8729ed76b586dd744e4e4d714b7dfd70629ebd6d9413cd64c5e49d56e1b5dd382f9b6d33ae6d7d303e22ad2ef6187d2ef3c3dd2cc32a8d2239776d2093797d1d1994cd1866965d136118ed0c5d5bfd0a58c92cfa4cb5dcf2bfc21cee4c0d7ce077de0cdfdc547cd9824e8cd2c68a3cd221a8ccd087d4bccf611f9ccc2315b
  | 8, 8 => 0xffdc5800ff4ee851ff27f417ff26a433fe4a5a22fdcbb131fdae81a5fc481500fbb7c077fb8c9ad2fb7f6cb6fb7dff07fb692170fb443382fab63cc8fa8ae9a3fa15893bf8213c27f7e6f7f4f6d70d67f6b1a46cf649ea54f589f083f50052a3f4ea3e47f4d53b27f42190f3f3f7ad9df3b5d1abf3481209f2d80fa1f2d2750bf29d48ebf2806609f2721ab8f2355aabf1585dc2f110d2ecf0cb414af0ca0198f062e301ef56e089ef463ff4eef0d408ee7ae469edc22ff3ed4cb68ced407379ec4d3744ec49cb77eb9a0147eada512aea35130de9c11186e955a311e7ab06f8e7a23e5ee7484ecae682d354e646e807
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fcd087d4bc2f82f95b2f317faac905a35aa179779a71f529ca31aba409222e77085e9baae7b9511f56992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe83f2081f1343d60ba2eaf1240227957f719d9378515d5932113753dcd11f2fca40ebf39420c51f0e90542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x98155003000026055400c02805d60115401
  | 5, 0 => 0x26055400c000000155002000000084200802805d601154010021080454c040000155002000000094104800005d601153010026115104c04000025041200
  | 6, 0 => 0x5898104c04000000084100000008021080000002000e202000005520080800000000e1000042484200c04000004880203000001220080c010126041301000000e200808000000041100000001620080800002001220200000d920080800004548420100000c12008080098154413010003898104c04010526041301000000004840000000391520100000800488080000200162030000041454804000020055202000001a200808000003880203000008003880c0080048843010000080210800000006880202
  | 6, 1 => 0x3898104c04000000080100000001a2008080000054802020017580454c040000200122030000000200408000020016202000005520080c00002005520300000004004000000201152010026115104c04000020084200000008015480800002000a2030020084058c040000001001000005898104c0400002504120000000801548080000200c0202000008003880c000004880202000009410480000002000a2020000016200808000020012202000010d2008080084200163010000094104800000000000003
  | 6, 2 => 0x804248080000200162020047498104c0401052604130100000941048000000068802030000080038808000020055203000001520080c00001550020000000800488080000009152010000195200808008420016301000001a2008080098048413010000094104800010d260413010000080324808001e2604130100000800588080000404802020000055200808000003880202000001a20080c010526041301000009410480000802100e301000001a20080c0000200552020026055104c04000020012202
  | 6, 3 => 0x8000880c00000008010300000802108000016260413010000080058808009846441301000000040040000802100e3010000080154808000000041100000008035480800003208020200000162008080000200d5203000000020040800002000e20200000000284000016260413010000180454804000000006100000010120080c0080211153010000094104800000005880203000008005880c0084200163010026109104c0400000000210000000162008080000029152010000016200808000001915201
  | 6, 4 => 0x38802020020084434c0400002000e2020000119200808001e260413010000094104800000004880202
  | 7, 0 => 0x80058804000000000002000000020040c00000000a103000000e018804000000080102000000000000400000001210300000002004080000260412010000115058804000060115201000000020040800000000000000000d8254804000000000001000000a104804000010501201000000000000c00000000e102000000020040c00000008010200000942548040000028412010000000000008000000016102000000000000400000008010000000000000000000000161010000084008804000000012102
  | 7, 1 => 0x18105880400000000000100000c93208040000000801030000016104804000000080102000000000000800002100a201000001200880400000000e1020000000028400000000000001000001220080c0000000000000000000008400000020016202000000015440c000000000003000000e018804000003901201000000002840800000008010300000000184000000000000010000000008408000000000000000000a038804000026041201000000243480400002604120100000840388040000464d4201
  | 7, 2 => 0x800588040000000161020000098104804000000002103000000001840000000000a1020000000008408000000080102000000000000400000580e2010000084200800000000012102000000a4348040000350d52010000000038408000000080102000009800880400000640a201000000000000c000000000003000000000000000004340620100000000000080000260412010000084200804000026041201000009935080400000004110000000122108040000211012010000000000000000000084100
  | 7, 3 => 0x1205880400000000a102000000000840c0000000000030000000104400000000002103000000010440000000000a102000001202880400002108020100000840588040000000801030000000000004000000080100000000005840c0000000801020000000000004000000012100000000002840c0000260412010000000028400000000000001000000000000400004140e2010000059028804000004806201000000000000000000000e1020000000200408000000000003000000020040c000000000003
  | 7, 4 => 0x5840c0000001001000000000154408000021080201000000004840c000000080102000010900880400000008010300000000000000000068412010000000058408000021080201000000000000000000000e100000000003840800000590d2010000016104804000000055102000000000000c000021080201000000a008804000000041100000000020040800000000e10300000980188040000008062010000000000008000000055102000000015440c00002000a2030000019028804000021080200
  | 7, 5 => 0x2058804000000000004000008405880400000000e10200001150388040000000000010000000200408000000000004000000a01880400000000e100000000005840c00000001610300000000084080000000551030000000200408000000000001000000020040c00002604120100000842008000000000000010000000000000000000000003000000000840000000580e201000000005840800000481620100000002104000000000000010000115104804000000012102000000000000000000000e103
  | 7, 6 => 0x2840c000000080102000000002840000002000a2010000084200804000000000004000000020040c00000008010300000842008040000000000010000000048408000000002103000000000000800002000e20200000000184000000200062010000000000010000000000002000008445480400000000000200001090288040000164d42010000098104804000026041201000008015480c000000055103000000020040800000000000300000800388040000000000020000109018804000021080201
  | 7, 7 => 0x38408000061416201000000000840800000008010200000020588040000000801030000109058804000026041201000000000000800000000000100001051048040000000000000000000008408000000041100000000a058804000000000001000000020040c000000080102000001205880400000005510200000002004000000000801020000055104804000005806201000000004840c0000000000010000000048408000004880201000000e1048040000000000030000000000000000000016102
  | 7, 8 => 0xc00000000a1030000000000008000021080201000000010440000000000000300000002104000000000021030000012200808000020105201000000020040800000640a2010000000000004000000080102000000020040c000021080201000010d10480400000008010300000840388040000620d52010000000048400000020016201000000000000800000000e1000000000058404000000080102000000000000400000000a10200000000084000000000121000000098104804000000000001
  | 7, 9 => 0x9800880400002110d2010000019028804000000080100000000020040800000000e103000000015440800000000a1000000000038400000026041201000000000000800000000a10200000941048000000264d42010000000028408000000080102000000001840000000000e102000000a05880400000000000200000001544080000260412010000000000004000000000000000010d038804000000080102000000020040800001640a2010000016018804000004841201000000015440c00000000a102
  | 7, 10 => 0x4000016480201000000020040c00000080e201000000000000c00004144120100000000584080000000161030000080058804000004884201000000002840c0000000000020000000000008000000000000000000000000c00001640a201000000020040c000061109201000000003840c000000080102000000021040000000008010300000000000080000000000000000000048408000000000003000001935080400000000000300000d435480400000000e102000001203880400000000a102
  | 7, 11 => 0xe01880400004244120100000d82548040000000801030000002018804000000000002000001a10480400000008010200000000484080000000801020000000028408000025095201000000a104804000002802201000000015440c0000000161020000084008804000000000000000000020040800000001210000000000000100000008062010000080454804000000000002000000020040c000000000000000000005840400000005510200000000000080000000000030000084200804000063416201
  | 7, 12 => 0x161048040000019012010000002058804000000000002000000002840c0000260412010000084028804000000002102000008005880c000000000001000000a018804000000002102000000000000c000000000000000000000000400004240e2010000000454404000000000000000000004840c00004640a20100000002004080000000000030000000028408000000080102000000010440000000280e201000000020040c00002108020100000000484080000464d42010000000100410000000016103
  | 7, 13 => 0x1000000020040c00000580e2010000000210400000021080201000011935080400000000000200000981048040000000801000000000000008000000080102000000000000c00002504120000000024148040000164d42010000000008408000002816201000000000000c000002901201000000003840c000042484201000000003840c000000000002000000003840000002000e201000000020040c00000008010200000000000080000324c82010000080154808000000806201
  | 7, 14 => 0x98018804000002905201000000020040800000000a102000000a0588040000059012010000000200408000026041201000011910480400000000000000000804348040000260412010000094104800000002816201000000000840c0000000021000000000154408000000080102000008405880400000000000000000000000000000000000020000094104800000005806201000000000840c00000000a103000000000000800002604120100000000000080000000021030000000058408000000000003
  | 7, 15 => 0x9810480400000580e201000009410480000000640a201000000005840c0000000801030000084200804000000080102000000020040c0000620d5201000000000000c00000000e1030000180424804000000000003000000004840c00000000000200000001044000000000801030000012200804000000000002000000000000c00000081620100000842008040000260412010000000000008000000080102000000020040000002504120000000000000000000000000020000016104804000026041201
  | 7, 16 => 0x16018804000021080201000000002840000000590520100000001544080000000161020000084058804000000000001000009810480400001640a201000000003840800000005510300000000000000000000121020000000058408000000000003000000020040c0000000801030000000028408000000000003000000020040c0000000161020000191058804000000080102000000020040c000000055102000000000000c00000000e1020000002454804000000080102000000000000c000000006100
  | 7, 17 => 0x20040c00000000a103000008002880400002000e20300000002004080000000121020000000048400000000012103000000000000c000000016102000000a454804000020006201000000020040800000000a10300000002004080000064d42010000098104804000000000001000008420080000000000a10000000000000000000454062010000098104804000000080102000000000000800000000e103000000015440c000000080102000000a058804000000084100000000000000000000000a103
  | 7, 18 => 0x20000000200408000000002100000000020040c00000000000200001890588040000000551020000084200804000000012100000008002880800000000e100000005510480400000001610300000000000040000000121020000119038804000000000001000010920080400000008010200000000000000000048162010000059200804000000000000000000e1048040000260412010000002038804000000000004000000020040c000041441201
  | 8, 0 => 0x20000000038404000000002102000000000000400000000000000000002004040000000000000000000000000000000000003000000041440400000000000200000000000040000000000030000000000000000000080101000000003840c00000000a1030000000000004000000000003000000021040400000005510200000000000040000000000000000000000010000000000000000000000000c0000000411010000000048408000000000003000000000840000000000a101
  | 8, 1 => 0x28404000000095101000000003840400000000a1000000000058404000000015101000000000000c00000000000200000002004000000000000000000000058408000000084101000000020440400000000610000000000000080000000000000000000058404000000000000000000000000c000000080103000000000000800000000e10300000003044040000000000020000000304404000000080101000000005840c0000000411010000000214404000000000002000000004840800000000e100
  | 8, 2 => 0xc000000012103000000003840c0000000801010000000048404000000041101000000000000c000000000002000000000000c000000012100000000004840c000000000003000000000000000000010d101000000000000800000000000200000000000040000000d410100000003144040000000161010000000028408000000084101000000015440c000000000003000000015440c000000080101000000000000c00000001610300000000000040000000121010000000038404000000000004
  | 8, 3 => 0xc0000000000010000000200408000000000003000000000000000000000210100000000584040000000000030000000038404000000000002000000000000c0000000021020000000048404000000016102000000005840400000000000300000000084000000000411010000000038404000000000002000000020040c00000008410100000000000000000000021010000000200408000000000003000000000000800000000210100000000000080000000000020000000000004000000012100
  | 8, 4 => 0x801010000000018400000000000002000000020040c0000000000020000000320404000000015101000000000000c0000000000010000000028404000000000001000000000000c000000000001000000000840000000000000200000002004040000000000020000000018404000000000002000000000000c0000001091010000000038404000000000002000000000000800000000000300000001544080000000000010000000404404000000000001000000000000800000000a101
  | 8, 5 => 0x5840400000000210100000000384080000000021000000000000008000000000002000000000000c0000000c81010000000038404000000006100000000002840c0000000000030000000454404000000012101000000000000000000000e10300000004544040000000411010000000028404000000002101000000035440400000000000000000000284080000000000020000000038404000000041101000000000840400000000a10000000001044040000000551020000000008404000000084101
  | 8, 6 => 0x1044000000000021030000000028404000000000003000000005840400000008010100000000000040000000841010000000000004000000002103000000015440c0000000161020000000028404000000006101000000004840000000000e103000000000000c00000000a101000000000840400000010910100000000484040000000061010000000210404000000000002000000000000000000000a1000000000000008000000006101000000005840400000000e101000000020040c00000000a100
  | 8, 7 => 0x800000000000200000003044040000000000020000000154404000000006101000000000840800000000e100000000000000c000000000002000000000000c0000000121030000000000004000000000002000000021040400000001210000000004144040000000c9101000000002840000000000a101000000000000000000000210100000000384040000000c5101000000001840000000000a1030000000000000000000000002000000000000400000000a1030000000104404000000000000
  | 8, 8 => 0x154404000000000003000000000000c000000095101000000005840c0000000000020000000008408000000000000000000005840400000000e102000000000000c00000001510100000000000040000000000020000000000004000000109101000000021040000000001210100000000000000000000161020000000058404000000000000000000040440400000001210200000000000080000000000020000000028404000000016101000000000000c0000000941010000000000010000000000002
  | 8, 9 => 0x800000000210100000000584040000000c11010000000028408000000000002000000035040400000000000300000002144040000000c5101000000015440c0000000000010000000008404000000000003000000000000c000000012100000000043440400000000a101000000020040c0000001011010000000038408000000000002000000020040400000000a1010000000000000000000000003000000004840c000000000000000000005840c0000001011010000000000008000000006101
  | 8, 10 => 0x58408000000012101000000000000000000000e1010000000018404000000000002000000002840400000004110000000000484080000000000000000000058404000000006101000000000000c00000001610100000000000080000000000020000000104404000000000002000000000000800000000a1020000000454404000000000000000000000000c00000000210300000000584040000000000030000000000008000000000003000000000000c0000000000040000000058404000000000000
  | 8, 11 => 0xc0000000411010000000104400000000006101000000002840c00000000000000000000384040000000801020000000210404000000016102000000005840c0000000021030000000104400000000000003000000000000c00000000e1020000000048404000000080101000000015440800000000210100000000384000000000801020000000324404000000000002000000020040400000000a101000000003840400000000000100000001044040000000000010000000000004000000000003
  | 8, 12 => 0xc0000000000010000000000008000000055103000000020040000000000a10100000000384040000000411000000000000000000000084100000000032040400000000e10100000000184040000000000030000000354404000000016101000000000000c000000041101000000015440800000000000000000000384000000000d5101000000000000c0000000411010000000000000000000016101000000002840400000004110100000002104000000000941010000000204404000000055103
  | 8, 13 => 0x40000000000020000000200404000000002103000000000000c000000095101000000020040c000000084101000000004840400000000000200000000384000000000000020000000200408000000000000000000000000c0000000000030000000210404000000016101000000000000c000000041101000000000000800000000e10300000000000000000000841010000000008404000000000003000000005840c00000000e103000000000000000000000e101000000000000800000010d101
  | 8, 14 => 0x1544080000000551010000000414404000000000002000000000000c000000002101000000000000000000001210200000000584040000000000030000000324404000000000003000000005840400000000000200000000000080000001091010000000000008000000041101000000015440c0000000841000000000038404000000000001000000002840c00000000000000000004144040000000000000000000000000000000000003000000000000c000000006101000000000000c000000080103
  | 8, 15 => 0x8000000000002000000002840400000000a1010000000210404000000115101000000005840c000000002101000000004840c00000000e1020000000000008000000006101000000000000800000001210300000000000000000000000030000000424404000000012101000000000000000000000e10100000004144040000000121010000000028408000000094101000000000000c00000000000300000000284040000000841010000000000008000000012101000000000000c00000000a101
  | 8, 16 => 0xc00000000610100000004344040000000021030000000000008000000080100000000000000c000000000002000000000000000000000000300000000000040000000000020000000104404000000012101000000005840400000004110100000000000080000001151010000000038408000000000002000000020040400000000000000000002144040000000000020000000104404000000002101000000020440400000010d10100000003504040000000021020000000000008000000101101
  | 8, 17 => 0x20040000000000000200000000000040000000411010000000210404000000006101000000002840800000000610100000000384040000000121010000000058404000000080101000000000000c000000000003000000002840400000000000200000000000080000000000000000000048404000000006101000000002840c000000080101000000003840400000000000200000000384040000000000030000000200408000000000003
  | 9, 0 => 0x1000000000000800000000000000000000000040000000000020000000000000000000000003000000000000400000000000200000000000040000000000030000000000004000000000001000000000000c0000000000010000000000004000000000001000000000000c000000000001000000000000400000000000200000000000080000000000010000000000004000000000000000000000000c00000000000300000000000040000000000010000000000004000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_91 roots_91 7 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 4 => checkCutEntry dom_90 roots_90 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 50 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 116 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 116 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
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
private theorem z7_624 : ∀ i, 624 ≤ i → i < 634 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 624 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 634 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 z7_576) (range_split z7_592 (range_split z7_608 z7_624))))))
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
private theorem z8_416 : ∀ i, 416 ≤ i → i < 422 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 416 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 422 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 31 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 31 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938378479148363575203987456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 6]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [7, 13]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101143__k11_aux

theorem PEqualNP.Outside.V_meta_101143__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938378479148363575203987456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938378479148363575203987456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101143__k11_aux.upper, PEqualNP.Outside.V_meta_101143__k11_aux.lower⟩
