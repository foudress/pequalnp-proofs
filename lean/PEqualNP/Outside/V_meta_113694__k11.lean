import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113694__k11_aux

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

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xea00a000ea00a0000000000000000000ea00a000ea00a0000000000000000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffff0000aa000000cc00000000000000ffff0000aa000000cc00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffff0f0c0000000cc00000000000000fffff0f0c0000000cc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffff0f0ea00a000cc00000000000000fffff0f0ea00a000cc00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_95
def pairsG : List (Nat × Nat) := [(13, 77), (15, 79), (25, 89), (27, 91), (29, 93), (30, 94), (31, 95), (69, 77), (71, 79), (73, 77), (73, 89), (75, 79), (75, 91), (76, 77), (78, 79), (78, 94), (81, 89), (83, 91), (85, 93), (86, 94), (87, 95), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94)]
def r1sG : List Nat := [13, 15, 25, 27, 29, 30, 31, 69, 71, 73, 73, 75, 75, 76, 78, 78, 81, 83, 85, 86, 87, 88, 90, 90, 92, 92]
def r2sG : List Nat := [77, 79, 89, 91, 93, 94, 95, 77, 79, 77, 89, 79, 91, 77, 79, 94, 89, 91, 93, 94, 95, 89, 91, 94, 93, 94]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [86085545646413, 99279483850073]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1def408d
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00ffffffff0000000000000000ffff000000000000ffff0000f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaff00ff000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x2668d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0fe7fffffe03ff007cc7387ccdad96a05c7f7fe0fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fffffffffffffff947ce73afcedad96a5ddff7fffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(25, 89), (26, 58), (27, 59), (27, 91), (42, 58), (43, 59), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (56, 58), (56, 120), (57, 59), (57, 121), (73, 89), (75, 91), (80, 112), (81, 89), (81, 113), (82, 114), (83, 91), (83, 115), (88, 89), (88, 120), (90, 91), (90, 122), (96, 112), (97, 113), (98, 114), (99, 115), (104, 120), (105, 121), (106, 122), (107, 123)]
def r1sG : List Nat := [25, 26, 27, 27, 42, 43, 48, 49, 50, 50, 51, 51, 56, 56, 57, 57, 73, 75, 80, 81, 81, 82, 83, 83, 88, 88, 90, 90, 96, 97, 98, 99, 104, 105, 106, 107]
def r2sG : List Nat := [89, 58, 59, 91, 58, 59, 112, 113, 58, 114, 59, 115, 58, 120, 59, 121, 89, 91, 112, 89, 113, 114, 91, 115, 89, 120, 91, 122, 112, 113, 114, 115, 120, 121, 122, 123]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [91478967270000, 56192455503930, 91376288690265]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xff000fff000ffcffcff0f03f03fccce20f3eaa0dbccadfffff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffab4fff6ffffffffff0f4bf53fccce25f3eaa5dbccadfffffaac9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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

namespace S_126
def pairsG : List (Nat × Nat) := [(26, 58), (30, 62), (30, 94), (36, 100), (38, 102), (42, 58), (44, 108), (46, 62), (46, 110), (48, 112), (50, 58), (50, 114), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (68, 100), (70, 102), (76, 108), (78, 94), (78, 110), (80, 112), (82, 114), (84, 116), (86, 94), (86, 118), (88, 120), (90, 94), (90, 122), (92, 94), (92, 124), (96, 100), (96, 112), (98, 102), (98, 114), (104, 108), (104, 120), (106, 110), (106, 122)]
def r1sG : List Nat := [26, 30, 30, 36, 38, 42, 44, 46, 46, 48, 50, 50, 52, 54, 54, 56, 56, 60, 60, 68, 70, 76, 78, 78, 80, 82, 84, 86, 86, 88, 90, 90, 92, 92, 96, 96, 98, 98, 104, 104, 106, 106]
def r2sG : List Nat := [58, 62, 94, 100, 102, 58, 108, 62, 110, 112, 58, 114, 116, 62, 118, 58, 120, 62, 124, 100, 102, 108, 94, 110, 112, 114, 116, 94, 118, 120, 94, 122, 94, 124, 100, 112, 102, 114, 108, 120, 110, 122]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [116884756131940, 94687758804062, 116918914540656, 99292839699550, 101413277284964]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 8
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdff304f5b4fa291e86337dfe84fe1e3b521328573ed7dfc92c504aa7070f7c04
  | 6, 0 => 0xef1d8f74d37497c9c9dcc0d183f0f7ea77c76deb521328574900c2cb47cb63083134806914e06d24
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88000000880000008800000088000001414141414141414141414141414141400002aaa80002aaa80002aaa80002aaad5555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa0001100110011001100110011001100110002828282828282828282828282828282d5555555555555550000000000000000
  | 0, 1 => 0x2222222222222222222222222222222311100001111000011110000111100002a802a802a802a802a802a802a802a804444444444444444444444444444444422aa22aa22aa22aa22aa22aa22aa22aa000000015555555400000001555555540000000000000002aaaaaaaaaaaaaaad0505050505050500000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x436b05362a05943625432085436205436705462505432105
  | 6, 0, 0 => 0x4d6c50643d6f0643dc10643d62063d6ca060436205943d6c643dc08643d6e0643d6c06
  | 7, 0, 0 => 0x43d6c06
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
  | 0, 0 => 0x30000001c031cfe71deff003e007e3fc0007fff800ffc1ff81f00c0c001a7ff38c063887fffff80000
  | 0, 1 => 0x33c94be492000da006c07f0f839e079f30dad06db73fcfcfff96003fff80007000001ffffc031cf80000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x807210a929d575cfe71de55002e00563feb7bffffbaaffd1ffa9f01c8c2a5a7aa28c063887fffffd5b5c
  | 0, 1 => 0x33894b4492221da42eca7f0fa39e979f31dad2edb73f8dcf569600148400004000000a928d575cfc515c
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
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 0 = true)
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
def pairsG : List (Nat × Nat) := [(13, 77), (15, 79), (25, 89), (26, 58), (27, 59), (27, 91), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 100), (37, 101), (38, 102), (39, 103), (42, 58), (43, 59), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 120), (57, 59), (57, 121), (60, 62), (60, 124), (61, 63), (61, 125), (68, 100), (69, 77), (69, 101), (70, 102), (71, 79), (71, 103), (73, 77), (73, 89), (75, 79), (75, 91), (76, 77), (76, 108), (78, 79), (78, 94), (78, 110), (80, 112), (81, 89), (81, 113), (82, 114), (83, 91), (83, 115), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 89), (88, 120), (90, 91), (90, 94), (90, 122), (92, 93), (92, 94), (92, 124), (96, 100), (96, 112), (97, 101), (97, 113), (98, 102), (98, 114), (99, 103), (99, 115), (104, 108), (104, 120), (105, 109), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123)]
def r1sG : List Nat := [13, 15, 25, 26, 27, 27, 29, 30, 30, 31, 31, 36, 37, 38, 39, 42, 43, 44, 45, 46, 46, 47, 47, 48, 49, 50, 50, 51, 51, 52, 53, 54, 54, 55, 55, 56, 56, 57, 57, 60, 60, 61, 61, 68, 69, 69, 70, 71, 71, 73, 73, 75, 75, 76, 76, 78, 78, 78, 80, 81, 81, 82, 83, 83, 84, 85, 85, 86, 86, 87, 87, 88, 88, 90, 90, 90, 92, 92, 92, 96, 96, 97, 97, 98, 98, 99, 99, 104, 104, 105, 105, 106, 106, 107, 107]
def r2sG : List Nat := [77, 79, 89, 58, 59, 91, 93, 62, 94, 63, 95, 100, 101, 102, 103, 58, 59, 108, 109, 62, 110, 63, 111, 112, 113, 58, 114, 59, 115, 116, 117, 62, 118, 63, 119, 58, 120, 59, 121, 62, 124, 63, 125, 100, 77, 101, 102, 79, 103, 77, 89, 79, 91, 77, 108, 79, 94, 110, 112, 89, 113, 114, 91, 115, 116, 93, 117, 94, 118, 95, 119, 89, 120, 91, 94, 122, 93, 94, 124, 100, 112, 101, 113, 102, 114, 103, 115, 108, 120, 109, 121, 110, 122, 111, 123]
def mpG : Nat := 0x7fffffffffffffffffffffff
def pool6G : List Nat := [86085545646413, 93721007438448, 117884759729264, 60607748203578, 51811505300538, 115845374040909, 95791582179417, 99416922803545, 85895844543070, 99292856476766, 95791582176350, 93721006653028, 76060102113892, 99193734390842, 85959999442276, 117781681748569, 78267715239524, 116780953193840, 93686646913636]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 2
  | 5 => 25
  | 6 => 425
  | 7 => 2112
  | 8 => 1113
  | 9 => 56
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x636d26501cbb92a3
  | 5, 0 => 0xfccb845ef6445f5aeb994ddecd656130cabf063bb478303e9dfe45b68cfda132820bd41a8133202f723c43486e70e1006a2f8a725e99737a5caff55557d7fa5954a611c05259a9bc38ed9ad32cdbdce2237df6c51ee6c5430b8a6fae08d4d7f0038527fe
  | 6, 0 => 0x26b1db3025a929652554cb7b25313fa224d2b392232f8d6f222debe121b7d722213c20d7213764f7206e01051f8dc9211eb688061ca7590f1c4834851b0dbde1190401e317f6bf5a16acae381616782e15af0a031569e6ee14eae92314afcd8a149dbdfb149c33f01486977c1470597013d034a81392437d1348e38e124cd3d011ecef2f11cc76e70fd80c9c0f99948b0f973c120d40be1b0cb597e10c70d6520b39fd0f0aa64aaa09dd5c2c098f0ad008842f720850552b07cb560e0641cbc4061ee6bc060ea40704eb2c550453b61d0425aabe041cb52403eb20ac029792ed020811230207ef2c01e21a6a01c6b55201219ede011f1a86010185fd00bef651
  | 6, 1 => 0x4a219f0049c7fa9a490631db4827ced346f2ac16442f1a904365f7564320af3f423adf9041ddd3144119a78d406b17813fdc1ef93fcad2303faffef53dfea3b33d5c99593d4adaa13cc953333b82b2803b7c76223b5e89383ab1e579398f478239386ec43908a63c38ea579d37ea9a4a37dbcef537b555da37497a3f3701c3713614c13336050443358bcbd4343574fc342a783e33d66be33368e0b230bd45bc305f99e93017fb3d2fc46e5c2f71d9be2ed93d622e14d65c2db2f07e2d01a0e22c6866752c5aabf92b8db0902af90ffc2ae3a6f12a4aaae329923ba328c8976828b94bd328afdb8727dcde3c279cb6dc275e0c17270efaa7270d9af626ebbd4a
  | 6, 2 => 0x75e2df49757427f17521280874ebca757416b20b73036c7671fb1f467183a3306f6609b36f1c74b16e61eaf86e28b2bd6de139446d9857e86d4d492d6d484e216cff6d9a6c2b1daa6ad7cd486a22ec2768a6cca36807925567b553d067a0e497676bc1a266f8971d66c48bbf64d6f5566464366b6450a70f63bc55fa63b7d25963562bd46324eb3c62d8219e61a18665601e514f5fcafb845ed28d295ec0473e5e6c85cb5e4e5a3f5cb45a425ca5c0405bba091b5b62d6355a1d800959bfa2ea591270ca58964c90582a5edd5824769054414c9f535aabdf52079715514e6ec24e151d024dfd2a944da5e7e34d9787324c9379434c1573b74a8557254a722e71
  | 6, 3 => 0x9a6f30e69a584fad99cd5d7a99baf52299a1eade99855f43987b3c6597fd266c973eefdd96baebfb965048c5938c48599358e15692ed72f292ce81da91b4c06d915c244d91396382911e313c90faf03990952a708ef2907e8ec4ca5f8eb469d98e427e658d6c38678d133eef8cf978fa8cdb9e198bdb09aa8b6f5a7b8b24c0c48a8531b28a36234e89c7999089c3dcd5890e09fe881aec0987e3e4d687df844d865e9a3a865e3c6785e3a881858214c684ee62b4836f92b4836b2d9e80f48f6b8067e0377fc6f6717e7eda977de191a77d50f09b7c7a740f7c2d56747b687da87b5e8ff67ab7051679cd74b1789afcba789ab80a778bd4f676e0827276a51748
  | 6, 4 => 0xc358b69bc34a0c9cc1ed8917c1cca1cec18e893ec18e6182c131fa22c11ed75ac067cfb8c035b65dbfd86ed2bfc207d6bf70a5f0bf557c39bf3da5a3bf2e0c2ebdf8c20abd559667bd10509cbbab6229bb533072bb24717aba0d62a4b96108cfb798594bb63faacdb59a7deab56ba925b4c423b5b3444b07b2d016f4b2536edab1dbfb0db1c02771b0927f6bb088981cb04f315cadf4fb33acf1aac4ac7093ecac661f1eac5284bdabd9a06ea95bd4fba895137ea725475ea6f1829ba6b57597a692530ba65fb75ca623f830a5338722a4635603a4416bbaa33c3520a2e72c46a16a2909a03c5d07a038174b9f10b2649cfa0e329c731d839bac10fa9aabe5bb
  | 6, 5 => 0xe704dad0e639d85ee60e52f0e5723185e546c071e3157cc8e2bd823fe131d703e11d200ce0a272b6e05d2cebe041bab4dfeb046bdfc24460df4548b4deecb636dd4f0ffadd315dcedce73d50dc6d17ddd7cb3584d6dc1022d5e26988d5c8eb77d434528ed3f83582d3356cd7d32854d1d24490aad1ef4e40d19e90b2d12d4ba0d0cfee2cd07fd519d04b4050cfa1caaccf8ef8eccf8dd257cec49cddce28adb5cdc23d2acd71ec14cbdd043fcba93f99cb21e7e3cb1f9ddacaca242fcab14746ca7bb90bca132439c9bfff38c9aef955c9439cb4c85693b8c8281d50c69da9a5c5dab71bc5d69b55c5b90befc5380e8bc4d737dbc45b26c9c405e489c3869bd2
  | 6, 6 => 0xff64e739ff06c492feaaaf92fdb72b8dfd913e16fc49f838fac5a68afa9a7e07fa7295d6f9a1cc60f860e5faf7b33ccdf6091a5df5d78a13f566d4c9f51ee0b1f490ecd5f3def276f3bbc866f3284a41f25bb200f23e5ccbf21ebf0cf133acfdf0c0fac3f00b98c9ef63c25ceecdd997ee46e8e8ee31b70fedc4807eedb94a8feca62c8eeb733f74ea914ffeea35c3c7e98ea022e8dffbfae8c2ccabe770e490e74f12ac
  | 7, 0 => 0x7c812d807b3f6a5079798d6076ca8b50758499e072f7f9a06eb86ba06e6a5af06d8467d0693111506702c4b06477c68062a64c905f64e7405cb050505b5f86d05adbcb60593684105566afd0549c272052e909a052a474c0508f76c04d04f7504c9cdcd04c274a2047e33be044f8bc203bc41f303b4ae7b039d8bc8038ed979037b898703652a72032b7c5c03133342031330370308337902f6ee5302e3c52702dd727602d6b59702c735ee02af72fa02a8b1740285c8da0279389402608f560217f6ea01d9bbc601c8edaf01c0a2e701adefc0019d61e401844485014b17eb010903cc0104198300e3454100d1b71200bde8f600bd3370006f46740026efe0
  | 7, 1 => 0x118f859a11523d8b1145213711427efe11191dab1100ace410c2f5051090d493107ee1451055792e0fd5fcfa0fc21ad20f944e600f544ec70f3ec5f50e9ae28d0e8dba300e7fe8620e262e370e18e35e0e150fb00e02eb100d634f9d0cff68d80ca660d80c8d03de0c7697f70c52c6710c451f2e0c3a54940c22cb6f0beef12f0bda75390bb16cc90bab3c220b5dff560b4e86960b37ca880b2a34c60ae101ee0ac65b250ac3c2f00ac27edd0ab1d04f0a91929f0a8559900a606dbb0a44ae240a35e04f09c48322098f4acd09892a5e0935c21c08ff05a508b20ca80891d3ec087b71f0086cb65f085d631f085c46f508439c0e083dc174080ed28007dca6b8
  | 7, 2 => 0x19edad7f19d2b00a193f4ae41919e2161910df2a190ee44f190d62d6190c087619011df918c30b6f18b8204618b7cc6718b4cf591815c0da17f3691517e62cd317c643f817bf34b417b4472e179f56e0178e88c91784a5ec175808f0174f322d17498e5f17219a4d1706d02816e0664516d9da4616d5794f16ba2c2216a045db166030cc165ad6cc16577713161db57d1610978315e7beba15e1007b15c9631715670eae154096981536f5a0152fb4ee152e33751524509814e9bf2214a27132146ac20b1455064213f7d32513db80c413cca60e13b644a213a5768b137d159a13525e14134bd7691268faa012373fbc1217d218120d0f3e11ed677b119b4df5
  | 7, 3 => 0x20a24590208cfc252086e9f0207ba2a3205b4efb20525893202c29fd2014f6c61ff036351fd811c61f60509a1f3a81811ec9a6f71ec773911ebb6f221e89ccb61e78be8a1e6fda161e4bb9171e42d59d1e22fe391e1e5e521e164d8a1e15127d1dff544b1df8bd821dcbd4a91d821bb21d6f7c091d1043301cf51ab41ceb37d71cdae5cf1cd9d5571cd1546f1cbc460c1caf01861cadccc41c9de1971c9b82401c98c68b1c9097a41c8e841f1c8d0fad1c1b4f211c0f84c21bf5e1041bb5f8361baa94c31b8667f21b71347e1b6db82a1aefe2661ae869901acd78dd1abab8251aa030a61a8af6b41a82b8fc1a7a907b1a565cc81a4307a91a39ebfb19f69888
  | 7, 4 => 0x27dc8a7c27b71d74279ef905278b7ca5277ca5ed276c2f192763609f2757fe68274327e327240e7a27081a18270231cb268b5817267858ab26668a43265d76572616ccf42604191425fbf88525c8bcd825ba81a2259602d125771f2b2543d5b8251ff9a024ebe08224dbb8c024d2d63e24b64aa324a7126b249ed592248f15d724115f1d23daaaca23d66c0123a2aace237cdf75237c27332378220f234cbabb231f07da231151c22303c0fb22ee679722e906b422cbbd57227764612271615e22508b89224177ba2238671a21e8668921d7fe3c21c1a0cc216f51192141864720ec656720d7c66920d44a1520bfad6f20b904b820ae554020a5f12120a3fdbf
  | 7, 5 => 0x2f323f7e2f30353c2f01fb1e2efc0c8a2eeb9d9e2ed47f692ec3067e2ea2529b2e6d20802e36f3962e31ebd12e2d98992e1b1a982dd1e7c02dc2dfc42d920e5c2d8fa4172d4b4a562d4a41062d3c4e342cc663a72c9b14692c76e7bc2c6000622c5edd722c46766c2beec9102bbc8b712ba14e5f2b92157d2b895bc02b57f9062b4d2cc72aeb6d2b2ae9ebb22ae907422adb17f52acd8b622abb391d2aafe87f2a6230c02a5c92ff2a23f4e02a01efe629ffda8d29e3487529d8b8d129c92c4f293cc1c1293a71f92931c029291bb89a28fb3b4428e7344628b34ca628a985ec28a5e6ce2899f5ac28727a44285c4dd92831dca62829122c28025eef27fd4f11
  | 7, 6 => 0x367e3a473652973f364a8554363581d9361e670235d2ac593580e82b3506e00b34fe19b334cbfdb334c1eb7a34b1ebf234a6bbf3347ab70e3449c6413416267d341521d8340361eb33b233f733a2557d339b81943352c396334bd9f5331534613312508032bdc41632b0d2f132958d94328181fc327dfa05327d376f3269850132607e9c325632be3233e70f32226dfb31fa49f931e7888831cb1f3231b1172131a30c97318be44e3151dea33144371030fe9cc530fdb59830e893b330cc821c30c1874830bb446530b1fb2c307f41a03065364c305d900f30166e86300855542ff316df2fce003c2fca71a22fc5c9d62f9746aa2f622c852f4f3ae72f360500
  | 7, 7 => 0x3ed3e4373ec585cf3ea6761b3ea0d5ee3e43a00d3e4151ca3e0109173df1af803dc8c2183db910c83daeaf7e3d8a41553d6d90453d6725923d459d153d3fa6333cef233b3cabcc2d3c97c1f93c763adf3c7613233c58ab683c26095c3c1464d73c01a6cb3bdd40a63bbfd1513ba5b52b3b8dcaae3b801cbc3b56b80b3b41eb9b3af7f12a3ae3a8ad3ac8ab9f3a7ddcbe3a7aec1c3a5a8dcf3a15bdcf3a12801f3a04e49639ab11f439a480be396d524c3969f3d6395d73d23927368d3918c5e23878e26b386169bc382d9bbf38229624380da3c337ffac0337e6fc0437970a7e378487de3783701d3734ec33370cfcf836ee023836c2c61036ae2358367e9fd2
  | 7, 8 => 0x485b9b8f485aadf0484b38dc48471d16483e998a482c689d47f4ffc147bfe513479248a7478b049c47839bf64776b23b47690df2472c79c2471f10cd46f2ac1646ec3db9468e74ce467018b64634331746168c2a46000fd24598f8e74594ea5f45901eb44552fee7453e4e0444f1f74244f1bd3d44db246f446036eb445e0ad8444e344d4434ab2043d6d2d543c02be1438d9ffd4371731e436df6ca434e2aa4428bfec1421ddd7141e127b14192373f41551bd74128b8584108e50440b80b07409b8bc24080d43740777f62406ff8b6406732c940615e6b402e194f4019330d3ff50f153fe648123fa462ac3f8ec7693f84e48c3f61959f3f0ca2f23f002887
  | 7, 9 => 0x5127d968510ba27b510786b550dcb163508cb812505c8c79502950cc4fd24aa64fce385c4f9ad1f84f794c924f2f8ef04f084cb34edfaee24ea8df604e350ad14e13807c4e04f6154deb8f024deb255e4daf738d4d9e9b624d9b1f0e4d974eeb4d7ce0cc4d745a754d5c95d24d5727714d1e74774d005ddb4cfd8d2e4cdeec904cd1460b4cd089404cbf4ce24cafc42b4c83a5fa4c37c6724c0247bc4be803844be2eb4c4bda97b44bd606374b96cca04b582f4a4b526d134b4d97c54b4cf95b4b467cb24af7ca634aa191504a77870c4a50ca294a38a5ba49dd75b749b20cd049a2a269498c6bec496638ed494dc8ea493c1125491384b748e36a4a48a6f855
  | 7, 10 => 0x594ce299593190ac5913de8958b6388d586b5a9a5821f3d6581ea6435810bbf357ccd25a57bbc0105756bf365738a9f5572a366257105f8757070c4f56f8a74456e49f1156bd3f8856b5173b56b3e7e056b3893556a325ad56a319c956832d6156522feb564e7ebe563cbfc755e5f96d55de241e55d5cee355be50ef556ef3b3555b6abc554a7fa655440f995504e78254ff352254ff0d6654f0ea9854c5c3a1549851f05465cdfe5463fdb55462dc165442c47554323c225410e65d53fe502253d021ab53b74a9a53877f18536a91e25347aaef52f73cc452e892b352bede4352ab4345529eb812529265b7525990e151bceae651b27c0b51a7b9e0517d8ba0
  | 7, 11 => 0x5ea479365e7a70745e77ec1a5e3f459e5e21f32a5e087dba5e0501665dfd2e695ddd22a35ddd122b5dd98a345dbf7c615d9225145d8b50955d8657255d85382e5d378f395d303a415d2467545d2251fb5d2039a05ca815a85c8581a55c7a160f5c6f7e7f5c6f06355c5f392f5c5e381e5c539b3d5c4423e25c2afb815c09abb45c03a08b5bf9ce315bf0fa2a5bc1c96e5bb8ca865bb272975ba8fc525b4f15a35b2f385c5b2601d15b128f205ae63bb05ad2b60c5abff3265ab5f5015aa9b1995a9eb6445a9addfb5a82492a5a6ac51a5a659f515a5679105a3f1ea55a25d2055a1bef285a04736659fde2ca59b96e7759b0721d59a76ea159775ad45973576b
  | 7, 12 => 0x66b815de669d7bca667c5d7c663dce85661cab186602c52a66028f3c65f834e665e403f765a3f96a6566451d653b971b64e7d4c564e4a61b64cfb056648282e66452ba5e64131d2e6401096263e67dd5639973c2636865346349f909630a18df6309a56b62f2ad8e62ece91062d1bbfe62c37339628ff35b627dd0fd6279d8166252acaa6236c44d62369c91620cfb8261c4ca09616d90ec615284dd611354e8610723526105ed1760fcf78960f9d6d760ad96c660927ba86062c174606293f3603d677f6039df88601d7ba960171ebd601628c4600c5bfc5feaad155fe8db155fd8ab745fd6473d5fbf91bb5f77a7ea5f722f0b5f57bf115ef28c9d5ea90564
  | 7, 13 => 0x6e6463096e295eb96dff6f096dee6d9f6de910696de78ef06da50fba6d25bd346cf2dada6cf2899a6cc2c48c6ca2f2a26c90cb956c8448876c7766d76c3955c36c2b1daa6c0ef7276bfb4b7e6bd7c96d6bb3172d6b7f01cc6b72a6146b5e07266b47c2456b40a50a6b35485d6b34f9f16b2975c86b12ba756af45aa56af397156adc34cb6ad7cd486acca3e36ac05b686a7ae5b86a7750716a5d6d8d69d17f0b69b626206989a0f669837526694cec2168fdd11e68e6710468e44eaa68c9207468a799566884795d687ffb5a68631a7e6861b2b6681828b06810395f67e462e867dfa940678286006770f19467479495671245e866fc8cd366e9484066e391a5
  | 7, 14 => 0x75e5f45875d861e675ae762f75a999bc759330d27567283f7566af277553ffb375517b82754e146e754b7675754a76b37516bf6674bbd4ba74ae44da7498330c746f70fc746f14e6746eb095744c28c0744b2fc67415c86473a42ebe73a2ad4573631c917332ee947321822a73196ec27318b35072bce2ca72b66a12728ec54f7219f05b71f9328571ee1d6671c4e78171b9222871b5487e71afdf0e7199e6aa718fe5f4716ac3be713c407e70abd6ca709007b3708f8134708c04e0706079157047e444703d20ac7025bfe46fea429c6fe36aab6fe18a426fc74e8e6fbcbc376fb99b076fb0790f6f787f7d6f0d31046ee49ddb6ea37a076e93a4626e6c0d69
  | 7, 15 => 0x7c64985d7c6316e47c4a36d27c35fc257c09507f7c049b887bd4fcb57bcf65ff7bc7bc8f7b92d5907b7562417b6994847b6057077b4e4f277b4e07a07b35e3317b303ff87b2246947b205a2c7b0f8c157ada59fa7ab75ba97aa4048c7a9af9cf7a94adbc7a7180d97a33cbf279f6d08479f31e1879a807f879945916797f781b796f10ab795538f879473eb679332b7c7929a61479241d7178cfeaa478c5d11c78af36c178a16cad78975718787a04a6786ac26e785591a8783dceec77f5cd547791900277808246776d562d775bb9297756b3d07713c9a176f2570576cf6a3a76a42ad4769aab2776981fb5768628ac7654765276497d337603029975e9fdec
  | 7, 16 => 0x840eb8c68406884283e2b03383d8973a83bdb7d783b5fb2483b3d10983af9dc383abaf3983a1def08395fa128391d15a836a57f883134f6282f8a7a782afd579829bc4ac8285c691828287ca82688dbc8266625e82649a20818574418168d1ec8159c9f08141899c8135f7ea81141d2980b06233809a223980980f6f8096d1e380761e00804fcc118040ebe58031dae5801ee4e37fbbfeb07f9eb9e17f9565377f6653577f570ff07f34ac6f7f16c98d7f0d5c5f7f0181c57ef8e5e47eeebb767ee2ae6c7ec36c387ebd748f7ea358697e1cc0b37e0913087d58310d7d475ee27d2177ed7d1f84c27d0d2faf7d0305217cff4c067cfac94a7caee35a7c8e6622
  | 7, 17 => 0x8ac96ee18aa9e6148a891d648a7e0f9d8a4cadd08a36db318a344baf8a0e8f9289fc154189f3052f89d827e989c1a697898c180c896d434e895177728949df0989260e2888f0527d88eb1ddf88dc4f8288db1f0e88bb8eed8850a225884a06e7883da61f883a1e28880cee8687ef607b87de59af87b4eac2877ae398876543ae875bae16872c744a86e9adc286d4761386a4b7d68698f625868b433b868ac88b86721e108647bd1d85caad4c85ad787d859b0587858695c5857a9b80856969d5856331c08550838c8509b70c84e61be584a2a9738496e31e848f9194847892e4845e76be84554d6184518e928447b5258429fe2384219e82841b59318411c8bc
  | 7, 18 => 0x9113a2ba90fe0fbe90fb7e4b90faa97290f0952e90cb445290a7af9c9066cae3901edd42901c17b58fae4a8d8f9cdb348f7a01798f4c2bd98f4736618f212ce38f203fe48f1981a38f066a1c8eef412e8ed7b53c8ebddac68eb62a0d8e8f31768e8552348e756af48e6aeefe8e51afca8e4e612b8e441ff08e26bfae8e2235c08e1d882c8e112fb38e0bc07a8de4625f8dc931fe8dc0fb368db185918d581d288d4c72af8d44168d8d3ef1a38d38fc838d32f1478d2a907c8d1a424e8d126c0d8cd964bb8cc4c84d8cafb00e8c8f94688c5bedf68c4661908c3351a28c0fcc978c0003358befe1b18bee0bd78bd8affb8bd3b9018bbf66068ba885288b41456d
  | 7, 19 => 0x999572f6998ff080998905879964da9a995eda82993a630598f6efde98f6b6c898f0df7498dcbe0e98cd057098b731ef9886f9ef984822e4981f8bc497b87b5b979656a2977531cc97248a2996ec295d96e4dc7b96cc2a1996908a20967128a0966c1a70966ae86f965daa899631d63d95d7360a957fab2195738f3a954ffe07954e69d1950e478c9506cb2f94bff63094b8725694b4569094b35c5a9464037593ff3e4593da54a193b4f316937bc7e49347b7de933652cc9334d6a19329b4689303171f92ed72f292cbdb9a928371ed9274984b926ace639267466c92581d029254013c920fd1ec920e9fe191d10b01919a97cf91945fd99172b724913f8f67
  | 7, 20 => 0xa2da989aa2d4b0bba2d128c4a2c6791ca28f9fb3a2754b28a1d567b1a1d49452a1c4a359a1af4b50a17419bfa147638ea13bc272a0dff563a0d8e4b1a0c97d86a01da0619fe74f3f9fdc26a59fd19a899f9ed0dc9f73db939f7181e09f28fb8b9f22ad409f017de09f0120089ef5ef599ef5815a9ef135449edd66de9ecfa8da9e6d2d9b9e6b8d929e0b91d79e0341399dede79d9dec55739dbfc3e49dbd96649d94ea5e9d6834e89d5e80fc9d56dcac9d1992669d1299bd9ca0039b9bab27c59b92527f9b8fb2109b0e5f319b0d9c679ab5ef7f9a9081629a8db0ae9a5d01ff9a552cae9a53094c9a1ae87b9a1a2efb99ffa31e99d39a8b99a96ef699a7df6a
  | 7, 21 => 0xaba21d90ab951a5aab915a7fab8d39dcab74cbc3ab40e85fab392a54ab2b35feab0391bcaafa63baaaf7b587aae116caaa9420a4aa5056b2aa1d5a1caa0b4670a9f54c86a9e134e3a9cc75e1a9c9db72a9c19100a975b853a964a337a9430d46a92d2baba92d13a9a8dc3fafa872fa8ea84c7657a8472532a830697da7a2c918a75ba966a7501816a711bd3ba6f4aca9a6eefa16a6c3aad8a6a8f0bfa699e0a7a6971700a67bea5ba66ecf14a6292400a626a7f1a5feb2c4a5ecd2b1a5a23351a56f79faa5151a39a4d55030a4cde5cda49e2640a46037bda450281ba447573fa401d783a3cfa49fa3c6529da39daa41a378b4b9a3307e98a3120dc9a30fcab5
  | 7, 22 => 0xb4098ec8b3f28450b3ea3733b3e0c6e7b3a34628b398956eb350a29bb3415c51b32dd002b2df2d80b2cda23cb2cbb00fb2b73e45b2b0923cb2ab3aa7b28eac9cb2115aa0b20a6775b1e2c690b1b2d846b1a56d88b17be717b151df95b14e0abcb11c225ab0eb5c7fb0b93c27b0728432b044a1abb01f7f16aff6235bafdf39f1afc067caafa095e0af9c5338af7c2f46af750a15af5c0aa0af24759caef18a41ae74d7b7ae725cb0ae42d19aae322b3fae1cc239ae0157b3adfccce3adf88a58adc0bf04ada54cd5ad5da6dcad5428b2ace65a85acc838f7acbd1471ac9d4b7eac82173dac5d5acfac5bd2c7ac523555ac2ccb35ac16f3faac013418abc4f88b
  | 7, 23 => 0xbbda4691bbc3745abb89f185bb77a7e4bb3418a8bb1884c3bb144307bb0557aabace1b3bbaa2c51eba7e2584ba286b0cba1b9cc9ba0ede81ba0d184dba0ae387b99e9bd5b966b376b94cd0e8b9375b9fb8cb82f2b89a4bd5b85cbcd7b84bc6d0b84b57f0b846c6edb8328c42b7f81430b7eddc70b7ae08a2b7abe818b7a1f54db78e6097b777c4cfb754e947b739b4d9b710088cb6d0dfbbb64e9fcbb629fb5cb6223002b6149251b5e996d6b5cf45d4b5c738d6b5c72fceb5a4d64fb58c3376b57b861fb564c3ebb55bb435b5582c3eb54488cab5371cfab530286ab51d1ea2b5179399b4ec0e2bb4b13997b4acccbbb496c0a5b47ea17ab44b4698b41b8889
  | 7, 24 => 0xc490a242c47e3942c4449004c3ede37cc3e25d53c3931b8dc3418c63c33e8f23c3246cf4c2f8ab36c2cd0c77c295c503c24e5a2fc22a08b0c205001dc1ef4465c1e6d52bc1dcdf04c1d2ac37c1ae50e5c18604b2c17e92afc1609695c15ab574c138de42c132c639c11c134cc0f11e14c0c99b53c0b3447cc07bc80fc047c27ec035b65dc0116838bff94b15bfd91259bfb78c9abf7ad17dbf40bc43bf16cc31beb062d7be66af3bbe3befbebe1895fcbdd7fd38bdc78934bdb1acdebdb112e4bdab94d2bda6d551bd816734bd71a336bd67066dbd34167abcb8b0f6bcb49530bc8f5deebc8c5f21bc53f60abc346a2ebc21c0afbc003497bbe8989fbbe2090b
  | 7, 25 => 0xccfe52ceccbd058bccb0237dcc88d239cc669e25cc6544b9cc4a92edcc496e56cc478247cc057ca9cbedf5bbcbc5e90bcbaf31f0cb82671bcb8040fecb37e1d1cb308965cb214f4fcb1f9ddacb1e4658cb176c72cb03894ccab28e00ca9d48a3ca5cb037ca3efc4ec9dbe0cfc9a361c5c9505111c945605bc909674cc8f9ad78c8c84686c8c2d0b5c8bc9a67c871f6cbc86f33eac861f688c8605c18c83be006c813aa97c7d6f5bac7c61fb2c77d6521c7560acdc7383d11c7185bc7c6f4f36dc6ebced0c6e5d93ac6e1bd74c6ac3bd8c68f7498c67ed741c639282cc627700cc5eadf37c5c6048cc5bbbe75c5afee9bc59b4121c56630fac506b13dc4d737db
  | 7, 26 => 0xd3c5372bd3bef083d39c51fed39c40ead3984e2ad3628d8ed2fe9e13d28a48fcd275bea4d24a3b68d240b5b8d2239776d2053240d202a09cd1f036bad1d9204fd1bdbd06d1b12bfdd1a91410d1833311d168923cd1534cfad1516c83d140e82ed12462ecd0f9b3c2d0edb2b5d0e5cc5ed0e5aa67d0dc7e4fd0af28cfd0aaf3fad0a2f2ecd06dac55d0563805d04e8caed045cd86d02833bad0100f4bcffcd5c1cfcce651cfb91ec9cf8088dccf765337cf5d67b2cf03fb04cf007eb0cefcf6b9ce9ae0cdce860bb7ce85770ace26e691ce143b7dcdd59e19cdd53e1bcdd1fc9ccdb5eb8acd886acdcd6bcaf0cd679067cd57d5f0cd3d5fe9cd2dcdf1cd203388
  | 7, 27 => 0xd9a59e3ad98405e5d969bdaed9541a87d9521e35d92f797bd92e15f4d9242fc8d8c49050d8c02ba6d8b3a6c1d888c4b4d860e58bd8540ed5d84c0d0fd818a4a0d7fe70a0d7eff94dd7c464a3d7c0e84fd7b888aed7b78622d7b762f6d7a28d68d79fc674d7835ce7d755e02bd74fbb92d74b9fccd739dc77d72631afd7244ef1d723b091d71006a7d70c6e5bd6d19409d6cee20ad682427ad66adc9dd66a4724d63f6ad4d633f60ad6324223d63069a2d6037abbd600ba5dd5fe0f03d5e7c505d5d34a53d5723b89d5411c2fd515bb5fd4fca1f7d4e71ac7d4cce216d4c61c2dd4a5e91dd46da0e1d43ee6d4d42dbc0fd42cda16d40d082cd3d7d611d3c8e790
  | 7, 28 => 0xe0e9f8b1e0dd078ce06c77bfe02fe6a6e02ea024e01c9ac7dff0c459dfe41a30dfdf8bdfdfdd4bbcdf7e4a35df6f9a27df565032df358e02df2ab0c3deea97d0ded807dddecb2c63de8b973fde5a3219de50faa1de471fb8de1a2cf5de0c226bde096a95ddf25f6fdde397fcdda7b50cdd99ddf7dd8c6fafdd749ccbdd746627dd455094dd2554b7dd1950dedd191330dd17d239dd0b76a4dcd3cf97dc9f5b07dc7f5a22dc77b289dc71d6f2dc48edbadc2f9540dc198727dc185a64dbef145fdbbbd8b2dbb49797dbb46fdbdb8b9fa6db8828b0db57c61adb2d59dedae8fa02da78f9f4da706628da222d67da17b84ada117184d9ec8cf9d9c529f5d9bea2ce
  | 7, 29 => 0xe7e1bd1ee7d97a98e7d186bee7cf96f2e7ab016fe7962871e776c717e772088ce74bdd42e744fa7de6d0fdd1e69c1567e693c195e685ffaae603d098e602ac70e5fdd998e5e99108e5d83bd8e5d3c32de5d309aae5abbc3ae5a54dede592816be574d706e552b63ce528c86ce4f43369e4d7559fe4951a20e48f85b7e48cc53ee485ba91e47c4251e44b8c35e43e99c8e42b306ce4205b86e3d9d697e3a2571ce38db4d9e37f4679e37b7936e36d6b55e36cade1e2f8324ee2dbfd61e2aa5bc4e2a5312be293de15e2446f84e23069f9e22c6feae2269ec9e2225662e1e899f6e1db0a1ce1a96f2de19c86b9e18d4dece13de105e13b2f97e11b01c6e0f8803f
  | 7, 30 => 0xefa53aebef1f004ceee2d643eecdd997eec41471eeb3e26fee9f484bee5c41c7ee587d50ee543b65ee46e8e8ee232b98ee0f2c2aee090cfeedb5ee6dedb54efbedb4ffc6edb1d2a7eda63b9ded8889f2ed8598dfed853575ed784389ed36b700ecc82698eca9b022ec8dda0aec1a5c24ebedfa60ebea2dceeb935a2deb7388ebeb693e5beb50b2f4eb4ed34ceb477ce2eb1ba777eb0c1bf8eafbe6e4eaf3ab7dead661aceab89a10eab87239eab46117ea9f905bea7269cbea4dbb54e9f35729e9ecc5f3e9d6bf0ce9d2a346e9c8c069e99d712be973ebefe96eb876e969a5c0e95de944e8eb90d0e8bdf12de8b96856e89db55be83f33b2e824142ae7e545a2
  | 7, 31 => 0xf78595cbf780c77cf771dbe4f766e720f7610cd8f72cb833f6be1b59f6ba9977f65f197bf64e45d9f61b22a4f5ef83e5f5ef30d3f590d538f54c801ef53ae9b1f5353541f51b9b1bf5100085f4f61812f4c4b163f4bd442bf4ba130ef49da2f7f494a606f48dc47df486e4a0f47c8197f47418e3f44badfaf3f424f1f3e928d1f3c522d2f3a93316f2d5091bf29d48ebf2840f3ff270447af264f621f25616d1f23ecf1cf23d4da3f1ee5b8bf19ff405f180fe26f14c2303f12a388cf116c312f0b490b9f0b3f493f0b138d6f0a4b23ff0a226bdf0980234f0806e1df06eead0f05a6807f040f900f008d9a9f007c874efe5ee33efd70c9eefd50b66efc020d8
  | 7, 32 => 0xff8e5b83ff68985bff3d0c90ff3a73d5ff3887e2feff169ffe8e9fb3fe6a0aaffe445f51fe3e28e3fe2f1eb1fe2600bafdb3b671fd9c6aa0fd701dd3fd3b8b21fce8a4d4fcb48e90fc792c06fc5b1017fc5978d2fc1a024efc098cb2fc09642efbc92630fb9fd784fb5e3d05fb48fb2efb44f4a7fb0291e7faa06856fa6d2ca9fa6b5027fa0eb0fffa06cc4ffa0434e2f9e8ef85f9deadd5f9ceb346f9c1622cf9bdfba6f9bce6f2f9a9375ef992519bf9573119f928661ef926833ff90c514cf8f912c3f8d54773f8c94348f8c43025f8bf6ecff8b68fc1f88171baf86ff6def8633169f8534844f7fd7f57f7bb82e7f7ba4c32f7aedcd5f7ae3510f7a652a3
  | 8, 0 => 0xf8b0a810f3fa5900ebf39420ebc67fb0dcb36fc0dadfa5a0d1f0d050ca67d530c96cc030c8c6ab90c5d09e50c51f0e90c3965cf0c0d30c80bfe0a830bec28f30bb540450b907baf0b0609310abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d10958a757091c8009089092cb0833f08107d6e69c074f616d072f7f9a0703f3cf06f8520306eb5efe068504fc05133d1404d9263804c06354048b09aa04782a16039fa6b5034fb32f0335e21d030b9f2e02c61e3b02b2e7c0029f3d03021425eb01dbcf0801701e9d0163536b012c9525011ae94c006724390028e6e600274461
  | 8, 1 => 0x1e1e5e521d6cc1251d29cf891d12c60c1cf51ab41ceb37d71cb620801bfa5e071b7a5e6c1b5611741afe2ed51acd78dd1ac0a6871ab270b81a8a871e1a69146e19cec22119adf71319532120194af0fa191da051190c087619056fde18f6971718d249fc17beeb92179e92531795e8971783eafc168f19c115ecdf7b15c9f8f41566e6f21526407d14e4c6381472a59a144d75e413e03d4013d5d67113b9b29913b0aa691398ef5013741cbf136e7e0313525e14133beb4813172ba71306919e12afea6012859ef0127e084312125046120d0f3e12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f7100673930ff72b020fd78a7a
  | 8, 2 => 0x2ae1f8ba2adb030f2a92cbe42a4383fa2a23fcd82a134ad92a03bd0c29cf964b29bd37e2299e18fb2993b03c29488055292cd5a028f77bf628e43b1e28d33cda28c93b4a28b34ca628775138286ba29d283e128927b71d74279ef9052770017727335ae826e82b0126516308264ef7d7263c19f42629e4ba2617efd52603f20d25cf8ed22592bbe8252c39f925050bbd24bbdf5924adcced24582c8423d66c0123d4433c23c8f7f12386ef39237cdf752337f35b22cbe4a522643afd224ab559224177ba21b113402192b39b21746136211ed87820d7c66920d53b2f20d44a15209f6777207f55312073dbac20413c611f598dcd1f233dd11e7a9e281e4a28f4
  | 8, 3 => 0x36b8da2f36703f8936650291360b263135d682b235c8138a357b3705351f4ba5351f28e73517af4534a6bbf3348ca959343d60ba3415ef49340a2dc333fa8a6f33c660013380ffa732d3b47832b0d2f1327bf0533271372f326090e23242a89b321af5983209bee431e4c1ee31caa44b31b1172131a90883316461b0315b8c383158e5f731579351313616a930f8a76830ef0df930be63352f407caf2efd20052efb36e42efa42272eeb9d9e2ee480802ed6cecf2ecb0af82e8161812e5ad0f42de250752dc2dfc42d8fa4172d85324f2d137bb42d0125432c76797b2c6412602c54b4db2c15bd4a2c07c3d52b7606152b6edaf12b61d0852b57d14a2b1fd485
  | 8, 4 => 0x431145a44273a13c426ce24242315488422334834210a9cf41f729fd41dca50e41bedf38416b83fa41579f7d4129e34b4127055140bb7374404bf1993fb6052e3f96d4a93f6bf1183f4c73e93f3c68383f236fb03f2081f13ed3e4373eb9d19d3ea9d6383e8e344a3e70b6583dc259163d6725923d4653de3d421e443cecc7523cd658e83c82caf53c47a3c83c1a0eb13bef7fd43b860e3b3b833cf43b6409d33b6203c23b20111c3ac240543ac0c3fa3ab903833a4adc8f39b9f0063969f3d63958a0f3394fb8b4392c4c5d3918c5e238e1339038b598033878e26b38066d9637db8c59379bce51378e462f37839df337599ab23758d8c13740a3f836c21e23
  | 8, 5 => 0x536d36bc53580fea52f4ce4052d9dbb352d7e4e852c743405288adbf5287781551e8ca4851b693ab5193eedc5148bef54fd860234fb656414f47666b4f402cf04f3dc68f4f23b3f54ef8d9b44ea4dd984d8b8bdc4d625a1e4d2c78994d1f0d0a4c976bcf4c197ce34beff0934bda97b44b7de2204b68370a4a3e124249d14abc4982a83a493fdda948c49ed048812873485d335648262bfc4824f9f147aa8650479eb2bf4747e7a84732c7a147311ff74729fcca4719203d46a00c7e467d24f346710d20465f8381462e36a1460f732745c7f05645c4a49d454ab35b451cc42c451c491b451304ac44cc331244a1f9124464ac9d443d19be4340ea8c4328eb01
  | 8, 6 => 0x61c4ca0961ba2ea661aab76f61705634615fcb7161437d3a6119ebcc610435b360de9ed75fe8db155fdbcaf95faa0f485f9c88fb5f42f66a5efb95e65ed814615ec4e5225e9179445e7a70745e76f40d5e6fdd7c5e46c38d5e10b92b5dfdfb1f5df314645d85382e5d5a6afc5d2251fb5d220a4f5cf92bd15ccd19515c99a7b05c84385a5c5f392f5c09abb45bc117205b75e7395b104e755b03cc9f5abc8ed05ab1743c5aa50f235a85d80d5a659f515a5db14f5a3189ca59ae2624595bcad858d9d41758afec955843cc1457fe302e57897d185759a0dd57273c375709eed657071c3856d70d6f56cab36256bc14ea555817c954faa4b65464510053af9a6d
  | 8, 7 => 0x6fefbffa6fed42076fc605806fbcfbd86efb5b9c6e9f6f316e6463096def1a866ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16ce1db266ccba2d86c7230226c6fb5386c3fb0cc6c2af9786c21c35c6be756ea6be59fe46bdfc9916ba28d866b6945db6ab65cf36aad1ab56a9ca6ba6a08f33d69a020e96990f250698745fb68cac95767e462e867c38335679d2e7c66a00faf66963696668492776633c4bb661c891c65c297b665a9e55465a3f96a65a071736589e6d0657e3cb165386bc5650d0185648b31c764551b28642c250c640b0b2163c0dad36388f31c637cf86f62ece91062e4a824629d57ab6256236e6252acaa623d59bb61ea5a3f61cbcfb8
  | 8, 8 => 0x7c5139427c35fc257be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0410d47a915ed17a7d51517a72d5957a5260d57a4a86af79eed83c79eac4a479e4cdcf796de2c7789c2ad6781bbe88781b5a2d77f911f877e7dc9d7780824677666fac7761408c775fe21d771805597703944876f5200b769239d876808453767fbeac7656ba3b7610422375ae762f75a33844757993917546e97a7506df3b75001a6b749a9120744b2fc67433b9e77432ac4a742490e174202eff73f5bfea73f2d57473d6544573c806ee739aba4d731551ac72f0848b723112c2716e180b712eded371246430709f29e0709007b370253891
  | 8, 9 => 0x8b313f378af104c38addefd28abc432d8a80765f8a59084f8a4cadd08a31c075897f98c8891d8b7389162207890870db88e0c85d887fc317887d9a7e8836d17687d44ae6878f7c00878bfb778754b390873abcfc873a7812869920c3867a87588679d8ee863e8dca85e9baae85618e7784a4eb09848e733984554d618429fe2383f51b858379858d8335bccb82af41db82912c538245fc6c81a96b4a81825f16815e91d781544ac58135f7ea80f8674380bf2f298096d1e3808328c380761e008059a2528040ebe57f4caa8d7ee8f9c37eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e22d36f7dbe67387d7af2fe7caee35a7cacc4a47c5cd0ed7c5b23ec
  | 8, 10 => 0x99e605dd99b0d3c2999d40fd99563c299953801d98a02c339856c76d980b978697a08bf0977531cc976cea5a973ed5bb973e1753971b78fa971576b396bfd52d96598bf09631d63d95f6170295b644f095a5e4029575775e94ba15be946db52f943c37c093ef512a93ed392e93b4f316936e5d7d92e0a5cc92b76c1d925f47ca924c0e4492271bc392251e76916cbbed913ca0a890f3b9b090bb5efa90a7af9c904481bd9016997d90063eec8f9c8d7d8f7e85b78f1371988ed83cbc8ebfc4d98e51afca8dbb17a38d8d8c8c8d3fc2168cf9d90f8cf5db518c39ef2c8c2c63ac8c11d1b58bfe1f158bf9ac1f8bf8ef468bd8affb8bd5dd3d8b44b64e8b411db1
  | 8, 11 => 0xa90c755aa8adeb37a8a06769a89c5e09a8836763a87d0737a7b45779a7325707a729c84aa6c36e48a69ea38aa641cd3da6132c8fa5bb94fba5979a20a54897d8a53e5d47a51d260fa4df6420a4c972f6a4bc5e18a4b1058ea493f4f9a3bc95ada390573ea34944c9a2dc573ea2bcd0bba2b5914ca2856c09a2801d8da250b03aa22ad984a1f93924a1227608a0cdf1f5a0580e3aa02f27bea01ea3699fdffdca9fb759849f7083209ea809f79e80c2f39e7fde839e57715f9ddc40279d99e6009d88b8ae9d7dd3be9d5b548d9d4346a79c8471599c702a6a9c35912b9c2db8489b2729919af4a6149ac5a49b9a6fb1559a24df759a1f04419a1ae87b99f35381
  | 8, 12 => 0xba193071b94a71c2b917cd8fb91526ddb8a6039ab88be143b87c35b6b7f3667ab77b7096b777c4cfb7304f88b6e81122b6b87180b6ad522db54ee1f2b4c678f3b398956eb36f1e86b359fd8cb3491b5db3415c51b3294770b2fefee4b2eae545b2de2e72b2b08fa7b29d1a79b21132e4b1b9b89cb1935d20b12b8a76b0e519a9b0ba412eb074c118afe6373aafb0dd90afb0ccd5af22ab5caed3962eae97cbcaae42d19aae320383adeac070adb40031ad59fbe6acfa78fdac857047ac6a2aeaac0707d9abd6dc81abd1ae2faba938e9aba72f48ab8d39dcab8343f3ab5143c1aaf8f363aaab0016aa913bfaaa83b7faaa2928b5aa179779a9dcb0daa9167427
  | 8, 13 => 0xc9723d2ac95ae30ec9544dabc93813c2c8f9ad78c8df9adec88e04d1c8200e9bc8056c20c7d6cdfec7b2b977c7a1eb60c78ef939c749d4ecc5abd77cc5abd254c57e8c6bc577fa23c57678aac56e85b2c541960cc4fea445c4c3a943c3edbbc0c397ce49c35c2706c33e8f23c31a71ffc267a10bc25b793ec24a4dcbc23db30dc2054b3fc1c7c6d9c1c2c016c18d666cc1666d39c1162fb5c0b1d38bc01f313fc007f3c7bf932072bf344d4bbe91cc00be9151c1be3cff8dbdadf2e6bdab94d2bda79e73bd919daabd29a123bd0b56b6bceb6dddbc61b383bc2f8825bbec2fc5bb73ec4ebb57e24fbb314856baf6b536bac7e909ba7e2584ba6412eaba5dd02c
  | 8, 14 => 0xda117184d980a4dad965f631d96314cbd9572f2ed92f797bd909a4cbd8bf007fd8a058a1d866e599d76b586dd7575791d74a8cf3d744e4e4d7244ef1d702bf77d64c5e49d6324223d6069045d5a17579d56e1b5dd54d50f2d513ef94d4f48d21d4e71ac7d4950c5cd46d5c29d4289873d4029aa7d3803890d3261dd9d303e22ad2ef3c3dd2e7ae7fd2cc32a8d2239776d2093797d18f0176d170931fd134612bd0c5d5bfd0a58c92d0198869cfe6e6c3cfe6bf07cf7e006acf2a06eacdd866edcd94c6eecd8669b3cd75390ecd3d5fe9cd1d64afcd087d4bccc3229fccb1442ecbf8a2e1cb9ed109cb56f0a8cb0bf4d2caada87dcaa8a944ca6f605dca247a61
  | 8, 15 => 0xeb6e52dfeb693e5beb5d2db6eada512aea5ac554e9f35729e9ece1f0e9c11186e9b0e5b2e98d012ee955a311e90c618ae8b74285e8083267e7b46f4be7ab016fe7a23e5ee7919837e7484ecae682d354e646e807e60659a2e5e6e061e5d309aae5b3348ae59bb07ae548998ee5439b84e4fa4eb6e4ee52bee48b24f7e43e99c8e3e7eb29e3db6be9e39c45fae2699555e1b418c1e17f6a1ee15a8946e11b01c6e0ad28e6e02ff8c6dffc3c88dff6d8e6dfdf8bdfdf7e4a35df632782df333469df3041e7deea97d0ded08536dec9a6b6de635fcdde1a2cf5ddcd7784dd836026dd2676c2dcdb46dbdcae7700db9cc1d4db9571fcdb22e5a3db1011a3da3bba91
  | 8, 16 => 0xfa15893bfa0434e2f9cf5244f9305a69f889789af7e6fda7f7705476f6ba45b7f65a6128f649ea54f61b22a4f60d202bf5fca222f5d284e5f5b7f4c5f589f083f54c801ef52ca743f50052a3f4ea3e47f4e5aef1f4c26ffbf4a87c20f43ab31cf42ebc7ef42190f3f3e99500f3481209f2d80fa1f2b86089f29d48ebf2806609f2355aabf2301733f1c13b9ff1b3c92ff16dda4df1551f9cf0fd7c3cf0fa02bdf0ca0198f0c94cbff09436cef02010b5efd70c9eefbf048eefa22a00ef8f5aa1ef83ac5cef56e089ef463ff4ee9ef714ee7ae469ee5c5056ee43f5cfedaebc5ded4cb68ced407379ed235708ec4d3744ec02065cebedfa60eb9a0147eb937f53
  | 8, 17 => 0xffdc5800ff59cf87ff4ee851ff42f187ff27f417fea82cddfe4a5a22fe2600bafe1aa226fe02d276fdf36a02fdcbb131fdae81a5fd7c02acfcfd74c7fc481500fbdf11d5fbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8cfad91c3efa8ae9a3fa3b72c5
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c9544dabc56e85b2c2f82f95be137c31b777c4cfb398956eac905a35aa83b7faaa179779a11191f490a7af9c904481bd867a875885e9baae7be7163e6aa615616992b6f763e0daa35e7a48b85c4f4d0e5c19f3644d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71acd78dd19d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccccccccccccccccccffffffffff00ff000000000000000000ffff0000ffff0000ffff0000ffff0000cc00cc00cc00cc00cc00cc0000000000ffff0000ffff0000ffff000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc00cc00cc00cc00cc00cc00cc00cc00ffffffffaa00aa000000000000000000
  | 0, 1 => 0xffffffffaa00aa00ffffffffaa00aa00ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000f0f0f0f0f0f0f0f00000000000000000ff00ff00ff00ff00ff00ff00ff00ff00cccccccccccccccccccccccc00000000ff00ff00ff00ff00ff00ff0000000000ffaaffaaaaaaaaaaff00ff0000000000
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffff0f0fafaf0f00000000000000000ffff0000eeee0000cccc0000cccc0000ffffffffaaaaaaaa0000000000000000ff00ff00aa00aa00ff00ff0000000000ffffffffaaaaaaaaffffffff00000000ffffffffffffffffffffffff00000000ffffffffaa00aa00ffffffff00000000
  | 0, 3 => 0xffffffffaa00aa00ff00ff0000000000ff00ff00ff00ff000000000000000000ffffffffaaaaaaaaffffffffaaaaaaaaffaaffaaaa00aa00ff00ff0000000000cc000000cc000000cc000000cc000000aa00aa00aa00aa00aa00aa00aa00aa00fffff0f0fffff0f00000000000000000cccc0000cccc0000cccc0000cccc0000
  | 0, 4 => 0xcc88cc88cc88cc88cc88cc88cc88cc88ffffffffff00ff00ffffffff00000000aa00aa00aa00aa00aa00aa0000000000ffffffff000000000000000000000000ffff0000ffff00000000000000000000cccc0000c0c00000cccc0000c0c00000eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaaff00ff00ee00ee00cc00cc00cc00cc00
  | 0, 5 => 0xcc33cc33cc33cc33cc33cc33cc33cc3355555555555555555555555555555555ffff000000000000ffff000000000000ffffffffffff00000000000000000000aaaaaaaaaaaaaaaa0000000000000000ffffffffaaaaaaaaff00ff00aa00aa00eecceeccaa00aa00eecceeccaa00aa00ff00ff00aa00aa00ff00ff00aa00aa00
  | 0, 6 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00fffff0f000000000fffff0f000000000ff000000ff000000ff000000ff0000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffff00000000ffffffffff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000ffffffff00000000ff00ff0000000000
  | 0, 7 => 0xaa88aa88aa00aa00aa88aa88aa00aa00ffffffffffffffffffff0000ffff0000ffffcc00ffffcc00ffffcc00ffffcc00cc00ff00cc00ff00cc00ff00cc00ff000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ff000000ff000000ffff0000ff000000ff000000ff000000f0f0f0f0f000f000f0f0f0f0f000f000
  | 0, 8 => 0xcccccccc88888888cccccccc88888888ffffffffeeeeeeee0000000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000ee00ee00ee00ee00ee00ee00ee00ee00ffffffff00000000cccccccc00000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaaaaaaa00aa00aaaaaaaa00000000ffff0000f0f00000ffff0000f0f00000
  | 0, 9 => 0xffffffffffffffff00000f0f00000f0fffffffffffffffffff00ff0000000000ff00ff0000000000aaaaaaaaaa00aa000000000000000000ffff0000ffaa0000ffff0000ffaa000033ff33ff33ff33ff33ff33ff33ff33ffffff0000aaaa0000ffff0000aaaa0000ffffffffffffaaaa0000000000000000
  | 0, 10 => 0xf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a000ff00ff00ff00ff00ff00ff00ff00ffffffffffffaaffaa0000000000000000ccccccccc0c0c0c0ccccccccc0c0c0c0ff00ff0000ff00ffff00ff0000ff00ff33333333333333333333333333333333ffffffff00000000ffff000000000000f0f0f0f0f0f0f0f0ffffffffffffffff
  | 0, 11 => 0xcc00ffffcc00ffffcc00ffffcc00ffff0f0f0f0f0f0f0f0fffffffffffffffffffffccccffffcccc0000000000000000cccccccccc00cc00cc00cc00cc00cc00aaaaaaaaaa00aa00aa00aa00aa00aa00cc00c000cc00c000cc00c000cc00c000aaaaaaaaaaaaaaaaaaaaaaaa00000000aa00aa00aa00aa000000000000000000
  | 0, 12 => 0x3333cccc3333cccc3333cccc3333ccccffffffff00000000cc00cc0000000000ff00ff00ff00ff00cc00cc00cc00cc00cccccccccccccccc0000000000000000ffff0000ff000000ffff0000ff00000033ff000033ff000033ff000033ff0000cc00cccccc00cccccc00cccccc00ccccaa00aa00aa00aa00ff00ff00ff00ff00
  | 0, 13 => 0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0fffff0f0f0f0f0f0ffff000000000000aa88aa00aa88aa00aa88aa00aa88aa003333ffff3333ffff3333ffff3333ffffcc00cc00cc00cc00cc000000cc000000ff00ff00fa00fa00ff00ff00fa00fa00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffff0000ffff0000f0f00000f0f00000
  | 0, 14 => 0xc0c00000c0c00000c0c00000c0c00000aa00aa00aa00aa00ffffffffffffffffffff0000ffff00000000ffff0000ffffaaaaaa00aa00aa00aaaaaa00aa00aa00f000f000f000f000f000f000f000f000aaa0aaa0aa00aa00aaa0aaa0aa00aa00ff00ff00aa00aa00aa00aa00aa00aa00faf0faf0aa00aa00faf0faf0aa00aa00
  | 0, 15 => 0xcccccccccccccccccc00cc00cc00cc00cc00cc00c000c000cc00cc00c000c000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffffffffeeeeeeeeccccccccccccccccffffffffaa00aa00aa00aa00aa00aa0000ff00ff55ff55ff00ff00ff55ff55ffff00ff00ee00ee00ff00ff00ee00ee00cfcf0000cfcf0000cccc0000cccc0000
  | 1, 0 => 0xfffffffff0f0f0f0fffffffff0f0f0f0f00ff00ff00ff00ff00ff00ff00ff00fffff0000ffff0000cccc0000cccc0000aaaaaaaaaa88aa88aaaaaaaaaa88aa880f0f0f0f0f0f0f0f000000000000000000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffffffcfcfffffcfc0000000000000000
  | 1, 1 => 0xf0f0f0f0f000f0000000000000000000fff0fff0aaa0aaa0fff0fff0aaa0aaa0ffffff00ffffff000000000000000000cccccccccccccccccccc0000cccc0000ffffffffffff0000ffffffffffff0000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ff00ff00ff00aa00ff00ff00ff00aa00aa00aa00aa00aa00aaaaaaaaaaaaaaaa
  | 1, 2 => 0xf0f0f0f0f0f0f0f0c0c00000c0c00000ffff0000ffff0000ffff0000aaaa0000f0f0f0f0f000f000f000f000f000f000ffff0000fafa0000ffff0000fafa0000ccccc0c0ccccc0c0cccc0000cccc0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0aa88aa88aa88aa88aa88aa88aa88aa88aa00aa00aa00aa008800880088008800
  | 1, 3 => 0xcccccccccccccccccccccccc88888888ffffffff00000000ff00000000000000aa00a000aa00a000aa00a000aa00a000fffff0f000000000ffff000000000000ffffffffaaaaaaaacccccccc88888888ff00f000ff00f000ff00f000ff00f000f0f00000f0f00000f0f00000f0f00000fffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 1, 4 => 0xfa00fa00aa00aa00fa00fa00aa00aa00ffffffffaaaaaaaaffaaffaaaaaaaaaaaa80aa80aa80aa80aa80aa80aa80aa80aa00aa00aa00aa00aa000000aa00000000000000ffffffff00ff00ffffffffffcccc3333cccc3333cccc3333cccc3333fffffffffafafafa0000000000000000cccccccccc00cc00cccccccccc00cc00
  | 1, 5 => 0xffff00000000ffffffff00000000fffffcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0c000c000c000c000c000c000c000c000cccccccccc88cc88cccccccccc88cc88ff00aa00ff00aa00ff00aa00ff00aa00f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffffffffcccccccc00000000000000000000000000ff00ffffffffffffffffff
  | 1, 6 => 0xcc00cc00cc00cc000000000000000000f0f0f0f000000000f0f0f0f000000000aaaaa0a0aaaaa0a00000000000000000f0f0f0f0f0f0f0f0f000f000f000f000ff00ff00aa00aa000000000000000000ffffffffff00ff00ff00ff00ff00ff00cccccccc00000000cccccccc00000000f0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 1, 7 => 0xffffffffff00ff00ffffffffff00ff00cc00cc0000000000cc00cc0000000000ffffffffaaaaaaaaffff0000aaaa000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaaaaaaaaaa8888888888888888ffffff00aaaaaa00ffffff00aaaaaa00fffff0f0fffff0f0fffff0f0fffff0f0ffffffffffffffffcc00cc00cc00cc00
  | 1, 8 => 0xff00f000ff00f000ff000000ff000000ee00ee00ee00ee00cc00cc00cc00cc00cccccccccccccccc33333333333333330000000055555555ffffffffffffffffff00aa00aa00aa00ff00aa00aa00aa00c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ee00ee00aa00aa00ee00ee00aa00aa00f0f0f0f0f0f0f0f0c000c000c000c000
  | 1, 9 => 0xfafafafafafafafafafafafafafafafacccccccc33333333cccccccc33333333fffff0f0f0f0f0f000000000000000003333333333333333ccccccccccccccccffccffccaa88aa88ffccffccaa88aa880000ffff0000ffffffffffffffffffffffffffffaa88aa88ffffffffaa88aa88ff00ff00ff00ff0000ff00ff00ff00ff
  | 1, 10 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffffcc00cc00cc00cc00cc00cc0033cc33cc33cc33cc33cc33cc33cc33ccffffffffcc00cc00ffffffffcc00cc00f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a000ffff0000ffff0000ffff0000ffff00ffffaaaaaaaaaaaa0000000000000000
  | 1, 11 => 0xaa88aa88aa88aa88aa00aa00aa00aa00cc00cc00cc000000cc00cc00cc000000ffffffff0000000000000000ffffffffeeeeeeeeeeeeeeee0000000000000000fffffffffffffffff0f0f0f0f0f0f0f0fffff0f0fafaf0f0fffff0f0fafaf0f0ffffaa00aa00aa00ffffaa00aa00aa00ff00ff00cc00cc00cc00cc00cc00cc00
  | 1, 12 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000aa88aa88aa88aa888888888888888888ff0000ffff0000ffff0000ffff0000ff0000000055ff55ff0000000055ff55fffffff0f0aaaaa0a0fffff0f0aaaaa0a0ccccc0c0ccccc0c0ccccc0c0ccccc0c0aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffffaaaaaaaaf0f0f0f0a0a0a0a0
  | 1, 13 => 0xf0f0f0f0f0f0f0f0fff0fff0fff0fff0ffffffffffccffcc0000000000000000ff00ff00ff00ff00ff00ff00aa00aa000000ffff0000ffffffff0000ffff000000ff00ff00ff00ffffffffffffffffffffffffffffffffffff00ff00ff00ff00ffff0000ffff0000cc000000cc00000033ffffff33ffffff33ffffff33ffffff
  | 1, 14 => 0xcccccccccccc8888cccccccccccc8888cccccccccccccccccccccc00cccccc0011ff11ff11ff11ff11ff11ff11ff11ffffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffcccccccccccccccccccccccceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaa
  | 1, 15 => 0xfafafafaaaaaaaaa0000000000000000333333333333333333ff33ff33ff33ffffaaffaaaaaaaaaaffaaffaaaaaaaaaa00000000550055000000000055005500cccccccccccccccccccc0000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0acccc8888cccc8888cccc8888cccc888855005500550055000000000000000000
  | 2, 0 => 0xffffffff00000000ffffffff0000fffffff0fff0fff0fff0fff0fff0fff0fff0ccffccffccffccffccffccffccffccffffffffffaaffaaffffffffffaaffaaffccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8cccccc00cccccc00cccccc00cccccc00ccccffffccccffffccccffffccccffffccff0000ccff0000ccff0000ccff0000
  | 2, 1 => 0xcccccccccccccccccc000000cc00000000000000555555550000000055555555ffffaaaaaaaaaaaaffffaaaaaaaaaaaaeeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaa33333333333300003333333333330000ffffccccffffccccffffccccffffccccccccffccccccffccccccffccccccffcceeeeeeeeaaaaaaaa0000000000000000
  | 2, 2 => 0xcc888888cc888888cc888888cc888888ffffffffffffffffcccccccc00000000ffff0000ffff0000ffffffffffffffff5550555055505550555055505550555000000000aaaaaaaa00000000aaaaaaaaccccccccccccccccccccccccffffffff55005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaff
  | 2, 3 => 0xf000f000f000f000f000f000f000f033330000333300003333000033330000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0aaaaaaaaaaaaaaaafffffffffffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc333333333333333333333333ffffffffffff0000cccc0000cccc0000cccc0000ff00ff00cc00cc00ff00ff00cc00cc00
  | 2, 4 => 0x33000000330000003300000033000000aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeecccccccccccccccccccc8888cccc88880000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f00000f0f00000f0f00000f0f0000f0fff0fff0fff0fff0fff0fff0fff0ff
  | 2, 5 => 0xcccc00cccccc00cccccc00cccccc00cccccc0000cc000000cccc0000cc00000000ffffff00ffffff00ffffff00ffffffffffff00ffffff00ffffff00ffffff00ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0fccc0cc00ccc0cc00ccc0cc00ccc0cc00ffffffffffffffffcccccccccccccccc
  | 2, 6 => 0xffccffccffccffccffccffccffccffcc33333333333333333333ffff3333ffffffff0000ffff00ffffff0000ffff00ffccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0aaffaaffaaffaaffaaaaaaaaaaaaaaaa00ff0fff00ff0fff00ff0fff00ff0fffaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fffffffffffff0f00000000000000000
  | 2, 7 => 0xf0f00000f0f00000f0f00000f0f0ffffffffccccccccffffffffcccccccceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0ff00ff00f000f000ff00ff00f000f0000000ffff00ffffff0000ffff00ffffffaaffaaffaaffaaff00ff00ff00ff00ff
  | 2, 8 => 0xf0f0f0f0f0f0f0f0ccccccccc000c000ccccccccc000c000cccccccccccc0000cccccccccccc0000aaaaaaaaaaaaaaaa222222222222222200000000ffffffff00000000ccccccccffffffff00000000cccc000000000000c0c0c0c0c0c0c0c0ccccccccccccccccf0f0fffff0f0fffff0f0fffff0f0ffff
  | 2, 9 => 0xffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff00000033333030333330303333303033333030cfcfcfcfcfcfcfcfcccccccccccccccc00000000ff00ff0000000000ff00ff000000ffff0000ff000000ffff0000ff00aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffff0000ffff0000ff00000000000000
  | 2, 10 => 0xcccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ffccccccc0ccccccc0ccccccc0ccccccc0ff33ff33ff33ff33ff33ff33ff33ff33ccccccccccccccccccc0ccc0ccc0ccc005050505555555550505050555555555fe00fe00fe00fe00fe00fe00fe00fe000f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 2, 11 => 0x33003300330033003300330033003300f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030aaffaaaaaaffaaaaaaffaaaaaaffaaaaccccccccccccccccccccccccc0c0c0c0ffffffffffffffffcccc0000cccc0000cccc0000cccc00000000000000000000ccccccccc0c0c0c0cccccccc00000000
  | 2, 12 => 0xaaaaaaaaaaaaaaaa0000aaaa0000aaaa0000ffff0000ffff0000000000000000aaaaaaaaaaaaaaaa88880000888800005555555555555555550055005500550055555555550055005555555555005500fffff0f0fffff0f0ffff0000ffff0000ffffffff333333333333333333333333c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0
  | 2, 13 => 0x3333333333ff33ff3333333333ff33ffffaaffaaffaaffaaffaaffaaffaaffaa00ff00f000ff00f000ff00f000ff00f003030303030303030303030303030303aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ff00fa00ff00fa00ff00fa00ff00fa00ccccccccccccccccccccffffccccffffccccc000ccccc000ccccc000ccccc000
  | 2, 14 => 0xffffffff55005500ffffffff55005500cccccfcfcccccfcfcccccfcfcccccfcfcccc0000cccc0000cccc000000000000ffccffccffccffcc0000000000000000ccccccccccccc0c0ccccccccccccc0c0aaaaaaaaaaaaaaaaaaffaaffaaffaaffffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffff00000000ffff0000
  | 2, 15 => 0xccffccffccffccffcccccccccccccccc00000000555555555555555555555555ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccffaaffaaffaaffaaff0000000000000000ffff0000fff00000ffff0000fff00000aaffaaffaaffaaffffffffffffffffff
  | 3, 0 => 0xff00ff00ff00ff00ff00ffffffffffaaaaaaaaffffffffffffffff00003333000033330000333300003333ccccffffccccffffccccccccccccccccf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0aaaaaaaaaaaaaaaaffaaffaaffaaffaaffccffccff00ff00ffccffccff00ff00ffff0000ffff0000fcfc0000fcfc0000
  | 3, 1 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000ffff0000ffff3333ffff3333ffffaaa0aaa0aaa0aaa0aa00aa00aa00aa003333333333333333ffffffffffffffffcccccccccccccccccc88cc88cc88cc88ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000ffffffffffaaffaaffffffffffaaffaa
  | 3, 2 => 0xccffffffccffffffccffffffccffffffff00ff00ff000000ff00ff00ff000000ccccfcfcccccfcfcccccfcfcccccfcfcaaaaafafaaaaafafaaaaafafaaaaafaf5555555555555555000000000000000033333300333333003333330033333300aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeecc880000cc880000cc880000cc880000
  | 3, 3 => 0x3333333333333333ffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000cccc000000000000aaaaaaaaaaaaaaaaffffaaaaffffaaaafc00fc00fc00fc00fc00fc00fc00fc00cc00cc00cc00cc00cccccccccccccccccc008800cc008800cc008800cc008800ffff0000ffff0000ffff0000cccc0000
  | 3, 4 => 0xf0f0f0f0f0f0f0f0fffffffff0f0f0f0cccccccccccccc00cccccccccccccc003300ff003300ff003300ff003300ff0055555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaaffff3333ffff3333ffff3333ffff3333333333333333ffff333333333333ffffff00ff00ff00ff00ee00ee00ee00ee00
  | 3, 5 => 0xccccccccccccccccccffccffccffccffff00ff00ff00ff00aa00aa00aa00aa00ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ffffffffffffffff0000ffff0000ffffff11ff11ff11ff11ff11ff11ff11ff11ffff3030ffff3030ffff3030ffff3030ffff0000eeee0000ffff0000eeee0000
  | 3, 6 => 0xff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffff0000000000000000ffff0000ffff0000fffff000fffff000fffff000fffff000aaaaaaaaaaaaaaaa00aa00aa00aa00aacccccc00cccc0000cccccc00cccc0000ffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55
  | 3, 7 => 0xf0f0f0f0f0f0f0f0f000f000f000f0000ff00aa00ff00aa00ff00aa00ff00aa00ff00ff00ff00ff00000000000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffff00cc00ff00cc00ff00cc00ff00cc00cccc0000cccc0000cccccccccccccccc
  | 3, 8 => 0xffff00f0ffff00f0ffff00f0ffff00f0ffffffffffccffccffffffffffccffccccfcccfcccfcccfcccfcccfcccfcccfc00000f0f00000f0f00000f0f00000f0fffffccccffffccccccccccccccccccccffffaaaaaaaaaaaaffff000000000000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 3, 9 => 0x33333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ffff00ff00ff00ff00ffffffffffffffff3333222233332222333322223333222211111111555555551111111155555555ffffffffffffffff0000000000ff00ff33333333333333333333000033330000
  | 3, 10 => 0xf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcff00ff00ff00ff00ff33ff33ff33ff33fcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0ff00ee00ff00ee00ff00ee00ff00ee00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffaaffaaaaaaaaaa0000000000000000ffffffff33333333ffffffff3333333333333333000000003333333300000000
  | 3, 11 => 0xcc00cc00cc00cc00cc00cc00cc00ccee00aa00ee00aa00ee00aa00ee00aa00cccccc00cc00cc00cccccc00cc00cc00ffffffff00ff00ff00ff00ff00ff00ffccc0ccc0ccc0ccc0cc00cc00cc00cc00cccccccccccc0000cccc0000cccc0000cccccccccccccccccccccccccc00cc00ccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0
  | 3, 12 => 0xaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffff00ff00ff00ff00cc00cc0000000000ff00ff00ff00ff00ff00000000000000f0f0f0f0f0f0f0f0303030303030303033223322332233223322332233223322f0fff0f0f0fff0f0f0fff0f0f0fff0f0ccccc8c8ccccc8c8ccccc8c8ccccc8c8
  | 3, 13 => 0xffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00aa22aa22aa22aa22aa22aa22aa22aa22ccffccccccffccccccffccccccffccccaaffaaffaaaaaaaaaaffaaffaaaaaaaaf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffffff0000ff000000ffff000000000000
  | 3, 14 => 0xffff0000ffff0000ffff3333ffff3333ffffccccffffccccffff0000ffff0000ffffffffcccc0000ffffffffcccc0000cccccc00cccccc00cccc0000cccc0000aaaaaaaaaaaaaaaafafafafafafafafaff00ffffff00ff00ff00ffffff00ff00ff00fc00ff00fc00ff00fc00ff00fc00aaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 3, 15 => 0xccff00ffccff00ffccff00ffccff00ffcccc000000000000cccc00000000000033337777333377773333777733337777f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f50000ffff0000ffff0000ffffffffffffffff0000ffff0000eeee0000eeee0000ffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0f
  | 4, 0 => 0xaaaaaaaa000000000000000033773377337733773377337733773377aaaaaaaaaaaaaaaa880088008800880000330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc0000000000ffffffff00000000ff00ff0033333333330033003333333333003300fffffffffff0fff00000000000000000
  | 4, 1 => 0xccffccffccccccccccffccffccccccccccccccccccc0ccc0ccccccccccc0ccc0cccccccccfcfcfcfcccccccccfcfcfcf00000000555555550000000000000000ffffff00ffffff00ff00ff00ff00ff00ffffffffc0c0c0c0ffffffffc0c0c0c00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0ccccccc88cccccc88cccccc88cccccc88
  | 4, 2 => 0xccccddddccccddddccccddddccccddddfffff0f0ffff0000fffff0f0ffff0000cccccccccc000000cccccccccc000000000000ff000000ff000000ff000000ffffffffffffffffffffffffffaaaaaaaaccccccccc8c8c8c8ccccccccc8c8c8c8aaaaffffaaaaaaaaaaaaffffaaaaaaaacccccccccccc0000cccccccc00000000
  | 4, 3 => 0xfffffcfcfffffcfcfffffcfcfffffcfcccccccccc0c00000ccccccccc0c00000cccccc00cccccc00cc00cc00cc00cc00fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ff00ff00ff00ff00cc000000cc000000ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c05544554455445544554455445544554455555555555555555050505050505050
  | 4, 4 => 0xccccc0c0c0c0c0c0ccccc0c0c0c0c0c0ff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000ccccc0c0cccc0000ccccc0c0cccc0000ffccffccffccffccff00ff00ff00ff00ffffffffffffffff00ff00ff00ff00ff
  | 4, 5 => 0xff00ff0000000000ff00ffccccccccccccccccccccc0c0ccccc0c0ff00ff00ff00ff00ff00ff00fffffffffffffffffafafafafffffffffafafafaeeeeeeeeaaaaaaaacccccccc00000000bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaff33ff33ff00ff00ff33ff33ff00ff000000000000000000ff00ff00ff00ff00
  | 4, 6 => 0xcccc0000cccc0000cc000000cc000000ffffffff00ff00ffffffffff00ff00ff000000005555555500000000ffffffffffccffccffccffcccccccccccccccccc00005555555555550000555555555555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb000f000f000f000f000f000f000f000fffffffffeeeeeeeeffffffffeeeeeeee
  | 4, 7 => 0xaabbaabbaabbaabbaabbaabbaabbaabbffff0000ffff0000ffcc0000ffcc0000333333333f3f3f3f333333333f3f3f3ff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000f0fffffffff00000f0f55555555555555555555555500000000ffffffffffffffff00000f0f00000f0f00550055555555550055005555555555
  | 4, 8 => 0xccddccddccddccddccddccddccddccddffffffffffffff00000000000000000000ff00ff00ff00ff00ff000000ff0000aaaaa0a0aaaaa0a0aaaa0000aaaa0000ccccccccccccffffccccccccccccffffffccff00ffccff00ffccff00ffccff00ffff0000ffcc0000ffff0000ffcc0000fa00fa00fa00fa00fa00fa00fa00fa00
  | 4, 9 => 0x33333f3f33333f3f33333f3f33333f3fffffffff55555555ffffffff00000000ffffff00ffffff00ffff0000ffff000000ff00ff00ff00ff00cc00cc00cc00ccffffffffffffffffff00ff0000000000ffffffffff000000ffffffffff000000f0f0f0f0f0f0f0f000f000f000f000f0f000f0f0f000f0f0f000f0f0f000f0f0
  | 4, 10 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffffaa00aaaaaa00aaaaaa00aaaaaa00aaaafffffafafffffafa0000000000000000ffffc0c0ffffc0c0ffffc0c0ffffc0c0cccccccccc00cc00cccccccc0000000033333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff00000000000000000000000f0f0f0f0f0f0f0f
  | 4, 11 => 0xffff0000ffff00ffffff00fffffffafa0000fafa0000fafa0000fafa000000000000333333330000000033333333ccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050
  | 4, 12 => 0xfff0fff0ff00ff00fff0fff0ff00ff00333333ff333333ff333333ff333333ffffffaaaaffffaaaa0000000000000000ffffffffccccccccffffffff0000000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafffffff00ff00ff00ffffff00ff00ff0000ee00ee00ee00ee00ee00ee00ee00ee
  | 4, 13 => 0xff00ff00ff00ff00f000f000f000f0000000000000000000ffffffffff00ff000000ffff0000ffff0000ffff00000000fff0f0f0fff0f0f0fff0f0f0fff0f0f000ff00ff00ff00ff00ff00ff00000000cccccccccccccccccccccccccccc0000f0f0f0f0f0f0f0f00000f0f00000f0f000000000333333333333333333333333
  | 4, 14 => 0xccc00000ccc00000ccc00000ccc00000ff00ff00ff00ff00ff00ff00f000f00000ff00ff0000000000ff00ff00000000333f333f333f333f333f333f333f333f0000ffff0000ffff0000cccc0000cccc33303330333033303330333033303330ffffffff00000000ffffffff33333333ffffffffffffaaaaffffffffffffaaaa
  | 4, 15 => 0xfafafafaaaaaaaaaf0f0f0f000000000ffffffffffffffffaaaaaaaaaaaaaaaa0000000000000000fffff0f0fffff0f0ffffffffffffffff333333333333333333333333333333330000000000000000ffffccccffff0000ffffccccffff0000cccfcccfcccfcccfcccfcccfcccfcccf00ff55ff00ff55ff00ff55ff00ff55ff
  | 5, 0 => 0xffff000000000000ffff555555555555555555550000555500005555550055555500555555005555550000000000fffff0f000000000fffff0f0aafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030ffffffffcccc0000cccc0000cccc0000
  | 5, 1 => 0xaaaaffffaaaaffffaaaaffffaaaaffffccccffffccccccccccccffffccccccccffff0000ffff0000aaaa0000aaaa000000ff00ff00ff00ff33ff33ff33ff33fffffffffff0f0f0f00000000000000000ccc0ccc0cc00cc00ccc0ccc0cc00cc00ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000
  | 5, 2 => 0xfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fffcfffcfffcfffcfffcfffcfffcfffcfafafafafafafafaaaaaaaaaaaaaaaaafcccfcccfcccfcccfcccfcccfcccfccc00000000cccccccc00000000ccccccccbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbfcfcfcfcfcfcfcfcccccccccccccccccffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 5, 3 => 0xffffccccccccccccffffcccccccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafcfc0000fcfc0000fcfc0000fcfc0000ffffffffffffffffc0c0c0c0c0c0c0c0faaafaaafaaafaaafaaafaaafaaafaaaffaaffaaffaaffaa000000000000000000000000000000005555555555555555ffffffccffffffccffffffccffffffcc
  | 5, 4 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0ffaa0000ffaa0000ffaa0000ffaa0000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaff000000ff0000000000000000000000ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeee
  | 5, 5 => 0xeeee0000eeee0000eeee0000eeee0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f00ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffee00000000ffff000000000000ffff0000
  | 5, 6 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0005050505050505050505050505050505fefefefefefefefefefefefefefefefe0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 5, 7 => 0x550055005500550055005500550055ffffffffffffffffffaaffaaffaaffaafcfcccccfcfcccccfcfcccccfcfccccc00000000ffffffff0000000000000000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccfffffffff0f0f0f0ffffffff00000000ffff0000cccc0000ffff0000cccc0000
  | 5, 8 => 0xfafafafafafafafa0000000000000000fffffffff000f000fffffffff000f00000005555000055550000555500005555fff00000fff00000fff00000fff00000fffffafafffffafafffffafafffffafaffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000
  | 5, 9 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff0000000000000000000000000f0f0f0f000000000f0f0f0f0ccccccccccccccccc0c0c0c0c0c0c0c0fffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 5, 10 => 0xcccccccccccccccc8888888888888888fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f0000000000f0f0f0f000000000f0f0f0f00000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefffffffffffffffffffff0f0fffff0f011111111111111111111111111111111
  | 5, 11 => 0xffcc0000ffcc0000ffcc0000ffcc0000fffafffafffafffafffafffafffafffaffccffccccccccccffccffccccccccccfffffffffffffffff000f000f000f000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffff0000ffff0000ffff0000
  | 5, 12 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fafaaaaafafaaaaafafaaaaafafaaaaafff0ff00fff0ff00fff0ff00fff0ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x140201000400c02004004
  | 5, 0, 0 => 0x740d02c180594050700201c0650340206c1a06540f014020100e50340b06017059410014020040650340b0541403140504c0201c065048050080101941101402004005040050080103940f00c020040e5034050040003140502c0202800501409008070014050200201c065
  | 5, 0, 1 => 0x2601402004145014020102509140302c0201c0050341b0682303140d02c2205c1950340b08418065410014020100e5034050801403140507c0201c1e5
  | 6, 0, 0 => 0x34050e0010dc0e60d835008070680e601401068340cc0e6034320c40705c23601430008070b81e6014090081805c246034050082f05c0e6034050082005c0e6044050080106824603405008010b80660b40b008070b02b600c090080705c246034050a80201c1e603405008290040e6034050a00209c0e603405008040680e6
  | 6, 0, 1 => 0x340502c0211c466014091140705c246014021104305c0e60340b0081810819603c050240201c0e603405008011040e60344002c0705c19603405008010fc0e60343e00801068236008010683b0cc0e60343d0081b0680e6034020f01a0ec0e60343a0080705c0660340b0602e08c0c60440502c0201c00603439008070680e6
  | 6, 0, 2 => 0x3402004370ec0e6014530080705c0e601430008171481e601451008010680e61404f034050041a61380d02c020601760144d0081805c0660340502c0705c16603405008010184c60340b060170d019601409008070b82460344b0a00201c0e6014020684a0cc0e60344902c0201c48603405004370d00e603c0502c020280e6
  | 6, 0, 3 => 0x34050085a0680e603c0d014010380c60144d008070b80660740d014020800e61440b01c1708c0c600c0b0080716424603405008371280e6014090080a05c24601430008070785860480502c0201c0660340502c5701c14600c0b01c170900c60341805c5608c0c6034050a00201c5560340502c5405c1960340502c180500c6
  | 6, 0, 4 => 0x143001c170780c60140210c6505c6460400502c0201c0660340206c1a038236034050e0010680e603405004170180c613c0f03405008016034630e00105c0e6034050081a1880e603405008610680e603405180020040e6034050085f0680e61780d02c1805c2360340b060171740c60140900817148246034050085c16c0e6
  | 6, 0, 5 => 0x3405008011d00e60d8351cc0705c0e603405008011c80e603405008011c40e6034051c0020040e60340b1bc1805c0e6034050081b1b40e60346e02c0705c236034630a00201c0e603405008011b40e60340b05c6c08c0c6034050086b0680e6034051a86901c0e60340b1a01805c0c60340b0081719c0e601402004660680e6
  | 6, 0, 6 => 0x3405008011ec0e6014020046605c1e60140901c170900c603405008011e80e6034390080705c0660340506c1a0d00e6034051e40211c0e60340b1e0170d00e60340b0607705c19602c02060170cc1961d84f034050080160144d008070184c60144d0081714806601402004370cc0e60740d0140b01c1660340b0080705c756
  | 6, 0, 7 => 0x140b2040705c0e60480502c070900c60343a01c170780c60340b0081805c806034050081a1280e6014300087f05c1e6040050240201c0e60140b0080a164246034050087e0680e60340501c560500c60340206c1a0ec0e60140900807164246034050a07d01c0e60340502c7c0500c603c11014020040e60340502c520500c6
  | 6, 0, 8 => 0x34052180705c0e60340b06c1708c0c613c0d0142800801603c050b4020040e6034050a0010380c603402214010680e603405008012100e61780d014010680e60340b1e01703883603405008010681960340b008180502360144d01c170180c6034050041a03883618c4d0e00705c0e61780d0140b01c146034052080201c176
  | 6, 0, 9 => 0x3463008010dc0e603405008012400e6034350080706819603405004170188f6034050e00105c0660140206c1a0cc0e6034052387301c0e60343501c172340c613c0d014010680c60340b2301708c0c622c2d008010680e60340b2148a05c646034492240201c0e6034050083c0680e613c0d0140200488621c0d02c1805c196
  | 6, 0, 10 => 0x3c2d0d40201c0e60340b0081805c19603405008010dc0e6034392540705c0e603c0d014010d00e60343201c1708c0c6034050a00201c06613c0d014020049160340b0c41805c2360349402c6901c0e60340b00818068196034390080716c0e60340b008180642b60340b24c1708c0c60340b0609205c19603405004910380c6
  | 6, 0, 11 => 0x149e0080705c1e6034050085a2740e60c00201c170ec1e62700b01c1708c0c60340502c0226c64603402004170ec0660d89a2640705c0e603498014010680e60143001c170d01e60b40b01c170b00c603c0d008010ec0e6034050081b0dc0e60340b0609705c23601430008010680e60349602c0201c14603405004170d0066
  | 6, 0, 12 => 0xd89a0081805c0e60140901c170d02460340529c020040e6014300080105c1e6014a60c00201c1e60340500801038006034050081712806603405008012940e6034050086b2900e6098050a00201c0e60140201c1728c1e60340b008a205c0e60340502c6901ca1603c0d014021280e60144d008a005c0660340502c0227c146
  | 6, 0, 13 => 0x340b2641805c1960343a008010680e6034050a0022b00e6034492ac0201c0e6144320080705c23603463008010680e60344902caa01c0e603405008010501e6034980d4070680e60140201c6605c1e6034021108505c0e60240201c170ec2460144d01c170188f6034050086505ca960144d0e00705c0662a00d01402004176
  | 6, 0, 14 => 0x34050c4010680e613c0d014600080160340b0087805c0e60340500801038b360144d01c170d0066048052c80201c0e60740d02c0206019603c05008b10040e6014090080105c246034050084411c0e603c05008010cc0e60340b2c00705c0e62bc0b0080705c0e60340b21417030646034052b8ad0680e6034050087f05c066
  | 6, 0, 15 => 0x3c05134020040e60140b008432ec646034ba0d40201c0e6034b90081b0680e603405008b8068b7621c052d8010680e60340b1bc171b00e602c1805c3308c0c6034050a0010d00e60340b1cc1805c1961340201c170ec0660340b00818064b56034052d0010680e6034050081b0680e6034351cc0705c19601402004170cc066
  | 6, 1, 0 => 0x2fc050200201c0e603c05008012f80e6034050a0021280e60340502c010500c60d80b264071080e62a0051340201c176034010683b0380c60340504c020040e613c0d01401068346034bd02c0201c2360140201c172f02460144d0080105c06603428008010ec0e60340b01c3b0500c6014090080709424603405008010dc066
  | 6, 1, 1 => 0x3405008c605c0e60340502c0205cc563100d0140b01c0c60340530c020040e613c0d014020684a60340502cc205c0e6034050041a08c0c603402004910ec0e6034050684a0380c61400d014010680e603405008c10040e60340b008180b81960140b008431902b613c0d008010683b603405004c00680e603405004910d00e6
  | 6, 1, 2 => 0x144d008070dc066034630080105c06603405008010182b601428008010cc0e63240d014020040e60140b01c330500c603403008010680e6034050080705cc861440b0080708c2b6034c701c1708c0c603405008911280e60340b00815038146034b9264010680e60340302c0201c1460d80b008181080e600c0b008070902b6
  | 6, 1, 3 => 0x340b060230302b60340502c4501c14601401068330380c60343501c1a08c0c60c03a0080705c1e601430008070681e60340502c073342b61440b0c40705c2360340502c0233017603c0d014020040e60340532c020040e6034020601715819603405008010680660d80b2640705c1963280d02c1805c0c601430008070782b6
  | 6, 1, 4 => 0x3405008040940e603405114010680e634c05008be0680e60340502c073481460340201c173440e6034050085c0680e6034050081b05c066034050a0022800e6034050048a0680e613c05008010683360340b0601a08c0c60340502c073400c6034050080105c0660340b33c1805c1960140b008ce05c0e603c0d0140206c0e6
  | 6, 1, 5 => 0x340b008171b0196034050240201c14603405004370380c603405008d50680e601409008070902b61d80d014020040e60349a2640705c1960140b008b12a42b60d80b0081805c1960340b0081505c0e603405008173500e60980502c0201c14601402004910cc0e60340b0601708c0c6098050080105c246014302d00705c1e6
  | 6, 1, 6 => 0x140210c010680e60349a0081805c1960340536c010680c6034da02c1805c0e6034d9014020040e6034021841a0ec0e603405008d80680e60340217c1a0ec0e613c0d014020043760340b35c1805c0c60340502c02028146034050a03801c0e60140b0080a0902b601409008070682460340b060170640c60340502c0705cd66
  | 6, 1, 7 => 0x34e50080705c0e603401068340ec0e603405008013900e6034e302c9901c0e60340b264e205c19601430008073841e60144d008070680660340502ce001c0c6034050080137c0e618c4d0080705c0660144d008070182b603405008de0680e603405008d505c1e6034b902c210600e60140b0080705cdd60140b0084305cdc6
  | 6, 1, 8 => 0x740d02c020540e6034050684a0d00e6034050a0020040e60340502c070500c6034050080116c0e60340502c070000c60740d02c1808c0c6034d90d40201c0e603402004e90680e60340500820038146034050081a3a00e6074050c00201c1e61440b0080739c23603405008013980e60740d014020040660343a2d00705c1e6
  | 6, 1, 9 => 0x340b0081b05c1960340506c1a0380c62fc0504c0201c0e6034b902c2205c0e6034ec02c0201c1762fc12014020040e6034020684a0ec0e600c0b1140705c246034e302c020600e6014300081805c1e63ac050c00201c17603c0302c0201c0e6040053a80201c1e6034050a00206c0e60d805008010680e603405008012200e6
  | 6, 1, 10 => 0x14090080405c2460740d3680b0600e6034050080105cee6034053b40201c146034050085c05c06613c0d0140206c1a604005008010381e60340b0c48c05c23607426014020040e6
  | 7, 0, 0 => 0x740d0f80b0080708dc0d01402028171580e7034050081a14856039c0d3d00201c173cc0e7034052680206017039c0d0140b008f20680e70740b008070ec33039c0502c0210c171480e7034053a8020041a039c0d02c023c4070ec0e70340502cdb05c52031c4f034b902c020601770340502cf000801039c1100c0b0080705c2470340502c010b834039c0d014ef02c0705c0e7
  | 7, 0, 1 => 0x13c0d0140b01c8a05dc0d0140b01c173e80e72fc0d0143800417039c110140b0081805c2470340502c0201c71039c0d0140b1c00201c0e70340502cf905c34039c0d0140b00807038f870340502c023dc17039c0d014ea01c170d01e70340502c020040e051c0d014280087301c0e70d80502c0201c2e039c0d0140b008f605c0e70740d0140201c65039c0d0140201c173d40e7
  | 7, 0, 2 => 0x340502c0240c17039c0d0140b408170d00e702c02404170ec33039c0d01402400171580e70340502c0201c0e3fdc050080710c171580e70340502c0205cfe039c0d18c0b01c170d00e70340502c02004bb039c0d014db01c171580c7034053f40b00852039c0d0140b008073f00e70340502c0201c1408dc1d0340502c021fc0e70340502c023ec17039c0d0b435008070680e7
  | 7, 0, 3 => 0x1d84f0340502c0201dc4f0340502c4501c1770343d02c0206017039c0d0140b114071640e70340502c0201c0e421c0d0140205c521580e70340b0e80705c34039d070140b0080705c0e70740d0140206056039c0502c0201c370cc0e7034054187305c52039c050090505c560cc0e70340b008010b83b039c0502c1805c340cc0e7034050a00201c0e079d040340502c0201c0e7
  | 7, 0, 4 => 0x340b05c520d03b039c0d0140b008f10040e70340502c0205d0b039c0d42805008010680e70740d0146a00807039c0d0f80b0080739c2370340b008f905c3b039c0d3a80201c170ec1e7034b92680206017039c1d0340502c024140e7034053f40201c56039c0d014021101805c0e70480d0140b00852039c0d01428008070040e721c0502cb615017039c0d02c02424170ec0e7
  | 7, 0, 5 => 0x340502c0201d14039c0b0081805c3b0cc0e70340502c0744c0e031c0d0140105c340381e70340b0090205c3b039c0d0140b0091205c0e70340502c0206111039c0d0140b008184400e70340502c0243c17039c0d0140b01c344380e72fc0d0142800807039c0d4340502c070380c70340502c0243001039c0d014020041a0382370340502c0201c7a039c1d0140b008010cc0e7
  | 7, 0, 6 => 0x3c110140b00807039c0d014070041a0380c73100d0140b00807039c4f0340502c0705cd270340705c341583b039c1d0340502c023880e70340502c2800852039c0d0140b0091705c0e7034050081819417039c5013c1d0340502c0770340502c0245817191c0d014b20080705c1e70343e02c020601708dc0d0140b008071ec0e70480d0140201c56039d150340b0081805c0e7
  | 7, 0, 7 => 0x349802c3501c17039c0d014ea0080105c1e70340502c520380c0adc0d01428008071580e703402004170ec0e079c0d0140901c170380c70440502c4501c17091c0d2e40b264e205c0e70340b008070ed0e039cbf03405004170d00e721c0d0140b01c17065c0d0140b0091905c0e713c0d0140b0080744dc0d0140b0082e1280e7034054600201c1a039c4f0350d0140b008077
  | 7, 0, 8 => 0x34054800705d1f039c0d0140b0082e4780e70340502d1d24817039c051440b0080739c0e70340b0c40705c3b039c0d0140b028170380c70340502c1a1480e031c110140b008070b82474700d0140b00807039c0d18c0b0080105c0e713c0d0140201c01069c0d02d1b248170ec0e7034052680201c2e039c0d02c0201c170ec0e70340502c0205d1a039c0d02c0201c852ec0e7
  | 7, 0, 9 => 0x140b01c2e0d033039c0d02c02404174900e70340502c0206c0e0adc0d014071948a05c0e72fc0d0080105c3b039c0d0140201c1748c0e70340502c0705d22039c0d02cb401c170ec0e70340b0e80200417039c0d02c02060174840e70740d0140b008a0039c360140b008171480e713c0d0140b008520adc0d014071580e0302b713c0d014090080705dc0d01409008071640e7
  | 7, 0, 10 => 0x340502c024a417039c0d0140b009282ec647034050080700491039c4f0340502c0202817713c0d0140b0081a149c0d01407068560380c70340502c0202859039c0d014020041a1280e70340502c0205d27039c051440b0081805c0e70140b01c4305c0e031c0d0140b008074980e70340502c0249417039c0d0140105c341580e71404f0340502c1805dc0d0140b2b8ad05c0e7
  | 7, 0, 11 => 0x2fc051340228017039c0d0140b01c9205c1970340502c020050e039c0d0140b008072a42b70340502c070382b20dc360140201c171580e713c0d0140201c560adc0d0140b05c520380c70352c0d40705c34039c0d0140b01c172340c70140b008070cc0e051c0d0140b0081b0680e70740d0140b0600e031c0d4ac0b0080705c237034054a80201c17039c1d0340502c021b00e7
  | 7, 0, 12 => 0x3405008074cc56039c0502c070d03344c0e70340502c070680e20dc4f034050080706856713c0502c0201c4305dc0d0140201c174c80e70340502c0200417039c0502c0201cbb0cc0e70340502c074c434039c0d0140b0080705d307034050092f05c56039c0d0140b008070642b70346302c024b817039c0d0140205c4a0381e7034053f40b01c0e031c0d4b00201c174b40e7
  | 7, 0, 13 => 0x340502c0201c1a065c0d0140b008911480e73280d02c0206017039c0d01537004170d00e70343e02c0201c2e08dc0d0140b008591480e713c1d0340502c02061c0d0140b008174d80e70740d0140b2a807039c0d0080105c560ec0e70353502c0201c17039c0d0140b0c40105c0e702c0201c2e0ec33039c0d0140b0088c0382b721c0b2d80705c3b039c0d0140b009340382b7
  | 7, 0, 14 => 0x740d014ab00807039c0d0140b0088c0680e70340502c021fc2e039c0d0149a008072740e713c0d014fd02c0201dc0d0140b0081b05c0e70340502c024d01a039c1d0340502c5701c0e70480d0140b01c0e031c11014090080705c2471780d0140b01c0e0adc0d0140b0c40705c23721c0d014020041a039c0d0140201c650b80e713c0d0140b00817149c0d0140705c560380c7
  | 7, 0, 15 => 0x34050093d19417039c0d0140201c591580e7034054f00201c17039c0d4ec0502c0705c0e70340b008074c43b039c0d0153a008070680e71780d0140b01c1a039c4f034054187301c1770350a02c020600e0adc0d02c0201c850382b703435008070680e08dcbf03405008171280e70340b0080705d39039c0d0140201d381580e70349402c0201c17039c0d0140b2d00105c0e7
  | 7, 1, 0 => 0x350a02c020601a039c0d0140b0080705c1970340b008072141a039c4f0480d0140b0080770340502c024b817039c1d0340502c3801c0e703405008180b856039c0b008070ec3344c0e70340b00818038230adc0d0140b01c1703883713c0d0140201c17159c1d0340502c021500e7034050080724456039c110140b0080a05c24703405008010683b039c0d0140b0200201c0e7
  | 7, 1, 1 => 0x140b0080705d43039c4f0340b01c170d03b70340502c0223017039c0d014020041a0cc0e70340502c024d017039c0502c020614205c0e713c0d0140b0094105dc0d02c020601a0382370340502c2801c0e031c0d02d4001c174fc0e70340502c024142e039d3e0140b2c4170d00e7034052680216817039c0d0140b00807038d07035370080105c3b039c0d0140b008a005c067
  | 7, 1, 2 => 0x340502c0251817039c110140b008171482470340502c024a0640adc0d01432008070382b7034050081712856039c0d0140b0c48c05c0e70740d0140b008f7039c0d014022c4010680e74704f0340502c070d1c0d2e40b0081b05c0e70140b008010b833039c0d0140b008b805cb7721c0502cb600417039c0d0140b514170d00e7034052680205c52039c0d0140b008525100e7
  | 7, 1, 3 => 0x34050080105d4b039c0d4280b0081805c0e70340b0080721417039c051440b008070b80e70352c0d40200417039c0d01402004920680e70140b008f905c33039c0d02c0201c175280e7014ea0080705c33079c5013c0d0140b01c2e713c0d0140b0a00201dc0f0142d02c0201c0e70340502c0752434039cbf0144d0e00705c0e70340b5200201c17039c500340502d4701c177
  | 7, 1, 4 => 0x18c0b0080705c33039c0d014021fc170381e722c2d02c0201c0e0adc0d0140b008014c40e713c0d0140b00807221c0502c17148340cc0e70340b0081805c0e08dd3e02c022c4170ec0e7034052ac0206017039c0d0140b008e20b80e70340502c0738434039c0d0140b009280686470340502c0253017039c0d01432008070680e7034050d43801c17039d3e034050086505c0e7
  | 7, 1, 5 => 0x34050084405c52039c360140b01c170380c713c0d0140b01c0c0adc0d53c0b0080705c0e74704f0340b008070edc0d4b0350081b05c0e7034050081747856039c0d0140201cb805c1e70340b0094505c3b039c0d02d4e0080705c2370340502c0205d4d039c0502c020043344c0e70140b0090205c33039c110140201c171582470340502c0224c17039c1d03405008521580e7
  | 7, 1, 6 => 0x34050c80201c17039c0d01554008070680e713c0d0140b01c1a031c0d0140b0095305c0e70140705c3415833039c4f0340502c0105c347034b902c9901c42039c0d0140b008075480e7034055440201c17039c0d02c0201d490ec0e70340502c3806017039c0d0140b008181b40e7034054dc0205c4a039c8b0b40b008070680e70340502c0705d50039c0b0e80201c170cc0e7
  | 7, 1, 7 => 0x340b0081805c0e065c0502c0201c334380e7034b20e40201c17039c0d0140b0e00705c0670740d0140b01c34039c4f0d80502c0201c1771400d02c0705c3b039c0b008171483b0cc0e70340b004170ec0e031c0d014b20081805c0e72fc0d014021fc17039c0d02c0201ce10ec0e70340502c0244452039c0d0140b009101480e70340502c024a017191c050080710c6505c0e7
  | 7, 1, 8 => 0x34050080705d56079c0d0140201c1a4b40e70340b009010ec0e0adc0d0140b01c170188f7034050090500417039c0d0140b0080705ca170340502c0255417039c504700d0140b01c0e70140b0084324817039c0d0140b008a00b80e701402004170cc0e079c0d0143501c1a0d00e7034050086505c52039c0d02c0705c3b08c0c7034050c83101c17039c0d0f80b00817148237
  | 7, 1, 9 => 0x340502c0256c17039c4f0340b0080105c3b70346302c0201c37039c0d0140b004c005c0e7034050080744456039c0d0140b0095a05d5970340502c024d131039c0d0140201d101580e703405009051580e0adc0d02cd70081805c0e70340502c180d00e0adc0d014b20080705c06703405134020041a039c0d0140b0095805c0e70140b46c9205c33039c0d0140b0095705c0e7
  | 7, 1, 10 => 0x340502d5e05d5d039c0d014024141a1580e70340502c1806834039cbf0144d01c170d00e74704f0340502c02005c0d0140b008075700e70340502c180b80e031c0d0f80201c171582370340b009010683b039c0d0140b404170d00e713c0d0140b01c17031c0d0140b01c910380c70080705c560ec33039c0502c3101c170cc0e70340502c020b86c039c0d0140b01c590380c7
  | 7, 1, 11 => 0xd8052680201c17039c4f0340502c0201c5970340502c0201d63039c0d0f805008010680e70356202c0705c23031c0d0140b01ce70d00e703435008070683b039c0d0140b008015240e70340502c0205d61039c0d0140b4056005c0e72fc050080105c33039c0d014021fc171580e70740d02c0201c3b039c0502cb401c170cc0e70340502c1757c34039c0d0140b008181080e7
  | 7, 1, 12 => 0x340b0090105c3b039c053a8300080705c1e70340b0081805c0e599c0d0140b0041708c0c70000d014010683403980d2e44002c0705c0e70340502c0206165039c0d0140b05c4a0380c703c0d0140b01c34039c500340502c0105c0e713c0d0140b008180b9c0d02c020603b0382b70340502c02004e1039c0d00c0b01c170d00e70340502c0201d64039c4f0340502c0201c917
  | 7, 1, 13 => 0x340502c025a417039c0d2e40b008181080e70340502c025a017039c0d02c02060174780e70340536c020041a039c0d0149a01c170380c70140b0c00201c0e0adc051440b008171480e70340b0081757c3b039c5013c0d0140b05c5270340502c6f05c52039c0d02c020601a0ec0e7034050090505c56039cbf1340201c170ec0e70340b008070ed67039c0d0140b060170d00e7
  | 7, 1, 14 => 0x3405008012f81a039c0d0140201c175b40e70340502c174780e031c0b0c03a0080705c0e70140b0c00201c1a039c0d0140b0e0070b80e70340502c0705c34019c0d0140b248175b00e70340502c020616b039c0d0156a0080705c0e70440502c0705c24031c1d0340502c520380c70340b0080739c3b039c4f0340502c0205c4a70340502c021502e039c050080105c560cc0e7
  | 7, 1, 15 => 0x340b0081805c3b039c0d0140b008e001c0e7034055b82800807039c0d014b2008070b80e713c0d0149a0080705dc0d01435008010680e7034980140b01c0e0adc051440201c171580e70000d008010683b0398bf03405008010dc0e703405418020041a039c5013c0d0140705c5674b0350080705c33039c1d0340502c020040e734c0502c022c417039c0f0340b008070ec0e7
  | 7, 2, 0 => 0x340502c9901c17065c4f0340502c0205d1e70340502c0206171039c0d12c0b0080705c0e70140b0080705d70039c0d2600502c070680e71404f0340502d4105dd1c0340502c020600e7034b902c9900417039c0d2e40b060170d00e70340502c0205d6f039c4f0740d0140b0085270740d014071580e031c110140b008071642470140b008074c433039c0d01402388171580e7
  | 7, 2, 1 => 0x340502c02004e7039c0d0140b008f20b80e70340502c074440e031c0d0140b0097305c0e70340502c074400e031c1d0340502c0703883713c1d0340500807159c0d0140b008075c80e713c0502c0705c340cdcbf0144d0080105c0e70340b0080705c3b019c0d014350081b0680e70740d2500b00807039c054dc02004170cc0e7034051100705c0e031c1d0340502c0206c0e7
  | 7, 2, 2 => 0x34050080105c0e5d1c0d0140b1fc170380c70740d0140b0088c039c0d01402280171580e70740d0140b00934039c0f0340502c020040e70140b0c0b401c17039c0d014020041a0382470356202c0206017039c0d01407194170380c70340302c0200417039c4f034050084401c1770343e02c0705c23031c1d0340502c0201c197034050082e14856039c0b01c170ec330380c7
  | 7, 2, 3 => 0x3405008071580e5e9c0d2580b0080705c0e70340b01c8a05c3b039c4f02c0201c170ec3370357902c0201c17039c5e0740d0140b01c0e70340b008075681708dc4f0340502c0201d117034b90140b15017039d780340502c0201c0e75dc0d0140b00807039c4f0340502c0201d107034b902c9901c17065c0d0140b0097605c0e70340502c025d417039c00034050081a1280e6
  | 7, 2, 4 => 0x340502d0505c0e031c0502c0201d490cc0e70340502c0200417019c4f0340502c021fc1770740d4280b00818039c1d0340b008072140e75f40b0080705d7c039c0d0141805c560380c70340502c0201c192d5d1c13c0502c0201c3370340502c025ec17039c8b0b40b0094505c0e713c0d0140201c6505dc0502c02514170cc0e703405008171b056039c0d0140b0080705c557
  | 7, 2, 5 => 0x340502c7301c17065c0d0140b008070b02b70140b0c00201c17079c0d02c02060176140e70340b1140705c3b039c0d02c02610170ec0e70740d0140b60c07039c0d0158202c0201c0e7034056040200417039c0d0140b008070381470340b6000201c17039c0d014ab008171480e70340502c0201c0e001c0d014025fc171580e70340502c0201d7e039c1d0340b00818038237
  | 7, 2, 6 => 0x140b01c170cc23031c0d6280b0080705c0e7034056240201c17039d88034050a00201c0e70350d0140b01c34039c0d0140b0601703883713c0d0140206017159c0d0140201c1761c0e76184f0340502c0201dc500140b01c170cc0e70340502ca700807039c0d0140b0088c39c0e70140b004170cc0e031c360140b008e205c0e70340b0d40705c23031c0502c0201ce10cc0e7
  | 7, 2, 7 => 0x34052c80205c52039c0d0140b0048a05c0e713c0502c02004170cdc0d0140b388170380c76300d0140b0092805dc1d0340502c024a06470740d0143200807039ca80340502c0201c1770145102c0705c0e031c1d0340502c0209c0e70340502c0262c17039c4f0340502c024141770340502c0206017065c0d0140b0e0171480e70340502c070d113039c0d01402264010680e7
  | 7, 2, 8 => 0x34ba0140b00807039c4f0145102c0201c1770340502c0217017039c0d4340b008070ec0e70340502c0264017039c1d0340502c0201ca170340b01c173483b039c0d0143801c171580e70340502c0705d8f039c0d014ea008070782b70340b0080705d8e039c5e0340502c1805c0e7034050085405c56039c0d0140b0089f05c0e70340502c076340e031c0d014070041a0d00e7
  | 7, 2, 9 => 0x340502c024080e0adc4f0740d0140b01c0c70340502c4500417039c0d0140b00818039937034ea0e80201c17079c0d014ea008070681e734c0502c022f817039c4f0340502c023881770346302c0201c0e0adc0d02c022141805c0e70340b008070ed13039c0d0140b008176480e70340502c520d00e0adc050d40201c1a0cc0e713c0d0140b0099101dc0d0140901c170d00e7
  | 7, 2, 10 => 0x340502c0266417039c0d0140b008070501e70359802c0201c17039c0d0140b028170d00e70340b0e80201c0e0adc0d0140b0099705c0e70340502c1a14834039c0d01596008070680e70340b0099505c3b039c0d4b005008010680e70340502c2e1480e031cb902c9901c170cc0e7034050080105c24079c0d2e40b0081805c1970140b008180cc0e0adc0d0140b008076500e7
  | 7, 2, 11 => 0x4100d0140201c56039c4f0359c0140b0080770340b0e80201c1a039c0502c0205d5f0cc0e70340566c0201c1a039c0d014070d0560382b70140b0081806833039c0d0140b280170380c703405008442c417039c0d0140b009020680e70340502c0266817039c0d008070041a0ec0e70140b0090105c33039c0d014320080739c0e70340502c0210852039c0d18c0b008070680e7
  | 7, 2, 12 => 0x34052c80201c5b039c0d014023c8171580e70340501c1a0d056039c0d014021cc010680e7034053a80201c17079c0d014320081805c0e70140b0080739c33039c4f0340502c020b85270340501c2e1580e031c0502c0710c170d00e70340b008520ec0e0adc0d0240201c170ec0e70340502c0242417039c0d6784902c0201c0e70340502cae24817039c0d02c0201d9d05c0e7
  | 7, 2, 13 => 0x740d0140241456039c4f0340502c0228017703c0502c0201c33039c0d0140b0081767c647034051b80b01c17039c1d0340502c180d00e70340502c0105cd2039c0d0140b0081b0b80e700c0b0080705c33039c0d014020040e0782b70740d02c024043b039c0d0140201c421580e70340502c0235417039c0d0140b05c6c0380c703405009280041a039c0d015540081757c0e7
  | 7, 2, 14 => 0x34053f40b01c34039c0d0140b1bc174780e70340502c0200513039c0d0140b0090205c0e70140b0240201c17091c0d014026800705c0e70340502cdb01d6b031c00014020041a0cc0e6034052680238817039c0d02c02028170ec0e70346302c0201c17039c0d02c02068520ec0e70340502c024a017371c0d0140b46c920382b70350d0140b00801039c0d0140b05c520d00e7
  | 7, 2, 15 => 0x340502d1b2481a039c0d02c3a0080705c0e7034050081844056039c0d014021949205c0e7034053a8b401c17079c0d0140b01c2e03883713c0d0140201c2e159c0502c30008073840e70340b01c8522817039c0d008071583b0382b70340502c3101c0e0adc8b0b40b0081805c0e703c0502c0201cb1039c0d0140b008176840e703405008010680e079c0502c02060170cc0e7
  | 7, 3, 0 => 0x340201c1a1583b039c0d0140b0c4070680e72fc0d014020040e0adc4f0340502c600080770340502c0201c17119c0d0140b009054400e7034052c89501c17039c0d0140705c341580e70340502c0201c0e2cdc0d0140b2d0070382b702c0201c4305c3b039c4f0340502c1805c0c70340502c0201c2e065c0d02cdb01c170ec0c70340502c025ac52039c4f0340502c0205c6c7
  | 7, 3, 1 => 0x340502c0201d0e039c0d02c3a2d00705c0e70340502cb401c1a039c0d02c02184170ec0e70340b008171483b039c1d0340b008180ec0e7034052ac0705c0e031c0d0140b008d805c0e70340502c022302e039cbf0144d008070dc0e70480d0140b01c34039c0d02c0217c170ec0e70340502c024d02e039c0502c0201c170cc0672fc0d18c0200417039c0d0140201c1a1280e7
  | 7, 3, 2 => 0x2e40b0081805c33039c0d0140b008070506470340502d2822817191c0d6880b008174780e70340502c5405c0e031c0d0140b009711480e7034050080106c1a039d1c0340502c021480e70740d12c0b00807039c0d3f40b008070ec0e7034050080105c0e079c0d0140201d6b1580e71780d0140b01c2e039c0d01435008070dc0e72fc0d014020041a039c0d014090080105c0e7
  | 7, 3, 3 => 0x480d02c0201c3b039c0d01402004560382b70340502c0206037039c0d0140206c170381e70340502c2801c34039c870140b2d8070382b70340502c0201da4039c3e1440b0080705c2370340b008180b80e08dc0d0080705c560ec0e70340502c0768c34039c4f034052ac0201c1770350a02c020602e039c0d4187301c170ec0e70340b008072142e039c0d2e40b0607705c0e7
  | 7, 3, 4 => 0x35a902c0205c52039c4f0340502c3801c1770140b0084300417039c870140b2d8070680e70340b0093d21417039c0d0140b36c0105c0c7035a802c0201c17039cbf034050080105c0e713da70340502c0705dc4f0340502c021501770340502c0269817039c0d0140201d711580e70340502c0205da5039c0502c07228170cc0e74700d0140201c56039c0d014b201c170380c7
  | 7, 3, 5 => 0x3405008010680e191c0003405008010dc0e613c0d014b20080705dc0d01432008070b80e7034050080105dae039c0d0140201d261580e7035ad0080705dac039c0d4b0350090205c0e70340b01c176ac3b031c0d0140b008070dc06713c0d014ef02c0705dc0f0140b1340201c0e7034050080106856039c360140b008071080e7034056a80201c17039c0d4b035008070382b7
  | 7, 3, 6 => 0xd02c020601706580d0140201c566cc0e70340502c026c817039c0d02c28008070ec0e7034053f40b00801039c0d6c40b0080705c0e70340502c0237817039c0d02c020601708c0c7034056c00201c17039c1d0340502c0201c5572fc0d0140206c17039c0502c4501c170cc0e70352c0d40201c1a039c0d0140b009af05c0e70740d2580b00807039c0d0140b009280b8647
  | 7, 3, 7 => 0x34050080105c56039c8b0b40b008070b80e7034056e40201c1a039c0502c4d0080705c0670d80502c0705c34039c4f0340502c070d02b7034054187300417039c0d0140b009b805c0e7034056dc0201c17039c0502c0201c176d82470340502c071080e031c0d01417148560380c7034056d40b01c17031c0d01537008010382b70340502cf205c0e031c0d6d0350080705c0e7
  | 7, 3, 8 => 0x13c0d0140b01c1a0d1c0d0140b01c176fc0e7035b402c0206017039c0d0140b0093d11c0e7034050240201c25039c4f0340502c070b80c7034050080705dbe039d3e0340b0088505c0e70340b01c3b0380c0adc0d0140200417039bd70480d0140b00801039c0d02c0201c176f00e7034054dc020041a039c0502c300081805c0e70340502c0201dbb039c0d0140b009ba05c0e7
  | 7, 3, 9 => 0x340b01c1a0ec0e031c0d0140b00817148197034057080b00807039c0d0140b04c0201c0e70340502c0256817191c0d0140206c171580e70340502c0270418039c0502c0705cd20cc0e70340302c025d417039c0d02c0105c340ec0e70340502c0201dc0039c4f0340502c0201c4270352c0d40201c17039c0d0140b05c5203883713c0d0140205c52159c4f0340502c023c8177
  | 7, 3, 10 => 0x34050080705cbc039c0d0140b009450382b70340501c171580e20dc1d0340502c0227c0e7034054dc0200417039c0d01432008072900e70d80b0080705c3b039c4f0340b008070ec2b70140b0084305c0e191dc6034050080105c0e703405009c505c56039c0d014022d8010680e70340b2640705dc4039c0d02c0270c1805c0e74f80502c022c40e0adc0d2600502c1805c0e7
  | 7, 3, 11 => 0x35c70080705c56039c0d0140201c1715819713c0d0140b01c170d1c0d02c024042e0ec0e70340502c0724434039c0d0140b01c590d00e70340502c0205ce8039cca0340502c0705c0c702c0201c4321417039c0d0140b0080726c0e74544f0340b0081805dc5e0340502c171480e74f80502c022c41a039c0d02c025681805c2370340502c075ac0e031c0d0140b0a0020040e7
  | 7, 3, 12 => 0x340502c0201c17725c0d02c0705c3b0380c7034050088c05c56039c0d0140b009025240e70340b0088505c52039c0d014024d0171580e70340502c0205dc8039c0d0140b009450680e70340b008013a417039c0d014024142e1580e70340502cf000818039c0d014ea008073841e703405418734d017039c0d0140b0602e0d00e713c0d02c0201c1a0edc05008070041a0cc0e7
  | 7, 3, 13 => 0x340502c0708c0c0adc0d0140b0081772c0e7034b9014020041a039c0d0140b008210600e71780d0140705c56039c0d0140b01d710380c71400d0140b01c0e0add1c0340502c070380c70140b008520cc0e0adc0d0140b0081803814713c0d0140b008075adc0d0140b0040e0302b7014090080705c33039c0d0149a008071080e70340502c0201dca039c0d0140b00852039937
  | 7, 3, 14 => 0x1400d0140b01c1a039c0d02c0201c590ec0e70140b0080a05c33039c0502c02068520cc0e70340502c010680e031c0d0140b008c101c0e70340502c02060bb039c0d02c3a008073840e70340502c1712834039c0d0140b33c0705c1970340502c0201c0e749dd10140b008177400e70340502c0205dcf039c0d015ce0080705c0e70340502dcd01c17039dcc034050080105c0e7
  | 7, 3, 15 => 0xd80502c0200417039c4f0340502c020042b703402060171580e08dc0d0140b0094505c0e70340502c2a00807039c0d02c020602e0ec0e703405008071580e64dc0d0140b01c1a08c0c70340531c0201c17039c0d015d40080705c0e70140b0092810c17191c4f0340b0080705c3b70340574c0200417039c0d02c0201c910ec0e70350a0081805c56039c0d00807214171580e7
  | 7, 4, 0 => 0x340502dd701c17039c4f0340502c020041a70440502c0705c34091c1d0340502c520d00e7034057580201c17039c0502cdb01c170cc0c7034052680705c34039c0d01432008171480e700c0b0080705c0e091c1d0340502c023e40e713c0d0140b008075c5c0d015540081a1480e70740d014ea00807079c0d0140b7541805c0e74704f0340502c0201dc0500807158330382b7
  | 7, 4, 1 => 0x140b0081714833039c0d02c0205c4a0ec0e70340502c0105c0e031c0d0140b009db05c0e70740502c0206033039c1d0340502c024080e70340502c023c418039c0d0140b05d1e0d00e70340502cc300807039c0d014ea0080705c0670340502c0276817039c0d0140b009d905c0e70140b0c00201c2e039c0d0140b009d805c0e70740d18c0b00807039c0500807068560cc0e7
  | 7, 4, 2 => 0x340502c0277417039c0d0140b009010382b70740d014070d056039c4f0340502c171480c71440b0080705c0e08dd15035b502c0201c1770340b0081805dc4039c0d01402440521580e7034050092805c56191c0d2e40b264070382b70340502c0705c23031c1d0340b0e80201c0e722c2d02c0205c52039c0d0140201c177700e7034050082705c56039c500340502c0705c0e7
  | 7, 4, 3 => 0x340502c0200491039c0d0144401c170d00e70340502c0200459039c360140b0080705c1970340502cb401ce1039c0d0140b009e005c0e7034050090505ddf039cbf18c4d0080705c0e703405009de01c17039c0d2e40b264070680e7015061cc0705c33039c0d0140b06c170380c72fc051340201c0e0adc0d2680201c170ec0e7034980140b01c2e039c1d0340502c0201c467
  | 7, 4, 4 => 0x340502c17149e3039c0d02c0205d1e0ec0e721c0d2e40b06017039c0d0140b009010680e70340b0081805c0e175c0d0140b008177880e722c2d0080705c56039c1102c0201c170ec2470740d02c021483b039c050080705c560cc0e7034050c8021ac17039c0d0140201c010dc0e713c0d0140b0080105dc0d0140b7840705c0e70340502c07228bb039c0d0140b0095f0382b7
  | 7, 4, 5 => 0x2c0705c340ec33039c0d014ea0081805c1e7034050080757056039c0d0140b01d110d00e70740d0140b46c92039ceb034053a80201c1770340502c0744034039c0d00c0b008070382b70340502c020695f039c4f0340501c171580c72fc051340201c1a039c0d0140b0080705c4870340b0080706017065c1d03405008010381e7034057900201c17039c120140b008070cc0e7
  | 7, 4, 6 => 0x346302c0206017039c0d0140b4d0170380c70340302c0201c1a039c0d7a40b0080705c0e7034051e40201c17039c0d7a00b0080705c0e70340501c6505c34039c0d0140b0080779c0e70740d008071583b039c1d0340502c3101c0e70340502de601c17039c0d0f80b01c170d0237034050080105c0e019c0d0140b01c170640c713c0d0140b0081b05dc0d0140201de505c0e7
  | 7, 4, 7 => 0x352c0d40201d49039c1d035a802c0201c0e70140b0a00201c33039cbf0740d014020040e70340502c0240417039c1d0340502cb401c0e713c0d0140b01c1720dc0d0140b35c0705c0c7014300080705c0e079c0d0140201deb1580e713c0d4ec0502c0705dc0d0084401c170ec0e70340502c7f05c34039c0d0140b008371480e70340502dea01c17039c0d0140b230170380c7
  | 7, 4, 8 => 0x13c0d0140b0093405dc0d0140b009ed1480e703405060170d056039c0d02c0201d110ec0e70350a02c0205c6c039c0d02c0201d100ec0e70346302c0201c17019c0d0090105c560ec0e70340502c0705c0e335c0d0140b0080405c0e70340502c0201c060adc0d0140b0081757c0e7034052680200417039c0d0140b009ec05c0e70340b0086806017039c0d02c3a0081805c0e7
  | 7, 4, 9 => 0x34050c00201c17079c0d015f10080705c0e70340201c6505c3b039c0d0140b0e0a005c0e713df00340502c0201dc0d0140205c4a57c0e70340502c070380c64dc0d02c0205c6c03823703405008070dc56039c0d7bc0b0080705c0e703405008444a017039c110140b0080105c24713c0d0140b0088c05dc0d4280b060170380c70340502c0705dee039c0d02c07214170380c7
  | 7, 4, 10 => 0x3ac0d0140200417039c0d0140b008184380e7034b902c1824817039c5e13c0d0140b01c1770340502c0238842039c4f0340502df30080770340532c0b00807039c0d7c80201c170ec0e70340502c0201c14031c1d0340502c7d01c0e70140b01c330380c0adc0d00c0b0080705c0e70340502c0201c1a019c0d0140b414170d00e70340b0601703823031c0d2e435008070680e7
  | 7, 4, 11 => 0x13c0d4280b0081805dc1d03405008011580e713c0d02c0201c8505dc0502cb601c177e00e7035f702c0201c17039c0502c07068330380c70340502c0206017039c0d7d80b0081805c0e77d40502c022c417039c0502c0105c340cc0e7034b902c020600e0adc0d0140b009f405c0e70340502c0208817039c0d0140b24c170380c70340b0087f05c3b039c0d0140b0c40739c0e7
  | 7, 4, 12 => 0x34050c80705c0e031c00034050081b0680e60145102c0705c34039c0d3680502c0705c0e70340502c2705c0e031c0d0081805c560ec0e70340502c3106017039c0d0140b01c8a0382b713c0502c0201c330adc4f0340b0081805c237034b902c020601a039c0d7e40b0080705c0e713c0d0140b0080764dc0502c30008171480e70340b0e40201c17039c3602c350080705c0e7
  | 7, 4, 13 => 0x3405008010680e031c0d0f40b0081b05c0e70340502c0200510039c0d02c020f0170ec0e70340502c072281a039c4f0140b008070683370340502dfc01c17039c0d0140b2d01805c0e70340b0090505c3b039c0d0140b388170d00e70340502c0201c17019c0d02c0201c177ec0e7034052680201c17065c0d0140b4a0170306470340b009fa01c17039c1d0352c0d40201c0e7
  | 7, 4, 14 => 0x34053a80201c2e079c0d2e40b0081805c0e70340501d101580e031c4f034050c80201c1770740d0153700801039c0d014021940105c0e70340502c4501c0e0adc0d0140b560170380c722c2d02c0705c0e031c0d0f80b0080105c23713c0d0140b0082705dc0502c0705c330380c702c02004170ec33039c0d2600502c171480e7014300080705c56039c0d0140b008014440e7
  | 7, 4, 15 => 0x340b008e205c3b039c0d18c0b008070b80e70340502cf000852039c504704f0340502c077034980140705c56039c0d0140b0b8520d00e70340502c027fc17039c0502c022c417038a970340502c4501c1a039c0d0140b0609705c0e77d40502c027f817039c0d0140b008177f40e71440b0080705c3b039c4f0740d0140b01c3471404f0340b01c170edcbf034050080105c067
  | 7, 5, 0 => 0x340502c021480e051c0502c0201c432ec0e70340502ca005c34039c4f03405008074405670140b008180b833039c870140b2d81805c0e70340502c0205e01039c050240201c1703824713c8b0b40b0080705dc0d0140b009020b80e713c0502c0201c170cdc1d0340b01c3b0380c70140b0080724433039c0502c0201c590cc0e70340502c0201c17801c260140b0080705c247
  | 7, 5, 1 => 0x35ad008070683b039c760340502c0201c0e70340502c0261017039c4f0740d02c0201c3b7034050080105e04039c0d02d0105c3b0380c70340580c0201c17039c0d0140b05c6c0d00e70340502c022ec52039c0d014f0008071580e70340502c021f00e051c0d4b0350081805c0e70340501c2e0d056039c0502c02028170382470140b0080705e02039c0d02c3a008070b80e7
  | 7, 5, 2 => 0x3405008010b80e079c052700b01c170380c70140b008180cd13039c0502c0201c3303a0770340502c0205e06039c0d0f80b0088c05c23703405008071580e051c0d0140b01c370380c70340b008171b11e039c26034050080105c0e70140b0081712833039c0d0140b008184c40e70340b0082e1483b039c0d0140b008018140e703405414171580e031c1d0340502c025140e7
  | 7, 5, 3 => 0x740d0140b0040e031c0d008070b8560ec0e70340502c3101c2e039c4f034050090505c5670340502c023c452039c4f0340502c1805c34713c0d02c02404170edc0d0140b01c178240e70149a0080705c33039c0d014021941703864703405008072ec56039c051440b0080105c0e70340502d1b2482e039c5013c0d0140b0041770340502c0282017039c0d02c02280170ec0e7
  | 7, 5, 4 => 0x340502c0201c0e831cbf03405008010b80e70360b0d40201c17039c0d0140b2d0070b80e78280502c022c417039c0d0140b008b805c647034052ac0705c34039c0d02c1805c3b0380c70140b0081747833039c1d0340502c0708c0c7034050240201c0e0adc0d008072146505c0e70340b008171b03b039c500740d0140b01c0e713c0d0140b008070ddc1d0140b008520cc0e7
  | 7, 5, 5 => 0x480502c0201c0e091c0502c3001c170380c7034052b8020041a039c0d01435008075240e7074050080715833039c4f0740d0140b008017034d90140b00807039c0d0e80201c170381e70340502c5405c34039c0d0140b0080a0382b703405008f101c56039c0d014280080105c0e7034050240201c1a039c0d02c022149205c0e70340502c0283417039c0d0140b01c170500c7
  | 7, 5, 6 => 0x34e30140b00807039c0d014b201c170d00e70140b0080710c0e0adc0d0140b008e205c197034050092819417191d1c13c0d0140b0081870340502cdb01c0c0adc0d0140b00a1005c0e70340500a0f05c56039c0d0f8320080705c2370340502c020281a039c050084401c170cc0e70340502c0283817039c1d0340502c0201c48713c0d02c02060170edc8b03405008010680e7
  | 7, 5, 7 => 0x740d2e40b26407039c0d014020042e1580e72fc0d0e80201c17039c0d014090080705c0e70740d0147900807039c0502c0201d110cc0e713c0502c300080705dc051340201c170380670356202c1805c0e031c870140b2d8070b80e70140b0080744033039c0d0140b008185240e70340b008078443b039c051440b0088c05c0e7034053a80205c52079c0d2ac0201c170ec0e7
  | 7, 5, 8 => 0x352c0d40201c2e039c0d0140b00a1505c0e71400d0140b06017039c0d02c3801c170ec0e70740d0140b00901039c0d0140b008183840e70140201c6505c33039c0d0d40201c178500e784c0d0140b00807051c0d0140201c1b0680e70f80b0080705c3308dc0d02c02150170ec0e70140b0080710c1a039c0d18c0b008171480e70340502c0284817039c0d0140b36c070680c7
  | 7, 5, 9 => 0x340502c0710834039c0d01417148341580e7034b20080705c3b039c0d0140b008078600e70340502cf205c34039c0d0140b00a1705c0e713c0d2600502c0705dc0d015061cc070382b70361602c0206017039c1d0340502c0257c0e70340502c0202817039c0d02c3a008171480e703405008f905c56039c0d0140201c652400e70340502c1805c23031c0502c021fc170cc0e7
  | 7, 5, 10 => 0x343a0080705c56039c0d0140b008524380e70340502c0216817039c0d0140b0090005c0e70340546c020041a039c0d01537008010b80e7034054187301c1a039c0d0140b01c0e0500c7014020601715833039c1d0340302c0201c0e7034050090205c56039c0d014027781805c0e7034050080786c17039c0d0140b00a1a05c0e7034630080705c56039c0d0140b008078640e7
  | 7, 5, 11 => 0x14510c80201c17039cd303405008010680e70340502c0205c62039c0d0140b0086105c0e7034050090544056039c0d0140b008171480e70340502c072ec0e031c1d0340502c020600e713c0d0140b3c00201dc4f0340502c070b83470340502c0217c17039c0d014ab0080105c0e70340b01c340ec0e0adc0502c02414170cc0e70340502c0287417039c0d0140b8709205c0e7
  | 7, 5, 12 => 0x340b008071083b039c0d0140b0087c05c0e70340205c521583b039c0d0140b0c4171480e713c0d0158202c0201dc4f0340502c0201c1470340b008f205c3b039c1d034da0140b01c0e70340b01c1a0d03b039c0d0140b008073900e70340b01c2e0ec0e031c0d014ea008070785870361f02c0206017039c0d0140b01c240302b70340502c0287817039c0d01435008180680e7
  | 7, 5, 13 => 0x34058900201c17039c0d0140201c171580e70340502cb405c52039c4f0340502c0201cbb70340502c0201c1788dc5013c0502c0705c3370740d0140b00807019c0d02c0206c170382370340502c0288817039c0d0140b0e00105c0e703405008071590e039c0d2e40b2641805c0e70340502c022b017039c0d016210080105c0e7034050080705e206f5c0d02d400081805c0e7
  | 7, 5, 14 => 0x34980140b89c17039c0d0140b009450b80e7034058980201c17039c0d0143101c171580e70740502c070cc0e031c4f0340b008070b83b7034052c80200417039e250140b0080705c0e70340502cf101c0e031c0502c02388170cc0e70140b0080119817039cbf0144d0081805c0e703c0d0143500807039d3e0140b008b10b80e70340502c075ac34039c0d0151b248171580e7
  | 7, 5, 15 => 0x3c0d0140b00818039d1c0340502c070d00e70340502c0705dab031c0d0140b004340382b7034052d00705c56039c0d00c0b0081805c0e7034058a40205c52039cbf0144d0080705c0677300d016280080705dc0d0140b0086b05c0e70340b01c170d03b039c0d0140b0081839c0e70340502c0250417039c1d034b902c020600e7034052380b00807039c0d0140b01c170b00c7
  | 7, 6, 0 => 0x340502c2800807039c0502c020b8520cc0e721c0502cb605c52039c0d0140b0042e0380c70340b008075ac3b039c0d014020040e0785870740d0140b01c8a039c4f0740502c0201c337034050d40201c17019c0d02c07580170ec0e7034350080705c0e235c4f0340502c023c40770340502c075c434039c4f03405008010680e70340502c028a852039c0d02c0223017038237
  | 7, 6, 1 => 0xf03405008010398360140b008070680e70340502cf905c0e031c0d014ea01c170780c70340b008073a417039c0502c02280170cc0e78b00d0140b1a407039c0502c300087f05c0e70340502c0201e2b039c0d0140b01c2e08c0c70340502c0200442039c0d2e4351cc0705c0e70340502c0106834039c500340502c070b80e70340b060170d121039c360140b008070382b7
  | 7, 6, 2 => 0x340502c024c452039c0d02c0201d710ec0e70346302c0705c0e031e300340502c0211c0e70140201c2e15833039d1c0340b008070ec0e721c052d80705c56039c4f0340502c020042e7034050080105e2f039c0d02c020043b0382b70340502c028b817039c1d0340502c4501c0e7034058b40201c17039c4f0340502c026681770340502c0206017019c0d4b035008171480e7
  | 7, 6, 3 => 0x340500a3400417039c0d0140b008078cc0e72fc120140b00807039c0d02c3a01c170380c713c0d0140b008f905dc0d02c020041a0ec0e71400d0140b01c17031c0d0140b004170d00e70340502c0201e32039c0502c1805c330380c70140b008520cd13039c0d0140b408170380c7098051340201c17039c0502c0205c6c0cc0e7034b902c7306017039c0d0147301c178c40e7
  | 7, 6, 4 => 0x340502c024bc17039c0d0140b0608a05c0e713c0502c02060170cdc05008071583344c0e70340502c1b05c34039c4f0340502c02408177034b902c9901c2e039c0d0140b008015ac0e70340502c0201e35039c0d0140201d311580e713c0d18c0b0080705dc0d0140b00807108197034320080705c0e08dc4f0340502c17148347034054187301d31039c00034050080105c066
  | 7, 6, 5 => 0x340302c4501c17039c1d034050a0020040e7014ab0080705c33039c0d0140b008a00dc0e70340b0e8028dc17039cbf0144d008070b80e703405004170381e031c1d0340502c070500c70340502c0201d33039c4f0340b0e80201c1770340502c074380e031c0d0140b009010b80e70740d0140b01cd2039c0d02c171483b0380c78d80d0140200417039c00014300080705c1e6
  | 7, 6, 6 => 0x340502c0201d38039c4f0340b008171483b70000d02c1805c2303180d0140b1141805c0e70340705c560ec0e031c0502c02150170cc0e70340502c0705c34065c0d0140b008015c40e70340502c021280e0add1c0340502c020040e70340500807194bb039c100140b008070381e7074260140b00807039c4f0340501c170d05670340502c020b95f039c0d02c02004170ec0e7
  | 7, 6, 7 => 0x8ec0502c0201c17039c0d0140b0081a1280e70b40b0080705c0e0b1c0d0140b008078e80e74704f0340502c02149c0d0140b0080705e3970340b0081b05c3b039c4f034050080105c1e70340502c8c05c34039c0502c3801c170cc0e70340502d3405c34039c0d0140b008078e00e713c0d0140b00807439c0d00c0b008070b80e71380d0140b0080705dc0d014bd02c0201c0e7
  | 7, 6, 8 => 0x740d0140b00a12039c0d8f80b0080705c0e70440502c0201c240adc1d034050240201c0e74f805008b105c56039c0d0140b00a3705c0e7034052240201c17039c0d0140b009491480e70340502c0205e3d039c0d0140b0080705cee70340502c021f817039c4f0340502d1b2481772fc0d0140105c0e031c4f0340502c0201c1770340502e3c01c17039c0d0149a008070382b7
  | 7, 6, 9 => 0x340502d4c05c34039c0d02c0201c170ec1970340502c0201e3f039c500340502c171480e74704f0340500807159c0d4280b060170d00e70340b01c8505c34039c0d0140b0082901c0e7034050094505c56039c0d0140b008e11480e7034052680201c1a039c110340502c0201c1470340502c024780e0adc0d02c0705c3b03883713c0d0080705c560edc4f0340502c3101c177
  | 7, 6, 10 => 0x340502c020691e039c0d0140201d491580e70340b0093405c3b039c0d0140b060173480e70140b01c340cc0e0adc0d014022e0010680e7034059000200417039c4f2fc0d014020041770340b060170d00e08dc4f0340502cb401c1770340502c1714823031c110140b008070682470340502c0201c2e019c1d0340502c020280e70340502c070d00e64dc0d5880b0080705c237
  | 7, 6, 11 => 0x740d0140b36c07031c5e0340b01c170ec0e73280d0f80b0080705dc0d014090080405c0e7034050080738456039c0502c070b8330380c70340502c0206113039c0d0140b0092805ca97034050080705e45039c0d0140b01e440380c70340502c0290c17039c0d0140b008171280e70350d0140b00818039c0d02c02230170ec0e7034059080200417039c0d9040b0080705c0e7
  | 7, 6, 12 => 0x3405008180041a039c0d0140b09c170d00e7034059080206c17039c0d0140705c569240e70340502c3801c37039c0d0149a0080705c0e70340501c1715823031c0d02e4801c170ec0e7034b902c020602e039c0d0140b00a4705c0e70340502c0201c17919c500340501c171580e70140b0080710833039c0500817148560cc0e703405004171580e031c0502c07068340cc0e7
  | 7, 6, 13 => 0x2c0201c3b0cc0e0adc0d0140201c179300e7034050d40206852039c500340502d4105c0e70340592c0201c17079c4f0340502c026e0177034050080105d5f039c0d02c0201c3b0399370440d014020041a039c0d0140b4a0170d06470740d0140b00852039e4a0b40b0080705c0e70352c0d40705c0e031c0d0143201c170d00e7034030240201c17039c0d1240b0081805c0e7
  | 7, 6, 14 => 0x740d0140b0087c039c0d0140b0081793c0e70340502c0105c0e20dc4f034050080105c567034057840705c56039c0d0140b00a2705c0e70343e02c0201c230adc0d0140b01d310380c7034053a8021fc17079e4e0340502c0201c0e7000050240201c1709180d0140b01c8a0b80e713c0502c0201c2e0cdc0d934350080705c0e713c870140b2d80705dc0d0140b008174780e7
  | 7, 6, 15 => 0x3c0d0140201c01039c0b008070683b0cc0e722c2d02c0705c34039c0d0140b0087f0382b70740d015061cc07039c0502c0705c340cc0e70340502c0200417065c0d014020601b0680e7034053b40201c17039c0d2e40b264171480e70340302c0202817039c0502c070cd130380c70740d0140b008ac039c0d014090081805c0e7034050080106834039c0d0140201c650382b7
  | 7, 7, 0 => 0x34320080705c3b039c0d02c3a0087f05c0e70340502c021fc1a039c4f0340502c0201d3170340502c4501c2e039c0d016510080705c0e70340b0082705c3b039cbf0144d008171480e703405008071941a039c0d0154e0080705c1e70340501d100d056039c0d0f80b008070682370740d0140201c56039c4f0352c0d40201c1770340502c0705e50031c0d01537004170380c7
  | 7, 7, 1 => 0x340502e5701c17039c0d0140b01c171740c70340502c0239c52039c0d02c0201e560ec0e70740d02c070d03b039c0d014020621b05c0e70340502c0201c17955c0d2e49901c171580e71780d0140b00417039c0d01402060560382b713c0502c0201c3344dc0d9500b0081805c0e70340502c0294c17039c0d0140b008179480e70140b008075ac33039c0d02c024a0170ec647
  | 7, 7, 2 => 0x34050081806856039c0f0340502c021480e70340b0088500417039c0502c0210c1805c0e70340502c0201e59039c0d0140201c0105c0670340502c0201d10039c0d0140b009050382b70340302c0205c52039c0d0140b36c1805c0c7034050090105c56039c4f034054dc020041770340500807068f3039c0d01537008012440e70340502c0201e58039c5e0340502c0705c237
  | 7, 7, 3 => 0x340b404170d03b039c4f0340b01c170ec0c70340502c024141a039d1c0140b008070cc0e70140b008b105e5d039e5c0340502c0296c1774f80502cb105c0e031c0502c02004330382b7034050080719417039c0d00807440560ec0e70343e02c0201c1708dc0d0140205d5f1580e703405009ec05c56039e5a0b40b0080705c0e70340502c020040e64dc0b0080705c3b0cc0e7
  | 7, 7, 4 => 0x340b0080705e5f039c051440b008070382b70140b0080106833039c0d2e40b9780705c0e71404f0340502c070adc0d0140b01c370d00e74704f0340502c07031c0d00c0201c171580e703405414170d056039c0d0140b514170380c703405008b800417079c0d014fd02c020600e70343e02c3101c1708dc0d014c701c170380c70340502c021fc17039c0d0140201ce71580e7
  | 7, 7, 5 => 0x144d0080705e2f039c0d014320080105c0e7036610140200417039c0d01402060171580e70340502c6801c17031d860340502c0201c0e713d3e0140b008b105dc0d0140b008e20382b70340502c075240e031c0d015061cc1805c0e70340502c0201c06131c0d0140201c179800e70340502c0205c52019c0d02d01580170ec0e77304f034050080105dc0f03405008071580e7
  | 7, 7, 6 => 0x9900502c022c417039c0502c17148330380c70740d0140b00434039c0d02c0201c1798c2370340502c0241417039c0d0140b008079880e70340502ddb05c0e031c4f0340502c025141770340502c073840e031c120340502c020600e70340502d4c05c0e20dc051440b008070680e70340502cb41fc17039c0d01402004ad0680e70340b01c1805c23031c5013c0d0140b01c1a7
  | 7, 7, 7 => 0x340b008070dc3b039c0d0140b008179a00e70140b01c4322817039c0d016670080105c0e70140b0080105c33039c0d0090505c560ec0e713c0d0140b00807525c0d0140b008179980e7034050080705c56019c0d02c1805c340ec0e70340502c0705e65031c0d0146a0080705c0e70340502c020f017039c0d014280d40201c0e7034050244501c17039c0d0140b008e20680e7
  | 7, 7, 8 => 0x340502c6f01c17039c0d0140b228171480e713c0502c0205c520cdc0501c17158330380c713c0d0140b00417031c0d0140b4747705c0e70340b0088505c0e191c0d0f405008010680e713c0d0140b00807385c0d02c0705c3b9a40e7034050240201c2e039c0d0140b1140a05c0e7034050080144056039c4f0340502dd701c177000051340201c1701988b0b40b0080105c0e7
  | 7, 7, 9 => 0x340502c0238817039e6e0340502c0201c17703405008010680e2ddc0d02c0201c179b40e70346302c0228017039c0d2e402060171580e70140b0081b05c33039c0d0166c1cc0705c0e70340502c022800e0adc0d0140201c179ac0e70340502c029a817039c0d0140b0099101c0e72e43602c9901c17039c0d0140b0a0020600e70140b0c00705c34039c5013c0d0140b01c177
  | 7, 7, 10 => 0x340b0080705e73039c4f0140201c171583370340b0090106017039c0d0140b008179c80e70340502c021b00e0adc0d014320088c05c0e79c40502c0201c17039c0d0140b008a00680e7034050d4070680e031e700344902c0201c0e703405009ff05c56039c051440b0c40705c0e70740d0140b01c0e031c0d014029bc0105c0e70740d02c020043b039c0d0140b0080a0b80e7
  | 7, 7, 11 => 0x34b902ccf06017039c0502c0201c170cc197034052ac0266417039c00034050a0020040e60140b0080710c2e039c0d0142d008010680e7034059d80201c17039c0d0140b36c070b80c78d8050080705e75039c0d0140b0600e0302b70000d0140b01c1403180d0140b008179d00e70340502c4505c52039c0d02c350080705c1970340501c8a05c56039c0502c0705c33038837
  | 7, 7, 12 => 0x340502c180680e031c0502c02230170cc0e713c0d0143500807069cbf0144d01c170380c70340502c0200437039c0d0140201c179e00e70340502c029dc17039c1d034052240201c0e70140b0093405c33039c0d015ad008070680e702c300080705c3b039c360140b1cc0705c0e70340502c020686c039c4f0740d0140b0080770359c0140b00807039c0d0140b404170380c7
  | 7, 7, 13 => 0x340302c0705c0e031c4f0340502c024041770340502c0739c0e031c0d0140b008a005c0e7034052ac023e417039c5e0140b01c170cc0e713c0d2e40b2640705dc0502c024f44305c0e70d80502c0206017039c4f0340502c020602b7034051140705c56039c0d0140b00a7905c0e70340b0092821417191c0d0140b05d5f0380c74f80d014020041a039c0d014b20085c05c0e7
  | 7, 7, 14 => 0x13c0d0140b0081757dc0502c0201c330399370000d014010680e03180d4340502c021480e70340502c0201c0e5e9c1d0340502c021280e701402004170cd4b039c4f0340502c020601a74280b0081805c33039c4f2fc051340201c17703c0d0140b01c0e031c0b00807214170cc0e70340502c1734852039c0d0140b01c340381470349802c0705c3b039c0d015061cc070b80e7
  | 7, 7, 15 => 0x340502c0201e7e051c1d034052680201c0e70367d0140b0080705dc0d00c0b008071640e70340502c3801c0e0adc0d0140b008179f27b713c0d0140b0080739dc0d0140b1800201c0e70340502c021500e0adc0d0140b01cbb0d00e70340502c1805c0e031c0d0140b0085244c0e7034050240202817039c0b0081805c330382370340502c0205c6c039c0d9e80b0081805c0e7
  | 7, 8, 0 => 0x4f034050080106980d43405008071580e70140b0c00200417039c0d014020041a1480e70340502c021501a039c0d0140b00817a040e70740d1240b00818039c4f03c0d0140b0080770340502c02a0017039c0d0140705cd21580e70340b3c00201c3b039c0d0140b0097f05c0e70340502c029fc07039c0d02c070b8340ec0e713c0d00c0b0080705dc0d18c0b0e00705c0e7
  | 7, 8, 1 => 0x140b0080705e84039c0d2e49a2640705c0e70340b008070ec0e051c4f0340502c020601770340502c0206091039c0502c0209c170cc0e7034050080715913039c0d0140b0e0070680e70740d0140b0091e039c0d0140b008181640e7034052c80201c0e0adc0d0140201e831580e70340502c0201e82039c0d0140b01c170180c7036610d40201c17039cb90d80b0081805c0e7
  | 7, 8, 2 => 0x34b902c1805c0e031c0d2600502c0105c0e7a26880140b0080705dc0d0140201c1a77c0e70b40b0080705e87039c0d2e40b008171b00e7034052c80201c1a039c0d02c0201cbb0ec0e70740502c070d033039c0d0140b00807a180e70740d014ed00807039c0d0140b3c4070d00e7034050240205c52039c0d0140b00807a140e70140b0092805c33191c050c80201c170cc0e7
  | 7, 8, 3 => 0x13c0502c0705c33031c0d01402148560382b70340502c023c80e0adc0d02c02a38170ec0e70340b0081805e8d039c0d0140201c17a300e70140201d1015833039c0d0140b00807a2c2b70000d014020049103980d0140b0080705c8070740d0140211007039c0d0140b0085405c0e70340502c02a2817039c0d02c0201c176ad6670342d02c0705c23031c0d0140b0087f3840e7
  | 8, 0, 0 => 0x2fc0502c0201c170cc0e80340502e9101c170380c80340502c0201c1703814803405a400b0080705c0e80340502c0201c176140e80343e0140b008070382b84f80d0140b008070b80e8034053a80b0081805c0e80340b00807a3c170ec0e80000d014b20080705c0e70740d0140b008070382380340502cf00080705c0e80140b00807004170cc0e80740d4280502c0201c0e8034050b40b008070b80e8034050080705c341580e8
  | 8, 0, 1 => 0x340502cdb008070680e80740d0140b0080711c0e80340502c0201c17a4c0e8034055500b008171480e87d40d0140b0081805c0e80340502c0201e9205c0e80000d0140205c521580e70000d0140b008f205c0e70340502cdb008070382b80000d0140b01c1a0d00e70000d0140b01c2e0380c70343e0140b008070680e80340502c0201ce205c0e80340502ccf01c170d00e80000d0140b01c340382b7034b90140b0080105c0e8
  | 8, 0, 2 => 0x340502c07a54170380c80340502c02060170382380340b0080705c3b5f00e80340502c35008070382b80740502c0201c170cc0e80350a0140b0081805c0e80340502c0201c8505c0e80340b33c0201c170ec0e80343e0140b0080705c0e80004f0340502c0201c2e70000d02c0201c3b0382b70340502c0201c2e1480e80340502c023c40705c0e8034054180b008070382b80140b0080705c560cc0e80340502e940080705c0e8
  | 8, 0, 3 => 0x340502c07060170380c80340502c0201e5b05c0e80340502cdb0080705c0e80340502c0201c171b00e80340502c024f4171480e80340502c0201d1605c0e80340502c35008070680e80000d02c0201c1a0ec0e72fc0d0140b008070dc0e8034054180b008070680e803405a580b0080705c0e80000d0140b01c170d00e70343e0140b0c40705c0e80340502c0201ca005c0e80140b0080705c33038648034b90140b0080705c198
  | 8, 0, 4 => 0x34050b40b008171480e80340502c350080705c0e8034053a80b008070b80e80340502c0201c0e0902b80000d02c0201c170ec0e7036980140b0080705c0e80340502c0205e7c1480e8034054180b0080705c0e8034050093d01c171580e80340502e970080705c0e89700d0140b0080705c0e82fc0502c4d0080705c0e80340502c0201c1798c0e80153702c0201c170cc0e80440d0140b01c170380c88c00d0140b0080705c0e8
  | 8, 0, 5 => 0xd0140b008010680e74f80d0140b008171480e80340502c0201c177e00e80340502c0201c1a03824821c1d0340502c0201c0e813c110340502c0201c17822c050b40b0080705c0e80340502c0201c17a640e80000d0140b008075c40e70440d0140b008071640e813c0d0140b008070601780340502c079f8173480e80011c0340502c0201c0e70340502ccf0080105c0e8034055b80b01c170d00e80000d0140b008010382b7
  | 8, 0, 6 => 0x340b5000201c170ec0e80340502c0201c174380e8034b902c350080705c0e80340502d200080705c0e80340502c0201c176ac0e80000d0140b05c520380c74f80d0140201c171580e80340502c024a0072ec0e80356e02c0201c170ec0e80340b0080705c3b0380c80340502c0201c170382c80340502c0201c5405c0e80740d0140b008070ec0e8034050b40201c171580e813c0d0140b0080705c3480340502c0201c17039748
  | 8, 0, 7 => 0xd0140b0081b05c0e7034053a80201c170381e80340502c0201c178c40e80340502c02264070680e80004f0340502c0205c5270000d0140705c560380c70340502e9b0080705c0e80340502c0201c2e0382380359e0140b008171480e80340502c02404170ec0e80350a0140b008070b80e80000d0140b0080105c0e7034056040b0080705c0e80340502c02264070382b80340502c0201c1703a9a82e40502c0201c170cc0e8
  | 8, 0, 8 => 0xd0140b0080705c1970340502c02060170ec0e8034055b80b0080105c0e80340502c0201c1708c0c89280d0140b0080705c0e80000d0140b01c170388371400d0140b0080705c0e80004f034050080705c567034050080705c521580e80340502c02004170380c80340502c023c80705c0e8034054180b008074c40e80359e0140201c171580e80340502e280080705c0e821c0d0140b0081805c0e80740d0140b008072480e8
  | 8, 0, 9 => 0x740d0140b008070381480005e0340502c0705c0e70352c0140b008070680e8034053a80b008171480e80340502c0201c170901e80340502c02060170cc0e822c0d0140b01c170d00e80000d0140b0088c05c0e70352c0140b0090205c0e80340502c0201c178800e80340502d3d01c170380c80000d0140b0093405c0e7035a20140b008171480e80352c0140b008070382b82fc0d014ea0080705c0e80340502c029f8171480e8
  | 8, 0, 10 => 0x340502e9d0080705c0e80000d02c02060170382370340502c020609205c0e8034050b40b01c170380c80000d0140b008070399370000d4280b0081805c0e70000d02c0201c8505c0e713c0d0140b0093d01c1780340502c024a0070382b80340502c021cc070382b80740d0140b0086901c0e80340502c022c41805c0e8035b40140b0080705c0e803405008079f8171580e80340502c0201e9c05c0e813c0da200502c0201c178
  | 8, 0, 11 => 0x4f80d0140b01c170380c8036a10140b0080705c0e80352c0140b0080705c0e80340502c02a800705c0e89680d0140b0080705c0e822c0d02c0201c170ec0e80340502c0201c0e0782b80369f0140b0080705c0e80340502c02a780705c0e8035ad02c0201c170ec0e80340502c024a0070680e80340502c021cc070680e80140b33c0201c170cc0e80000502c0201c330382b7034053a80201c171580e80340502c0270c0705c0e8
  | 8, 0, 12 => 0xa240d0140b0080705c0e80000d0140b0092805c6470000d014320080705c0e70350a0140b008171480e80740d0f80502c0201c0e80000d0140b0082705c0e70340502c0201c010382b80340502c0201c1a0381e813c0d0142d02c0201c1780340502c020601703959803405a900b0080705c0e8036a30140b0080705c0e80340502c0201c1703aa284544f0340502c0201c1780000502c0201c1a0cc0e70340502c0201c179740e8
  | 8, 0, 13 => 0x740d0140b36c0201c0e80340502c090080705c0e80359e0140b01c170380c80008b0b40b0080705c0e79900d0140b0080705c0e80000502c0201c170cc0e72fc0d18c0b0080705c0e80340502c02061fe05c0e82fc0d0140b008070382b80340502c024a00705c0e80001d0340502c070d00e721c0d0140b008070b80e80340502c0201c010680e813d3e0340502c0201c1780340502c0205c520382380340502d1b01c170d00e8
  | 8, 0, 14 => 0x34055b80b0082705c0e813c0d015b502c0201c17822c0d0140b0080105c0e80004f0340502c0705c0c70340502c0705c520380c88c01d0340502c0201c0e8034050080705c560382380340502cae0080105c0e80340502c0201c2e0ec0e80340502c4d0081805c0e803405a980b0080705c0e80340502c0201c170381e80000d0140201d101580e70340502c02a940705c0e80350a0140201c171580e82fc0d0140b008070680e8
  | 8, 0, 15 => 0x340502c0201cb10b80e80140b0080705c330380c813c0d0140b0080705c52813c0d0140b0094701c1780340502d1d0080705c0e8034050093d1100705c0e80340502c0201c560382b80740d0140b0d40201c0e813c0d6780502c0201c1780340502c0201c2e0cc0e80001d0340b008070ec0e70740d0150602c0201c0e80340502c0201c0105c0e80340b46c0201c170ec0e84704f0340502c0201c1780343e0140b0080739c0e8
  | 8, 1, 0 => 0x340502c0201c176b80e80140b0080705c33aa00e803405a9c0b0080705c0e80000d0140b060170d00e70340502c0201c920b80e813c0d0140b01c170d00e80000d02c02404170ec0e70340502c079f8170380c80340502c0201c1a1580e80340502c0201c177100e80340502c0201c1b05c0e80156e02c0201c170cc0e80340502c0201c0e1902b80340502c0201c179400e80343e0140b0081805c0e82fc0d0140b0080705c0e8
  | 8, 1, 1 => 0x340502d1b0080105c0e8034054180b1cc0705c0e80740d0140b008074380e80340502c0201c17aac0e813c0d0140b008079f81780340502cdb0081805c0e80340502c02060171b00e8036aa0140b0080705c0e8034054dc0b008070382b821c0d2e40502c0705c0e803405aa40b0080705c0e8034053a80b01c170380c80340502c0201c170385d80340502c024f4b105c0e80340502c0201c1a0386480000d01402414171580e7
  | 8, 1, 2 => 0x340502c022d8070382b803405ab00b0080705c0e80340502c350081805c0e80340518c0b0080705c0e834c0d0140b0080105c0e80340502c0201c170386480000d02c02060170ec0e7034054180b0081805c0e813c0d014ea02c0201c1780340502c0201c17039bd813c0d02c0201c170ec0e8034054dc0b008070680e80001d0340502c020040e70340502c0201c8c05c0e80340502c0201c171580e80340502c0201d3405c0e8
  | 8, 1, 3 => 0x34054ac0b0080705c0e80340502c4d008070b80e80340502c02abc0705c0e80340502c02ab80105c0e80340b00807060170382387180d0140b0080705c0e80340502c022d8070680e80000502c300080705c0e70340502c021a00705c0e821c0d0140b008171480e80340502c3a0080705c0e80340502c0201c176d80e80350a02c0201c1805c0e8ab40d0140b0080705c0e80340502c0205c524780e84704f0340502c0201c0e8
  | 8, 1, 4 => 0x340502c0201c2705c0e80340502c0201eb205c0e8034059b00b0080705c0e80340502eb10080705c0e80000d2600502c0705c0e7034b90140b008070382b821c0d0140201c171580e8034b90140b01c9205c0e80340502eb00080705c0e80740d0140b0089901c0e80352c0140b008075240e80340502c0205c520ec0e80340502c0201c1703a6580340502c0705c0e08c0c80350a0140b01c170380c8034054dc0b0080705c0e8
  | 8, 1, 5 => 0xd0140b01c2e0d00e70340502c022c4171480e822c0502c0201c170cc0e8034050080705c560ec0e87300d0140b0080705c0e813c0d0140b0080705c238034b90140b008070680e80343e0140b008070b80e80340502c0205c520cc0e80340502c0201c17a1c0e80340502c024a00705c64813c0d0140b0080105c0e813c0d4280502c0201c1780340502c0705c34acc0e80340502c0206017038248035f60140b0080705c0e8
  | 8, 1, 6 => 0xd02c0201c2e0ec0e7034054180b008070b80e8ad80d0140b0080705c0e80340502c0201c17ad40e8034b90140b0080705c0e8034051340201c170381e80740d4b00502c0201c0e803405008072c4171580e80340b0080705c3b4fc0e80340502eb40080705c0e80340502cdb008070b80e80000d0140b00807038147034050080705c560cc0e80340502c02248171480e80340574c0b0080705c0e80000d0140b3c00201c0e7
  | 8, 1, 7 => 0x352c014350080705c0e80001d0140b008070cc0e70440d0140b01c170d00e8034050090501c171580e80000d0140b008f101c0e70140b46c0201c170cc0e80340502c07060170d00e8034053a80b0087f05c0e80340b0090101c170ec0e80340502e4b0080705c0e80740d0140b0092801c0e80740d0140b0087301c0e8adc0d0140b0080705c0e80340502c35008070b80e80340500807248171580e80340502c022641805c0e8
  | 8, 1, 8 => 0x34051340201c171580e80440d02c0201c170ec0e80340b00807060170ec0e80000d0140b008010b80e7034050d4021cc0705c0e80352c0140b0081805c0e821c0d0140b01c170380c80340502c0201c2e0382480340502c02a48171480e80740d0140b008070040e803405ae00b0080705c0e80340502c0201c170380680340502d4e0080705c0e80340502c4d008171480e80740d0140b008070381e80340502c0201e8f05c0e8
  | 8, 1, 9 => 0x340502c022e00105c0e80000d18c0b0080705c0e70000d0140b05c520d00e70340502c024a01805c0e80340502c021cc1805c0e813c870340502c0201c1780342d02c0201c170382380340b0080705c340ec0e80340502c9a0080705c0e8034050d40201c170381e80000d0140b008f905c0e70000d014ea0080705c1e70340502c0705c3b0380c80343e0140b008171480e8ae40d0140b01c170380c82fc1d0340502c0201c0e8
  | 8, 1, 10 => 0x9c00d0140b0080705c0e80340502c02060170381e80000d02c3a0080705c0e70340502cdb008171480e80340502c02a941805c0e813c0d0140b0080705c3b80343e0140201c171580e83ac0d0140b0080705c0e80340502c0201c175b00e80000502c02060170cc0e70340502c0705c330380c80000d0140b0090205c0e713c0502c0201c170cc0e80340502c0201c1767c0e8034050080705c569d40e80350d0140b0080705c0e8
  | 8, 1, 11 => 0xd02c0205c520ec0e70740d0140b00807038648034054180b008171480e80440d0140b0080105c0e80340502c021100705c0e813c0d0140b0080705c338035620140b01c170380c80340502c020600105c0e8aec0d0140b0080705c0e80000d0140705c341580e70740d0140b008071580e80340502c02264070b80e82fc0d014350080705c0e80340502eba0080705c0e80340502c072c4170380c80340582c0b0080705c0e8
  | 8, 1, 12 => 0x13c0d0140b00807248178036160140b0080705c0e80340502c020601b05c0e80340502c0201c1a0380c80000d0140b46c9205c0e70359e014ab0080705c0e82fc0d0140b0081805c0e80340502c02004170d00e80000d01402004170381e713c0d0140b008072c41780340502d1d0081805c0e80340536c0201c171580e80000d0140b008074380e70340502c35008171480e86300d0140b0080705c0e80340502c0201c0e0302b8
  | 8, 1, 13 => 0x340502c0201c173cc0e8000bf034050080105c0e70352c0140b008070b80e80000d0140b2d00705c0e70340502c0201c178500e82fc0d0140b0080705c0680340502d3d01c170d00e80140b0080705c3303abc8034050d40201c171580e80740d0153702c0201c0e80340502c0201c6505c0e80000d0080705c560ec0e70000d0140b0c40705c0e7034054180201c171580e8034f40140b0080705c0e80340502d2801c8a05c0e8
  | 8, 1, 14 => 0x340502ebd0080705c0e80340b0093d01c170ec0e80340502c024a0070b80e8034053f40b0080705c0e80340502c0206017038648034b90140b2640705c0e80340502c021cc070b80e80340502d400080705c0e8034050b40b01c170d00e80340502c4d01c170380c80361f0140b0080705c0e80740d0140b0081805c0e80340502c02060171580e80340b0080705c3b6b00e80340502c0205c520382480340502c0705c34038838
  | 8, 1, 15 => 0x34054dc0b0081805c0e80343e0140b01c170380c80340502c02004ad05c0e80340502c024f52805c0e80340502c0201c2e0381e813c0d0140b1340201c1780000d01402004171580e70000502c0201c2e0cc0e74f80d0140b01c170d00e80980d0140b0080705c0e8000870140b2d80705c0e70340502c0201c17038dc8034050080705c56038248034054800201c171580e80340502c0201c178100e80340502c0201c17aa00e8
  | 8, 2, 0 => 0x340502c022d81805c0e822c0d0140b008070382b80340502c0201cf905c0e82fc0d0140b008070b80e813c0d0f80502c0201c1780340502c0705c344840e84f80d02c0201c170ec0e80000502c0201c3344c0e70340502c0201d5a05c0e80340502c02264171480e80340502c0201c010b80e80340500c0b0080705c0e80342d02c0201c170ec0e80340502c0205c527400e80000d4b0350080705c0e70740d2e40502c0201c0e8
  | 8, 2, 1 => 0x140b00807060170cc0e80340502c0201d0205c0e822c0d0140b008070680e80340502c0200417038b780340502c0201c170388d8034050089901c171580e80004f0340502c0705c34703405af80b0080705c0e80340502c0705c520d00e80340502c0201c1703a7b80340502c280080705c0e80340502c024f40105c0e80343d0140b0080105c0e80000d015370080105c0e70359e0140b01c170d00e80340502cdb01c170380c8
  | 8, 2, 2 => 0x352c0140b008171480e80359e02c0201c170ec0e86200d0140b0080705c0e8034050b40b0080105c0e80140b0080705c340cc0e813c0d0140b0080796c17813c0d0140b36c0201c178034b90140b1cc0705c0e80340502c3501c170380c80340502c022c49205c0e80000d02c0705c3b0380c7034054180b01c170380c80440502c0201c170cc0e8034050080705e201580e84f80d0140b0092805c0e88b00d0140b0080705c0e8
  | 8, 2, 3 => 0x340502c0201c2e0386480000d0140b0094505c0e722c0d0140b0080705c0e813c0d0140b0d40201c1780340502c0201c17afc0e80340502e5e0080705c0e8034056b40b0080705c0e80004f0340b0080705c3b70340502cae0080705c0e813c0d0150602c0201c1780340b0080705c520ec0e80340502c079f8170d00e89704f0340502c0201c1780013e0140b008b105c0e70340502c0201c2e1580e8034b90140b0081805c0e8
  | 8, 2, 4 => 0x34054dc0b008070b80e80000d0140b004170380c70340502c0705c0e0900c80740d0140b33c0201c0e80340502c024a0171480e80340502c021cc171480e80340502ec10080705c0e80352c0140201c171580e80340502c02b000705c0e80340502d1b008070382b8034053a80b01c170d00e80340502d1b01c9205c0e80011c13c0d0140b0080770140b0092801c4305c0e80340500807004170381e84f80d0140b0080105c0e8
  | 8, 2, 5 => 0x340502c02004171480e8034ea02c0201c170ec0e813c0d0140b0080705c2480359e0140b0080105c0e8034050092801c171580e8034050087301c171580e80340502cab0080705c0e80340502c0205c520381e89c01d0340502c0201c0e82fc0d0140201c0105c0e80000d0140b01c1708c0c70340b0080705c3b4900e80340b008079f8170ec0e8000500340502c0705c0e70340502d1b008070680e80000502c0205c520cc0e7
  | 8, 2, 6 => 0x340500807004171580e884c0d0140b0080705c0e80340502c0201c1777c0e80000d01435008070680e70340502c0705c34038238034052c80b0080705c0e8036c20140b0080705c0e80001d0340502c0201c0e72fc0d0140b008171480e80350a0140b01c170d00e80340502d1b0080705c0e8034050080705c560381e8034058840b0080705c0e80340502c022d8070b80e8000050080705c560cc0e70004f0340502c02004177
  | 8, 2, 7 => 0xbf0144d0080705c0e70140b0093d01c170cc0e813c0d0140b008070680e8034b90140b008070b80e803405b100b0080705c0e82fc0d0140201c171580e80000d0140b0090105c0e71404f0340502c0201c1780340502c020067e05c0e8036c30140b0080705c0e80340502ccf0081805c0e80000d2e40b2640705c0e70000d0140b008180382b713c0d0140b8a00201c17813c0d0140b008070382b834c0d0140b0080705c0e8
  | 8, 2, 8 => 0xd00c0b0080705c0e7034054dc0201c0105c0e80740d0140b008171480e80740d0156e02c0201c0e80340502c0205c521580e80340b0080705c3b038238034053a80b0080105c0e80740d0140b008070380c80340502c0201c0e078588034051240b0080705c0e80350a02c0201c170ec0e821c0d0140b0085405c0e80000d0140b0081757c0e713c0d0140b0089901c1780340502c02ab80705c0e80000d0140b008180680e7
  | 8, 2, 9 => 0x4f80502c0201c170cc0e80340502c0201c1703ac78034050080705c56039bd80740d0140201c171580e80364d0140b0080705c0e80f8051440b0080705c0e8b180d0140b0080705c0e80000d0140b0081805c0e713c0d0140b0080705c0e80340502c0201c178bc0e80352c0140b01c170380c80000003405008010680e60340502c0201c17b140e80000f0340502c0201c0e70340502c0205c520386480342d02c350080705c0e8
  | 8, 2, 10 => 0x340502c02060170380c80000502c0705c330380c78d80d0140b0080705c0e80340502c02004170382380340502c0201d4505c0e80340502c0201d1005c0e80350a0140b0080105c0e80340502d2801c170380c822c0d0140b0094505c0e813c0d4b00502c0201c1784f80502c0201cb105c0e80000d0140b0080705c0670340502c028d00705c0e8034054dc0b008171480e8034050080705c56038648036540140b0080705c0e8
  | 8, 2, 11 => 0x140b0080705c520cc0e80340502c07004170380c88b01d0340502c0201c0e80340502c0201c1703abc80440502c0201c170382486780502c0201c170cc0e813c0d0140b0092801c17813c0d0140b0087301c1780740d0140b0a00201c0e80000d2e40b0081805c0e7034055b80b0081805c0e8a244f0340502c0201c1780340502c0705c0e0780c8b200d0140b0080705c0e80340502c022d8171480e8034054dc0201c171580e8
  | 8, 2, 12 => 0x7440d0140b0080705c0e80140b0080705c33b300e80340502c0705c340ec0e8034b90140b008171480e86201d0340502c0201c0e80340b0080705c3b0396682fc0d0140b01c170380c80340502c0201ecb05c0e813c0d0140b0080705c1e803405008b601c171580e8b280d0140b0080705c0e80340502d180080705c0e821c0d0140b01c170d00e80000d0140b01c8a05c0e70004f0140b0080705c33703405b240b0080705c0e8
  | 8, 2, 13 => 0x14ea02c0201c170cc0e80340502c072c4170d00e8034b90140201c171580e8034059080b0080705c0e80340502c0705c340cc0e80340502e400080705c0e813cbf0340502c0201c17821c0d02c0201c170ec0e80340502c025681805c0e80140b008079f8170cc0e80340502c0201c17acc0e822c1d0340502c0201c0e80340502c0201c1703acd80000d0140b1140705c0e70340502c02a440705c0e813c0d0140b00807004178
  | 8, 2, 14 => 0xd4340502c0201c0e70440d0140b008070680e803405ab00b01c170380c80340502c0201c340382b80000d0140b01c173480e70340502c0201c180680e80340502c0705c0e0306480340502c024040705c0e80340502d5e0080705c0e80740d0140b01c170380c8036ce0140b0080705c0e80440d0140b008070382b80340502c0705c560380c80343e02c0201c170382380340502c02004171280e80340502c0201c180382b8
  | 8, 2, 15 => 0xd0140201c010680e722c0d0140b0081805c0e821c0d0140b0080105c0e8034054dc0b01c170380c80740d0140b46c0201c0e813c0d0140b0080705c6480340b008072c4170ec0e813c1d0340502c0201c1780340502c0201c1a0d00e80340502c0201c2e0380c813c0d0140b0080705c5680340502c0201e9505c0e80340b0080705c3b0cc0e8034b90140b33c0705c0e80340502c0201cb805c0e80340502c0201c1757c0e8
  | 8, 3, 0 => 0x340502ccf008171480e80340502c02004170ec0e80000d0140b008520382b70340502c0201c175580e80140b0080705c330382380000d014090080705c0e70340502d3a0080705c0e80367a0140b0080705c0e8034050092801c6505c0e84280502c0201c170cc0e80340b0d40201c170382380440d0140b0080705c0e884c1d0340502c0201c0e80340502c0201c1805c0e80340b00807248170ec0e85f40d02c0201c170ec0e8
  | 8, 3, 1 => 0x13c0d0140b008b601c1780340502c022c40105c0e80340533c0201c171580e80000d0140201c560382b70340502c0201c17b400e82e4360140b0080705c0e80340502c02004170cc0e80740d0144902c0201c0e80000d0140b0080a05c0e70000d0140b0081a1480e70340502ecf0080705c0e80340502c4d01c170d00e80340502c024a09205c0e81404f0340502c0705c0e813c0d0153702c0201c178034054dc0b008072440e8
  | 8, 3, 2 => 0xd0140b008171480e70340b1340201c170ec0e80340502c320080705c0e8014ea02c300080705c0e80001d0340502c020600e7036610140b0080705c0e8034b90140b01c170380c80343e0140b01c170d00e813c1d0340502c0201c0e80340502d1b0081805c0e80340502c020049205c0e80000d0140201c1a1580e77304f0340502c0201c1780000502c0201c4305c0e70000d0140b36c0705c0c7034b902c0201c1805c0e8
  | 8, 3, 3 => 0x340502cdb008075ac0e80340502c0205c520380c822c0d0140b008070b80e8034f40140201c171580e80343e02c0201c170ec0e8000120340502c0201c0e7034055500b0080705c0e8036d10140b0080705c0e80340502c0201d101580e80000d0140201c171580e70340502cdb01c170d00e813c0d2e40502c0201c1780000d015061cc0705c0e70340599c0b0080705c0e80340502c0201c17a340e80000d014fd02c0201c0e7
  | 8, 3, 4 => 0x4f80d0140b008070382b8034050b40b008070680e8034050080705c560380c813c0d0140b0081805c0e80340b36c0201c170ec0e8034050080705c563cc0e80340502c4d0080105c0e80340502c0201c174b40e80340502c0201c176b00e80340502c022c417038648034050b40b008070382b80340502c3501c170d00e80340502c029bc0705c0e80000d02c0705c340ec0e7034054180b01c170d00e8034055b80b008171480e8
  | 8, 3, 5 => 0x4540d0140b0080705c0e80140b0080705c3b0cc0e80340502ccf01c170380c80000d0140b01c0e0302b70343e0140b0080105c0e80340502c0201c170388380340b0d40201c170ec0e80350602c0201c170ec0e84f80d0140b008070680e80340502c0201c17038b780340502c02414171580e8034b90149a0080705c0e821c0502c0201c170cc0e8034055b80201c171580e80343d0140b0080705c0e80000d0140b0a00201c0e7
  | 8, 3, 6 => 0x2fc0d0140b008a005c0e8000360140b0080705c0e70004f0340502c0201c2b74f80d0140b0080705c0e80340502c0201c520382b80340502c0205c5203a7b8b4c0d0140b0080705c0e80000d0140b01c1a0380c70140b0080705c3352c0e8036d20140b0080705c0e80000d0140b004170d00e70340502d1b008070b80e80359e0140b008f905c0e80343e0140b0080705c2380340502c0705c340382480340502c0201c179f00e8
  | 8, 3, 7 => 0x340502c350080105c0e80340502c02b540705c0e80000d0140b01c170380c70340502c0201c1703a8b80000d02c02004170ec0e7034054180b0080105c0e80140b00807248170cc0e80340502c02004be05c0e80340b0080705c3b0382480004f0340502c0201c1a70340502c0201c0a05c0e80340502c0201c1a1480e80340502c0705c34b500e80340b0080705dab0ec0e80340502cdb0080105c0e813c0d0140b33c0201c178
  | 8, 3, 8 => 0x34059080b0081805c0e8034053a80b008070382b813c0d0140b008070b80e80004f0340502c0201c177074110340502c0201c0e80340502c0201c171480e80340502c350081b05c0e80740d0140b008070600e80340502c0201c17b5c0e822c0d0140b008171480e80340502c0201c174840e80340502c0201d7105c0e84700d0140b0080705c0e803405b580b0080705c0e80343e0140b0088c05c0e8034056d40b0080705c0e8
  | 8, 3, 9 => 0x13c0d0140b0080705c0c83280d0140b0080705c0e80340502c0201c174900e80000d0140b008171280e72fc0d0140b0e00705c0e8034054180b0093405c0e8034051000b0080705c0e8036d80140b0080705c0e80340502c02004170382480340b0089901c170ec0e8034055b80b01c170380c8034ea02c3a0080705c0e8034053a80b008070680e822c0d0140201c171580e80740d0140b008070d00e80000d0140b008180b80e7
  | 8, 3, 10 => 0x110140b0080705c2470001d0340502c021480e70350a0140b008070382b80340502d1b008171480e80140b0080705c33a4c0e8034053a80b0080705c0e8034b90140b008e205c0e80440d00c0b0080705c0e80000d0149a0080705c0e70340502c0201c1703ada80340502e1c0080705c0e80343e014320080705c0e813c0d0156e02c0201c178035a20140b0080705c0e80340502c0201ed905c0e80352c0140b01c170d00e8
  | 8, 3, 11 => 0x1d03405008071580e70340546c0201c171580e80340502c022640105c0e80340502c0201c1a0382380340502c02060170d00e80000502c0705c340cc0e7034053a80b2d00705c0e80352c02c0201c170ec0e8034050080705c5647c0e80350a0140b008070680e80340502d2801c170d00e80f80502c0201c170cc0e80440d0140b0081805c0e8b6c0d0140b0080705c0e80000d0140b008174780e70340502c0201c0e08c2b8
  | 8, 3, 12 => 0x3405b740b0080705c0e80000b0080705c3b0cc0e70150602c0201c170cc0e80340502c0201c170382380000d0140b008074440e70000d0140b008074400e70350a0140b0080705c0e80340502c02b700705c0e80340b0092801c170ec0e80340b0087301c170ec0e80340502c07004170d00e80140b36c0201c170cc0e80000d014021100705c0e7034050080705c5677c0e87d40d0140b0080705c0e80340502c0705c340381e8
  | 8, 3, 13 => 0x340502c0201c17038a9813c0d0140201c171580e80340502d9b0080705c0e80340b00807004170ec0e80340502d960080705c0e80352c0140b0080105c0e822c0d0140b01c170380c80000d0140b0087f05c0e70740d0140b0093d01c0e8034053a80b0080705c1e813c0d0140b008171480e80340b0080705c3b0381e80000d0140201c6505c0e70000d0f80b0080705c2370140b0d40201c170cc0e82fc0d0140b01c170d00e8
  | 8, 3, 14 => 0x340502cd70080705c0e80340502c0705c340386480340502c0201c180b80e80340502c0201c4705c0e80740d0140b01c170d00e8034980140b0080705c0e80340502c024a00105c0e80000d0140b0090505c0e70340502c0705c341580e80340502c021cc0105c0e80340502c0201c1703819813c8b0340502c0201c1780440d0140b1140705c0e82fc0d02c0201c170ec0e80340502c0705c34aac0e80000d01402060171580e7
  | 8, 3, 15 => 0x340b0080705c560ec0e80000d0140b008e205c0e70340502d1b01c170380c80340502c024f41805c0e8000051440b0080705c0e70005013c0d0140b01c17721c0d0140b008070382b80340502c0201c2e0d00e803405b7c0b0080705c0e88d80d0140201c171580e803405b780b0080705c0e80340500807440171580e80340502c02004170381e84f81d0340502c0201c0e80440d0140b008070b80e80000502c02004170cc0e7
  | 8, 4, 0 => 0x340502c0201c1a0ec0e80140b0089901c170cc0e813c0d0140b46c0201c17803405b800b0080705c0e80340502c020041b05c0e80740d6780502c0201c0e80340502c0201c170396682fc0d0140b0080105c0e80340b0080705c3b0386487440d0140b008171480e80340502c0201c3b0382b821c0d0140b008070680e80740d02c0201c170ec0e80001d0340502c070380c7034054dc0b01c170d00e80340502c0201c171280e8
  | 8, 4, 1 => 0x4f80d0140b0081805c0e80440d014090080705c0e80340502c0201cb10382b821c0d0140b0080705c0e8034053a80b008073840e80353702c0201c170ec0e80340502ee10080705c0e8034b90140b008071080e80340502c024a0170386480000d0140b0082e1480e70340502c0201c174780e80340502c0201c330382b80004f0740d0140b008077034050b40b0081805c0e80740d0140b008071480e88280d0140b0080705c0e8
  | 8, 4, 2 => 0xd0140b008171b00e70740d0140b008079f80e80340502c0205c5257c0e80340502c0201c170ec0e80440d0140b0080a05c0e80740d0140b0080105c0e80000d0140201c2e1580e7ae40d0140b0080705c0e80340502c02004171580e80340502c0201cb10680e80340502c0201c920382b80340502d5e008171480e8b880d0140b0080705c0e80340b0092801c8505c0e80000d0140b008a005c0e70340502c0201c1a0cc0e8
  | 8, 4, 3 => 0x34054dc0b0080105c0e80004f0340502c020601770340502c02060171480e80340502db90080705c0e80359e0140b0081805c0e80740d014ea02c0201c0e84b00502c0201c170cc0e80340502c0201c1752c0e80352c02c350080705c0e80340502c0201c920680e80000d0140b060170380c70340502c0200417038648034b90140b01c170d00e8036e30140b0080705c0e813c0d0140b01c170380c80340b008b601c170ec0e8
  | 8, 4, 4 => 0x340502c0201ee605c0e80340502c020607705c0e80340502c0205c525740e80340500807060171580e80340502c4d008070382b8b940d0140b0080705c0e80340502c0205c520d00e80000d014ab0080705c0e70140b0092801c170cc0e8034b902c0201c170ec0e8035620140b0080705c0e80140b0087301c170cc0e85f40d0140b0080705c0e80340502c0201ee405c0e80340502c0201c7f05c0e80440d0140b008171480e8
  | 8, 4, 5 => 0x340502c4d008070680e80340502c020627e05c0e80340502c0201c170395980340502c024140705c0e80000d0140b0e00705c0e70140b0080705c330381e80340502c022d80105c0e80000d0140b0085405c0e70440d0140201c171580e8
  | 9, 0, 0 => 0x340502c0201c0105c0e80340502c0201c170381e80000502c0201c170cc0e70340502c024a00705c0e80340502c021cc0705c0e80352c0140b0080705c0e80340502c022640705c0e80000d0140b0080105c0e70340502c0201c170382480340502c350080705c0e80000d02c0201c170ec0e7034054180b0080705c0e80340502cdb0080705c0e80000d0140b01c170d00e70343e0140b0080705c0e80340502c4d0080705c0e8
  | 9, 0, 1 => 0x1d0340502c0201c0e70340502d1b0080705c0e822c0d0140b0080705c0e8034055b80b0080705c0e80340502c0201c170380c80000d0140b0080705c0e70000d0140b008070680e70340502ccf0080705c0e80000d0140b008070382b7034b90140b0080705c0e80340502c022d80705c0e8034054dc0b0080705c0e80340502c0201c170386480740d0140b0080705c0e80340502c0201c171580e82fc0d0140b0080705c0e8
  | 9, 0, 2 => 0x340502c0201e7e05c0e80004f0340502c0201c1770340502c0201c171480e80359e0140b0080705c0e80000d0140b01c170380c74f80d0140b0080705c0e8034050b40b0080705c0e80340502c024f40705c0e80000d0140201c171580e70000d0140b008171480e70340502c0201c170d00e80440d0140b0080705c0e80340502c0201c1805c0e80000d0140b008070b80e70000d0140b0081805c0e713c0d0140b0080705c0e8
  | 9, 0, 3 => 0x340502c0201c9205c0e80340502c0201cb105c0e80340502c0201c170cc0e80340502c0201c170ec0e821c0d0140b0080705c0e80340502c0201c170382380350a0140b0080705c0e8034053a80b0080705c0e8
  | 10, 0, 0 => 0xd0140b0080705c0e7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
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
  | 0, 0 => 0xf0f01cf1c733800f3cf3cf75fffffe000ff80000000000000003ffffe0003ffffc003fe78000e0003980000007980000000fffff8000fffff0000000001c1fc0f87fe1f81f9ff0fc00070001cc0000003cc3dd7fff8000001e000000000000
  | 0, 1 => 0xffff0000003c0ffffffffcefffffffffffffe00000000003fffc000000003fffffffc000000707f03e1f80000000000ff00ff0007fc0ff000ff0fffe1e039e38e67001e79e78003fc03fc001ff03fc003fc0007fe60066d81fb7f8007f8000
  | 0, 2 => 0xcccc00cdb03f6cccb2caacee0001c1ff6f87e00000000000000073f7c000003cf0003dc7fff8066d81fb00000000000ff000000003c0ff000ff0001fffe019b607edfffffffe003ffffffffffffffffffffc007fff8000001e07fffffff800
  | 0, 3 => 0xffff0000003c0ff000ff0001fe01fe000ff8000000000003fffc0336c0fdbffffffff3bffe60000001e07f8007f800000001c000000000000000f719800000000781980019419dc0003ffffff0fc000000000000000e78e00000079e0007b8
  | 0, 4 => 0xf0c01cc18733000c30f38f75fffffe000ff81fffffffe0033000000000f0330003280007fff800000000000000000000000fffff800000000000000000001e00000001e78001e03333003f6c0fdb33ecb2abfbff800e00039e0000007987ba
  | 0, 5 => 0xf00f1c0e3f307000c3f33f746667fe649f8126669a6aa6200000000000003ffffc000007ffffffffc00000000000000cccc00cdb03f600000000001fffe019b607edfe001fe19dff3c0000000f0333cf3ef33bff800000001e07f8007f8677
  | 0, 6 => 0xcccc0000003c0cccb2caacee0000000000001ffffff9e0000003fc0000003fc000003fe7fff8f80fc1e00781f81803c0000fffffffff00000000ffffe01fe000ff81fe000001ff0000383f81f0ffc3f00003e07fff8000000007f8007f8000
  | 0, 7 => 0xccc00000003c0ccc30ca8ceffffffffffffffffffe001ff3c003fffffcc03fffffcc3ff7f800e0003fe0000007f87bbffff000007fff00000fff0060001fffff0001fe000001ff00003fc0000003fc000003fe0000700003e00787e07e7fc3
  | 0, 8 => 0xf0f000c18033000f3cf3cc65fffe39fbee7fc00000000000000383f81f0ffc3f03f3c007e000e00039e0660007d87ffffff00000000000f3cf3c0000000019b6006d999659159df3330000000f03332cb2a8000000707f000007ffff8007c0
  | 0, 9 => 0xffffffffffffffe000000781ffffffffffffc00000000003fc003fc00066660000001e0000000000000000ffcdb0000fffff000ff81fffc7fff19ffffffe19e11400000336c0003ffffc0033a7ffffffffc1fb00000000000
  | 0, 10 => 0xe0fe07c3ff0fc0fcfc8601fe01fff007e01ffe01e003ffffff36dffd80000000000787800780381c0079e79e782ff0000fff803fff000ff00001e1fc61c7198ffe186186117fffc000000003ffffc000000000707f03e1ffffffffffff
  | 0, 11 => 0xffff1c0007fff00000ffff77fffe3e03f0781fffffffffffc3c3fffffcce0000000000078780e0003980000007987bacccc0000003c0cc000ca0cee000038000e00000001e01eeb33300336c0fdb332cb2a80066000000001e000000000000
  | 0, 12 => 0xf0f0e30e3f338ff0c3f3c08dfffe00000000000001e60003fc03fc001ff0000003cc3dd78780e78e399c000000000000000ff0000000fffff000ff80001c7fff0001ffffe000113c3c070001cce000003cf3dd66000000001e07f8007f87ff
  | 0, 13 => 0xe3fe3fc3ffffc3fcff8e0001c1fc0f87fffffe0000033000030600f03330c32833bfffff1871ffffff861fff847f0001c000730000000000f71fe01c0000ff81fe001fe1fdc00000330000dbc3f03f3f2180007ffffc000787e00007c0
  | 0, 14 => 0xf00000000f00000f019800000000781ffffffffffc0003ffffe000000003ffc01e6000000001e0666596506770000e00007c00f0000fc0f879800000000781999019559dffc00000000f03300032833be6000000001e07e7e07f7e77
  | 0, 15 => 0xf0f01cf1c733800000f30f75e00000000e00000001e61e08000383301f0dbc3f03f3fe1ffff8e7efb9ff0079e79e7baffff0000003c0cc000ca0cee01ffffffff87e01ffe01e623fc0070001cf03fc003fc3ff80000ff8fc0000079e0007b8
  | 1, 0 => 0xffffe0fe07c3ffffffffff8601ffc003ff801e007ff81f0c0003ffffe000003cf0003dc66660060c01f866659655677ffff1f01f83c00000000000001fe01fff007ffe001fe1ffc00007c07e0f03c3f03f3c1e78787ffffff9f80000000000
  | 1, 1 => 0xe00007c0000000000001fe000198007edfff81fff9dffc03fffffff00000000000078780e78e399c0079e0007b8fffffffff8000ffffffffff80001c1fc0f87e01e01e19e0bfc03fc0000f03fc003fc3ffe6000000001e066659655677
  | 1, 2 => 0xe0fe07c3f00f00000f000001fffff0001ffffe0019d0000380001f003c0003f03e18000707fd80007ffff8007f400001cf1c703800f3c000f70000001e00e07001e01e19e0b3300030600fc3330c32a33be6000000001e000000610632
  | 1, 3 => 0xf0f01cf1c733800f3cf3cc65fffe000000001fe0000000000000000000003300032033b80000000000007ffff800000ffff00cdb03f600f3cf3cc640001fe000f801fe001f81ffc000383f800003c3f00003e00000707f03e1fffffffe7fc3
  | 1, 4 => 0xcc000000003c0fc000fe0ceffffe019b607edff965ff59df3000030000fc3330032a33be6000000001e0660000006740000fffffffff00fff00fffe1e1e39e38198e01e78187ee7ffff83fedfffc000000000078780e00039800079e79e7ba
  | 1, 5 => 0x7ffffffff000007e001f9fc0fe7fe1f81ffffec000000001c00000003c03c178780e60c39980079e79e7bacc00ff00003c0ff000ca0ffe0001c1fc0006de1f81f9ff0ffffc73c71cce000000000000000007ffc01ffffffffffff
  | 1, 6 => 0xf0001c0007300000000000000000000000001e1f81f9e00000000336c00d800000000000000707f03e1ff80007e07c3ff000000003c000000000001fffffe000ff81fe001fe1fffc3c000000000003cf3cf0007ffff07f001e0787e00187c0
  | 1, 7 => 0xffffff0007fc0fffffffffffe00000000000000001e60003fffc0336c0fdbffffc0033a007f807ffc01f807ff807fffcccc00cdb03f600c30c28c65fe00019b60781ffffffe19dc0003ffffff0ffffffff3ffffffffffffffff800007987ba
  | 1, 8 => 0xff0007c00ff000000ff9f80038000e78000001e61eebc3c073c71cce3fc30c30c2280007f9927e04fffffffffffcc000000003c0ff000ca0cee1e1e07e07e1f01fe07e19e1bf000000000f0330003ec33b8000707f03e1f80000780782
  | 1, 9 => 0xcccce0ffb7ffffcff2feffefe1e1c61c7198e01e79e78114000383f81f0fc00000000000787f1871c6638079e79e7bafff000c1803f0fff3cffcceffffe00000ffffffffffffffffffc030600fc3ffffffff3bff807f8003fe0007ff807800
  | 1, 10 => 0xffffffc3ff0fc0fcff860001c1fc0f87e1e07e0600f3fffc70001cc0000003cc3dd07f871f8e067c7ff9e066045ffff1c0007300fffffffff740001c1fc0f87f8190191590ffc0003fffff0003ffffc001e6660066d81fb00000000000
  | 1, 11 => 0xccc000c1803f0cc000ca0cefe00038000000000001e61ee3fffc00000000000000003fffe7e0e7efb9ff00000000000ffffffffffffff0fc0fcff860001c1ff6f87fffffff9ffdf3000000000f03fffff2833bff800e0003980000007987ba
  | 1, 12 => 0xcccc00cdb03f6cccb2000ce999800183007e0018618518c803fffc00000fffc00003ffe00007fffffe1f80000000188000000cdb0036ffffffcfcee000039e38e07001e79e19eeb33300336c0fdb300032833bffff8066d81fb787e07e7e43
  | 1, 13 => 0xe0fe07c3ffffc0ffffffffffffe38fff000000000003fc03fc001ff03fc003fc33bffff800003ffffffff8007fc00ff00fff803ffffffffffffffffffffffffffe001fe1ffc0003ffffe000000000003dc7ffff1fffffffffffffff847
  | 1, 14 => 0xf0f01cf1c033000f3cf3cf75e1e039e38e67001e79e61ee80fff8fffe30fccfffc13c00007ffffffc01ffffff807ffc000000fff800000fff000001fffe39e38e67001e79e79eebf3f00336c0fdb33efbefb3be6660066d81fb7e7f97f7e77
  | 1, 15 => 0xcccc00cdb03f6000000000001e1fc61c7198fffffe19e117ff300336c0fdbff2cbfeb3b80007f8003e0000000000188f0f01cf1c733800f3c000001fffe3e03f0780180640400d3030073c700cc003cf30a3dd19807f8003e0000000000000
  | 2, 0 => 0xffff000000000ffffffff007fe01fffc0fffffff81ffffffc3fc73fffccfc03fffcffdd7fff807ffc1ffffffffffe77f0c01cf18733800f30f3cf75e00039e38e60001e79e61eebfffc73c71fffc03cf3fffdd80000e7ffc000007ff8007b8
  | 2, 1 => 0xf0f01cf1c733800000000f700001fe649f8120000000062333300336c0fdbfffff2ab3bfe660066d81fb666597dd6770f0fe30e38000ff0c30c3089e1e1fffffe671fffffe79ffbffc073c71ffe003cf3ff3ddfe7e0066d81fb00000000000
  | 2, 2 => 0xc0c01cc18033000c30c28f75ffffffffffffe01e79e780000003ffffe0003ffffffffff99807f9903e04999a01aa988000000cdb03f600000000cefe1e039e38e67001e79e79ffccc03fc001f000cc000d40c4667f807ffc1ffe67ffe57e77
  | 2, 3 => 0xfe0003f00fc000f0000001c61c70001fe1860001100003f3ff1f0ffc3ff3f3ffde6660066d81fb7fffffffffff0f0fcffc7f3ff0ffcfffff61e1fc61c7198ffe186187ffc000073c70000003cf0003dc7f800e00039807f8007f87ba
  | 2, 4 => 0xe30000000ff00000008999f801fbe07fd99f7d95d9dfc3c073c71cce003cf30a3dd787800000399c0000079e00200ff00fff803f00ffffff007fffe3e03f07801e07e06000000007c07e00003c0fc0001e007ff07fffe1ff87fffe7fc3
  | 2, 5 => 0xf01cf1c003800f3c00cf70000038000000001e78001ee3fffc03ffffffc03fffffc01ff807ffffffe07ffffff87ffffffffffffffffffff000001fffffe000ff81fe001fe1fffc00073c01cc0003c03cc3dd7ffffffffffff8079e79e7ba
  | 2, 6 => 0xfff0fff1c7ff8fff3cffcffe1e1fc61c7198ffe187ffe11c0003ffffe00ffffffc003fe78000e780399c0078079e7baccff00fff83ffcccb2caaceffffe01fff07fe01ffe07e0033000033000fdb332032ab3bffffffffffe1f80000000000
  | 2, 7 => 0x7c3f00000fcf007fffe39e38e671ffffffffeebf3f073f7dcffb33efbefbffff807f8003fe07f8007987fe0000e0fe07c3fffffffcfffffe01c0000f801fe001fe1f0ffffc03ffffffc00003ffc01e67f807ffc1ff807ff807800
  | 2, 8 => 0xf0fc0fcff87e1e000000e00001e79e79e0bc3c073c70000003cf3cf3dc66660066d81fb660410410450000fffffffff00000000f75fffe00000000001e78000000000003c01c0e003cf3cf3dd7ffff07f03ffff87e07fffc3
  | 2, 9 => 0xfffff8000fffc0000ff9ffffffffffffffe000001ff000038c38e301ffc30c30c22ffff8ff8ff9fc0079e79e7ba0000ff0007fc000000000ffffffe00000ff8000001ffe00f30000336c0f03332cb2833b80007ffffc0007f800000000
  | 2, 10 => 0xf0f01cf1c733800000f30000000000000000001ffe01e003c00073c71cce003cf3cf3dd7f87ff871ffe3ff861ff9ffff0f01cf1c733800f00f3cf746667fe649f8120601a020623f003f0001ff03f0003fc3ffffff8f80fc1e00781f80003c
  | 2, 11 => 0xf00e30000cc0ff0000c008a1e1fc7fc7f9fffff87f9ff1c000380380301fc030030c20e666007ffc1fb667ffe55677f0f01cf1c733800f3cf3cf05ffffffffffffe01e78001ee0000073c7000000000000000787800780381c0079e79e000
  | 2, 12 => 0xcccc00cdb03f600000caa007fffe00000fffe0000000000333300336c0fd8030c0003181999ff9927e04998001a81883333ff0007c003334d3553100001ffffff87fffffe001ff3ffff8c38e331ffc30c30c228000007803e1f807807e7f83
  | 2, 13 => 0xf0fe3fff8cffff0c30c308bff99ff9b6ffedff965ff5ffc000003ffe00fc03ffc03c00078781801c06007801800004cccc00cdb03f6c0c80c8ac879801fe000ff81fe001fc1fffc3c073c71cce003cf3fffdd80000e78e38000079e7807ba
  | 2, 14 => 0xffffff0007c00ffffffff311fffe39e38e7f001e79e79ee8000073c70000003cf0000007ff87ff8e3ffc00000000000f0f01cf1c703800f3cf3cf759998019b607ed99fff95f9dffffc0336c0fdb332cb2ab3b80007ffffffff800000007fc
  | 2, 15 => 0xf0ff1cffff33f00f3cf3cf740001fe649f8126669a6aa623fffc00001fffffffffffc01ffff800000000000007ff800f0f01cffff33f00f3cf3cf7599fe01fff07fe000000000000003fff800003ffffc003fe667f807ffc1fffffffffffff
  | 3, 0 => 0xfff803f00fff00f001fffe019b607edffffffffffc3c3c00000331c0000030c00ffff8e78e3fff8079e79e7ba000000fc0703ef0fc0fcff879998019b607edff965ff5fffffc3fc001ff03ffcf3ff3ff80007ffffc000787fe0007f8
  | 3, 1 => 0xffff1f01f83c000000030079fffe00000fffffe187ffe11f3000033000fdb300032833b8787f1871c663ffffffffffff0f01cf1c733800c30f38f740001fffff0001ffffe001f03fc03fc001f003fc003fc3ffffffffe6dbffb7ffffffffff
  | 3, 2 => 0xffff1cfffffff00fffffff77fe01fe0000001fe001fe1ff3c3c073c71fcfc03cf3fffddffff8066d81fb6665965d6773333ff324fc09000000000001e01c61c71981fe18618011733300336c0fdb33efbefbff80000e60c0000006180007b8
  | 3, 3 => 0xff0c30c308b9999fffff07edfffff955ffc0003ffffe000003cf00000066660066d81fb7ffffe557fff000fc0007f00f0000ff0ff7e00038000e60001e79e79eeb0000700000c0000003083dd00007ffffc0007ffff8007b8
  | 3, 4 => 0xe0fe07c3ffffffffff87e1e039e38e60001e79e79eebfc038c001ff03fc003fc0239999ff9927e048018618a188ffff00cdb03f6cfcbfcbacee1e1ffffff198fffffe187ff43c3f8c38ffffffc30c30c23ff807f8003fe0660007d87ff
  | 3, 5 => 0xf0f01cf1c733800ffff3ff75fe01fe000ff81980019419dffffffc001fffffc003fffffff80000003fe0000007f8003fffffffffffff00000fff007fe07fe041ff83fe083fe3ffc0003ffffe301fffffc30ffe80000e7ef80007ffff8007fc
  | 3, 6 => 0xff00ff0007fc0ff000ca0ffe000000000000000000001ffc0000000000003ffffc003fe00007fffffe007fffffe07ffcccc00cdb03f600cb200a001e00039e38000001e79e61ee00003ffffe0003ffffc003fe7f99ff8003fe4ff8007fafff
  | 3, 7 => 0xffff1f01f83c00f000030078019801fff006c01ffe01400003fc03ffe00fc00000000007fff800003fff800007f8003cccc00cdb03f6cccb2fffcefe1fe39e38e67e01e79e7feebc003fc001cc03fc003cc3ff00000e78e00000079e79e7ba
  | 3, 8 => 0xfffff803ffffff00fff9ffffffe38fff1fffffffffffc3c073ff1ccfc03ff3cffdd7fff8000001e000000018000f0f0ffffff33800f3cf3cf759998019b607edffffe00000333300336c0fdb33efb2ab3be67f8066d81ffe6659657e77
  | 3, 9 => 0xf0fe30e38cc7ff0000c008bfe01fe000ff81e0001fe1fec000383ffff0ffc3f03f3fe1ff807f8003fe07ffffffffff0c0ce30e380c6ff0c308208a0607fe649f81266082082623ffffffffffffc00000000000787f1871c663ff861800044
  | 3, 10 => 0xe0fe07c3ff0ffcfffff7fe01fe000ff81fe187fe7ffc000383f81f0ffc3ff3f3fe1fe007f80039e07f8007d87ffff00fff007ff8fff00ffcfffff98019b607ec00000000003ffff8c38e331ffffffffc2287878000000007f861861800
  | 3, 11 => 0xf000f1c003800f3c00c001980038000078198001941fffc00070001cc0003cf3cc3dd7fff807ffc01f807ff807800f0001cf00733800000f30f75e1e039e38000001e78001ee3c3c073c71cce003cf3cf3dd780000780381c0078079e782
  | 3, 12 => 0xccff00cdf83f6cccbfcaacee0001c1fc0f87fe1ffff9ff0ffc03fc001ff0000003cc0007f807f8003fe07f8000000000000e0fe07c3ff00c00c30821e19c6186198dfe104184114000383ffff0ffc3ffff3fe1e0600e78e399c0079e7967ba
  | 3, 13 => 0xfffff8000ffcb2000ff9fffe3e00007801e07e0600f330300030c0f1b3020b28b3bf8780e7fff99c007fff9e7baccff00cdb03f6ccfffcafcee0001c1fc0f87ffff87f9ff1c0003ffffe0003ffffc03ffe00007f80000007ffff800000
  | 3, 14 => 0xfffff8000fffff0c3ffbe1e1fffffe671ffffe001ff3fffc73c700003ffffffffdc78000e78e39800079e0007b8cccc00cdb03f6fcff2feffeffffffe000ff81fe001ffffffc003fc001fc03fc003fc3ffe6660066d81fb7fffffffe77
  | 3, 15 => 0xff1cfff803f00fff00ff70000000000000001e78000000fcff8c38ff33ffc30cf5c228000707f03e1ff9fe6feffcbffff000007fff00000fffffe0001fffff000199f7c001ff00003ffffe0003ffffc003ff80000f80fc1e00000000003c
  | 4, 0 => 0xcdb03f6000000000001e7fc67cf199ffe79e18e11733300336c0fd80000308319000780071c00380061801800ff00ff0007fc0ff000ff0f740001ffffffffe00000001ffc3c3f8c0003303fc30c30c22ffffffff03fff80000000000
  | 4, 1 => 0xf0ff1cf1c733800ffff3ff75e1e039e00e67001e79e79eebc3c07fc7fcfe003cf3cf3df00007f9927e0480000000000ff00fffffffc0ff000ff0ffffffe01e00e071ffffffffe0bfffc7c07e0f00000f00c01c78600e78e39980079e79c7ba
  | 4, 2 => 0xf3f31cf1c7f3900f3cf7df740001fffff0001ffffff9fff3c3c070000000003cf3cf3dc007f80000001f80000007800fffffffffffffffffffffcefe1e001e30e67001e79e79ecbfffc0336c0fdb332cbfff3bf8780e78e00000079e79e000
  | 4, 3 => 0xf0f0fffffff3ffffffffffffe1e001e00000001e79e79e03c00073c71cc0000003cc3dd7878707f03e1ff87fe7fffc3ff00ff0007fc000000000f70000039e00e07001e01e19ee8ccc3fcc11f020ccc30d50c41999ff9927e04981a01a2980
  | 4, 4 => 0xf00703800f3cf0cf05fe01fe000ff81fe001fffffffffc000000003fffffffc007f807f8003fe07f8007e07ffff00fffffffff00000000000000039e38000001e79e19ee3ffc3ffc71ffe3fc003fc3fffffffffffffff807ff807800
  | 4, 5 => 0xfff803f00000000001e1e039e38e67001e79e19eebfc03fc001ff03fc003fc3fffffff07fdbfffffffffffff7fcfc00cdb03f600f3cf3c0019f9e019b607edff9e79d79dffc3ffc001ff03fc30ffcfff80000000000007f8007f87ff
  | 4, 6 => 0x1cf1c000000000000f71fffe01fff007ffffffffe0000003fcc93f02400000003fffff87ff8e3ffc0079e79e7ba3333ff324fc09000003553119998019b607edff9e79d79dc03fc0007e0000000fc000007fff8e7efb9ff7ffffffffff
  | 4, 7 => 0xcccf00cfb83f7cccf3cabcee0001fffff0001ffe78001ff03c3ffc3fe3f1ffc30c30c3e8000707f03e1ff87e07e7fffffff0000003c0ffffffff0006667fe649f8126669a6aa003ffffffffffffc000000c0000019ff9927e04801a6802988
  | 4, 8 => 0xf0f31cf3cf33900f7df3df75fffffffffff800000000000003fc03ffe00fc03ffc0000000000066d801b66659000674f0f01cf1c7fff00f3cf3cf77fe01ffe38ff81ffe79fe1ffc0003ffc700003ffffc003fe6600700003fe07e0007f07f7
  | 4, 9 => 0xffffe30e38fc7ff0c30f308bfffffe649f813fffffffe003fc03fffffff03ffffc003fe007f807ffc01f8079e006000fffffffffffffff000ff0001fffffe0000001ffffffffff0000383f81f0fc03f0003c000000700003e1ff80007e7fc3
  | 4, 10 => 0xe0fe07c3ff0fc0ffff8799980000007ed980019559df3333ffffffffc000000000000007fffff81c7fffff867fef0f01c000730000f3cf3c0001e1fc61c7198ffe186186003fc03fc001ff03fc003fc3fe00000000000000781f81803c
  | 4, 11 => 0xffff000007fff00ffffff0060001c1ff60001f9fe4001fd000038c38e331c0000000022f8780e78e399c7ffffffffff000000000000000f3cf3cf75fffffffff0001fffffffe00333300336c0fdb332cb2abff80007f9927e04999a69a2988
  | 4, 12 => 0xff00ff0007fc0fffc0fffffe1fffc61c719fffe18619e1173333ffffe0fd800000000007fff8e78e399c7fffffff800000000000000000000fff0079998019b607ed9f97f9759fffc03fc001ff03ffffffc3ff807e007ef801f007df007000
  | 4, 13 => 0xff00ff0007fc0f0000fc0f860000000000001ffffffffffffffc00001fffc00003ffc0000007fff03e1ffffe07e7fff00ff00fff803f00fff00f001e1e039e38e67001e79e79ee0000383f81f0fc00003f3c01800071871c663ff861861845
  | 4, 14 => 0x1cf00000000f00000f71fe01fe000ff81fe001fe1f0c03fc00000000003ffc03c0007fff187fc663ff87f861845ffff000007fff00000f3c0041e01c61c0198ffe180186117fffc000000003fffffffc22fffffffffc1fb7ffffffffff
  | 4, 15 => 0xcccc00cdb03f6f0fc0fcf001fffffffffffff999659559dc0000000000003ffffff3ffffffffffffffffff8618618450f0fe30e38cc700000000001e1e1fffff0001fffffe79ff3c3fc73c7fcce003cffcf3dd19ff807fffe1f807ff9af800
  | 5, 0 => 0x7fff000000000066667fe649f8126669a000620cc03fcc93f000ccd34d40c400007fffffe1f800000007ffcccc00ffb03ffccff2cafcef999801fff07ff999659559dc3c3f80380301ffc30c30c20ffff8e78e00000079e0007b8
  | 5, 1 => 0xffff00cdb7fffcccb2fffceffffe39e38e67001e79fffee80003ffffe0003332c80033a007f807ffc01ffffff867845ffffe0fe07c3f00000000001e00038000e60001e01e79eebfffc000000003ffffffffff80000000000007fffffff800
  | 5, 2 => 0xf0f0fcffc7f3ff0fc0fcff87ffe1ffff8ffffffff9ffffff333383fedffff332cb2ab3bf8787e78e3f9c7879e7fe7fb00001cf1c733800000000f759f9fc79f71fefff9e79d79dfc3c3f3ff1fcfc03cf3cf3dd66667fe6d81fb7fe596557ff
  | 5, 3 => 0xf0f01cf1c7338ffffff3cf75999801fb6e7fd99f65f5dfdc0003f3ff00003c3ff0003fc7ffffffffffff80780786782cccce0cdb7ff6fccb2feafefff99ff9b6ffec000000000000000000000000ccd34d54c47ff87fffffffc7ffffffe7ff
  | 5, 4 => 0xff00e0fe07c3ffffc0ffff860001ff9b60001ff964001ff3333073f7c0fdb33efb2abfff8787ff8e399c7ff9e79e7feffccffffffff6fffffffaffe0001fe000000000000000003ffffffffffffffffff2abfffffffffffffffe67df7df7ff
  | 5, 5 => 0x1cfdf0000ccfbe000ff9f998399b6e7ed99965f75ffffffffff81ffffffffffffffff807fff03fffff8007f87ffff001f00003c00f000030079fe01fffff0001ffffffe1ff3fff3fff7dfffbffefbffbff80007ffffc000000000007fc
  | 5, 6 => 0xffffffffffffffffffffff87fffffffffffffffffffffffccccc7c01200000c034040047e7e7e7ffbffffe7ff7ffffff0f01c01c03000003c030071f9f839fbee7fd999659559dfffffffffffffff3fcbfbffbfffff07f03e1ff87e07e7fc3
  | 5, 7 => 0x330032480090034d005001fffffffffffffff965ff5fffc3c3f3ff1cce3c3ff3cf3fd00007ffffffff80000000000ffffffffff338ffffffffffde1e039e38e671e1ff9fffeebffff83f81f0fffffffffc0000000e78e00007ffff8007b8
  | 5, 8 => 0xcccce0ffb7fff00000000001ffffc0000f801fffffffff0ccccc00001f02400000d540000007fff000007ffe00007fcccccfffffffffffffffeffffffffffffffffffffffe79ffbfffffffffffffc3ff3ffffdffffffffffffff87e00007c0
  | 5, 9 => 0xff00fffe07ffff0fc0fcff87fe01fffffffffffffffffffffc03fff81fffc00000000000000707f03e1f800000007c3f0f01cf1c733800f00f0cf05ffffc1fc00001fffffffff03fffffffffffffffcf3ff3fffffffffffffe07ffffffffff
  | 5, 10 => 0xf0f01cf1c733800c30c28c65ffffffffffffffff81fffffffffffffffffffc3f03f3c007fff8000000000781f818000fffffffffffffffffffffff9f9f9fffffe7fdffffff7dffffffffffffffffffffff3fff8181f1810460099820820800
  | 5, 11 => 0xfff1c0000fff3c000ff9ff99ffff6fffffffe5ffffffffc073c71cce3ffcf3ff3dd7fffffffffffff80007e07c3fffffcffc7f3fffffffffff7e1e1f9ff8fe7e00000000003ff33ff36dffdb332cb2ab3bfffffffffc0007ffff8007fc
  | 5, 12 => 0x19999fffff07ed999659559dffffffffffffffffffffffdd60600078c399c007987967b2ffffffffffffffffffff0fffffffffffff87ffffffffffff333383fec0fdbf3fcb2abfbff807fff03fe07ffe07f87ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0f05cf1c733855f3cf3cf75fffffffffffff555d759f59eaaabffffe8a03ffffd4c3fe78002e28439882aa8a7987baaaaafffffa280fffff530ff8aaabd1fc0faffe1f81f9ff0fc00171421cc4155453cc3dd7fffdbf7fefffd5575d67c67
  | 0, 1 => 0xffffb7effdfffffffffffdfffffffffffffff555d759f59ffffe4aadb20b7fffffffd4c2aaaf47f03ebfd0560567d43ff00ff5497fd2ff514ff0fffe1e0b9e38e670abe79e79eebfc03fd525ff4bfd453fc3ffffe65be6daffb7fedb7fd6ff
  | 0, 2 => 0xcccc25cdb17f6cccb2caaceffffffffffffff555d759f59eaaabffffe8a03ffffd4c3fe7fffdbf7fefffd5575d67c67ff00b74495fd2ff514ff0dffffff6fdffbfffffffffffbfffffffffffffffffffffffffffffdbf7fefffffffffffeff
  | 0, 3 => 0xffffb7effdfffffffffffdfffe01fea92ffa55400158159ffffedfbff7fffffffffff7fffe65be6daffb7fedb7fd6ffa0005c508220055514530f7198004a8922fa5988219419dfffffffffffffeaabaeb3eb3d0502e78e11002af9e2987b8
  | 0, 4 => 0xf0c05cd18733055d34f38f75ffffffffffffffffffffffff3000951245f4b310432833bffffc955b6416d5575d67800aaaafffffa280aaaeb000ac94140b1e284000abe78a61e633331b7f6cdfdb73ecb6abfbff807faa4bfe97fa8a7f87ff
  | 0, 5 => 0xf00f5c5aaf315555d7f33f746667b4649d0126669a6aa622aaaa4aada0003ffffd4c14c7fffffffff556d5575d67d64cccc25cdb17f6888a288a8cfffff6fdffbfffffffffffbfff3c0d79755feb77cf3ef37fff805ba24afe97fa8a7f86ff
  | 0, 6 => 0xcccc25cdb17f6cccb2caacefffff2556d905bfffffffea62a803fd5248a03fd4514c3fe55550b80fc1400781f81803c00006d54937d200000000acffe01fea92ffa5fea29fe1ffd5557a3f81f5ffc3f03f3fe1ffffc955b6416ffffffffa98
  | 0, 7 => 0xccc025c5917f2ccc30ca8cefffffffffffffffffffffffffeaabfffffce43fffffcc3ff7a802e2843fa92aa8a7f87bb5555000005d7f00000acf0075555fffff4501ffffea61ff2aaabffffe8a03ffffd4c3fe2aaaf47f03ebff87e07e7fc3
  | 0, 8 => 0xf0f014e1c533855f3cf3cd75fffffffffffff555d759f59d5557a3f81f5ffc3f03f3fe1fe003eaa4bbe96ea8a7d87ffffff92ab6c82dffffffff53199984b9b62fed999659559df33309736c5fdb332cb2ab3bd5557d7fb50007ffffa987d8
  | 0, 9 => 0x555145305300000000000000aaa28a60a63fc02480012003fd453fc14c666612e6d8bfb44451445467aaaafffffa280fffff530ff81fff475ef19df555d619e116aaaadfbfe0a03ffffd4c37e7ffffffffffffd5575d67d67
  | 0, 10 => 0x5555e8fe07d7ff0fc0fcff8601fe0156d005a015d601e003ffffffffffffeaabaeb3eb3f8782c78a389c2af9e79e79aff00920004800ff514ff05301e1f461c7198f54186186117fffe4aadb20b7fffffffd4c2aaaf47f03ebffafea7fffdb
  | 0, 11 => 0xf5555c5087f7f55514ffff7755542e03f0500bea7ea60af3ebebfffffcee2aabae832b378782e78e399c2af9e79e7bacccc25cdb17f6cccb2caacefe000b8a10e620aaa29e61eeb33309736c5fdb332cb2ab3be60012a248be944000440467
  | 0, 12 => 0x5a5aa30e3d1b8aa0c3a0c08dffff2556d905bfffffffea63fc03fd525ff4bfd453fc3fff8782e78e399c00514506522aaaafffffa280fffff530ff81555475ef0101555d6000113c14171421cce155453cf3dd660012a248be96ea8a6d86ff
  | 0, 13 => 0x5f5febfe3fdfffafc3fcff8ffffff5fedfafffffffffff6f3200971645f4b330c32833bafafd1871eeffd5061d67847f0005c508731055514f30f75fe01fea92ffa5fea29fe1ffd555683b8175ffc3f03f3f61d5557ffffd1407d7f5a807e4
  | 0, 14 => 0x48f00200050f00500f0198004a8922fa5baa29b61bfeaaabffffe8a02aabac002b2664412e6d8be9666596506775500e85407d52f0500fc0f8798884b9922fed999219559dffc02dd1257f4bb9043b833beeaad2f74affffe7e87f7ef7
  | 0, 15 => 0xf0f05cf1c733855f3cf3cf75e000b0a00e220aaa29e61e695557a3f81f5ffc3f03f3fe1ffffffffffffffffffffffffffffb7effdfffeeefbeefcee01fe9176d405a015d601e403fc03fd525ff4bfd453fc3ffd5552ff8fd1402ff9fa987bc
  | 1, 0 => 0xfffffaff6fd7ffffffffffb6ab55d0aadfaa5e0a57f81f0eaaabffffe8a03ffffd4c3fe666612e6d8bfb66659655677aaaa1701f82800a02b00004801fe0156d005aabffea7ea61555616aa52ab7c3f03f3d527ffffffffffffd5575d67d67
  | 1, 1 => 0x5555e8fe07d7fa0ac0acfa87feab6fdd2bffffffa9fffbfffeabfffffff4aaabaeb02b3f8782e78e399c2af9e79e7bafffffffffeaadffffffffff8aaabd1fc0faffe1f81f9ff0ffc03fd525ff4bfd453fc3ffe60012a248be966208650677
  | 1, 2 => 0x5555e8fe07d7ff0fc0fcff875555fffff4501ffffea61ff15557a3f81f5ffc3f03f3fe1d5557ffffd1407ffffa987fcf0f05cf1c733855f3cf3cf74a0a091e00e270a1e01e19e0b3300971645fcb330c32a33be60012a248be966208650677
  | 1, 3 => 0xf0f05cf1c733855f3cf3cf75ffff2556d905bfffffffea633000951245f4b310432833bffffc955b6416ffffffffa98ffffb7effdfffffffffffdfffe01fea92ffa5fea29fe1ffc0003a3f808003c3f01403e07ffffd7fb7ebffffffffffdb
  | 1, 4 => 0xdd00a54495fd2fc510fe0defffff6fdffbfffffffffffbff3100971245fcb330432a33be60012a248be96620865067700006d54937d200000000acf4b4ab9e385c8eabe78be7ee7ffffffffffffeaabaeb3eb3f8782e78e399c2af9e79e7ba
  | 1, 5 => 0xaaaa92ab69552fffff530537eaabf9fd0feffebfa9ffffed400121401c44141403c03c178782e78e399c2af9e79e7baee00ff54937d2ff514db0ffeaaabd1fc0faffe1f81f9ff0fffff7befbecf6aabaeb3e9100000000000002aa8a298298
  | 1, 6 => 0xf0005c508731000000a00a44aaab01540905be1f81f9ea0333309736c5fda2228a22a33aaaaf47f03ebff87e07e7fc3ff00b74495fd2aa000ac08cfffffffffffffffffffffffffc3c04285100a157cf3cf14c0000747f01000787e02807c0
  | 1, 7 => 0xffffffffffffffffffffffffe000200008000aaa29e60a63fffedfbff7fffffffffff7f807f8055b401680575807800cccc25cdb17f6cccb2caacefff556fdffbfa5ffffffe1bfffffffffffffffffffffffffffffffffffffffffffffffff
  | 1, 8 => 0xff00ff5497fd2ff514ff0ffff800faa92efa5baa29f61fffc3c173c71cce0028a28329100002408010002aa8a298398ee00b744917d2ff514db0dfeb4b497e07e370b5e07e19e1bf000d51255f4b75453ec37faaaaf47f03ebff87e07e7fc3
  | 1, 9 => 0xddddedffb7ffffcff2feffefe1e0634aa89d4abe79e78b77ffffebfdbf5feaabaeb3ea18787d1871c663ffaebaf9addfff0b7e5d5ffafff3cffcdfeaaaa00000bafeaaa29ffea6ffffedfbff7fffffffffff7fff807faa4bfe955000560567
  | 1, 10 => 0xffffffffffffffafebfcffceaaabd1fc0faff4b5a95ff56fffff7befbecf7ffffffffdd07f851d2a867555514066045ffffdefbefb3dfffffffff74aaabd1fc0faffc1d81d9fd0d56a802adb754802baeb0001f7775bf7fcbfb55575c45467
  | 1, 11 => 0xccc025c5917f2ccc30ca8cefe000b8a10c400aaa29e61ee3fffe4aadb20b6aabaeb3c007e7e3efefbbff44555547567ffffffffffffffafebfcffcfffffffffffffffffffffffffbaaadfbfe5f4bfffff6c37fff806f2843d887fa8a7f87ba
  | 1, 12 => 0xcccc25cdb17f6cccb2caacef99804b8b22fe5998619519dea957fd5248ab7fd4514fffe000024080100000000000100ffffb7effdfffffffffffdffe1e0b9e38e670abe79e79eeb33309736c5fdb332cb2ab3bffffdbf7feffffd7f5fe7ee7
  | 1, 13 => 0x5555e8fe07d7ff5fd4ffffb7fffffffffffff555d759f59ffc03fd525ff4bfd453fc3ffaaaa800002ebfaaa8a7ffa9b00ff00ab6802d55fff53f531fffffffffffffffffffffffeaaabffffe8a03ffffd4c3fe2fffd1d7beeffd5575d67847
  | 1, 14 => 0xf0f05cf1c733855f3cf3cf75e1e0b9e38e670abe79e79ee80ffe0aada20b48abac13c00557ffffffd156fffffa9fffc00aa00ab6800000aeb000001ffffbdf7df67bffffffffeebf3f0d7b7d5ffb77efbefb7feeeed2f7daffffe7f97f7ef7
  | 1, 15 => 0xdddda5efb5fffa8ae2acf8ce1e1f461c7198f54186186117ff32df36d7fdbff6dbfeb7f800024080100000000000100f0f05cf1c733855f3cf3cf7555542e03f05001c0760400d3838173c70ccc157cf34e3dd19806d080340011000120100
  | 2, 0 => 0xffff92ab6c82dffffffff531feabfffd2fffffffa9ffffffc3fd73efbccf557fffcffdd7fffdbf7fefffffffffffefff0d05cf18733855f34f3cf75e140b9e38e620abe79e61eebd7d573c71fdfd57cf3fffddd0552e7df51002afffa987b8
  | 2, 1 => 0xf0f05cf1c733855f3cf3cf74000090200400000000000403bbbadfbfe5fdbfffff6eb7ffe661ae6dabfb6eedb7dd6ff0f0fa30e38885aa0c30c3089f5f5fffffe771fffffe79ffbd7c173c71fde957cf3ff3ddfe7e1af6fabff44555547467
  | 2, 2 => 0xe0c05cd18333055d34d38f75fffffffffffffffffffffffeaaabffffe8a03ffffd4c3fe1988ed1903404999a21aa98800002544917d2000000008cfe1e0b9e38e670abe79e79ee8cc0368401a000cc410d40c4667f92f7fcbffe677de57e77
  | 2, 3 => 0x5500aa0002d00ac000f0001415461c7010154186000113d7d7f3ff1fdffd7ff3ffffde66612e6d8bfb6eedb6dd6fff5f5fcffc7f7ff5ffcfffff61e1f461c7198f54186186116aaab7befa8803ffffd4c3dc7f806f2843d887fa8a7f87ba
  | 2, 4 => 0xa00a30410080aa00000008999f84bdbe2ffd99d7595d9dfc3c173c71cce157cf3cf3dd282800000289c0000050600200ff00ab6802d00aeb00f00155542e03f05001e07e0600f2aaa85c07e0a003c0fc0c01e2afff47fb7ebff87f5fe7fc3
  | 2, 5 => 0xa0f05cf1c222855f3c53cf714140b9e384400abe78a61ee157fc02adb75fc02baeb3c01ffd57ffffffe97ffffff87fffffffffffffffffffffffffffe01fea92ffa5fea29fe1fffc00173c21cc4157c53cc3dd7fffffffffffffffffffffff
  | 2, 6 => 0xfff0fff5d7ffafff3cffcffe1e1f461c7198f54186186116aaabffffe8a03ffffd4c3fe78282e784399c2af8a79e7baccff25eff97ffccefbcafcee01fe0156d005a015d601e0033110973245fdb332432ab3bfffffffffffffd5575d67d67
  | 2, 7 => 0x5555000005d7f00000acf007ffffbdf7df67bffffffffeebf3f1f7f7ddffb77efbefbffff807faa4bfe97fa8a7f87ff5555e8fe07d7ff5fd4ffffb7fe01f4a80faa5fea29fe1f6d55540000175fc00002b3c01e67f92f7fcbffc4575c47c67
  | 2, 8 => 0x50500500501e1e0b1e28e270abe79e79e6bc3c173c7188a157cf3cf3dc666612e6d8bfb4445144546700006d54937d200000000acfffff2556d905bfffffffea61414123c01c4e157c53cf3cd2aaaf47f03ebff87e07e7fc3
  | 2, 9 => 0xaaaafffffa280fffff530ff9fffffffffffffffffffffffc3c3e8c38e331ea830c30c22fd7d2ff8ff9dc2ff9ff9e7be00006d54937d200000000aceaaaa00000bafe0000159e00f32209736c5f4b332cb2833bd5557ffffd1407ffffa987fc
  | 2, 10 => 0xf0f05cf1c733855f3cf3cf74000000000000000000000003c3c173c71cce157cf3cf3dd7f87ffaf5ffebffaebff9ffff0f05cf1c733855f3cf3cf744444b420940000601a020423f403f5525ff4bf5453fc3ffd5550b80fc1400781f81803c
  | 2, 11 => 0xf00a30410cc2aa0000c008abebfd7fc7fbfff5f87f9ff1c141680380311e8030030c20e67712f7fcbfb6677de55677f0f05cf1c733855f3cf3cf75fffffffffffffffffffffffe828173c708800028a00029078782c78a389c2af9e79e79a
  | 2, 12 => 0xcccc25cdb17f6888a288a8ceaaaa00000bafe0000159e00f33309736c5fdb332cb2ab3b9999ed1927404999a69aa9883333da324e8093334d355311fffffffffffffffffffffffffffecebdf33beaabaeb3c22aaaaa47803ebfa87807e7f83
  | 2, 13 => 0xf0fa30e38cc7aa0c30c308bff99ffbb6ffedffb6dff5ffc03fc02ada00b402bac03c00050501801c04005001800004cccc25cdb17f6c8ca2c8accffe01fea92ffa5fea29fe1fffc3c173c71cce157cf3cf3dd78502e78e39882af9e7987ba
  | 2, 14 => 0xffffdabb6e82dffffffff731e1e0b9e38e670abe79e79eea828173c70880157cf14c3dc7ff87ffaebffd55514566567f0f05cf1c733855f3cf3cf7599984b9b62fed999659559dffffedfbff7fffbbbefbbf3b800036aa49be900000000567
  | 2, 15 => 0xf0ff5cfbef33d55ffff3ff74000090200400022208220623fffe4aadb75fffffffffd4daaaa80000241680000567800f0f05cf1c733855f3cf3cf7599fe4bdff2fff115d711f19eaaabffffe8a03ffffd4c3fe667f92f7fcbffeefffedfeff
  | 3, 0 => 0x1ffff6fdffbfffffffffffbfc141400000311c0000030c00fafaae78e3fbfaaf9e7fffbb5555e8fe07d7ff0fc0fcff8799984b9b62fedbbb6db75bffffc3ffd75ffebffcf3ff3ffd5557ffffd1407ffffa987fc
  | 3, 1 => 0x5009028000000000048aaaa00000bafe0000159e00f3110973245fdb332432ab3b8787d1871c663ffaebaf9addf0f05cf1c733855f3cf3cf755555fffff4501ffffea61ff3fc03fd525ff4bfd453fc3ffffffffffffffffffffffffff
  | 3, 2 => 0xf5ff5cfbeff7f55fffffff77fe01fea92d501fea29fe1ff3d7d573c71fdfd57cf3fffdde66612e6d8bfb666596556773333da324e809222492452001e15461c719855418618011733309736c5fdb776db6eb7fd0402e68c11002ae9a2987b8
  | 3, 3 => 0x1ddddfffff6fedfffffb75ffeaaabffffe8a03ffffd4c3fe666612e6d8bfb6eedb6dd6fff500fc5487f52f5514ff0ff7e000b8a10e620aaa29e61eeb800171420cc41554534c3dd55557ffffd1407ffffa987fc
  | 3, 4 => 0x5555e8fe07d7ff5fd4ffffb7e1e0b9e38e670abe79e79ee97c028c105774aa8002b00239999ed1927404999a69aa988eeee37cdf97f6cfcbfcbacff5f5ffffff5d8fffffebe7ff43c3e8c38e775ea830c30c23ff807faa4bfe97fa8a7f87ff
  | 3, 5 => 0xf0f05cf1c733855f3cf3cf75fe01fea92ffa5dc821dc1ddffd57fd525fffffd453fffffaa80000002ea900000560003fffffffffffffaaaebacfacffe07fead3ffa7feaabfe3ffebebfffffebb1fffffd7cffed5557ffffd1407ffffa987fc
  | 3, 6 => 0xff00ff5497fd2ff514ff0ffe0000000000000000000000000000000000001554514c14c7fd57ffffffe97ffffff87ffcccc25cdb17f6888a288a8cfe140b9e38c400abe79e61ee2aaabffffe8a03ffffd4c3fe7f88ffaa4bfedffa8a7fafff
  | 3, 7 => 0xaaaa1701f82800f03f03007801dc0156d0048015d601400003fc02ada00b402bac03c002aaa800002ebf80000567803cccc25cdb17f6cccb2caacefe1eab9e38e67aabe79e7feebe803fd525ce43fd453cc3ff50502e78e11002af9e2987b8
  | 3, 8 => 0xaafffffffa2adfffff53fff9ffffffffffffffffffffffffc3d573ef1ccf557ff3cffdd000000000000000000000000fafaffffff3b8ffffff3cffddddd6fdff2fedfffffb75bffb3b0d7b7c5fdb77efb6eb7fe66e92e6d8bffe6659657e77
  | 3, 9 => 0xf0fa30e38cc7aa0c30c308bfe01fea92ffa5fea29fe1ffd5557a3f81f5ffc3f03f3fe1ff807faa4bfe97fa8a7f87ff0e0ea30e384c6aa0c308208a060794241500244082082403ffffffffffffeaabaeb3eb38787d1871c663d5061861845
  | 3, 10 => 0x5555e8fe07d7ff5fd4ffffb7fe01fea92ffa5fea29fe1fffd7d7e3fd1f5ffd7ff3fffedff007faa4bbe97fa8a7d87ffff50fff497ffafff14ffcfffff996f9b6bfed5514559519ffffecebdf33bffffffffd6e8787c10514402d5061861800
  | 3, 11 => 0xf000a14002800a2800c001d800faa926fa5baa29b61fffc28173c71cc4157cf3cc3dd7fffc955b6416d5575d67800f0505cf08733855f14f3cf75e1e0b9e38c450abe79e79ee3c3c173c71cce157cf3cf3dd78282c780389c2af8a79e79a
  | 3, 12 => 0xccee25cdf97f6cccbbcaaceeaaabd1fc0faffe1f81f9ff0ffc03fd525ff4bfd453fc3ffff807faa4bfe97fa8a7f87ff5555e8fe07d7fa0ac0acfa861e1946186198d5410418411557ffa3fdbf5ffc3faff3fe1f8782e78e399c2af9e79e7ba
  | 3, 13 => 0xaaaafffffa280fffff530ff955542e03f05001e07e0600f330309532c5f5b3124b28b3bf87d2e7df799c2affff9e7baccff25eff97ffccefbcafceeaaabd1fc0faffe1f81f9ff0eaaabffffe8a03ffffd4c3fe55557ffffd1407ffffa987fc
  | 3, 14 => 0xaaaafffffa280fffff530ff9f5f5fffffe771fffffe79ffbffff7befba8b7ffffffffdc78502e78e39882af9e7987bacccc25cdb17f6dcdb2daadeffeabfea92fffffea29fffffffc03fd525ff4bfd453fc3ffe66612e6d8bfb6eedb6dd6ff
  | 3, 15 => 0xa0ff5cfbea22d55fff53ff714140214280000abe78a60a607c7e8c38f333ea830cb1c22aaaaf47f03ebff8fe27effcb5555000005d7f00000acf0075555fffff4501ffffea61ff2aaabffffe8a03ffffd4c3fe000002804814000000000024
  | 4, 0 => 0x2544917d2000000008ce1e7f465cf199f5459618e11733309736c5fdb332cb2ab3b800780051400280061801800ff00ff5497fd2ff514ff0ffe0000daa926fa40000000159c3c3e8c38e331ea830c30c22fffffffffffffd5575d67d67
  | 4, 1 => 0xf0ff5cfbef33d55ffff3ff75e1e0b9e38e670abe79e79eebc3c177c75cee157cf3cf3df000024080100000000000100ffaafffffffd2fffffff0fffffffb5f6df27bffffffffe6aaaa85c07e0a003c0fc0c01e78702e78e39982af9e79c7ba
  | 4, 2 => 0xf1f15cf1c7b3955f3cf7df75fffffffffd55bffffffffff3c3c173c7188a157cf3cf3dc002a80000001680000007800ffffffffffffffffffffffffe1e0b9e38e670abe79e79eeb77749736d7fff332cbbbf3bf8782e78e31142af9e79e7b8
  | 4, 3 => 0xffffffffffffffffffffffffe1e0b1e28c050abe79e79e63c28173c71cc4157cf3cc3dd7afafc7fa3ebffaffe7fffdbff00ff5497fd2ff514ff0fffe0a0b9e10e670abe29e79ee8ccc368c11a020ccc30d50c41999ed1927404991a49a2980
  | 4, 4 => 0xf0f058f14713855f3cf3cf35fe01fea92ffa5fea29fe1ffffffe4aadb20b7fffffffd4c7f807faa4bfe97fa8a7f87fffffffffffffffaaaebacfacfe1e0b9e38c450abe79e79ee3ffc3ffd75ffebffcf3ff3fffffffffffffffd5575d67d67
  | 4, 5 => 0x1e1e0b9e38e670abe79e79eebfc03fd525ff4bfd453fc3fffffffffffffffffffffffffffcfc35edf57feddfbefbedff9f9f4f9f73fefdd9e79d79dffc3ffd7afff5ffd75ffcfff80000000000002aa8a298298
  | 4, 6 => 0xa0a05cf1c220055f3c530f71ffff2556d905bfffffffea60000120400800000000000807ff87ffaebffd7ff9e7fe7ff11114810068090000024520199984b9b62fed999659559dc02a80005a0000000ac000007fffffffffffffffffffffff
  | 4, 7 => 0xcccf25cfb97f7cccf3cabcef5555fffff4501ffffea61ff03c3e9c3ae3b1ea830c30c32aaaaf47f03ebff87e07e7fc3ffff92ab6c82dffffffff5306667b4649d0126669a6aa623ffffffffffffeaabaeb3eb38019a4192500480124802900
  | 4, 8 => 0xf0f35cf3cf33955f7df3df75fffffffffffff555d759f59c03fc02ada00b402bac03c00666612e6d8bfb66659655677f0f05cf1c777a55f3cf3cf77ff41ffebaffa5ffe79fe1ffeaaabffffe8a03ffffd4c3fe6e8076aa4bfe97e2887f07f7
  | 4, 9 => 0xf0fa30e38cc7aa0c30c308bffffb576dd05bfffffffee63feabfffffff4bffffffc3ff807f8055b401680575807800fffffffffffffffffffffffffffffffffd55bffffffffff15557a3f81f5fe82b02b3ea1aaaaf42a03ebff82807e7fc3
  | 4, 10 => 0x5555e8fe07d7ff0fc0fcff8798884a8922fed988219559dfffffffffffffeaabaeb3eb3fd7d7fffff9dc7fffff9e7fef0f05cf1c733855f3cf3cf741e1f461c7198f54186186117fc03fd525ff4bfd453fc3ff80000000000000280a018018
  | 4, 11 => 0x5555000005d7f00000acf0071111dbff64501f9fe4a41fd000008410413080000000022f8782e78e399c2af9e79e7ba000000000000055514530531fffffffffd55bffffffffff333309736c5fdb332cb2ab3b9999ed1927404999a69aa988
  | 4, 12 => 0xff55fffe97ffffffd4fffffe1ebf461c719df5418619e117bbbbffffedfdaaabae22ab3ffffef7df7d9efffffffffba00000000000000000000000199984b9b62fed9b96d9759fffeabfffffff4bffffffc3ff807e0054b001600555007000
  | 4, 13 => 0xff00ff5497fd2fa500fc0fce0000000000000aaa28a60a6155540000175fc00002b3c01ffaaffff4bffffffea7fffff00ff00ab6802d00aeb00f001e1e0b9e38e670abe79e79ee95557a3f81f5fe82b02b3ea1800010820826100000000045
  | 4, 14 => 0xa0005cf08220055f14530f71fe01fea92ffa5fea29fe1ffc03fc02ada00b402bac03c0007d7d187bc663d50758618455555000005d7f00000acf0061e0b461c2198f54180186117fffe4aadb20b7fffffffd4c7fffffffffffffffffffffff
  | 4, 15 => 0xdddda5efb5ffff8fe2fcfdcffffffffffffffdddf7ddfddc0000000000001554514c14c7ffffffffffffd5575d67d670f0fa30e38cc7aa0c30c308bf5f5fffffc551fffffe79ff3c3e973c7bcce157cffcf3dd08ff8055b641680575927800
  | 5, 0 => 0x1552000000000066667b4649d0126669a6aa620cc8b68c93a000ccd34d40c4000036aa49be900000000567ccdd25efb17ffccef2cafcef99984b9b62fed999659559dc3c3e8838a311ea830c30c20ffffef7df7516fffffffffb8
  | 5, 1 => 0xdddd25cdb5fffcccb2eefcefebeab9e38f67aabe79fffeeaaaabffffe8a03bbbed083ba007f8055b401680575807800fffffaff6fd7faaaebacfa87e0a0b9e10e670abe29e79eebfffe4aadb20b7fffffffd4c00000000000002aa8a298298
  | 5, 2 => 0xf5f5fcffc7f7ff0fe8fcffc7ffebffffaffffffff9ffffff7777b7fedffffb3bcbbbfbbfaf87e7ae3fbd7af9e7fe7fb00004c508331000000000a459f9f4f9f73fefdd9e79d79dfd7d7f3ff1fdffd7ff3ffffdf7667feed9bfb7fedb6dd7ff
  | 5, 3 => 0xfafadefbef338ffffff3cf75b9b8dbfb6effdb9f65f5dfde8283f3ff08803d7ff14c3fc7fffffffffffffd7f5fe7fe7ddccedddb7ff6fcdb2feafefff99ffbb6ffed5514559559c000000000000044410440447ffd7fffffffd7ffffffe7ff
  | 5, 4 => 0xff55fafe07d7ffffd4ffffb75511ffbb64501ffb6ca61ff3b3b1f7f7cdfdb77efb6ebfffd787ffaeb9dc7ff9e79e7feffeeffffffff6fffffffafff5401fea92450154000001593fffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 5 => 0xa8a87dfdf2280ddfbe530ff9f998fbbb6efedbbb6df75ffffffffffffffffffffffffffffaaffff4bffffffea7fffffaa001700902800f014030079ff55fffffd501ffffffe1ff3fff3fff7dfffbffefbffbff800036aa4914000000000564
  | 5, 6 => 0xfffffffffffffffffffffffffffffffffffffffffffffffc88884801200000c034040047efefefffbffffefff7fffffa0a01401c02000503c030071f9f8fbfbeeffd99d75d5dddfffffffffffffffbfeffbffbfffffd7fb7ebffd7f5fe7fc3
  | 5, 7 => 0x3300224800900249005001ffffffffffffffffffffffffc3c3f3ff1cce3d7ff3cf3fd000036aa49be900000000567ffffffffffbbdffffffffffdebebb9f78f67bebff9fffeebffffebfdbf5ffffffffffedd5556f7df51007ffffa987b8
  | 5, 8 => 0xddddedffb7fffa8ae2acfacffffff5fedfafffffffffff6c4444000012024000009140055007fff491407ffea2987fcfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd7f5fe7fe7
  | 5, 9 => 0xff55fffe97ffffafc0fcffcffffffffffffffffffffffffffd57fffa5fffeaab02b3eb38000342a01aa900000000543f0f05cf1c733850f28f0cf45fffff5fedd05bfffffffff63fffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 10 => 0xf0f05cf1c733844e38e2ce65fffffffffffffffffffffffffffffffffffffebfaff3ff3d5550900b40000781f818018fffffffffffffffffffffffffdfdfffffeffdffffff7dffffffffffffffffffffffffff8181c1010440091020820800
  | 5, 11 => 0xaaa0fff5d2280fff3c530ff9ffbbffff6fffffffedffffffffc37bc71ece3ffcf3ff3dd7fffffffffffffd7f5fe7fe7fffffeffeff7fffffffffff7ebebf9ff8feff415d159f58fff33ff76dffdbbb2cbbabbbffffffffff556ffffffffffc
  | 5, 12 => 0x1ddddfffff6feddddf7955ddffffffffffffffffffffffffe8682678c399c2a7987967b2ffffffffffffffffffffffffffffffffffffffffffffffff3333b7fecdfdbf3fcb6abfbff807fff4bfe97ffea7f87ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 95 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 95 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 743 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 743 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 743 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 743 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 67
  | 7 => 501
  | 8 => 364
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf8f912c3f5100085f29b3247ef4a4cd2ebe6640ce824142ae750de15e4c9a588de5eda3edb8943b5da425d24d755e02bd07810f2cbb3b3b1c816bf8fc6f4f36dc3390253c214bec5bf4ff015be2bac87bc27d564b32de9fdb169cf96b14341cfac21df0fa71fe5b6a6a06b6b9d76816d97bb63189418329792a0a6528f9c8d7d8725aff181ce7d7880a79a677a78f95770565f5b6eadc27568223d0b5c7a160f5c091ef45959503758b8397f58a6d21854bdbfda4ffc6e7e4a4150293dc8c2183909b27a380da3c326ba059f2595c2111d7b666a146de57c100e58180b2cbf290abdc0df0808b1a80743aceb06e46e1a024d935301f2ba4a01294fc50120ba69
  | 6, 1 => 0xfe445f51fbb9981df9ef8ce0
  | 7, 0 => 0x21704206213bcf5820e552502095c482200418631fb56d7a1dd37b561daf3f791c71e48819a37236199cc2f1195e111b193520121931313f18c6294d18780cfb16aed34e1566e6f213d5607813b0aa6913a9910b1306919e12dfbd1b12a578e812344f221224450011bef2391137c7760f3ad1d20e602a860ddfc2d80d69f8b30cf472090cd142340ca67d530c51f0e90c3bfefa0b20270b0aacf1fd0a6e173a0a4627ff0a448bfe098bc15f0975d7d209380fd408c240fe08ba34af074f51840703f3cf06eb5efe068504fc0575471604f27c6e04bc7839048b09aa0469870f045d2b9c04597f0c03ccfee401701e9d0145ee0800fe0bba00ab292d0013caee
  | 7, 1 => 0x3f341a963e02b9c43dab0aa53da1925e3d0d0d823c799cf33abf5c353a73dc373a13611739b58883399419c33976a0a93926d0fb391876fc390fc92637bbaded3785e04c375409f437235dc336e9b4de35ab76f5352a8716348bc674347febe2339cce0e336af7b63347d5dc330fd5ca320592b63202a67730f8a76830be63352f2ce4cc2eecde952e44bd4a2df7d7e62dc2b55f2d0125432ca043cc2c8b66352b6264c42b57d14a2a9d1417299da08429689b0728f77bf6283e128928370b7227b0a806279a93582795f4ba27848d5326cf67d326bde4b62699e7922592bbe8254d36b0253a3e042409cb5223bd7fd6239b7b15223317b121c04532218e6eda
  | 7, 2 => 0x679d2e7c6769073666991e5365a071736571c5846522b22b647651c3640b0b2163e0daa363d7187c638280e962ccf2c4621c3cdc5fd6aac35fbe7b1f5f7f5aa35e7a48b85d81b6995d2738d75c19f3645b72c7095b5bdba75a85d80d5a18f8a059dc7d0d592b844c58b8397f58abd5f657fe302e577cac46551f462254b6764c5476faa3545cc9b3543f07e953ba1c825392541d53580fea52d7e4e852bef0ce5098d8a650705f924f3dc68f4ddd2f934cc975b84c30b8a94a48bd5b4a4638e349d14abc4982a83a48eba98648d1af4748a074f046f7d7e646a5bd2745c7f05645553f88452fd3f844e89d09449cab7f42158be141dca50e41665d3f4062af31
  | 7, 3 => 0x86a6bff6868e9052867a87588645f255861c2e0f85325e8684e422e8846045eb83bda70982c7909582af60f181a40185817ed133800163fe7fefb15a7f7740317ed72b9e7e36f1407e1a41d17d7f39fa7cea26557c558fa17c23b9497bfd909a7b3c6fc47b35cfc17b2cdee67a7d5151796f7775792b006d78273e6277dab3ce774daf85769a714c76689af475fda0f175b65fd37514a64773dba243734c64ea731551ac72562a0c722f1a60722a6edb7228215c721be5d9705096566ed9ebf36def1a866dc9ac696d3864836cd6c8606c543ca86c15e9156bdbbe3f6bc734426a31dc946991849b698741c969745b9668cf74db6889e07368619d0b679e9220
  | 7, 4 => 0xa728727da6b3d68ea6a5973ba637c91aa5b70c88a53e5d47a4bc5e18a48c7509a454e127a4102773a20951b7a1d039e3a1cdfa4aa1bba7cca13f0550a11191f4a0b572ea9f55cc2d9ee8402f9edeaffc9e7e74ea9e57715f9d8adec59d693aad9d16fe069cf576d99c6c5b109c542b6c9b69b2ca9b06e3989ad50d409a1f0441988348d297b68f5e97acbdb197457b0a9661c83b928f37499282103690f27a009063591e8ff1716e8f9c8d7d8f1371988ef38f198e9fe9448df2c8258da15e9c8d6196138d1b7e4b8d0967c28bc0a1cf8b4205528b411db18b313f378b05909f8afb01f28a6c67b389a81592890870db88e0c85d880affe887e640478754b390
  | 7, 5 => 0xc8844109c7d6cdfec61e73d1c577fa23c57678aac55a2346c5321e52c47709d4c45af3f8c412c2bac3edbbc0c313fc70c25b691bc18d666cc16ce0f6c07bc497c03691f8bfc0ef26bf9eb5febf96f89dbeb18fb5be28080dbd0f724abc9c0c5fbbe8538dbbc864ccbb4021c0b9042b79b88be143b7a087e6b7599c14b7006928b6b87180b678c9cab5f12616b59fa9bab4c678f3b40f1e9bb3a760c3b30c7f63b2de4f3db2754e97b21132e4b1935d20b12b8a76b0545d2cb03607c1affadb47aff01394afb0dd90af4ca8e9af44bdc4ae320383adcaebecad3c9579ac6b4aeeac65e7a8ac52b293abd1ae2faa66fef0a920185fa90c755aa89574a1a75f0fd6
  | 7, 6 => 0xe804970ae70272e5e668c321e5ba54d6e53c10bfe4cb9d88e444d4e2e43165f4e2e37376e2e25028e1ed1569e13c0a65e123dac1e102f5a9e0c3e70de08e32fbdfcc4edcdfc005fcdfa6d682df9b9c36df6be908dedfcd84de8292f4de6f68a2de635fcdde4dcd44dc3ecb7bdc1e7956dc16dd87dba99926db9571fcdb89aee9db80ec10db640746db4e918ddb126aabda208f12d8faaf55d7494f29d64c5e49d6377cd4d62ee011d5f04245d5c22955d582a74bd4f9c91cd4d75b0cd4a27a0dd42d09d5d3e17c61d3ce8abdd2f411f7d0070b00cffe75a4cf1008b0ce4da72fcdf784aecdd866edcd88a925cd221a8cccf611f9ca3cff01c9544dabc952a32e
  | 7, 7 => 0xffed5e5cffdf9f6affd52eb8ffa51c9eff27f417fef5b678fe4ead68fe4df67ffd0dbf9cfcef2995fc868856fbdf11d5fbb3eaeffb7b65c8fb48ea22fabe59a7f9ff19d6f9b23920f9b12052f905cab7f8e60afef882ce78f85763bff838a23cf77e567bf6b5523af6934b7bf6819ca5f6787feaf5aa601df55246cef5240c81f4b52652f4a87c20f4737d4cf4182a96f2426102f0ca90eaf0c94cbff0af8180ef68ee2cef4a4cd2eefdf988ec3446d8eb5b6847eaeedd06ea86bbddea5ac554e9fc7404e9e44460e9cf2f0be8d49d57e811a6d8
  | 8, 0 => 0x281f543527dc96a02795f4ba254a64ef24ebbc022406283b22a83ace227957f721bca95920e76f151f6c42e51f1de2f31dedaf2f1cca14431c4f9d401c21cf931b5837d81b23c1681aea0a4d1a80a4a919d9378518668b02165c071915d5932115837862143b447a13753dcd1203cd3d113370610fccaf800fc3b1df0f597a970f3ad1d20f0eb80d0e0815b50dd52f760d82bce40c773f8609d68ccf09b19a3509362f25090539cd08f35af2088e2d4807db97c807c4f17b074f5184069910f8068a0226060e483705dedabf0542e9eb053879fc0455b2390449746d03b7b65302aad2c502364b0c022591170207384501203cb500e490f200e34df100ddf2a3
  | 8, 1 => 0x56e8bb23563eb4525628883b55ca6f1f548865cf547a381d53a138d55259d3f65169f3c25146eedb4ddd2f934d654bd94b8bd086490f85aa48729a87475dbbe846f7d7e6455186bb4518904744fac76444bce07c43007ac4429c681a41a5e61041082a1641063c8740fbaa51404f1c0b403c12c63ff68f7c3ef803273eaffdf93e95daab3dd5d1c13dd234a33d5b38783c72e43a3c5a87423b7a38d33a93fdb63a5d6d8d3a3de66b39b58883386f3fd6375cae6736749073360eea8235758c3a353ad8eb34f24128330fd5ca32f7a6263281b02f31cd2cc22eaf12402eada9342e4d59812dbc729b2d4e2c012b44983c2a709c1529c14690298a64c92946da27
  | 8, 2 => 0x800163fe7fd0a08c7f4e6f717f3218677e1a41d17df89e587cd1c3137bf5a68f7b9511f57b4906297b0689127a73dcc578e8b0d578bbf1df78684b4e75835276757c98e974b531aa722f1a6071ed8a3971df654070c409cc701cc08b6ffb47d66ff842d26fe334a96fdeeb236ecbe70b6dbc6b376aa6156169f7689d69dfb6346992b6f7696c7d4d6905f1de687be4eb686b79bd6820446d67fd978d670c27f96673a3f3658d4dec653f837664fe0ced63e0daa3632cf89862df2e22619d587e6123ef47611f4c9560e2837260b4fdac6067bfc35ffebdc45f0070025e7a48b85d9313835cd9d4965c4f4d0e5c19f3645b642e405a07587a586cdc5d56f6dacc
  | 8, 3 => 0xbbe65413b8d96746b8acea46b893fc46b873dd03b7687b7fb64c94f2b5f3d32ab4bc9425b3a73663b2f317fab270e6dfb1c7f7b8b1c03c6db1835a13aec60e88ae13f666ad2b887facd12ef0ac905a35ac03c689aa8f5ebaa873edcca85be6eea854886da8249728a7d86a90a7d6ccb2a787170ba7451c10a637c91aa4df4548a4219285a31aba40a11191f49f665d639e6b37349e2ebeaa9d74f3089be8037b9980045f988a940b96d0746a9676bde995cf9faa9501a0859422854892e93b1e9222e77090bdf7528fd5b8278e6174548d7050208d6196138ca08ee28c564a1f87eccaff86ca8c498533b15685096e75847d64f584515c6281c436db805cdfa1
  | 8, 4 => 0xd9ce1a0cd98aad38d8a178c2d85ec19bd7202886d70629ebd6d9413cd58cc4afd5785759d33ae6d7d3360f72d2ef6187d292fa8ed220727dd20732cdd12c9509d0a04b2ccfe18f39cf2bfc21cee4c0d7ce88a557ce295b06cdfdc547cdf784aecd2c68a3cd221a8cccf611f9ccc2315bccaea0ebcbc2a3a1cb644391cb4cccc0caea6e3dcad798a1cacc134fca61dc07c9a9074bc74fc98cc6961c3bc665ab70c65c11b6c5d12534c5b466f5c57106b6c401c7bcc3fbbc62c3c94e1ec2f82f95c28895cfc2838668c1c961a3c1a17268bffa6377bf203be4bf043721bee9bc69beaa9bedbe46a967be28080dbe137c31bde04f65bcfc50b1bca76cc7bc493651
  | 8, 5 => 0xff1600c5fbb07c3ffb7f6cb6fb7dff07fb692170fb443382f98822def8213c27f7e6f7f4f7965a78f6b1a46cf4d53b27f412b20ef3f7ad9df3b5d1abf2d2750bf2721ab8f1585dc2f110d2ecf0cb414aefced22eec49cb77ea52f08fe87f2d23e857eb01e79942e3e6c9add1e6b6c017e5b9d19ce591dc4ae4f1973be2b31bb3e2a438f4e1daa23be10884fde052c65fdfdc66f4dfb9ecf3df752a01df4c7c1bde2301cddd4e61d9da67937eda3e4308
  | 9, 0 => 0xb2f317faa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2c2000003840000050800001210000190200001504000003080000c0100000000020000000800400800000000040128400c5200801aa4010005480200c0190400552008021240100360802008a9004008002880100091000014c1010d10040016200800006a080a00542004001c40098300801000310020480200
  | 1 => 0x2100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x20f1c838934930b2861030431412492071c6143103042040
  | 6, 1 => 0x18431314520d49124510f3051861042451484091c3042009
  | 6, 2 => 0x508
  | 7, 0 => 0x5d679661455f79d55671b5545d96965146545566175d4595
  | 7, 1 => 0x55a5165d75205d65d66565545d52578155d7516755516816
  | 7, 2 => 0x8145a05155557dc75759c51455551f5205966555d468d75d
  | 7, 3 => 0x5175dc51a5975145d75146d67df59459761e69a5542945d7
  | 7, 4 => 0x5d85165d75d871b7945d73145997df6955575d66946176df
  | 7, 5 => 0x5986565575d65175945d861451651459d617555556560617
  | 7, 6 => 0x81965c5d55d57175155575977166947965965555d76945d6
  | 7, 7 => 0x75d5175de5546e081759459951651769e7965167575c559b
  | 7, 8 => 0x69851655655f5dd5545d455e5156985185dc51451661565b
  | 7, 9 => 0x51b4d47d76965a059569755451a5152166145da7df59c716
  | 7, 10 => 0x59e7805d551771775758665461d1568175045dc814515557
  | 7, 11 => 0x59f5d77d75d775469759a5a051651755451c5d7554514515
  | 7, 12 => 0x6545147d551769551e5d451c5d7554654597518594517596
  | 7, 13 => 0x51b5d659951659669e7965175175575d65565155145d7554
  | 7, 14 => 0x5975d55d559b5dd0d775c6d65e074155651461e5d5555597
  | 7, 15 => 0x1c7dc5165151d45156d6594616597597
  | 8, 0 => 0x51e59459f5975d751a59451e7545975175968175175d4519
  | 8, 1 => 0x51751c5195965975d75947d75965175da5945175165d6515
  | 8, 2 => 0x5945965d459959751451451451751455459451459671e516
  | 8, 3 => 0x5165d451d51759e51765571655651651661751459e61651b
  | 8, 4 => 0x59d5d459459d52051452051759e514557714517514655516
  | 8, 5 => 0x51c5df5147d751a5166975d45975166145177165175145d5
  | 8, 6 => 0x5945165945da5165145145945205d45d45d4594616514557
  | 8, 7 => 0x6565145975165175175d45d45945967575987e0514597517
  | 8, 8 => 0x5945155d75175165147945975947de5945985195146975d6
  | 8, 9 => 0x5145165945145945145175165987575d45d4514515594520
  | 8, 10 => 0x5d45205175165975175d45d77577dc52069c5d85175d75d9
  | 8, 11 => 0x5967d45145d75da754
  | 9, 0 => 0x14514514514
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 25 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 25 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_416 : ∀ i, 416 ≤ i → i < 425 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 416 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 425 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416)))))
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
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2112 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512)))))) (range_split (range_split (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640))) (range_split (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)))) (range_split (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832)) (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896))) (range_split (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 (range_split z7_1024 z7_1040))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 z7_1104)) (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 z7_1168))) (range_split (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 z7_1232)) (range_split (range_split z7_1248 z7_1264) (range_split z7_1280 z7_1296)))) (range_split (range_split (range_split (range_split z7_1312 z7_1328) (range_split z7_1344 z7_1360)) (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 z7_1424))) (range_split (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 (range_split z7_1552 z7_1568)))))) (range_split (range_split (range_split (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 z7_1632)) (range_split (range_split z7_1648 z7_1664) (range_split z7_1680 z7_1696))) (range_split (range_split (range_split z7_1712 z7_1728) (range_split z7_1744 z7_1760)) (range_split (range_split z7_1776 z7_1792) (range_split z7_1808 z7_1824)))) (range_split (range_split (range_split (range_split z7_1840 z7_1856) (range_split z7_1872 z7_1888)) (range_split (range_split z7_1904 z7_1920) (range_split z7_1936 z7_1952))) (range_split (range_split (range_split z7_1968 z7_1984) (range_split z7_2000 z7_2016)) (range_split (range_split z7_2032 z7_2048) (range_split z7_2064 (range_split z7_2080 z7_2096))))))))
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
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1113 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 1104 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1113 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400)))) (range_split (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464)) (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544)))))) (range_split (range_split (range_split (range_split (range_split z8_560 z8_576) (range_split z8_592 z8_608)) (range_split (range_split z8_624 z8_640) (range_split z8_656 z8_672))) (range_split (range_split (range_split z8_688 z8_704) (range_split z8_720 z8_736)) (range_split (range_split z8_752 z8_768) (range_split z8_784 (range_split z8_800 z8_816))))) (range_split (range_split (range_split (range_split z8_832 z8_848) (range_split z8_864 z8_880)) (range_split (range_split z8_896 z8_912) (range_split z8_928 (range_split z8_944 z8_960)))) (range_split (range_split (range_split z8_976 z8_992) (range_split z8_1008 z8_1024)) (range_split (range_split z8_1040 z8_1056) (range_split z8_1072 (range_split z8_1088 z8_1104)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 56 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 56 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282061489564056351620601134865973248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [1, 12]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_113694__k11_aux

theorem PEqualNP.Outside.V_meta_113694__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061489564056351620601134865973248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061489564056351620601134865973248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113694__k11_aux.upper, PEqualNP.Outside.V_meta_113694__k11_aux.lower⟩
