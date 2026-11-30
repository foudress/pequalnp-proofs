import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_103140__k11_aux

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

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffff000000ff00000000000000ffffffffff000000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xff00c000c0000000ff00c000c0000000ff00c000c0000000ff00c000c0000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xffc0c0c0ffc0c0c0c0000000c0000000ffc0c0c0ffc0c0c0c0000000c0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffffffffc0c0c0c0c000c00000000000ffffffffc0c0c0c0c000c00000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffaa0000ff00000000000000ffffffffffaa0000ff00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffeac0c0ffeac0c0c0000000c0000000ffeac0c0ffeac0c0c0000000c0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffc0c0c0ff00c000c0000000ffffffffffc0c0c0ff00c000c0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffeac0c0ff00c000c0000000ffffffffffeac0c0ff00c000c0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (32, 96), (40, 56), (40, 104), (48, 56), (48, 112), (64, 96), (72, 88), (72, 104), (80, 88), (80, 112)]
def r1sG : List Nat := [24, 24, 32, 40, 40, 48, 48, 64, 72, 72, 80, 80]
def r2sG : List Nat := [56, 88, 96, 56, 104, 56, 112, 96, 88, 104, 88, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [79337044326496]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6f7a5f78
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x10100000101000001010000010100008000800080008000800080008000804040404000000000404040400000002000000020000000200000002000001010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_62
def pairsG : List (Nat × Nat) := [(14, 30), (14, 46), (22, 30), (24, 56), (26, 30), (26, 58), (28, 30), (28, 60), (38, 46), (40, 56), (42, 46), (42, 58), (44, 46), (44, 60), (48, 56), (50, 58), (52, 60), (54, 62)]
def r1sG : List Nat := [14, 14, 22, 24, 26, 26, 28, 28, 38, 40, 42, 42, 44, 44, 48, 50, 52, 54]
def r2sG : List Nat := [30, 46, 30, 56, 30, 58, 30, 60, 46, 56, 46, 58, 46, 60, 56, 58, 60, 62]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [46291395419704]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6c827880
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28282828282828284444444444444444aaaaaaaa000000015554000155540002a802a802a802a804040404040404040
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x346c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0xcc71e8d37ffc03c0fc0fbee0107
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcd75e9d77ffeabeafdffffe1557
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_94
def pairsG : List (Nat × Nat) := [(6, 70), (14, 30), (14, 78), (22, 30), (22, 86), (24, 88), (26, 30), (26, 90), (28, 30), (28, 92), (66, 70), (68, 70), (72, 88), (74, 78), (74, 90), (76, 78), (76, 92), (80, 88), (82, 86), (82, 90), (84, 86), (84, 92)]
def r1sG : List Nat := [6, 14, 14, 22, 22, 24, 26, 26, 28, 28, 66, 68, 72, 74, 74, 76, 76, 80, 82, 82, 84, 84]
def r2sG : List Nat := [70, 30, 78, 30, 86, 88, 30, 90, 30, 92, 70, 70, 88, 78, 90, 78, 92, 88, 86, 90, 86, 92]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [81424428193862, 83623485003846]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x81442579
  | 4, 0 => 0x61458db6
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1555400000000000155540002a802a80000000002a802a8050505050000000005050505088888888000000008888888954000000000000015400000202020200000000020202020555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | 5, 0, 0 => 0x6b185
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e03f807cf9b18b1f31937c003e000007fffc00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f53faafcfbb5af5f73b77eb53ea52b57fffeb5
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_94 goal_94 := by
    have h0 : isConstB dom_94 goal_94 = false := by decide +kernel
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

end S_94

theorem low_94 : Lower dom_94 roots_94 goal_94 6 := S_94.noCircuit

namespace S_110
def pairsG : List (Nat × Nat) := [(6, 70), (14, 46), (14, 78), (32, 96), (34, 98), (36, 100), (38, 46), (38, 102), (40, 104), (42, 46), (42, 106), (44, 46), (44, 108), (64, 96), (66, 70), (66, 98), (68, 70), (68, 100), (72, 104), (74, 78), (74, 106), (76, 78), (76, 108)]
def r1sG : List Nat := [6, 14, 14, 32, 34, 36, 38, 38, 40, 42, 42, 44, 44, 64, 66, 66, 68, 68, 72, 74, 74, 76, 76]
def r2sG : List Nat := [70, 46, 78, 96, 98, 100, 46, 102, 104, 46, 106, 46, 108, 96, 70, 98, 70, 100, 104, 78, 106, 78, 108]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [81544486995552, 81424697679942]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa67ecfbd
  | 5, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28280000282800002828000028284444000044440000444400004444aaaa000000000000aaaa0000000154000001540000015400000154020200000202000002020000020205555000055550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x318c7398c6d7003ff1f07c1800063ffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35ad73b9ced7ad7ff5f07d194a563fff5bd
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_110 == dom_110) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_110 goal_110 := by
    have h0 : isConstB dom_110 goal_110 = false := by decide +kernel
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

end S_110

theorem low_110 : Lower dom_110 roots_110 goal_110 6 := S_110.noCircuit

namespace S_121
def pairsG : List (Nat × Nat) := [(17, 81), (24, 56), (24, 88), (25, 57), (25, 89), (32, 96), (33, 97), (40, 56), (40, 104), (41, 57), (41, 105), (48, 56), (48, 112), (49, 57), (49, 113), (64, 96), (65, 81), (65, 97), (72, 88), (72, 104), (73, 89), (73, 105), (80, 81), (80, 88), (80, 112)]
def r1sG : List Nat := [17, 24, 24, 25, 25, 32, 33, 40, 40, 41, 41, 48, 48, 49, 49, 64, 65, 65, 72, 72, 73, 73, 80, 80, 80]
def r2sG : List Nat := [81, 56, 88, 57, 89, 96, 97, 56, 104, 57, 105, 56, 112, 57, 113, 96, 81, 97, 88, 104, 89, 105, 81, 88, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [80440867240032, 53984791912504, 80475493785681, 88069131810904, 45188580991032, 79337059078496]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfff4aa68
  | 5, 0 => 0xe05f77b2b7c96edf805f60747aa9aa2177281e4345c27d0205a02c92
  | 6, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c000000000c0c0c0f030000030300000303000003030000c0000000c0000000c0000000c000002020202020202020202020202020202c0c0c0c000000000c0c0c0c00000003020000030200000302000003020000c000c000c000c000c000c000c000c03030303030303030000000000000000
  | 0, 1 => 0x303000003030000030300000303c0c0c0c080808080c0c0c0c0808080b02030203020302030203020302030200c000c000c000c000c000c000c000c000000000000000303030303030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x314c05b3610536a105364905836145614705365405
  | 6, 0, 0 => 0x361405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ff01e07c00003c336659003ff0001807c780f3dff8000
  | 0, 1 => 0x3f87e019bffc8fd9f7f87f0c2007fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6a800af55ea7d28553c736659957ff5355aa7d785f3dffd575
  | 0, 1 => 0x2a8560bdfffdbfdbf7e87a0c2002a8a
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
  | 4, 0 => 0xdfcc264c
  | 5, 0 => 0xd5ba44c86966c9c10e10a4970d96fa97
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) := h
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 7 := by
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

theorem low_121 : Lower dom_121 roots_121 goal_121 7 := S_121.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (14, 30), (14, 78), (15, 31), (15, 79), (17, 81), (19, 83), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 88), (25, 89), (26, 30), (26, 90), (27, 31), (27, 91), (28, 30), (28, 92), (29, 31), (29, 93), (65, 81), (66, 70), (67, 71), (67, 83), (68, 70), (69, 71), (69, 85), (72, 88), (73, 89), (74, 78), (74, 90), (75, 79), (75, 91), (76, 78), (76, 92), (77, 79), (77, 93), (80, 81), (80, 88), (82, 83), (82, 86), (82, 90), (84, 85), (84, 86), (84, 92)]
def r1sG : List Nat := [6, 7, 14, 14, 15, 15, 17, 19, 21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 65, 66, 67, 67, 68, 69, 69, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 80, 80, 82, 82, 82, 84, 84, 84]
def r2sG : List Nat := [70, 71, 30, 78, 31, 79, 81, 83, 85, 30, 86, 31, 87, 88, 89, 30, 90, 31, 91, 30, 92, 31, 93, 81, 70, 71, 83, 70, 71, 85, 88, 89, 78, 90, 79, 91, 78, 92, 79, 93, 81, 88, 83, 86, 90, 85, 86, 92]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [84727308376134, 29786979714590, 82562409973329, 90276305457496, 29752502076958, 81424445034822]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdb99edd4
  | 5, 0 => 0xf9c22320e8fa7bbfc6c012bcbac32560b848bf6098af05e438ffb6d41ac2b8da
  | 6, 0 => 0xf614cee4b6d73b308babdc2383d52acc77d83d70755dd7702045feb61eec6b9a
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000ccccccccffaaffaa00000000ffaaffaaffff000000000000ffff0000eaeaeaea00000000eaeaeaeaffaa000000000000ffaa0000ff00ff0000000000ff00ff00c0c0c0c000000000c0c0c0c0ffffffff0000000000000000
  | 0, 1 => 0xf0f0f0f000000000f0f0f0f0000ffff000000000000ffff3f3f3f3f000000003f3f3f3f0000000000000000ffffffffff00000000000000ff000000aaaaaaaa00000000aaaaaaaa00ff00ff0000000000ff00fff0f0f0f000000000f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x21ae0552ad05c521a55b1a0551a905328705562105524105
  | 6, 0, 0 => 0x5628706287ae065281a06c5287a65b87a06587a906527af060521a05
  | 7, 0, 0 => 0x5287a06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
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
  | 0, 0 => 0x1c0f07079ebf00fff6fff9feff00007fffc000ccb6e65fff0000007ff9c000ffc07fe03c000000001e3fffffff800000
  | 0, 1 => 0x1f0fc787e0c000ffff80003fffffffffe1c00000007fffff0000007fe00000ccb6e659f2ff003f801fc3e0f038781f3f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5c5f1f2f9ebfb7fff6fffbfeffaae4ffffd46dddbfeedfffb7aae4fffbd492ffc07fea3c48551b2a9e3fffffffd575eb
  | 0, 1 => 0x170ac48560c000551b00002bb7aae4d561c00000002a8a1492aac07fea1425ccb6e659f26d003f8015c3e8f53b7a9f3f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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
  | 4 => 1
  | 5 => 4
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdd9d99c
  | 5, 0 => 0xdb074f2acaeef1ac7a9475554ba8b477
  | 6, 0 => 0xdc0183aa981c673a37a98d6508bdcc87
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc8100001004032040200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x65
  | 6, 0 => 0xff
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 70), (14, 30), (14, 46), (14, 78), (22, 30), (22, 86), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (28, 30), (28, 60), (28, 92), (32, 96), (34, 98), (36, 100), (38, 46), (38, 102), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (64, 96), (66, 70), (66, 98), (68, 70), (68, 100), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (76, 78), (76, 92), (76, 108), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [6, 14, 14, 14, 22, 22, 24, 24, 26, 26, 26, 28, 28, 28, 32, 34, 36, 38, 38, 40, 40, 42, 42, 42, 44, 44, 44, 48, 48, 50, 50, 52, 52, 54, 54, 64, 66, 66, 68, 68, 72, 72, 74, 74, 74, 76, 76, 76, 80, 80, 82, 82, 82, 84, 84, 84]
def r2sG : List Nat := [70, 30, 46, 78, 30, 86, 56, 88, 30, 58, 90, 30, 60, 92, 96, 98, 100, 46, 102, 56, 104, 46, 58, 106, 46, 60, 108, 56, 112, 58, 114, 60, 116, 62, 118, 96, 70, 98, 70, 100, 88, 104, 78, 90, 106, 78, 92, 108, 88, 112, 86, 90, 114, 86, 92, 116]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [46291395419704, 90392319907910, 83795553181766, 90272532291672, 83752100185696, 81475766470232, 81596496371782, 46240056096814]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 2
  | 5 => 31
  | 6 => 48
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x57031ef02ad5ba1f
  | 5, 0 => 0xe58c54d5e549d233d96531d9d55cd9cbcfa27d52c2fd4099be7a0579b6832713b3104831afc49d1babe535d7aa9e86b9a6962eaba49bc8239f1d59a79d69204299d5f0bf8262d16c64410df15c9ff3bc5a53998458979bae4cb2fb5448467f563fc27eb637daf1df3526417a334865302d5c19411983640f10fbd396
  | 6, 0 => 0xff280f89fb022fceeb5b560ceabe106fe9573059dcdb7defd53f521ed0616469bc4450c1b861dd18b440a0ffb07a5041affe837badc59fdcabe7c392a419e321a3403be3a05686409f9ab8799c410ec29723e79b9222c271899b31f88262d16c767e31127275d90464bb3f045de9309555be0dc45204903b3b9c9efb371963db34efbed12f2285752cc3c1982669a1e0260603dc233de51b1d8a736a1d3b268517bcb8091635a51412a32d370f9e98f90a772ffe0794ed70062913b103b9f89f
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66c9dcc0d19f0900429ea5623e9c410ec277c76deb63fab46e635d6ed1557adc514900c2cb45cf79b53b20f4e134e3af232cdfff61297cd64f183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab54015401540154015401540154015402aaaaaaa800000002a802a800000000040404040404040404040404040404040aaaaaaaa00000000aaaaaaaa0000000154000001540000015400000154000002020202020202020200020002000200055555555555555550000000000000000
  | 0, 1 => 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a00015554000155540001555400015556a802a802a8000002a802a802a80000055555555555555555500550055005500aaaa0000aaaa0000aaaa0000aaaa000000000001555555540000000155555556aaa80002a8000002aaa80002a80000000005500000055000000550000005500
  | 0, 2 => 0xaa008800aa008800aa008800aa00880141414141414141414141414141414142222222222222222220022002200220055555555555555554040404040404040aaaaaaaa80808080aaaaaaaa8080808155555555555555555555555400000002aaa80002aaa80002a8000002a80000000550055005500550055005500550055
  | 0, 3 => 0xaaaa8888aaaa8888aaaa8888aaaa8888141414141414141414141414141414148888888888888888888888888888888d50040005500400055004000550040008888888888888888888888888888888955400001554000015540000155400002aa000002aa000002aa000002aa0000055550055555500555555005555550055
  | 0, 4 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0155550101555501015555010155550102aa02aa02aa02aa02aa02aa02aa02aa055445544554455445544554455445544aaaaaaaaaaaa0000aaaaaaaaaaaa000155555555555555551111111111111112aaaaaaaaa802a802aaaaaaaaa802a8055555555505050505555555550505050
  | 0, 5 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a155555555111111115555555511111112aaaaaaaaaaaaaaaa82828282828282855555555555555555555000055550000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x14210040c20404
  | 5, 0, 0 => 0x309654054c32c650060032c440054d22c61006003110380500319110050032cf400500318f380500b185100500608428050032cd100500330210050072c610a5003246100500318420050070c60845
  | 5, 0, 1 => 0x32dc100500b110280500610e280500b18f28050050966c05003084400500360610050070cb11050031823c05003686100500364610050070c610e50070cb18f500360440050032d71005
  | 6, 0, 0 => 0x2c658428061c32d66d062c66de28060cb30610068432c610061c31966ce68032c610060d859b40060cb5d66c060df2c610060c609610060cb6c440060c609b78061c32c659d61c32c658460c66c43806
  | 6, 0, 1 => 0xe62c610060cb94610060cb90610060032c610054c32c610060c659b20061c318259b60032c4400500318438050032c63c058c32c610062d66d028060cb1a210061966ce28060c259b40060d81966c06
  | 6, 0, 2 => 0xb18428050cb59b40060e82c610060e72c610060cb194100600318210050d66d038060070cb18454832c6100618259b28060cb18440060cb3566c060cb6de40060cc0966c061cb1966ca60c66de3806
  | 7, 0, 0 => 0xcb30659b01e10cb1966c070000cb18401402c659b28060e82c659b01c39cb1966c0700318259b01801c32c659b60eb2c659b01ea0cb1966c074832c659b01c32c659b40070032c66c401832e41966c070cb1a959b01c00cb1966c06
  | 7, 0, 1 => 0x32d66d001800c659b38068c32c659b01c00cb19b7806
  | 8, 0, 0 => 0xcb1966c06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 40
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffffff00ff0007f83fce00000007f800000000060006003f000007ffffc00000000000003fc00000000000000efffff800000000
  | 0, 1 => 0xfffff9fff9ffc000fff807ffc00f00000007f83fc0fffff807f83fceff0007f8003ff0fffff800003fff000007f8003fc000ff0007f8000e
  | 0, 2 => 0x1c0000e03fcee0e0c78707383f1c1c3000e0070efffffe0006003f000007ffffc03fffffffffffc000ff000000003fc0ff00fff807c031
  | 0, 3 => 0xff1c37f8e6bfff1f1f3878f8c7c0e3e3c99f1978c000000000003fce1c1c3660e6873fe0000780003ff000000600003ff0ff00fff807fff1
  | 0, 4 => 0xffff07fff83ffeff0007f8063fff00ff0607fe3fff1cff3667febfffff0007fffffff0fffffe60e6873f00ff07ffffffcee0e0c7fffff83f
  | 0, 5 => 0xffe0c7ff073fff1c1c37ffffc73fffffff8707383ffffffff8003ff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2ab6a1b5649ff02affa3fde9292afffffd2442424560126093f9292afffffd244494902aa483fd22424560126093ffffffd5495e4a9
  | 0, 1 => 0xdbdba9fed9f6c000b6f805b7c00d49db02affa3fd6ffffffffffffffff4907fa483ff26d6d5000002dbbdb4907fa483fd200b60005b2000c
  | 0, 2 => 0x497d02abea3fdee4e4d78727393f3c3c7661e68f3fffffff55b7edbfb6b6ffffffdb7ffffffffffff6edff4907fa483ff2b600fd5005c021
  | 0, 3 => 0xff7d77fbeebfff1b1b2878d8c6c0c3c3899e1970c0496d02ab6a3fde3c3c7661e68f3fed4907aa483ff26d4906aa483ff2ff49fffa4dfff3
  | 0, 4 => 0xffff07fffa3ffeff6d57fb6e3fff6dff56affe3fff7dff76effebfffffdbaffffffff6ffffff75f7efbfdbffafffffffdef6f6fffffffb7f
  | 0, 5 => 0xffedd7ff6f3fffbebeffffffdf7fffffffd7b7fdbffffffffeddfffb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 44 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 44 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 44 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 44 then wireAt i else 0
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
  | 5 => 21
  | 6 => 52
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xff280f89f97ab009ee80bb0fe49ac660dcdb7defd0616469cf3184ebc93faa57a8176493a74a00af9c410ec28fe0a6f788757fdd767e31127275d9045db1b63e3f7646313d81dd6b35bab075275976631c191a85
  | 6, 0 => 0xf29f43afef1d8f74d5de26c6d2f2f7e6cf097fc5c9dcc0d1c9c0d1a6c7deb9d6c0e5ddb8bcd9f177b815a493b6213bcdae5a0ed7a83d884ca5fb77a3988d61158eac80a88870eb76870511b777c76deb74da41bc721a0e6b672019715e051e6d59c88df7557adc51520e2b324f1910f24d2160bd4c19e6b84900c2cb47d0e34d45d0e9943710dbd63632302c3238b51c30b9a6972e3c06b32c0bc92f29bc4947297cd64f2863fb7d2616285c20b6c2f51fe95f111f376cbd194e519614e06d2411eec1c608e7202204f3b3ee0114de3f
  | 7, 0 => 0xcaad8994c4b9451abe7047f6afb03a38a95904f9a6db65159eb586be91edaff86b3ea21160b05f565f44859744996c48407e18382faee1db2ebb9d35112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x32040c0000001000000000004103000104040000003001004080040101c810080c00401000010040c0000002
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x122524422514120032110
  | 6, 0 => 0x6992991004aa21001200092950298476
  | 6, 1 => 0x4909a01260b960900006
  | 7, 0 => 0x6a966999a0009a60
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 2 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 3 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 48 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (17, 81), (19, 83), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (64, 96), (65, 81), (65, 97), (66, 70), (66, 98), (67, 71), (67, 83), (67, 99), (68, 70), (68, 100), (69, 71), (69, 85), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (80, 81), (80, 88), (80, 112), (82, 83), (82, 86), (82, 90), (82, 114), (84, 85), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [6, 7, 14, 14, 14, 15, 15, 15, 17, 19, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 32, 33, 34, 35, 36, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 45, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 64, 65, 65, 66, 66, 67, 67, 67, 68, 68, 69, 69, 69, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 76, 76, 76, 77, 77, 77, 80, 80, 80, 82, 82, 82, 82, 84, 84, 84, 84]
def r2sG : List Nat := [70, 71, 30, 46, 78, 31, 47, 79, 81, 83, 85, 30, 86, 31, 87, 56, 88, 57, 89, 30, 58, 90, 31, 59, 91, 30, 60, 92, 31, 61, 93, 96, 97, 98, 99, 100, 101, 46, 102, 47, 103, 56, 104, 57, 105, 46, 58, 106, 47, 59, 107, 46, 60, 108, 47, 61, 109, 56, 112, 57, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 96, 81, 97, 70, 98, 71, 83, 99, 70, 100, 71, 85, 101, 88, 104, 89, 105, 78, 90, 106, 79, 91, 107, 78, 92, 108, 79, 93, 109, 81, 88, 112, 83, 86, 90, 114, 85, 86, 92, 116]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [84855923557984, 29751962908702, 90276844943448, 81596243726662, 47396227735608, 49542936279086, 84899376554054, 82699848926801, 28820612079672, 82528251564358, 82700320399441, 90345095379040, 29924418668062, 82579589842520, 16730279141422, 84899076847716, 82699849975392, 46291412262712, 29752619517470, 82700050256198, 47516604712494, 82700976807982, 81596513214790, 82700319744582, 90272549130584, 90276825555032]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 5
  | 5 => 87
  | 6 => 460
  | 7 => 607
  | 8 => 256
  | 9 => 25
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb9f808618103b8a869d5f55931faade52fcae1bc
  | 5, 0 => 0xa9fdae79a798a9e4a537c6c5a24d3e08a1a43827a0927a829d0eaf3d99e8642397b147f5978ee3ef946161ae907df2808a3cc4918972f2da88fc21f980f532627d4abfbf78ef8ce578257b50779f69337757a1066ff8a0616fbd62706eaba4cb6d8d96476d46c3c76ccc1f516a71f69468eaf5a565f16b92632c6d955ff4a4695fb39c7b5edd1c935da6345855364a5050da7c2e4d6966f34a8c72343fc9f35c3ef6b6f73c407f4d3af22620391bacf5375154073607f1112abfa12729ff34a92769f21826925c0623498c551f40da901d6b833f1c3a3c4b15016f811458815410ef9d9f0d8421500bab1ba10afa07e6070de78903c106cf02f5ff280014f3bd
  | 5, 1 => 0xfcab72f1f4f8ba68f3e6f69bef36b02de5ee7993e5903bcbe3eb76e6d92d1ccdd469089fd3c18f61cb41ef17c51bb961c4f60607bee8f89db8db8e55b6947bd3b6645423b4bfbd9eb3666a12af7ab0a7aee4fca5abf7f71eaa892e83
  | 6, 0 => 0x1a5199f919aa898e199dbec01986f9781887740a184179dd1830a5fe182d1b6b17ac337517159395165db5a215e910d0154d511b1546f67915399b121474aff4146e60ec14522673136b8e6712c8bb5912af81a8126c2cf0126a357f1259d0c211b13383117d5940112dac1d10cf46a3105e2f490fcfb7580fbf3ba30fa16a060ea1c69f0d6ec1520ba541b80b9f7d8b0b2343b60ad04a150a8ef70209698988093e71650902a1490896b641086fa9420856ac1607ca6d7f07c64eff079528e206beff27065411af0604bb20052f1f4704eaa32f04bf0d6b0470b3fc03c0b08503986c80038d9d19025eabac0226749701cd38cb01812263003d7de30014e5da
  | 6, 1 => 0x396766f439465020384dfe4a3817b508380e2062368610d335bda784358d9b9e353aafe833e214ad33c9495233c3f1ea323ef1f631f9ce0131bebac93161d962313d47b73097ed81304cdb482ff1e0412eb8d4242ea90cdb2e86c4432d3d2ccf2c4e8a0b2bc3a3d52bc358292bb324802b78622d2af992402aa887752a934cf72a7380232a55814229e3734c29895f55293ed67928ada5cd289a8a2e27dc0ac92769f218273f06a926c60c8a26ab547d243bdf2624097218235d94342345ce23232eca94229f707922917960224132b121fb7d3d210febbd2104fe102061ad37201adab71fada3f61ecee44c1e4f11a61db7b8ab1d460d841d288f981bbf0c95
  | 6, 2 => 0x5d9fde7f5d5f61d85d5d45735d03a17b5d0343ac5ccc48c85c436b525c21fadc5b2244785ae8ff545a6cc0d45a0bf9c259ec5ae459e1b9af5975992b59600e5d594be9cc5911a3d6590fec59590393b658ae9ed756dd262155f4a021554469eb5526b4f1552154f854784f1753ddebf053a40c465269660e52242af151b14eb1516240ec50c6a1294fe9bef74f8b812f4c7aa83f4b46d5db4a89b50b4a855ee54a40155347b5fbe947a207184735789e46c94d9b4694d9934680306a456f1e9143c4ad7542a6273e42753b93424d61e9417adefd403af9af3f31a73c3eb2d2d03e84bfe83e0035a53cd0e7c03c4709ca3be7f91e3a7d8bf839a7b02439772e3d
  | 6, 3 => 0x817256e67fc9de087f19011e7e1606077d960c717d5a70657d4d363c7cc793767b4ab82f7b3ee2477af564ed7ab3b0657a68ba6979dddd1779d28402787fef4b787d96a17816412377ca1cf7764b27a8759e522e74cf592f74cea37874b8e8c5742e31db7373a3cc724c943c7236265f721c7339711f53da7099a8876d635dd06c18e7d46be1d7056bc812716ac421c56954e168692db5bd690f004068f7488368f696df680f3b0067dcb403671d73a76692965566620bb7663a81026633dae764ca53db64468ce8643da95763b2cc0562f2d134627901a4624ec79761b9139561a7cb64615155e560dd798d60b79f44606db17c5fe7fee75f3c3e635e221439
  | 6, 4 => 0xa722ed7aa6bb0d8ba537c6c5a509c164a4bdcbeca41aa42aa3b6d59da348d5ada1e669e7a194d802a171bea7a15cca0e9fb7fb779fb2a38e9f66c1b79f16c3a09e70854b9e53a6979e4c97f99d7ade179d3061989c86f7679c69e3cb9c6493619c23ede89bba3bca9b8b4f0c9b5e58a39af259479adbec879937112099306d8f990d613898c2908398a5129797df98b796bf8dd69442b8a49327bf3192c5b74e9265dc1991f23e5391e9c552916593cf90dab67d908f93858f1274038e48a24c8d539d208cf9dc3f8ce50eb98cab908d8a69162089fb8d9d89b72d0b8987927c893d40638867867987a7820085cae1d4856a64a0848acaed81cd8e8c81aa3210
  | 6, 5 => 0xc883d5c2c715a4b1c6e8cdadc6ae6f47c69d9092c5c59c27c5bc9852c5a70c19c56fd1f6c5262276c40fffadc2db2f1fc25dac16c18b5c90c16dd70dc098e294c04ee750bfcddaf8be299176bdfb0754bceeb88bbca4abe4bc2b1da1bc1a5da0bb3a0395b9e1fe79b9956d10b84d6abfb849e422b83c1984b7fb004bb6af7cf4b681b255b5d9ba70b4e3e9f3b485ac2bb4506019b3baac17b3b90746b3b4f639b2c7db7cb2b20879b1f3da3db11c1210b050b786af7f89e1af4576c2aed8fe43ad03a08eac91df4eac6e5956ac56d279ac181863abd2dd46ab572d4dab4eeb40aa23d63ea9d51db9a8779b8fa8004495a7ccd158a7cb0d0aa74afdb7a747ebca
  | 6, 6 => 0xf7a067e7f7480fcaf6bcdde8f68cbc7ef671e7ecf4ff3b44f4d45539f486c424f42bb164f0516ebdf036d101ef14963dee3f53e2ebefc3e5eba0f0a8eab757e8ea256af7ea15fb20e9e385c0e8c12658e67dd999e498de30e33310e0e2d0b8eee2409d64e20a1acfe1563455e0e2968fe046d6dadff8fdcfdf75d867df1916f5dea0d56fde552f0dde4be1ffde02cc3fddc864fddd93b817dcd34b99da6d06fbda33c06cda04c5a9d9aa31f2d978905dd96672f6d95b5d68d8a44326d7b33153d74bc0b6d732af04d61da345d4334fb1d14d976ecfe1ba84cf0e533bceebd7d9ce808788ce6dcd1ecbc3589bca88239fca3d3574c9e5bd29c9aee1dfc939f7cc
  | 6, 7 => 0xfeec376afe434fdafdbd41ebfd8a5003fd2b9bcbfb95b796fb4a7cf3fb0cb24bfb035866f8c575f5f8bca60df8b1aedc
  | 7, 0 => 0x187d422317ba3849179e6acb17531b7a171aa3d81711c0471686e2f515e89cc91597d8da14c6da67147be25413f7564613b1907d138bb6341353ce3f1341c86c12b80e8a12936a23127d424f1148635b10d4387c105d505f103378c80fd7b86b0fd75a9c0fa05fb80f4031580f306a0f0ee816af0e4cf1560e2d17230df65b680cc071d40c49b01b0c2000bc0be9c80d0bd7aaa60b4316db0a7ad5a60a59e4c90a15e01d09bf425908f9827b08c8b71108634c8b081880db07facbe107777ce306ca74d5067823360655c995062e533d048565a103f8a19203becf1e039ab819037f4cdd034e88ed03210f1502bdd5e701f773e701efc821018c5b4400f2396a
  | 7, 1 => 0x2e2130d12e1485eb2d95742e2d87c7552ca69af22c422d742b9725942b57151c2b51ad9129b9477a29b0f6ff298844752957cadc292ea6a5292e1598290c6d3328e31f9c28df218a28c75e3f287f694a285904b62816300a2810fd1427a2ba68278cffb526f7fbd426d12caf2647babc263a07562520ab2c250a3d4f24f08a29244432562405efd723bbe5f823b4f590236dbf7722fc98c7228d681d2255fcba21db475b213c8dd62120503620f752b920b08b9220474037203778ee201a21261efc77671eecfec41e9c29611e736e321e1228581d52a2fb1c28f8581c01ccad1b5d685c1ab0caf31a934d071a4dede319f18a971966ad451927d5e51907f1d7
  | 7, 2 => 0x44e433d044dabbd144bddc424492a8694464180644315278440756ae439850d94363aa7542c59e7642c025e14175b894411cb93c409ffd7b4049911c4027b4103fdff9023fcdf32f3fb925a93f25ee7d3ee5ba2b3d3d2d103d23adbc3ccfa48d3c5ba96c3c1157533b796bac3b3b9d693b3b14df3b34cd7e3a9356f63a3ba52f39af47c338b8792f389ef8c43899a15c3875f2d036e1ebac36d2246336cf7d7336946a3b3585ad3e35631c72353b770534a1a57c347e490033b703673398c30b3348b081331b7f053316a7c932f4380932f0c34232e45b9032ab88253244860c3198ed0e30f4503b30214d2c301bc8242f6321dc2f52e6f72eb922be2e839eaa
  | 7, 3 => 0x5ce51d1c5ca934a95c8d61b95c6414755bef4c9f5be10d365b4c34ab5b4bb27f5b3895ef5aca4f935a927d965a4d42795a380d2b5a1c02ba59f7046a59c361eb588deaa6580bddb557ddd854568aec8d567aa9c8563d21c25637f05e561cec9d555e2dd254a25acd543d8c68537562ee535d577252fc4f9d528c1267523ad8a75127bd875120aee9510e1a76504ef5075033ebea501c854d4f8d5f974f5b0e574f3dfabb4ef804d84ec4b26e4e9d05d04e70bda14e5f65fc4dc670374db003774c8f10f54c0b28104c084ab44be1b42a4b7929874a9e531b493058bf4860c71e46da18a646d0da76469ed07246508e6f464fc05d4539f3094520b958451d85bb
  | 7, 4 => 0x716213b170f560a570f3aa4270c03b51707fe5ed6f99d1376f287eb06eff34916eb5c2046e1ea80c6de9eb686c0e72b56b37bb296b1f47896b1dfb126b1030746956351f682edf3467b800e3679d44bc67383e226724770966eff59a66aabe38668ec3076647965f65f1c1d465c18bd4659bf26c64f357ea64c7f12d6403e3df63f8e51463f0290063b47e2a6324ce766235114a62198db261ad15336155d47a61191ac460ec2afc60c5661b609fb0c760513b3c6038bb97600671c15fd7b77e5fadde455fa7a9c85f8062cc5f4270465eec2f535ec20a565eb771405ea6f4365e5785a25e49a70d5e2b443d5e2302305de59bcb5ddc340e5daa19e35cf7ed2e
  | 7, 5 => 0x8cd8dc998c7e48e28c7d31728c4ca74d8c2f74588b785a168b03b2a28ac69e598a8748438a2525ba8a06c5f48802c9de87f2f59087f23a0b873c2d6286d6ff0a86d4372c8582a4bc8502affe84a2015e845d24ba8421ae5e83823edc82b5d174823908bd8222e5ae8141e40e80c1aefe7f9e20d47f36e0d37e976f8b7e36d3007e00a16a7d446fc57d10a7947cfaecbb7cebf0957cdcafe97c6947eb7b7e956a7b20d71a7b1018dc7b0ddf427ad5677b79e9bba17982863778d4cd9c78d336657899b317787b23097860225c782804337701555076e4169d75f5034c75da6993752fc4287471f3f3745f73807441edfd72edcbf272a1f1e872799b8771ecf103
  | 7, 6 => 0xa7f3d8b8a7e5cf3da7a86c29a75adb14a7406c35a73fdb28a6ffc854a6a5788ba61ee87ea5b14cf6a48daae9a41f5d8da13f933da1136ad2a0f7c825a0debb609ffe72b29fc808b99e8b66659e7507989dbeffa19d8b6ed89d676aa89cb79cb09c3e8dc79b953d489b6239599a7549749a1b55db998eab57991bf5e89903ce0598ff5f55988209a7984df6c0973b8b8b9736da2896a220df9660569e95a4cfde95303c7d9514b45494de31bf949a887b942a4b459417198d931aedca9234e8d791ed2de591babe2b91ad76139174ec5f912945fd911ff8ef90bcb0d2909c7bed8fd099888f5cfbc28f3de3038f39e9588f24e0388d937c288d4e35ba8d07d75c
  | 7, 7 => 0xc7c1ddb6c75b499dc7263d63c6fd7783c6b55ef5c63fa557c4a62087c489efa6c4637603c4517030c401c30dc3324639c27580f6c19151a9c175dd8fc0593b09bf703e29bf350b71bee2a8a3bed8947cbeb79621be7958a8be73947bbdd2fd70bda61a40bd0f8a2cbcf5f48fbca92afebc128855bbc6141bb9c960aeb928289fb8e922e8b8d8d210b778a271b76aa44fb744caecb6b1507db661b409b58fbf8bb53a18f7b4fa8b87b4553953b3071babb23b15b8b14cf06bb0249ab2afb5be57af4ad026aefd658caecc2597aec53380ade9af42ad669c9dacd5f407ac43bbb2ac238a54ac1d9b3cac157f52ab998ce5ab90bcfdaad02142a990f4d8a88c850f
  | 7, 8 => 0xe95a27c3e90bae17e8221557e6f14b26e69808dae62be3c7e5e69314e5ca7f93e5268b55e51308e6e4dafc8be4115ea7e403dfcde36c0471e260fec7e21bea4ee1a0ec60e072c9a0df8744f4df74d83ede976f19dd299832dcb78a3cdc5d7645dc41e91adb6ea11edab021b9da3e0908da131d99d97f6b6dd9621ecad925d7ced714ef61d70ff616d700c14ad6f3221ad69fb036d631ab24d619e513d5b46f87d59226efd5738769d4342e9ed3e402add293d84dd1db7f82d1d7f967d13f44e1cffca688cff471c0ce677db5ce4a6955cd25b0e9cc8c76a4cc8a9d75cc7ea07ecc71d5b0cb01325bca6eeda6ca6be6d1ca68df5ec9e9aa85c9a102bcc821680b
  | 7, 9 => 0xfe423640fe1aeccbfccba019fc56f4d9fb626bf0fb4379b9faf50d72f99d648bf968f083f954475af786b977f698c465f61c6c4bf5f8b77bf57a3e2ef3d9898ff30a82d3f23f12a8f1afa53ff186e9c0f02ab883f0048afaec7bc714ec4b452dec3b7de4ebfc68ecebf9b548eb22153aeae23752ea324503e9af27ba
  | 8, 0 => 0x3ad6e0ce3ac70c80389f8aed37d6c6ee3717ccc234f6fc9e3494b39c30b36df02fbfab962fb0c6d92fabbf6a2f3d5edb2e52ac5a2de42fcc2de1f6322da97e6b2ab434fe29d56c4028ae808326d71d91257bba83239a99b92353fcdd21fc95a020f2befc206756361e82cff71d835f1f1c2a4c0f1c1e42731b7ce5c71a2357ea19c40c8a197ed52817c76eda1735de251688951a15aaea411522e8251509283a13c041ec12da88b1125479bc11962146112b9c9210b04afe107e30d30ee10f0e0ec3638f0eb320ca0e204b9b0d9e66830d6694860d31d6730d215969083244c207faf79f07b10913077671bd064979de05d0668d04e23a5203e2316602f09c3d
  | 8, 1 => 0x6c207f736a4cb9616985676d6879973f6863d67b680e2fe767bf39a86788a1ea6621036b640a24be636587eb62f8b1a261d17c7c615633df60bdc6325f17d2a25ef1b22c5ee996425e30238a5dcbccf95c222eaf5b609bff5b50593a5ac7efa85a1483255a13f21859798f7b5761c1d956f3747d56c561d35413aa2d52d289a2529c1fa9514798854f12a4b74e78d7e54cef6ccb4c62c2474c17978d4bf00cd84bd7e4f54a0fa27b49346d8e492b32564809108a4804536d476e9f6b464b68064648e9084508ffc7448ed51b444b9c924390c7c242a4b0784276e19d420e004841f8f7284067931840224caa3f9363193dd7c9923db44e8b3cf93caa3c686a6a
  | 8, 2 => 0xaad15a0caa86fc68a6ada07fa5de99c3a5132998a487974fa483bc2fa2fecf73a2d8a1ea9ed07fdc9d3aa57d9c833eaa9bdfc5079af62c4798fffab798baaa049786134a96d7f6bd966a1cc4953515b794f0013e94a648fa94750350944b646b9346e09093369dcb92c272ec925b5be49248ef2e901b51938fd22d5a8f0ab8d18db5d06b8bf9eebe89e9065189d4d83a89c7390a8973c72688fd607b856d874d84af967284135bd1811e8045810e3d807f608d947f5eb4657e1df7ee7d4304967c7519ac7a95f4a67a2f608d79d18e7378e952d9775e0696724455197209226171acab6c6fe458f66fe3a11c6f7d41ee6e9a2b0b6deaa35c6d048ea66c9d779e
  | 8, 3 => 0xfd726a0bf7f19cabf766bf59f7056968f66c67c9f374146bf1b9d11beff7c4acef1a62aeee4d829cee0f2bcfeb6db84ceb4a09c0e9b6029ce9a63b53e859c42ee8373362e5eabeb9e5c84ef9e46d03fee23738cce18d39aee16e9d3cdddd870fdc5c5b65dc02bd95dc022c88db53803adb2d1ba6daea46fadae51404d9cc12c4d690953dd68ffce8d384a282d1478522d0e63f48cd6763f7cc8c8d8bcbfbecd5cb515913ca27326ac8bcb3b9c86befcac70bc02bc6cb6d36c58c257ac1ce3372c1bc2d9fc1012e13bebddefdbe172dcbbbcd996bbb37637bba642d40b9026a2db773e7aeb692e60eb65363cdb6229fddb5c472eeb4c3df11b071d91aab46054c
  | 9, 0 => 0xfadd277ad84fd173ce50fcb7c9f74afaa1ee799e9442b42c90b19dff90a15b3a8964ac2d7f60a47b79dfd71b6d3844306a47fe9e4a5a2a3a477a5fea42ef688338419e3d2d167cd92bbd69c920beba4c178e155916de3bae16399edb0a9c93e2014ceed5
  | 10, 0 => 0x7ccb61ea
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffaa0000ffaa0000ffaa0000ffaa0000ffff0000ffff0000ffff0000ffff0000ffffffff00000000ff00ff0000000000ffaaffaaffaaffaa0000000000000000ffffffff00000000ffffffff00000000ffaa0000ffaa0000ff000000ff000000c0c0c0c0c0c0c0c0c000c000c000c000ffffffffffffffff0000000000000000
  | 0, 1 => 0xcccccccccccccccccccccccccccccccc0015ffff0015ffff0015ffff0015ffffff00c000ff00c000ff00c000ff00c000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffffffffaa0000ffffffffffaa0000ffffffffc0c0c0c0ffffffffc0c0c0c0ffeac0c0ffeac0c0ffeac0c0ffeac0c0ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffff00ff00ff00ff00ffeaffeaffeaffea0000000000000000ffffffffffeaffea0000000000000000ff00f000ff00f000ff00f000ff00f000ffaaffffffaaffffff00ff00ff00ff000000ffff0000ffff0000ffff0000fffff0f0f0f0f0f0f0f0f000f000f000f000
  | 0, 3 => 0xffff0000ffaa0000ffff0000ffaa0000ffffffffffaaffaaff00ff00ff00ff003f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f0055ffff0055ffff0055ffff0055ffffffffffffffffffff00ff00ff00ff00ffffeaffeaffeaffeaff00ff00ff00ff0000000000ffffffff00000000ffffffffffffffffffff0000ffffffffffff0000
  | 0, 4 => 0xff000000ff000000ff000000ff000000eaeaea00eaeaea00eaeaea00eaeaea00ff0000ffff0000ffff0000ffff0000ffffea0000ffea0000ffea0000ffea0000ff00ff00ff00ff0000ff00ff00ff00ffffaaffaaffaaffaaffaaffaaffaaffaaffff0000ffff0000ff000000ff0000000000000000000000ffffffffffffffff
  | 0, 5 => 0xff00ff00ff00ff0000ffff0055ffff0000ffff0055fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccccc00cc00cc00cc00ffff0000ffaa0000ff000000ff000000001500150015001500ff00ff00ff00ffffffc0c0ffffc0c0ffffc0c0ffffc0c0ff00ff00ff000000ff00ff00ff000000
  | 0, 6 => 0xffffffffffaaffaa0000000000000000c0c0c0c0c0c0c0c0c080c080c080c080ff00ff00c000c000ff00ff00c000c000ffffffff00000000ffaaffaa00000000ff00ff00f000f000ff00ff00f000f0000000000000000000ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ffffff0000ffff00000000ffff0000ffff
  | 0, 7 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffeaeaeaeac0c0c0c0c0c0c0c0ff00ff00ff00ff000000000000000000ffff0000ffea0000ffff0000ffea0000ffffff00aaaaaa00ffffff00aaaaaa00ffea0000ffea0000ff000000ff000000000000000055005500ff00ff00ff00ffffffffffffeaffeaff00ff00ff00ff00
  | 0, 8 => 0xff00ff00aa00aa00ff00ff00aa00aaffffffff00000000ffffc0c000000000ffffffffeaeaeaea0000000000000000aaaaafafaaaaafafaaaaafafaaaaafafffffffffaaaaaaaaffffffffaaaaaaaaff00ffffff00ffffff00ff00ff00ff00ffccffccffccffccffccffccffccffcc15151515151515150000000000000000
  | 0, 9 => 0xffeaffeaffeaffeaffeaffeaffeaffea00ff00ff00ff000000ff00ff00ff0000ffffffffffaaffaaffffffffffaaffaaffaaffaaffaaffaafaaafaaafaaafaaaffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0ffff0000ffff0000fff00000fff00000ffff0000eaea0000ffff0000eaea0000ffffffffaaaaaaaac0c0c0c080808080
  | 0, 10 => 0xff00ea00ff00ea00ff00ea00ff00ea00ff00ff00ff00ff00ff00ff00cc00cc00c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaffffffffffffffffff00ff00ff00ffffff00ff00ff00ffffffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000
  | 0, 11 => 0xffffffffffffffffffaa0000ffaa0000aaaaaaaaaaaaaaaaaaaaffffaaaaffffffff0000ffff0000ffff0000ff00000033333333333333333333333333333333aaaaffffaaaaffffaaaaffffaaaaffff0000000055555555000000005555555500ff00ff00ff00ff000000000000000000000000ffffffff00000000ff00ff00
  | 0, 12 => 0xffffffffffffffffcccccccccccccccc00550055005500550055005500550055ffaaffaaffaaffaaffaa0000ffaa0000ffffffffccccccccffffffffccccccccffeaffeaffeaffeaeaeaeaeaeaeaeaeaffaaffaaffaaffaaaaaaaaaaaaaaaaaaffff0000aaaa0000ffff0000aaaa0000ffaaeaaaffaaeaaaffaaeaaaffaaeaaa
  | 0, 13 => 0xaaaaffaaaaaaffaaaaaaffaaaaaaffaaffffffffffffffffc0c0c0c0c0c0c0c0fffafffafffafffafffafffafffafffa0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000ff000000ff000000ff000000ffffffffff00000000ffc0ffc0000000001515151515151515151515151515151500ea00ea00ea00ea00ea00ea00ea00ea
  | 0, 14 => 0xfffa0000fffa0000fffa0000fffa0000ffffffffffc0ffc0ff00ff00ff00ff00ffffffffffff00000000000000000000ffaaffaaffaaffaacc88cc88cc88cc88ff00ff00ff00ff00ff00ff00ff000000aaaaaaaaaaaaaaaaffffaaaaffffaaaaffffffffaaaaaaaaffff0000aaaa0000aaaaffffaaaaffffaaaaaaaaaaaaaaaa
  | 0, 15 => 0xeaea0000eaea0000eaea0000eaea0000ffffffffeaeaeaeaffffffffeaeaeaeaeaeaeaeaeaeaeaea0000000000000000ffffffffff00ff00ffffffffff00ff00ffaaffaaffaaffaac080c080c080c080ffffff00ffaaff00ffffff00ffaaff0000ff3fff00ff3fff00ff3fff00ff3fffcccccccccccccccccc88cc88cc88cc88
  | 1, 0 => 0xffaaffaaffaaaaaaffaaffaaffaaaaaaffffffffeaeaeaeaffffffff00000000ffff0000c0c00000ffff0000c0c00000aaaabfbfaaaabfbfaaaabfbfaaaabfbfffffffffffffffffffffffff00000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0aaaaaaaaaaaaaaaaaaffaaffaaffaaffffffffffaaaaaaaa0000000000000000
  | 1, 1 => 0xffaafaaaffaafaaaffaafaaaffaafaaaff00ff0fff00ff0fff00ff0fff00ff0fff00ff00ff00f000ff00ff00ff00f000ff00cc00ff00cc00ff00cc00ff00cc00aaaaffffaaaaffff0000000000000000ffffffff00000000fffff0f000000000ffffffaaffffffaaffffffaaffffffaaff00ff00ff00c000ff00ff00ff00c000
  | 1, 2 => 0xffaaeeaaffaaeeaaffaaeeaaffaaeeaaffffffffeaea0000ffffffffeaea0000ffffaaaaeaeaaaaaffffaaaaeaeaaaaaffffc0c0eaeac0c0ffffc0c0eaeac0c0ffaaffaaffaa0000ffaaffaaffaa0000ffff0000ffff0000ffaa0000ffaa0000ffffc0c0aaaa8080ffffc0c0aaaa8080ffffaaaaffaaaaaaffffaaaaffaaaaaa
  | 1, 3 => 0xffffffffffffffffffaaffaaffaaffaaaaaa0000aaaa0000ffff0000ffff0000ffffffff00000000ffffffff00ff00ffffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffaaffaaffaaffaaffaaaaaaffaaaaaac0c0c0c0c0c0c0c0c0ffc0ffc0ffc0ffffeaffeaffeaffeaaaaaaaaaaaaaaaaa
  | 1, 4 => 0x550055000000000055005500ff00c000ff00c000ff00c000ff00c000550000005500000055000000550000ffffffffffeaffeaffffffffffeaffeaffff0000ffff0000ffff0000cccc0000ffffffffffffc0c0ffff0000ffff0000ffffffffc0c0c0c00000000000000000ffffffffffaaffaaffffffff00000000
  | 1, 5 => 0xff00cc00ff00cc00ff00cc00ff00ccffaac080ffaac080ffaac080ffaac080ff00ff00ff00ff00ff00c000ff00c000ffffffff00000000ffccffcc0000000000ff0fff00ff0fff00ff0fff00ff0fffff00ff00ff00aa00ff00ff00ff00aa00ffffffffffaaffaaffffffffaaaaaaaaffffffffaaaaaaaaf0f0f0f0a0a0a0a0
  | 1, 6 => 0xffffffff00000000ffffff000000000000ff00ff00ffffff00ff00ff00ffffffaaaaaaffaaaaaaffaaaaaaffaaaaaaff00000000555500000000000055550000ffffff00ffffff00ffffff00ffffff00ffc0ffc0ffc0ffc00000000000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffeaaaaaffeaaaaaffeaaaaaffeaaaaa
  | 1, 7 => 0xff00ff00ff00ff00ff00ff00c000c000aaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffeaeaeaeaaaaaaaaaaaaaaaaaffffccccffffccccffffccccffffccccffaaffaaffaaffaaffaaffaaaaaaaaaaffffc0c0ffffc0c0c0c0c0c0c0c0c0c0ffffffffffffc0c00000000000000000
  | 1, 8 => 0xffaaffaaffaaffaaeaaaeaaaeaaaeaaa15150000151500001515000015150000ffffffffff00ff000000000000000000ffff0000ffff0000ffff0000c0c00000aaaaaaaaaaaaaaaabfbfbfbfbfbfbfbfffaaffaaeeaaeeaaffaaffaaeeaaeeaa0000ffff0000ffff0000ff000000ff00ffeaeaeaffeaeaeaffeaeaeaffeaeaea
  | 1, 9 => 0x150015001500150015001500150015ffffc0c0ffffc0c00000000000000000ffffffffffaaaaaaffffffffffaaaaaa00000000151515150000000015151515aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffffffcccc00000000000000003f3f3f3f3f3f3f3f3f003f003f003f00ffaaffaaeaaaeaaaffaaffaaeaaaeaaa
  | 1, 10 => 0xffff0000ffffff00ff3fff00ff3fff00ff3fff00ff3fffffffffffff0000ffffffff00000000ffff0000ffff0000ffff00ffffff00ffffffffffaaaaaaaaff00ff00aa00aa00ffff0055ffff0055ffff0055ffff005500550055005500550000000000000000ffffff00ffffff00ff00ff00ff00ff00
  | 1, 11 => 0xffeaff00ffeaff00ffeaff00ffeaff00ffffffff00550055ffffffff00550055ffaaffaaffaaffaaffaaffaa00000000fffff0f0aaaaa0a0fffff0f0aaaaa0a0ff00ff00ff00ff00ff00f000ff00f0000000ffaa0000ffaa0000ffaa0000ffaaffeeccccffeeccccffeeccccffeecccc00000000555555550000000000000000
  | 1, 12 => 0x33333333333333333300330033003300fffff0f0fffff0f00000000000000000fffffffffffffffff0f0f0f0f0f0f0f0ffff0000ffff0000ffff000000000000ffff0000ffff0000ffc00000ffc000000000ffff0000ffff00ffffff00ffffffffeaffeaffeaffeac0c0c0c0c0c0c0c0ffffffffffaaffaaaaaaaaaaaaaaaaaa
  | 1, 13 => 0xffffff00ffffff00ffff0000ffff0000fffffff0fffffff0fffffff0fffffff0ffee0000ffee0000ffee0000ffee0000fffffffff0f0f0f0fffffffff0f0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffff000000ffffffffff000000ffffffffffffffffeaeaeaeaeaeaeaea000000000f0f0f0f000000000f0f0f0f
  | 1, 14 => 0xff00ff00ff00ff00c000c000c000c000ffc0ffc0ffc0ffc0c0c0c0c0c0c0c0c0ffff0000f0f00000ffff0000f0f00000ccffccffccffccffccffccffccffccff0000ff000000ff000000ff000000ff00fffffffffffffffffff0fff0fff0fff0ff00ff00ff00ff00f000f000f000f000ffff0000ffff0000c0c00000c0c00000
  | 1, 15 => 0xfffffffffffffffffffffffff0f0f0f0cccfcccfcccfcccfcccfcccfcccfcccfffccffccffccffccccccccccccccccccfffffffffffffffffffff0f0fffff0f0ffaaffaaffaaffaaf0a0f0a0f0a0f0a0ffffffffffffffffffffc0c0ffffc0c0ffffccccffffccccccccccccccccccccff00ff00ff00ff00ff000000ff000000
  | 2, 0 => 0x3333333333333333fff0fff0fff0fff00000000000000000ffffffff00ff00ffffffffff00ff00ff003f003f003f003f003f003f003f003fffffffffffffffffffffff00ffffff00fffffffffafafafafffffffffafafafaffffffffffffccccffffffffffffcccc0000ffff0000ffff0000000000000000
  | 2, 1 => 0xffffffffff00ff00ffffffff00000000ccccccccccccccccccffccffccffccffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffff00ff00ff00ff00ff00ff00f000f000fffff0f0fffff0f0fffff0f0fffff0f0000000003f3f3f3f000000003f3f3f3fffaaffaaffaaffaaeeaaeeaaeeaaeeaa000000000000ffff000000000000ffff
  | 2, 2 => 0xffff0000ffff000000003333000033330000333300003333ffffffffffffffffffc0ffc0ffc0ffc000003f3f00003f3f00003f3f00003f3fffffffffffffffffffffffffc0c0c0c0ffffffffcccccccc0000000000000000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffffffc0ffffffc0ffffffc0ffffffc0
  | 2, 3 => 0xffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffffffffff0000ffeeffeeffeeffeeffeeffeeffeeffeeffc00000ffc00000ffc00000ffc00000f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fffffffffff0fff0fffffffffff0fff0aaaabbbbaaaabbbbaaaabbbbaaaabbbbcccccccccccccccccfcfcfcfcfcfcfcf
  | 2, 4 => 0xff00ff00ff00ff00ff00ff0000000000ffffffffffffffffffffffffff00ff00ffffffffffc0ffc0ffffffffffc0ffc0000000000000000000000000ffffffffffffff00ffffff000000000000000000ffffffffffffffffff000000ff000000ffffffffffffc0c0ffffffffffffc0c0fff00000fff00000fff00000fff00000
  | 2, 5 => 0xffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0ffffffffffffff00ffffffffffffff00ffffffffffffaaaaffffffffffffaaaa00000000000000003f3f3f3f3f3f3f3f00330033003300330033003300330033ffff0000ffff0000f0f00000f0f000000000000000ff00ff0000000000ff00ffffff0000ff000000ffff0000ff000000
  | 2, 6 => 0x333333330000000033333333ffffffffffffffffffffccccffffccccffffffccffffffccffffffccffffffccff00ff00ff00ff00cc00cc00cc00cc00fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0fff0fff0fff0ffffffeaeaffffeaeaffffeaeaffffeaea
  | 2, 7 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2808180040582812080028000e05008010000602804088000180802004
  | 5, 0, 0 => 0xc100c0e001400200187c100c50000c3c0c088014000304074380050000c0e160080140003038303600500018340c0c80140018050342e0050000c0c16060554000303820020050000c0c0806051400030384c180050000c240c0880140007028401e0050000c100c07001400030383418005
  | 5, 0, 1 => 0xc0c160e81140003038a0180050000c100206001400200181c101d50000c3e080e801400030f0ac180050000c0c0c150014000a148a02e0050000c4e260600140003128302e0050008006240403140003030302e2350000c2c0c0e0014160a0382018006000880a2106001400080607032005
  | 5, 0, 2 => 0xc48160600140003060c4380050000c100c0b8c140003030305e0450000c100c17001400240403032005000182c05060114000611014020050000c2c0206001400200181c2c0c500014042d07801400060b030320450000c3e160600140006028b4580450500c0c0904001800200382018195
  | 5, 0, 3 => 0x58280c0806001800070b014180050000c0c1e06001400070b030320050000c2c21060114000311084020050000c0c1e0e8014160304820180060001c10050600140003038583a005000d00e0806001400030d030220050001c101d0c80140003038cc180050000c0c1206001400200181c640c5
  | 5, 0, 4 => 0xc0e1d18801400031e020180050000c343a06001400031d89c180050000c103a060014000303030720050000c480c1880140003030e0180050000c0c16060dd40003038206c0050000c0e350600140003038c8180050000c0e0c17801400200181c183150000c102b06001400030f83062005
  | 5, 0, 5 => 0x303858183d5000800608060714000303858180450500c120704001800030b030220450000c0c160081140007060c432005
  | 6, 0, 0 => 0xc0c080e80008c000408418170c801800202180c100c08b000060604030004560000c0c220683000c0001818100c2200180020018180e08063000860303074620060000c0c420605c00c00019040e08060018000303020180020300006061f858180060000c0c081f03000c00018184416060f5800030f0ac5a0f00300006060f82018006
  | 6, 0, 1 => 0xc0c0c0b93800c001000c10170e8458004d0182018110030001005108302e0060000c12070403000c000c02852080b80180003110203a11003000060604130180060000c0c4b0403000c0001928100c0b8018000611014200f003000060624820180060000c0c080612000c001000c0c0d0605d800030302018470030008c06040302e006
  | 6, 0, 2 => 0xc48082a03000c001000c0e08060018000303058100c0230004007040b41e196000800606098302ec000000c0c1a060014005301818101d003000060611020020060000c0e281683c00c000302018190001180003031481817003000060807830380060000ca20c0b8c4a0c00018184413060018000327820181100300086030f82018006
  | 6, 0, 3 => 0xc0c0c0b86cb2c000302018172c0018004d0181c100c00300006060b0b4580460000c44070407400c0001818ae5406001814030301c100c00380040080605c221960000c0c162a0307ac00018a0181708801800030315818170030000c170e8c43200600088100c0886400c0001818105506001800200181810010bb00006061202018006
  | 6, 0, 4 => 0xcba080605c00c00018882c0c08801800060b0145a0f023000060611058020060000c0e2d2e0c400c0001818440c0d8018000303020b61d0030000616010b41e0060008006070b0b41ec000187c102d0600180003030203a5a0030001403030342e0060000c9e070403000c00030585a0f0c81180053030201819003000061f0b0b41e006
  | 6, 0, 5 => 0xc0c2d078bc08c0001820186608801800180181c100c003000060632820180060019006070403000c00018181063060018000303030c431003000400303184100c60000006080607000a002180c0c16060f580003031801a0c003000065f03820180060000c0c080617800c001000c0e081683180006028302e3100300044070403032006
  | 6, 0, 6 => 0xc4e0c0b9ac00c00018880e160600180043018203a110030000c6a040302e0060000c0c070407400c00018182c170e8f580003030585a0c0230003003068302e00600018100c3486400c00018b41e310e0018000604030b6190030000606060c4d000600020a80c0886400c00018205a0f0b8c180043018181a0c00300006070419c18006
  | 6, 0, 7 => 0x182c0c0b8647ac000181810740600180003038201866003000860303020020060000c0c730605c00c001000ce40604031800200181c100f36300086030304c180060000c0c710403000c0001818100c38001800200181c642d07b000065103820180060000c0c08061bc00c000181c106e06001800033681c100c003000061f0403cd8006
  | 6, 0, 8 => 0xc0c3f060c400c00019e80c0806001800080b874221900300006060605cf20060000c0e08168b000c00018182c0f3601180003038205a780030000c16028302e3d60000cee220403000c0001818ec0c0b80180006068302e190030000607198b41e0060000ca2080605ceac0001888421007801800531000c0c0c18b0000c070403032006
  | 6, 0, 9 => 0xc0e16168b000c00018183c080600180008028302e110030000c08028042e0060000c0c7f060c400c000181c2c0806001800203f00c0c080630000e08028b41e0060001810010b86400c000304c18170c801800030303062003eb0006807040b41e0060000c0c070b03000c00018181817178f58007c0187c100c003000060604030f6006
  | 6, 0, 10 => 0xc0c0c1891c00c00018a50a080b80180007040b4181900300000030f820180050000c52280605c00c0001818100c42001800830181c100c00300006210605c620060000c100c3104400c00038585a0f0c801800030b0845a0f023000062441020180060000c0c080620400c0001818101d002018000303184101d00300016030382018006
  | 6, 0, 11 => 0xc0c08060006ec0000080060704031400030f8b41e3100300006064784c180060000c0c8e0605c00c00018191a0c0b8018000303a305a0f003000060604030008b6000809a030302018c0045018100c0b801800070b0145a0f003000400303088101d60000d12070403000c0001819100c0b801800030321c500c0030010c030302018006
  | 6, 0, 12 => 0x800c220403032c00018192e0806001800031103062110030000606110a0180060025806060403000c0001a540c080600180003038b41e2f0030004003038b41e3160000d180c0b84400c0001a500c0806001800030324c100c003000062249020180060000c0c0c1880008c0001a440c080600180020018189e0806300006900302018006
  | 6, 0, 13 => 0x14c0606060c400c00018183c2d060018009d0302018170030000e08079b0320060000d380c0ba6c00c000181934080600180003030213217003000067203020180060000c0c080626000c00018205a5c0e00180000018182c0c02280040030605c62116000800606140302ec000181c2c2d0600180003038c85a0f003000a6200182018116
  | 6, 0, 14 => 0xc0c0c1896800c000181c2c0f3600180003030b41e39003000068203820180060000d44080605c00c0001818106e0ba858002001820185b08b001400303020180060000c100c08800fac00018193e080601180020018193c08063000062203830620060008006061105818c000500c0e0806001800030b08418171eb00000031202018005
  | 6, 0, 15 => 0xc10210085c00c001010c0606040758000303024100c003000063b138b41e0060000c0c1e079b000c0005018500c0b8018007c0181c100c0030000606040314a0060029006060403000c00018181869188018002003020a80c0cb00006060616c620060000ca80c1884400c00018185054060018002001818100c33300006a3040302e006
  | 6, 1, 0 => 0x2a406060403000c0001820181100011800030382018310030003085040302e0060000c0c870403000c002180c1831088018000303021500c003000065111020185060000c0c080629c00c00018180e0c18801800000181c101d002800400303088640c60013406060407400c0001818181753001800060289c181700300006420605c22006
  | 6, 1, 1 => 0x20c0c080605d42c00018585a0f0881180053018201811003000060657020180060001c5a0f1886400c000313c100c0c80180003032b418170030000cac040302e006000000e080606400a001001810170e86580003030302eab00300006170e8c4220060000c0c280b87400c002180c0caa0600180006110203a190030000606110cc18006
  | 6, 1, 2 => 0x2dc0c080605c00c000181818175b001800030302018b50030009a0303058180060000c0c08062d000c0003088100506001800035981c100c0030000606110583a006000302e310886400c00018182c0c0bac9800030302018b1003000060658020180060000c0e080600008c000181818175780180006110d0100c00300006060085c62006
  | 6, 1, 3 => 0x1844160606400c000181c2c2d0781180000018183c0c002800060806044b40060000c0c9e0403000c0001818101d33001800030382018001eb00006065d020180060500c0c085c85c00e00018189e16060018000303020a8b90030000606040302eb860000006070b03000a000194410540614180020030200a0c0bb00006082d87422006
  | 6, 1, 4 => 0x8006b3138302ec000181980080600180006110580a0c00300006065f8302e0060000c0c0c1880100c0001818c20c1880180020018197c08063000069f03820180060000d66221383000c0004030b6110c801800030302018bd003000060716830620060008006081683c38c0001820186908801800030302018bc00300006bb0382018006
  | 6, 1, 5 => 0xc0c600403000c00018182c0c0bb15800030b0302e111eb00006060b0042e3d60000c0c22060bc00c001000c0c22060c580003620201817003000060604031860060000c0cc20403000c00030200a54060018000304030e01100300006080605d820060000c100c3784400c000181c2c2d078f58004301944100c2830000c080619832006
  | 6, 1, 6 => 0xd66272a03000c001000c0c3f0403180003030202ec900300006060d020180060000c0cc80403000c000181810c706001800030305818660030000606040318c0060000c0c22040d800c00018485a0f0880180003030886a0c003000060d0605c220060000c44080607000c0001818443206001800030302018000ab00006510405c3a506
  | 6, 1, 7 => 0x800606041fc18c0001b50100c0b8018000303021a60c00300006d211020180060000c0c0806001a2c000181844d00600180003040042e11003000160303020180060000c0c080633c00c0001944100c0bb39800cd01818100c003000060604031980060000c76060403000c0001818100c6580180051040302e192830000606040302eca6
  | 6, 1, 8 => 0xd66270b87400c0001b640e0806001800030f0b41e1100300006060403000d86000800608108302ec002180d66270600180003038b41e1b0030000606041883a006001f80606060c400c000188810210600180003040302ed728300006066b0302e006053540c080605c00e001000c0c54060c580006040142e1d00302806290409c2e007
  | 6, 1, 9 => 0xc0cdd0403000c00018882c210600180003690201866003000060611074620060000c0cbe0403000c0011014422d07801800081683c381900300006dc03020180060000c100c0880116c0001819b60c0b8018000604030c4190030004043018181831600080061f040b41ec0021b540c080600180003040302200403000062204031b4006
  | 6, 1, 10 => 0xc2c2d0787000c00018187e080e801800030f888100c0030000c22060c4320060500c0c08060008ae0001820425406001800030313c18310030009a030f820180060037806060403000c005989c18170c801800000181c183100280040030305c3a3160008006220403022c0029880060604075814031481844080038009a030303062006
  | 6, 1, 11 => 0xc0c270085c00c001000c0c08061a58002001818100c2db000062903820180060008006082a03022c0001818100c70001800061f8201819003000400303020185a60010c06081083000c0001819be08060018140303020180002380006251683c2e0060008006220382018c00018185a0f0b88d80020030302e310cb000a6200302018196
  | 6, 1, 12 => 0x18a80c1886400c0001890440806001800037182018170030000c083f830320060000c100c0bb8800c000182042170e8018000327890100c003000fc0304030220060000c0c087083000c0001830b6310880180003030882c0c0230000c0806064007d6
  | 7, 0, 0 => 0x500c0c08138302e0080000c0c081683d020070000c0c08139501800700080060604394181770002c0607040b41e0070014c06060403c18007000000608108302e0060000c0c1e040b41e0070000c2c080605c220070000c0c2204394180070000c0c16040042e007000200a2d0785c220070000c0c820605c620070000c0c080605c360070000c0c080796cd80070000c0ce4040302e007
  | 7, 0, 1 => 0xd1207040b41e0070000c0c87140b41e0070000c0c2d078c48e007000008603030306200600000061f040b41e00600080060620820181770000c0c080605dd00070000c0c081685dce0070000c44070403c180070000c0c080605c00e67001f006060605c620070020c0607040b41e0070000c0c4111020180070000c422d0785c620070000c102d0798822007000181e0c0b8c432007
  | 7, 0, 2 => 0x62204030220060000c0c0807830b60070001810051685cb8007000205a0c0b844320070010c0608079b0220070000c0c0807830b4007000004003038205a0f60000c0c8f098b41e0070000c0c8e1683c2e0070000c0c8d1683c2e0070000c0c070403cd80070000c0c160785cd83d700000060604030000460000c0c0874950180070020c06080605c22007000809a03030205a0f7
  | 7, 0, 3 => 0x600608138302e0070000c0c0816988b8007000800c22040b41e1970000c0ceb040302e0070000c0c97040b41e0070000c442d078c4220070000c0c22140b41e0070010c06060409c18007000004003040302e116000280629030202e0070000d182d0785c22007003a80606040302e0070000c0c93040b41e0070000c4492040b41e0070000006060b874620060000c0c2d078c400047
  | 7, 0, 4 => 0xdda22040b41e0070014c06061683c62007002740c081683c2e0070013406061102018007000000c0c0b8c4320060000c0c081385c3a0070000d382d0785d360070000c0c9a040b41e0070000c10210803c2e0070000006060b0b41e04600000a6030302018006003b006060605c6200700080062d0785c62117000800606140b41e17700080060611020180070014c4003040b41e117
  | 7, 0, 5 => 0xc0c08063c02e007001f8060604150180070000dde06040302e007000600629040302e0070000c2c211683c2e3d7000201e1736044320070000c0c4f11020180070000ddc06040302e0070010c060807830220070000c0c0816830008070010c062903020180070000c0c61040b41800700000062203820180060000c0c070403c180070000c0c16078302e3d70000d66271685cb8007
  | 7, 0, 6 => 0x6082a03022006000800606110205a0c70014c4003030205a5c70000c0cf2040302e0070000c0c080605cd60070000d66060605c620070001810270605c320070008006081683cb6117002800606040b41e00700000060604030b40060000c0c2216970620070000c0c9f040b41e0470000c0c08788302e0070008006064f0205a0f70000c44071683c62007000800606110585a0f7
  | 7, 0, 7 => 0x10c0606208201800700190060611020180070000c5251040302e0070000c0c2d0796c62007000800606040b41e6670000c0cf5040302e0070000c0c27168b02e0070000c0c087a0302e0070000c0c2d078c4b400700000060604030d20060008006061685cb83170000d3806040302e0070002806080605c220070000c0c080605de600700000060604030b60060010c06060439418007
  | 7, 0, 8 => 0xa40c080605c320070000c0c100785c62007000600606140302e0070000d76060605c620070000c0c08079b0008070000c0c3f040b4b80070000c0c610403cd80074180c0c08370302e008000803003030201817700080c8030302018177001f00607040b41e007003b006060983c2e0070000c0c0c0b8c4003d7000800606041501800700060060611020180070000d04080605c22007
  | 7, 0, 9 => 0x800606041b8181770000c0c4f0415018007000800606110c85a0f70000ca2061102018007000008603040302200600000060603820180060000006060b0302e3d60000c0c22041b8180070000c0c6d1102018007001f006080605c220070000c0c16138302e0070000c0c08063dc2e007000180a271683c2e0070000c842d0785c220070000c0c087b0302e007001f886030302018007
  | 7, 0, 10 => 0x6080b874220060000c102d07844000470000c0e081683c620070000c0c087c8302e00700080860303020180070000c0c87040b41e0070000c0c2204030cc0070010c062d078c4220070000ca222040b41e5070000c0c081683d4e00700080065103020181770000c0c071683c620070000c0c087c0302e0070001810e50605c32007000800606110201e6c7000000606068302e006
  | 7, 0, 11 => 0x60060604150180070000c0c080605c005970000c0c2d0785d560070000c0c08140302e0070000c10211685cb800700134860303020180070000c0c22040b4f00070000c0c2204030005070010c0606550b41e0070000c0c080605c00b270000df406040302e007003b00607040b41e0070000c0c22198b41e0070000c0c0c0b8c4220070001882080605c32007002a40606040b41e007
  | 7, 0, 12 => 0x10c06061697062007000184434040b41e0070000c0c0816bf82e0070000c0c087e8302e0070014c06081683c2200700000100c0b84432006000800606040b458177000601406040302e007003b006080605c220070000df806040302e0070000c0c0816bec1e0070000c0c22040b4580070008006060405c3a007000000e081683c32006000000606098302e0060000c100c0b8c422007
  | 7, 0, 13 => 0xc0c2d0785d6c0070000c0c081683d6a007000800c080605c320070013406060b0b41e007000280606041b82e0070000c0c220b020180070000c0c081697000047000184408028b41e0070000d6607040b41e007000b41e1718844320070000ca2060415018007000808603030205a0c70000c0c160803c2e3d70000c0c081683d620070000c0e081683c000470000c0c2d0785d5e007
  | 7, 0, 14 => 0xc0c080605c010070000006060f0b41e0060000c102d07844b40070000c0e081683c003d7000000607040b4180060008006081685cb81170000c0c220b0b4580070000c0cba040b41e007003fc0606040302e0070000d66080605c22007001340606040b4180070000c0c0c0b86c620070000c440816970220070008006060b020181770000006070b0b41e006000800c08028b41e177
  | 7, 0, 15 => 0xc0c080605c00c57000205a0f2d844320070010c0606041b8180070000c0c080605d360070000c100c0b844003d70006006060405c3a007004040606040302e0070000c0c081683d7a0070014c0606040b4b80070020c06061102018007000000606040300080600000060630820180060500c0c080605c005080000d7607040b41e0070001844161683c320070000c0c082a03000507
  | 7, 1, 0 => 0xc0c28168302e0070000c10100785c220070000d76080605c22007000184416028b41e0070000c0c2d078c4008070000d12061102018007000185a172e0c4320070000c0c611683c620070010c06510302018007001f8140303020180070008006065f0205a0f70000d3e07040b41e0070001844081683032007004088603030201800700081060303020181770000d6622138b41e007
  | 7, 1, 1 => 0x800606460b41e1770000c102d0785d82007004140606040302e0070000c102d079bc2200700000400303088100c60010c0651040b41e50700018102d07998320070000c4407040b4b80070000c0c22460b41e007000600651040302e007000800c08168302e1970000c0c080605e08007000808603030201e6c70000c5a0c0b8c4220070000e0606040302e0070008006b3138b41e177
  | 7, 1, 2 => 0x10c060604030005070000006070403cd80060000c2c2d0785c223d70000c0c0816970b40070000c0c0816c241e0070000c0c221683c5e0070000c0c080605e10007000800606040c818177000800606110b41e3170000c0c1604150180070013406060403cd80070000ca2060405c3a0070000c0cc2040b41e0070000c0c080605e0e0070000c102d079c0220070000c0c080605c01067
  | 7, 1, 3 => 0xc0c280785cd80070020c060604150180070000c0d0c1683c2e0070000c0c080b87400507001440c080605c32007000184408079b0320070000c0c08198302e0070000c0c161683ccc00700018106e0605c320070000e1606098302e0070000c102d0616c220070010c0606040b4580070000c0c220b0b4180070000c0c080605e140070000c44081683c380070000c0c22190b41e007
  | 7, 1, 4 => 0xc0c22680b41e0070002c0606040b41e00700000400303020a80c60000c0c4f41020180070000c0c270605c62007003340606040b41e00700028060611020180070010c06060b020180070000c0c08868302e007000290606040302e0070000c0c081683d9600700144102d0785c325070000c0c0816830cc0070008006061f8205a0f7000800c080785cd81970000c1e17360c422007
  | 7, 1, 5 => 0x80060641020181770000c0c160405c3a0070000e2006040302e00700000fc0303020180060000c0c220b03cd80070000c0cf40605c620070043c0606040302e00700018100c0b864005070000c0c82110201800700134f80303020180070000d38060605c620070000c0c080605dae0070000da8081683c2e0070000da422040b41e00700080140303020181770000c0c0816c382e007
  | 7, 1, 6 => 0xc0c080605c00a170000ca208168302e50700080f80303020181770000c0c08079b0cc0070000c0c080605c01127000800608108b41e177000181005168b02e0070010c06b3138b41e0070000c52060605c62007001f0060611020180070000c4408108b41e0070000c0c088883c2e0070000c100f2d9b0220070000c0c080605c00ce70000c102d0785dae50700018102d1605c32007
  | 7, 1, 7 => 0xc0cdb1683c2e00700018102d0798832007000000606110203a006000808603030b41e3170010daa06040b41e0070000c102d07844008070000d6608138302e0070000c0c080605e280070000c44081683db40070000c0ce50605c620070000db207040b41e007000182c080605c3200700000404301818100c60020c06060405c3a0070044c0606040302e0070010c0606460b41e007
  | 7, 1, 8 => 0x13406061683c620070000c0c22040306200700000060627820180060000c0cdd040b41e0070000c4416108b41e0070000da4081683ccc0070000c0c080605e2c0070000c0cbe040b41e0070000000030382018005000004003030202e1d60000c0d15040302e0070000c0c410605c620070000c0c08460302e007000009a030302018006000182c08028302e0070000c102d07844008b7
  | 7, 1, 9 => 0x19182d0785c32007000181005168302e007001f006060415018007000000c2204030320060000ca2080785cd85070000c0c85040302e0070000c0c0c0b8c40059700134061f040b41e0070000c0c080605c5e007003780606040b41e007002cc4e2d0785c32007000800606040302e3170000006071683c620060000c0c0816c602e007000800622040b41e1170008006068b82018177
  | 7, 1, 10 => 0x8006060605c620070000c0c2204030000470000c0d1c040302e007000800c2d0785c621970000c0c0816830c40070014c4006040b41e1970000c0c088d83c2e0070000c3e22040b41e007004680606040302e00700018442d078c4320070000c0c081683e320070000c0c081a8302e007000004006040302e19600000060c0b8c4220060000c0c08190302e007000000606140302e006
  | 7, 1, 11 => 0x4780606040302e0070000c0c082a03062007000187e081683c32007000800606040b41e5a70000c100c0b845e60070000006080616c220060010c0608108b41e0070000c0cd0040302e0070000d6627168302e0070000e3a07040b41e00700000060611058180060008006b303020181770000d66061102018007000800622038205a0f70000c5206068302e0070010c06064102018007
  | 7, 1, 12 => 0x1f006060405c3a0070008006bb03020181770014c4003030205a0c70000c52080605c220070000c0c0c0b8c536007000000c082a030320060000c0c22168306200700000060604030cc0060000c0d20040302e0070000d760611020180070047c860303020180070000c5a0f2d8c4220070000c0c220b0b41e0470000c0c08108302e007000800606040b41e5b70000c0c2204030003d7
  | 7, 1, 13 => 0xc0c3f040b418007000808603040b41e1170010c060604030620070000d66060415018007000800606038205a0f70000c10e50605c220070000c8207040b41e0070006006060605c620070041406060605c620070000c0c3f0b0b41e0070000c0c220b0b41e3d70001904080605c32007000008603030203a0060000c0e08728b41e0070000c0c9f1102018007000800606168302e317
  | 7, 1, 14 => 0xca2060605c620070000c2c08108302e0070000c0c080b87462007000000651040302e5060000c0c082a030003d70013406081683c22007000200a211683c2e0070000c0c085c8302e0070000c0c6e0605c620070000c0c08910302e007004840606040302e007000800606040302e1170000c0c4b040b41e0070000c82080605c220070000c0c22040302200700020422d0785c32007
  | 7, 1, 15 => 0xc0c220382018007001f006060b0302e007000800607040b41e0070010c06b303020180070000c0d0d0605c620070000c0c16040b41e0470000c0d17040302e0070000c0c080605e48007000000c080b8743200600018102d07864000470000c0c521683c2e0070000ca22d0785c625070010c061f040b41e0070000c0c080605c012370000c0c2d0785c9c0070000c0c820b0302e007
  | 7, 2, 0 => 0x14c0c081683c320070000c0c082a030220070000d66060405c3a0070010c060604030003d70000c0c2d0785c36597004980606040302e0070008006080605c2200700018102d0785cb0007001340607040b41e00700080102d0785c221970000c0c0c0b8c400507004940606040302e0070000c1021168302e0070000c502d0785c2200700018100c0b8c43200700088102d0784432007
  | 7, 2, 1 => 0x60604030c40060000c0c081683cbc0070000c0c080605e520070000c0c160605c620070000c100c0b84401007000180a2d0785c62007000880e081683c320070000c0c080b874003d70000c0c0816830000470000c44161683c220070000c0d28040302e0070000c0c221683c360070010c060616830620070010c06bb0302018007000000c08028302e0060000c0c08938302e007
  | 7, 2, 2 => 0x20c06060605c6200700018100c0b864003d70010c060604030220070000006b3138302e00600018102d0796c320070000c102d0799822007000600607040b41e0070000c0c65040b41e007000800608168302e1170000c0c2d0798862007000800606308205a0f70000006081683c380060010c06060b0b41e3d70000cbe07040b41e0070000c44081683022007002cc0c080605c32007
  | 7, 2, 3 => 0x800672030205a0f7000004003030302e31600000a62001818100c60000c0c080b874220070000ca207040b41e0070000006061103062006003540606040302e0070000c0c08068302e0070000c5208138302e0070000c0c081683cde0070000c0c08950302e0070000c4e2d0785cd6007002ec0c080605c320070000c44070b0b41e0070000c0c16040302e3d70006006080605c22007
  | 7, 2, 4 => 0x4b80606040302e0070008006060409c181770000006061f8201800600018100c0b84432007000182c051683c2e3d70000c0c220409c18007004b4860303020180070014c4003030b41e317000180e081683c32007000182c2d0785c323d70000ca2080605c220070000c0c080605e580070000c0e081683ccc0070000c0c731683c2e0070000c106e0605c220070000c0c080605e56007
  | 7, 2, 5 => 0x80062903020181770000c0e16040b41e0070002806060605c620070000006062a030620060000c520611020180070000e60060415018007000000606041fc180060000c0c070b0b41e0070000c0c2d0785c5e3d7001f0061f040b41e0070000c0d2f040302e0070000c0c3f1683c6200700000060604030007d60000c0c080605c007570000cf406040b41e007
  | 8, 0, 0 => 0x18205a0f0b844003d80000c102d0605c220078080c0c081683c2e0084180c0c22040b41e0080000c0c081683c0080700018102d0b970320070000c0c61040b41e0077f80c0c081683c2e0082180c0c081699c1e00801818102d0b9706200801acc102d0785c22008018185a0f0b86c620081000c0c16040b41e1780000c0c0f0605c6200710018102d0785c32008018184416040b41e008
  | 8, 0, 1 => 0x1818102d0785e100081000c0c08190b41e17801818102d0785e0e00801acc0c081685cb80088280c0c081683c2e0080181811311683c2e0081000c0c08168302e008000800606110205a0f70c00ca2081683c2e00801c0c0c081683c2e00801aec102d0785c2200801a240c22040b41e0082180ca206040b41e0088110c0606040b41e0081020c0606040b41e178018181027078302e008
  | 8, 0, 2 => 0xc00c0c08168302e008018184e2d0785c620082180c0c16040b41e0081000c0c080785cd80080000c0c08138302e0077600c0c087283c2e00828818102d0785c320080181810331683c2e00801c2c0c131683c2e0080000c100f0b9b02200701818102d0b970003d82180c0d33040b41e0082180c0c081683c005080181811321683c2e0080000006060605c62006030205a670785c32008
  | 8, 0, 3 => 0x3058102d0785c32008000808603030205a0f70000c0c08728302e007101f00606040b41e178018182c08168b02e0083e00c0c22040b41e008019440c08168302e0080000c5206040302e00701818102d0b97022008018185af40785c62008034cc102d0785c320088780c0c081683c2e008030205a0f0b86400508269f00606040b41e00801a700c2d0785c6200801818102d0785dae008
  | 8, 0, 4 => 0x19440c080785cd80081000c0d17040b41e1780181844081683c620083200d7606040b42e00801818102d0785e2c008000000607040b41e00601818102d07cd02e00801818822d0785c6200801818108c1683c2e008001340606040b41e0070305810051683c2e00801818102d0605c0050801acc10271683c2e0080000c0c41040302e00701819ca2d0785c620080c00c0c080785cd8008
  | 8, 0, 5 => 0x181844081683c0004801818100f0b9b0005088d00c0c081683c2e008000800606040302e007000800c081683c2e1970000c5a0f0b8c422007018182c08168302e0080181810321683c2e0080000c0c281683c2e0070001844081683c32007018185a0f0b8c400598103b00606040b41e1780000006080605c2200601818102d0785c5e0081000c0c081683c2e3187600c0c22040b41e008
  | 8, 0, 6 => 0x1aec0c22040b41e0088f90c0606040b41e008000800606040b418177018182c080785cd80080000c0c2d0b970620070181844081683c003d80000c0c22040b4180078f00c0c081683c2e008018205a0f0b845e60080000c102d0796c2200701819a0081683c2e0080000c0c220b0b41e0071000d6606040b41e1784180c0c08168302e00801acc0c22040b41e0081000c0c2d0785c62008
  | 8, 0, 7 => 0xc0c08370302e0072180c0c081683c6200801821ca2d0785c220084180c0c080785cd80080c00c0c2d0785c620088280c0c2d0785c620083200c0c2d0785c6200801cd80c081683c2e0080181810271685cb8008000600606040302e007001900606040302e007018193e22040b41e0081000d7606040b41e17801cd40c081683c2e008018185a0f0b8c5360080000c0c081683ccc007
  | 8, 0, 8 => 0x30205a0f0b8c432008018184407040b41e0083e00c0c161683c2e0082180d6606040b41e0080000c0c080605c0050701818102d0785e48008019440c2d0785c620080185810211683c2e0080000ca2081683c2e5070008006060403c2e6c70181811221683c2e0081000c0c081683c2e11801904102d0785c220080000ca206040302e0070000c0c220403cd80070181844081683c22008
  | 8, 0, 9 => 0x1818102d0605c6200859818102d0785c320080000c0c081683cc400701818102d0785e52008018182c2d0785c62008018205a0f0b8440100801818102d0785e6e0080000c0c16040302e0072180d7606040b41e0080181811271683c2e0082180c0c081683c003d80010c0606040b4180079300c0c081683c2e0081000c102d0785c220083e00c0c08168302e008018185a0f0b8c400508
  | 8, 0, 10 => 0x400303020181765d818102d0785c320080000c0c8c1683c2e007018182c081683c2e3d80c00c102d0785c2200800000060611020180064180c0c2d0785c620083200c102d0785c22008030205a0f0b864003d800018102d0605c320070010c06060403cd80072180c0c081683c220080000d66271683c2e0070020c0606040302e0073e00c0c080785cd80080181811381683c2e008
  | 8, 0, 11 => 0x60604150180060181a3a22040b41e0089700c0c081683c2e0081000c0c08138b41e1780000c0c3f040b41e00701818102d0605c003d8030205a0f0b84432008018184408138b41e0089690c0606040b41e00801944102d0785c2200801acc0c08168302e00801818102d0785e560080008006061683c2e3170014c4003030205a0f70000c0c221683c620076a80c0c081683c2e008
  | 8, 0, 12 => 0xc0c081683c000474180c102d0785c220080010c06061683c620071000c0c41040b41e1783e00c0c2d0785c62008018188222040b41e00800000860303020180061000c0c08728b41e178001f00606040302e0070000c10211683c2e00701858102d0785c22008018184408728b41e00801818102d0605c2200801818102d0785c360080000c0c82040302e007000280606040302e007
  | 8, 0, 13 => 0xd6606040302e00701bbc0c081683c2e0080000c4407040b41e0072680c0c22040b41e008000185a0f0b8c4320070014c0606040b41e007000000c080605c320061000c0c22040b41e0080c00c10271683c2e00801819d6081683c2e0082180c0c08138b41e0080008006081683c2e1170000c0c080605c620077500c0c081683c2e0080000c44081683c220070000006060405c3a006
  | 8, 0, 14 => 0x18182c271683c2e0080c00c0c281683c2e00801aec0c2d0785c62008100600606040b41e178018185a0f0b8c4003d80c00c0c22040b41e0080000d7606040302e0070000c0c080605c003d701a700c081683c2e00801818102d0785de60080000c0c081683cb600701819e4081683c2e00801818102d0785cd600801acc0c2d0785c62008030204e2d0785c320080000c0c081683cb4007
  | 8, 0, 15 => 0x205a0f0b84432007018205a0f0b8c4220080181810281683c2e0082690c0606040b41e0080181844081683c00508018185a0f0b8c4220081010c0606040b41e0080181844081683ccc0080000c0c080605c220071000ca206040b41e1780181810f81683c2e008019440c22040b41e0080010c06081683c220070000c0c07040b41e0070000c0c161683c2e3d73e00c102d0785c22008
  | 9, 0, 0 => 0x18102d0785c3200701818102d0785c620080010c0606040b41e0073e00c0c081683c2e008000800606040b41e1770000c0c22040b41e0074180c0c081683c2e008018182c081683c2e0080181a66081683c2e00801818102d0785c00508019440c081683c2e00801818102d3383c2e0080c00c0c081683c2e0083200c0c081683c2e0080000c0c081685cb80071000c0c081683c2e008
  | 9, 0, 1 => 0xc102d0785c220070181810271683c2e0080000c0c2d0785c62007000000606040302e00601818102d0785c2200801aec0c081683c2e00801818102d0785c003d80000c0c08168302e00701acc0c081683c2e008
  | 10, 0, 0 => 0xc0c081683c2e007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 76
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
  | 0, 0 => 0xcccc0000003ffff3807ff00000007fff8000001fffffc0000000000000003fffc0000000000003ffff9cc0000000000000000000000000000ffffffffffc0000000000000000000000000001fffe000000000000000000000000000001f9fffffffffe000000000000000000
  | 0, 1 => 0xf007e00f8f0f003f0f300fc3d7fffffffffff8199ffffffe000003fc00000000000000000000ffff01f80000000001e0000001e0000078ff0000000000fffffffffffffff38000000000007fffffffffe0001e3fc0000000003f3300003c0fffffffe003fffc0000001fffe007fff80fc
  | 0, 2 => 0x1c719ce6cccce38ccab8e333f17fffffffff80007fff801fffe03f0007ffff398000000000000000000003ffff9cc000000000000000000001f8000000000fc00003fffc07e000fffffff80007fff801fffe03f0007ffffffc0003ffffff000001ffe03f003e000001f800007e0000fc
  | 0, 3 => 0xffff0000003ffff380000ffffe7300007fff801fffe03f3fffffffffc3ffffffc3fffff0e01fffffffffe6667ffffff800018ffffffffffffffff0000ffc0003f81800ffffe7300007fff801fffe03f3fffffffffc0000000000ffffffffffc0000001ffffffffffffffff00
  | 0, 4 => 0x3fffc000000e38c0007e6671c6001c719fff00000007ffc00000003ffffff00060000000001f9980000007fffff00001fffe000ffff0000ffc0003f81800ffffe7366667fffe55ffff9ffbff800000000000000000ffff00000000000001ffffffffffffffffff
  | 0, 5 => 0xffff0000ffc0003f81ffffffffff80007fffffe000063ffc07e007c03fc03f003f0fc00f9fe1e00fc01f0000007e00001f800fc000000000000000000003fffc0007ff000018cffff80007fe0001fc0fff80000003fffc0003c0fffffffe00000000000001fffe007fff8000
  | 0, 6 => 0x1ffffce6000000000000000000000000000060000000600000183f800000000000003fffc00000001f800000000019999ffff9500000000001f8000000000ffff003f00007e000000000000007fff801fffe03f3ff80007ffffffc0003ff0000fe07ffc00000000001ffffff800000ff
  | 0, 7 => 0x1c719ce6cccce38ccabffff3f1000e38ce73780000007800001e3fc007fff80000000000000000000000000000001fffe0000007fffff00001c718000ffffffff0038e333f0000000000000000000001fffe0003ff80000c67fffc0003ff0000fe06003ffff9cc0001fffe007fff80fc
  | 0, 8 => 0x1ce6ffff0000ffc000338100000000007fff8000780000000000071c673980000000000000000000038fff9ff9999c7ff97f1c667e2001c719ce6fffffffffff8e333f1000fffffff80007fff801fffe03f03c7fff83e3c3c3ffffccfffff5ffffc71cc632000000000000000000
  | 0, 9 => 0x1ffffce6fcccfffffabffffffffff00000007fff80007fe0001fc00007ffff39bffffffffffffffcffc003ffff9cd9999ff19957fc667fe001f801c00ccccfc00c83ffff3ff7ff00000007f800000001fffff0000000000003fffc000000e38cfe000038e339cde0000001e0000060e2
  | 0, 10 => 0x1c7180000000e38c003fffc07e000ffff00000007fff80007e003f3ff80000c67cccc0003d50000f1fe0038e339cdf999c719f571c67fff001c719ce6ffffffffffffffffff800fffffff80007fff801fffe03fffffffffffffffc000000fffffe01ffc0000000000000000000000000
  | 0, 11 => 0xffffffffffcccc0000003ffff380000e38ce7366667ffffffc7199fffff80000003fffc000000ffff0001e1ff03fe0e1e1ff81e19fe078500001fffffffccccfffffff8e333fffff1c7318c8000000000038e66077ff80007ffc000000000000000001fffffffffe00000000007fff80fc
  | 0, 12 => 0xfffffffffff0f003f0f300fc3d7ffff000018c999980001aa00006004007ffff39b3330000000ffffce001e00fc01f1ffffffffff81f87aff001ffffce6fccce38cfab8e33fff800ffffe73666671c6655c7199f880000000003fffc000000e38cce000038e339cd9999c719957fffe7fe
  | 0, 13 => 0x1ffffce6ccccffffcab8e333ff7ffffffffff80000007800001e3ffc07fffff9bff33fffffafffffffe1fc0ffc1fe01fe07fe0781ff83000000001fff00000000ffc0000001800000000078007ffff8000000003ff8e398c640ccc71cc151c73000000000039cdf9980001f500007f03
  | 0, 14 => 0xf000000000ffcc0000003fffff80000ffff00000007fff801fffe03f3ff80000000000000000000000000003ffff9cd818007e18401f862fe001fffe0000000ffff003fffc000000e38ce737ffff1c6655ffffff880071c6739bfffc000000e38cce00003fffffff9999c7199571c667e2
  | 0, 15 => 0xfccc00000038e33f80000e38ce737ffffffffffc719fffc0071c67398000000000000000000003fffc001ffffffffffffff80fc001ffffce6c0000000c00000307f000ffff0007fffffff801ffff9ff3ffffffffffffffffffff0000fe061e00fc01f1818007e18401f862fe
  | 1, 0 => 0x1c719ce6ccccffffcabffff3f1000e38ce737fffffffffe000000000000000003fffc0000000000f000003fffffff9999ffff9ff1c667e2ffffffffffffffffffffc0000000000ffff00078007ffff81ffffe3fc0071c6739bffff8e33ffe38cffc60038e339cc000000000000000000
  | 1, 1 => 0x1ff19ce6ccccff8ccabffff3ff000ffff07f80007fff81ffffe03f0007e0000000003fffc00ffff01f80000fc0000000007e0007fff80fc001fffffff00000000000000000000000000007ffffe007e000000003fffffff39bffffffff2afffffffc00000000000001fffe007fff80fc
  | 1, 2 => 0x1c7f9ce6cccce3fccabffff3ff00000000007ffffffffffc719fc000071c6739bffff8e332ae38cffc40000000001fffe0001e071c67fff0000000000ccccffffcabffff3807ff000000066660000001ffff9c000000000003fffc0003c0e38ccfc40038e339cdffffc719957fffe7e2
  | 1, 3 => 0xffffffffffccccffffcabffff3ff00000000007fff8000001fffffc000000000003ffffffffff0000fe07ffc0003ffffffe0001ffffffff03ffe0000000ffff00000000003f80000ffffe73666671c6655ffff9f880000000003fffc0003ff0000fffe003ffff9cd9999c7199571c667e2
  | 1, 4 => 0xffe0000319000000000000000c00fff00000007fff80007800001fc0fff80000000cccc00000000003000003ffff9cdffffffffffffffffffffe0000000ffff00000000fc3d007ff00000007fff8000001fffffc000000000000000000000000000000003ffff9cdffffffffff80000000
  | 1, 5 => 0xffe00000f8ffff0000f300003f81800000000066660000601ffff9ff8007fff80000000000000ffff01f80000000001e1e1ffffe600000000ffe07fffffffff03ffffc0003f81800e38c00000007fff801fffe0380007ffff39bffffffffffe38ccfc40038e339cdfe01f801f8700064e2
  | 1, 6 => 0xffffffff00000000007fffffffffffff80007fe0001fffc0071c67fff33338e33ffe38ccfc7ffc000000000000000000e399800ffffffe000ffffffff003ffffffe000ffff0000000000000000000000007fffffff33338e332ae38ccffe0038e339cdf999c719957fffffe2
  | 1, 7 => 0x1fffe0000000ffff000000007e000e38ce7366667fffe55ffff9ff80071c6739b33338e332afffffffe0038e339cd9999c7199571c667e2ffe07e00f8ffff03f0f33fffffff800ffffe7366667fffe55c7199f8bff80000003c0000003c00000f1ffffc0000000000000000000000000
  | 1, 8 => 0x1ffffce6cccce38ccab8e333ff7ff00000000199800000038e60000007fff8000000000000000000001ffc0000001fffe00000000007800001c719ce6cfffffffcffffff3f1000e3fce7366667fffe55c7f99ff8007ffffffc0003fffc00000001f80038e339cdf999c719f57fffffff
  | 1, 9 => 0xffe00003190333000005400000007ff000000000000000000000000000071c6739bffffffffffffffcfc5ffc71cc63200000000000e398000001c719ce6cfcfff8fceffe3f3f17ff03f007c0000000000000000003fffffffffc0003fffc00ffff00000038e339cd9999ffff9571c667fe
  | 1, 10 => 0xffffffc000007f800fffffff80007fff87ffffe03f3ff80000003ffffffffff00000001ffc0000001fffe0001ffffffff03001c719ce60000ffff0038e300707ff000018cffff80001abfffffc07ff80000c64000000000000000001ffffffc0000001fffe007fff80fc
  | 1, 11 => 0x1fffe000fcccffff003ffffffe7ff000018cffffffffffe00006004007ffff39b3333ffff2a000000000038003801fffff801f871c667e2001fffe0000000fc00003fffc07e000ffffe7300007fffe54000003f83c01f803e3f3f00fc3ccffffffffffc71cc632000000000000000000
  | 1, 12 => 0xf0ff81ff070000fc0f003f03c0007fffc00f800000000000000000003fffffffffffc03f003f0fc00f9ffffc0000001fffe00000000000000ffe0000000f0000000003ffffc00000fffffffffffffffffe0001fffc007ffff39bc0000003c00000f1fe003ffff9cd9999c7199571c667e2
  | 1, 13 => 0xffffffe000ffff0000003fffff807fffffff807ffffffffe1fffffffc3c00000003f3f0000000fffffe01e03f003e01fffffffffffe007cfff01f801f00ff00fc00fc3ffffe7f80000000007fffffffffffffe0003fffffffffff3338e33eae38cfffe1fc0ffc1fe000000000001ff8300
  | 1, 14 => 0x1fffe00000000000000000007e000ffff000780000007800001e3ffc000000003fffc000000fc00f801ffc0fc3ffffffe07e1ff81f87fff001fffe0000000ffff000000007e7fffffffffff807ffffe1fffff3fc007fff80000003f00000fc0001f9ffc0000001e00000000000007800
  | 1, 15 => 0xffffffffffffffffffffff003e7f87f03f007ff87f81f879e07e1effc3c7fff83e3c3c00fc3cc03f0f5fffffffffffffffff801f87fffffff001ffffce6cc00fc00c83f00327f7fffffffffffff8000781ffffffffff81f803e3c3c00fc3cc03f0f5fe003fffc00000000000007fff8000
  | 2, 0 => 0xf0ffc0f0cff03c280780fffff800000000000000000003ff80007fffffffffffff0000fe07ffc0003ffe1ffe00001f80000700ffffffffffffffffff003ffffffe780ff8cff37ffffffffffff19ffffff81f803e3fffffffffffffffffe003ffffffe000000000000000000
  | 2, 1 => 0x1fffe000ffffffffffc000000007803f007c7fff81f87fe07e1ffffff80007ffffffc0003ff0000fffe003fffc0000001fffe007e0000fcffff801f00fffffc00fc3fffffffffffffffff80000000001fffe1c00007ffff39b33338ff32ae3fccffc003ffffffe0000000000000000ff
  | 2, 2 => 0xffff0000003fffff80000fc0ff8380007e0786600000003ffffffffffc003ffffc0fffff1fe003ffffffe0001fffe1f80000000ffffffffffffffffffffc0003c7f87803f007c0000000000000000003c07e07fc1ffc03f03ff3fc00f9ffffffffc001ffffffffe07fffffff
  | 2, 3 => 0xfffffffffffffffffffff8e333f17fffffffffffffffffffffffffc003c7ffff3fbf3f3ffffeefffffffe0000000001e0000000007ffff800f0ff81ff07ff00fc00fc3f03fefff80fffff807fffffffffffffff3fc007fc7ff9f3333fe3f3be38ccfc41e00fc01f1e1fe07ffe781fffbff
  | 2, 4 => 0x1fffe0000000ffff00000000007fffffffffffffffffffffffe03f0007fff8003fffffffffffffff1fe000000000000000000007fffffffffffffe0000000000000000000007fffffffff80000000001fffe0003ff80000003ffffffffffffffffffe000000001fe000000007ffffc00
  | 2, 5 => 0xf0000000f03ffffc7ffffffff0007fffffffffffffffff3fff1c6739bffffffffffffffffc400000000001ffffffe1fffff8700f0e0001f070f0f00000cc00002807ff00000007f800000001f801f003ff80007ffc00000000000000fe060000000001fffe0000007fff8000
  | 2, 6 => 0xf0ff81ff0700000000003f03c2807fffffffffffff81f8799ffffffffffffff83e3ffffffffccfffffffe003fffc000000007e00001f800fcf01fffff00ff00fffffc3ffffe7ff80fffff807f807e007e1f801f3fffffe007ffffffff003fffc00fffffff8e339cdffffc719f57fffffff
  | 2, 7 => 0x1ffff003e01fe01f801f87e007cff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x556924a842dddd4925003ffff7927ff49254217fffa492801fffffc922249254a57ffffffffff49250090aafffff9cd1111249515492547928892495295ffffffffffd24940242ab49254216eeea492801ffffbc9088124814a3c0009243c02490f1ffffffffffff555524955fc9255793
  | 0, 1 => 0x2f04fe05f8f0f027f0f309fc3d7fc44b6dabde81115b6d7fe0000036d1136da80015555b6d540ffff51f84409240a51e0004921e0124878ffddfb6dfad7fffffffffffffff7b6554b6dabdeffffffffffedb6be3fdddb6dab5abf775b6d7c0fffffffe88bfffc000aaabfffea07fffa8fc
  | 0, 2 => 0x113c719ce6cccce38ccab8e333f17fffffffffffffffffffffffffffdddfffff7baa222492aaa924aaf27ffffffffff555524955fc9255793445fb6a0005555fdb5503fffd47e2abfffffffeeeefffffffffffbffc005b6d5ef40002db6bff000001b7e43f243e51fe01f921f87e487cff
  | 0, 3 => 0xdde924a842ffff4925003ffff7926effffff7bfffffffffffffffbffb77edb7eb5c3fff6dbc3fdb6f0e01552db6af7a44456db5ff800010dbffffffffffaaaa924aafe492abc9bbbffffef77eeefffffd5fffffffdddb6dab5a80000000000b6daff6ffff6dbf5afffffffffffffffff6c
  | 0, 4 => 0x444924a00055554925003fffd412199e79c4217e6673ce281cf39fff1112492def555552496bfffff504eeed2495085fbba924a007fffff24445fffe0000000924a00249280482abffffe736eeeffffed5ffffbffbffa492a10bfffd249400fffffe480000000000aaaadb6aa036daa86c
  | 0, 5 => 0x110b6dabde80005b6d7fe0000436fc87e487ca3fc03f243f0fc90f9fe5e09fc0bf1e1e04fe1e613f87affdde924a842ffff4925003ffff79244400001088111000002a00000003ffb6dab5abfffdb6d7c0fffffffe88b6dbc000aaabfffea07fffa86c
  | 0, 6 => 0xddfffffef7aaaa924aafe492a3c91102490294780012487804921e3fc005b6d00015557fffd406db551f9112492a52bffffffffffa4928048401fdb40005555ffff503f6d547e00000000002aaab6daa80db6aa1b2ee80007ffeaaa80002bf0000ae07ffd249508555544920a049255748
  | 0, 7 => 0x557d75bce6ddddebadcabffff7f35ddf7deffffd555b6d7ff4d31fffd117fff80000002492800924a0121ffd2495085fffe924a007fffff2499be79c842ffffffff503aeb73f43bb49254217eeea492801fffffc908800000420000000000000002003ffffffffffffffffffffffffffff
  | 0, 8 => 0x99a0001ef7aaaa0000afc0002381444924a94affffffffffe924a0122eefbef7ffeaaaa492abf8208af262278f3b9ef9999c79d97f1c667e299be79def7fffffffffffaeb73f5222ffffbdeaaaaffffffffffea3fdbd7fff97e3d7d7ffffccfffff5ff998618c422044420840a88210000
  | 0, 9 => 0x777ffffdeefdddfffffabfffffffddd0000d6bd555000057e00015c0377fffffbdfffffffffffffffdffcaafffff9cdbb99ffbdb57fef6ffe557fb6bc62ddddfdb5d83ffff7ff7ff49254217fffa492801fffffc92eea082210bfffd249400efbdfe49337cf3bdeff5556db5ffd14467ea
  | 0, 10 => 0x445df7a0005555efbd503fffd47e222ffff0002aaaffffa81fffea3f2aa12481ce7c8889243d52490f1fe6679e73bddf999cf39f573ce7fff113c719ce6ddddefbddabbef77f7222ffff2942aaaffffa81fffea3ffffffffffffffff6dbebfffffff6fffd2495085555400000049255700
  | 0, 11 => 0xffffffffffffffdb6fafffffffdb889e38ce73666673ce6d5c7199fabffa492a10bfffd249400fffffe49a1f603f40e1e1fb01e19ec078500113efbdfffccccf7defff8e333fdb320c310840000000000028a46056ee80007ffeaaa80002bf0000ae06eedb6d5ad400000000005b6d7fb7
  | 0, 12 => 0xfffffffffffafab7faffedfebfffd54000018c9111000012a0000400555fffff39b77776dbe2affffdf6d5f2dfeaffbffffffffffb7fafaff777ffffdeefcccf7defabdf7bfffaabffffe73666679e7655e79d9fca66a082210bfffd249400ebadce40aafbef79cdbbbbdf7bb57fffeffe
  | 0, 13 => 0x113efbdce6ccccf7dedab8e333fd7ffffffffffd555b6d7ff6db5ffffddffffffbbff77fffffafffffffe1bc0dbc1ae01fe06de0781b7830000000017bd00000000afc0000001c44924a94affffffffffe924a0123330c3188440ccc618c15186300006640003bdd511000015500005703
  | 0, 14 => 0xf76924a842ffdd4925003fffff92776ffffbdefffffffffffffffe3ffffedb7eb5eaaaa492abf924aae00aafffff9cdb1b16ff5b55bfd6ffe445fffe0005555ffff503fffd47e089e38ce736eeef5d6e55df7bbf9a66f9e77bdfffff6dbebfebadcf44227df7bfff9999e79ddff1c667f3
  | 0, 15 => 0x3328208842fccc41040039e73f925ddf7deffffffffffffffdf7bfffcccf3ce77baa2220822aa8208af2799bfffe52bffffffffffffffa8fc557ffffce6d888b6dadaadb6b7ff6efffff4217fffffffa81ffffbff2eec9257ffeaaaa492abf0000ae065e09fc0bf1e1e04fe1e613f87aff
  | 1, 0 => 0x557f7dfce6ddddffffdabffff7f75ddf7deffffffffffffff965b5f6eaa00000003fffd2494006db5f048227cf3bdef9999e79d9ff1c667e2fffffffffffffffffffff6dbebedb32ffff2947aaafffff81ffffe3fc44f1c6739b33338e332ae38ccfc5337cf3bdef555524955fc1044782
  | 1, 1 => 0x557ff7bce6ddddffbddabffff7ff222ffff04aaaaaffffa9ffffea3f1117fff80015557fffd40ffff51f8889bfd4000aaaadfeaa07fffa8fc113efbdfff8888924aafe08223c9c44924a94affffffffffe924a0123fffffff39bffffffff6afffffffc88bfffc000aaabfffea07fffa8fc
  | 1, 2 => 0x557dffbce6ddddeffddabffff7ff5ddd34ed6bfffffffffffdf7bfdb2eef1c6739bffffaeb72aefbdffcd7759651ad5fffedb6be077deffff557b6df8c6ddddffffdabffff7b67ff49254217fffa492801fffffc9266b0c2318bfffdb6d7c0ebadcfd5bbfaeb79cdffffd75b957fffefe6
  | 1, 3 => 0xffffffffffffffffffffffffffff88941044216eeea492801df7bbc922249254a57ffffffffff49250091ffd2497ffffffe924b5fffffff27bba0000842aaaa00000000002b802abffffe736eeefdf7e55ffffbfd888124814a3c0009243c02490f1feeefffffbddd999e79dd579e777f3
  | 1, 4 => 0x2200000108000000000000000800ddd00006b55555000050000015c0eaa00000000888800000000002001ffffffffffffffffffffffffffffffe924a842ffff4925003fffff927fffffffffffffedb7d7ffffffedeaa5b6d5ef6aaaa492abf0000a127bbfffffdefffffffffffedb7c7da
  | 1, 5 => 0xbba0000dfaaaaa0000a300002b81aab6db56316eeeb6dae81ffffbff9117fff80015557fffd40ffff51f9112492a52bffffffffffa4928048bba0495fffaaaa024aafc0002b81a22fbef0002aaaffffa81fffea3b377fffffbdffffffffffffbefcff5337cf3bdefff55fdb5fff54467ea
  | 1, 6 => 0x8892495295ffffffffffd24940245dd2490fffd555000057e00015e4c44f1c67fff33338e33bfe38ccfc6cc8208400000000000000a291804ffffffe842ffffffff503ffffffe332ffff294500049255012495424c44f3ce77bb33338e332ae38ccfe6eefaeb79cdfbbbd75b957fffffe6
  | 1, 7 => 0x445fffe0005555ffff503fffd47e089e38ce736eeef7deed5df7bbfb844f1c6739b33338e332ae79cdfcd777df7bfffdddde79ddff1c677f3ffedfeadfaffff6ff5f33fffffffaabffffe736eeeffffed5f7df9febffb6dab5abeaa89243c0b6daffffffffffffff555524955fc9255793
  | 1, 8 => 0x557ffffce6dcccf7dedabdf7b7ff66608210000199841080030c60003337fffca56aaaa492abf924a0121ffd2495085fffe924a007fffff24113c719ce6cdddebadcabaeb73f10a9f7fee736eeeffffed5dffbbff8005b6d5ef40002db6bff000001b6eefbef7bddfbbbdf7bf57fffffff
  | 1, 9 => 0x88800002110222000005400000007ff6db56b55555000050124955e4f77fdf7fbdfffffffffffffffdfdc8882084000000000000008210000113c719ce6cdcdeb8dcabae373f17fffffffffd555492557f24955e4f77edb7eb5c3fff6dbc3fdb6f0e00227df7b9cdbbbbffffb577deeffe
  | 1, 10 => 0x24905000000024222ffff94aaaaaffffafffffea3f3ffedb7eb5fffffffffffdb6fae91ffd2495085fffe924a007fffff2499be79def7fffffffffffaeb73f57ff49255adffffa49292bfffffc96aa00000c64888800009500002003ffffffd085fffffffea07ffffffc
  | 1, 11 => 0x777fffe842fdddffff503ffffffe554924a9ceffffffffffe924a412555fffff39b7777ffff6adb6f8fb5337c613cc5fffffb6bf875d6e7ea445fffe0005555ffff503fffd47e000b6daa5200005b6d6d400000369fdb7fab7ebf7f5bfd7ccfffffffecc830c4210000000000008211011
  | 1, 12 => 0xd0fb01fa070f0fd80f0cf603c2807fffdb5fb55555480056124955e4ffffffffffffeabfb6bfffedaffffffd2495085fffe924a006db7d700ffe924a842ffff4925003fffff92000b6dabde80005b6d7fe0000036dddfffff7bbe222db6beab6daffffbbfffffdefdddde79ddff9e767f2
  | 1, 13 => 0xffffffe842ffffdb6f003fffffda7fffffffb57ffffffffe1fffffffdfda492a10bf7f5249400fffffe49f53fb6bf7bfffffffffffedafcfff65fb6bf28ff55fdb5fc3ffffe7fe66db6f94affffffffffffffea1b3fffffffffffbbbdf7bfff7defffe0ac0494084000000000001250300
  | 1, 14 => 0x445fffe0005000b6da502db6947e332ffff29478005b6d7816db5e3ffea24002003fffd249400fdb5f8497f49fc3ffff5f44fe1ff93f87fff0016db40000000b6da500000006c7fffffffffffffffffffffffffffd117fff80015403fb6940feda51f9ffd2495085f5540000005b6d7f24
  | 1, 15 => 0xffffffffffffffffffffffffffff97d27f02fff87d13f879e4fe1effdbd7fff97e3c3c2dfebccb7faf5ffffffffffffffffffffffffffffff557ffffce6dd88fedadabfb6b7ff7ffffffffffffffffffffffffffffffb7fab7ebebe89fc3ccb7fafffe88bfffc000aaabb6de007fffa8b4
  | 2, 0 => 0x505480500120140007b2fffff94550049255612495524eeec9257fffffffffffff4925ae9733400035ae155400001f80000700fffffffffffffffffffffffffffffddffdeffffffffffffffff7bfffffffffffffffffffffffffffffffe002db6af7a000124955f80000093
  | 2, 1 => 0xccdffff295fffffffffff6dbc06c17827f02fc787813f87984fe1ebfeee92487fffeaa89243ff2490fffe88bfffc000aaabfffea07fffa8fcffffb6bf6afffffdb5fc3fffffffaab49254210000000000124941c0155fffff39b7373dffb6af7fedffc0009240a50000000000000000093
  | 2, 2 => 0x55554925001b6d5412000900a9028000480506600000003fffffffffffffffffffffffffffe002492a52a000124941f80000000ffffffffffffffffffffffffffffd7cb7fabfed555492557e04814a4fc87e4d7cb7fc03f26bf3fc90f9ffffffffdad5ffffffffe07fffffff
  | 2, 3 => 0xfffffffffffffffffffffefbfbfdffffffffffffffffffffffffffffdfdfffff7fbf7f7ffffeefffffffecc92494001eaaa924a007ffff824f27f92bf2aff00fc90fc3f26beffff6fffffdeffffffffffffffff3fc44f9c77b9f3333ce3b3be38ccfc45e09fc0bf1e1ea4febe613fafaff
  | 2, 4 => 0x445fffe0005555ffff5036dbc06c7ffffffffffffffffffffffffffffbb7fffdef7fffffffffffffff1fe0000000000000000000012482824ffffffe842aaaa924a002492abc87fffffffffffffedb7d7ffffffedfffffffffffffffffffffffffffffec92495001feaa924a007ffffc24
  | 2, 5 => 0x664db6a528f5556db5f03ffffc7ffffffffd6bffffffffffffffffff3fffdf7fbdfffffffffffffffffdc00000000000aaa924a002492800090a0001a070a0a00000cc00002807ff49254217fd52400001fdb5fc90cc800035a800000000000000ae079992494001fffe924a007fffa824
  | 2, 6 => 0x506900a8020000000000240282807ffffffffffffffffffffffffffffffffffb7ebffffffffccfffffffe88bfffc000a0a16ff4a05bfd28fcf65fffff28ff55fffffc3ffffe7ffb2fffff947f807f6d7e1fdb5f3ffeefe487ffffeabf243fffc90fffffffbef7bddffffdf7bf57fffffff
  | 2, 7 => 0x1ffff6d7ed5ff55f921f87f6d7fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 313 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 313 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 313 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 313 then wireAt i else 0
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
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 1000003 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 56
  | 6 => 497
  | 7 => 926
  | 8 => 497
  | 9 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x974066c50849cb27
  | 5, 0 => 0xf935b1bee1563455dffaf540df82b967dbbc240fd8a1a50acd7ae9b1c3a1edb0c153db1fc0efecb5bb1de217ae1406e1ad187532a7cd0956a5990c169fb7fb779dfe33af96f033aa9265dc19901fb4b89005b6a78fd099888fa778df8967569a87a782008208243c81453a427a7ca57c77dc7c8f72c68f156d635dd06c343376653a464863c19f6961c7b5a55d5f61d85b98d647590393b650d129634bbb753b4b8a6a3f4a993a4d3db835cf37907f953183c7e72fc632bb2470edb719d49f84152343dd148933a813cc347b126c2cf00cf73b5d0a43156809cad98f072305df
  | 6, 0 => 0x1b7ce5c71b28b93d1b15b4411a934d071a627c2319e3cba7198ba557196d6c56189cb013164f99e91632221315db651b151710471514b32d1462afa913d6052513c5bbb71397d907134b27d3132ea0fb12b419ae127eda3711f3f117119766d0107a4b48103378c80ee816af0ec05fde0e7f0a9e0e6ced370e5a26260dfd7b4c0dd54a6b0db4707b0d55fade0bd7aaa60b97ae7e0b913fd00aec27f30a58b62e09a455900950a11307f0f9ad07c0801e07bc9fec074dc5a00707200b06ed13bb05a38fef04cae12804c922cc04c2424b03c5fe8503becf1e03ba3f5c03a5405302f7fe2302d1b14f022fd770022f0901020ad2230147a54300e15b1b008ce53c
  | 6, 1 => 0x396d5c20391fee4a389ffc273879b413381d6a9337f99ea1376f4068372aa71236e1ebac36cb5ebc361273f6354f9b8634dc3b2c34d3f2ce347d24703419513233239912327916c032128da731bc212230de2c133084c4e02ded17032cfc4ceb2ce0b4f82c0c2bf22a83cd6e2a3c1d902a2bb7f629928a55298d3e65292e15982906837128f9e4512884e1d428509cee282145e6275b621e26e1efba26341abd25fac86a25dbe6d8259aa605254d3c5524f9f97f24ba5369246caa7824652c4924369a45238ffdb223881d2f220eee0721e508b421902ff220ba08141fefef701fdbf6ec1f01414d1edd4cd11ecf789e1e4cb1631e38eae01db9e58d1d15b0d6
  | 6, 2 => 0x5d27c0275d1d494b5ce2850a5ab51cd25aa120465a8586d45a1c2e8359bc320c58c8c571580bddb5575c932857579de5567aa9c853b4a3ce5337421c529939ff528c1267524eb40f50d24a9f4fc70a954f6ee9bf4f4e39ef4e5192404d4eca194c840a944c4951da4c1f53354c105ebf4abf667c4a46105049ef1b9449c44a9a48bb05fa489e534848715d7b485c1ced483bcf404809108a473443db4691dd1e4617d01a4539f3094520b95843efc8ca432f78e842dbc4ac42d9cd9742a4b07841a0ddf040b9dcd5409f08024004d9de3f841d8c3f45f9573ec2a1673eaacfd13e15a46a3d5e2ae93cf7a1d03c662f073c3b6d8a3b0b35613a409b3e3a3ba52f
  | 6, 3 => 0x7e4955407e3911737e0628ec7c96d4377c09683b7bda64b27bae3bc37b995e5a7afc842e7a00d02e7906d302780235c576356e4b754617b1753d62ab74d1d533749d7fd1744c739873e14cc373c403a573b3be4a731c1eab720b7b827109e2e870be1f547050d83870370ad46fd178806fcefa306fa422376f47afca6efa05e06e24c6816d6921e86caf65846c9104a16aa1cf2d69c3bf94696892c3685dc492682edf346797357a6599fad1650805996407688363f5067e63b6d1d5636377cb635307e56303f6476224134d621664c8616f3273614b9a1a613a7e9d60f648b560e81dd1609bc6106087bf0c5fec8c225f49f2155f4342ca5ecc0e0e5ddd5fa2
  | 6, 4 => 0x9903ce059865b370985982269786134a96c7c72e95510b0d94e9ef5594a648fa943e82e2942a4b45929b9b6b9258c76c9256d0579226624f91cc1ce891c31f8491ad761391413f96911de0b0910d5f2290fe86aa909393469035557e902a04da9028beb98fdf32a88fd099888f9c88968f5df40b8f459b828e903aff8dfb5d368d9b280d8d937c288d27f0d38d13e9cf8cb904a68bdc1ab68a8838218a3b223289845e8b8970b04b8910847d883dbc5d879a6d5386ddd3ae84e2cfdb84a933df849f90f3847335ce83fa2730838a19ca8296867e826941e2822cd2cd822635668109c3b380a76825804f00a17f902f4c7f8edd867f5ca71f7f467e747e721863
  | 6, 5 => 0xbcc30a58bca0e794bc9dcbd0bc60ab94bc0e0761bb6600d8ba9fde44ba642d40ba2752d0b9f71ccfb9e34008b900a171b8cc1164b7028b2fb61cd80db570a755b560e27eb4f3b13cb4d05849b482fefdb405be26b3826697b37ccefeb333d495b20719fbb1215b7bb1197e31b0cc40e3afdb5173af89bb8caf7ae75aaf682ad7af1d5cd3af19a782af074a6fac7207deabf67e87aad15a0ca9499c8ea9483f66a8f02779a8213f0da7a97ef1a79a38eda73fdb28a53de23da53d8515a4a3b7b1a455dafba44cc55ba448f056a2e98f50a2d3e321a2a53efaa1de29e0a1032702a072f01c9fa8496e9f60b4c59d57add19d08e4c09b99109699c3131099bb4396
  | 6, 6 => 0xe1491fa8e1435a57e0f81660e0368655e0109606dd785ff6dca4f393dc90ec8fdc86992bdc76deffdc1fbb9dda3e0908da2d89b3da1ab6a1d89e0157d85f0809d82501d3d7b249cfd780e8a4d77e2cedd72e1499d7274ad4d609a143d5533474d2df917cd209e8efd1d37d0bd1bf8108d00e511acec98d51ce7b443ccde866f2cd6a2d6acd62709fccf27ad1cca8b674cc8c8d8bcb866afbcb576772cb4b472aca156af8c9f74afac97bea46c957d518c8779d22c75d4a98c6afba92c6a04b6bc5c9d274c4e5ace9c40b3338c3ab349bc37541a4c244dbadc234bc8bc2212a48c1ce3372c0de3566c0231172bf0420e8be7eb8a0be40c513bda1e15fbd82cb7b
  | 6, 7 => 0xfe8f8c2bfe5e812ffdf7a2abfdd2d24cfdc9567ffd6d513dfc03ed6bfbfc40affacbbe52f9e019b4f7e07fb5f705b1b1f6443b27f600112cf5ce8b23f42ddd51f425e761f359af20f2cbf5eaf2944922f2422004f21a12e4f1f88ae9f18ab750f10f8ce4f09d73c1f08c4cbfefc8f697ef254c2eee98a1aaee2305e4ee0dc458edf354c3eb550911e973c2dfe8fa3e5ae8dc4e0fe85d544ae8221557e70b2a80e6fc5150e6880050e6562789e466f215e35bc0a1e29a49abe1b1d804e1af9fa7e152dc29
  | 7, 0 => 0xfb69bfa0f162b430f033f620f02243f0ef611cc0ebc99cd0e54e3020e4eeb900e158e210dbd16440d7df7990d6dc4570d599dc40d5909b10d04db630cd993a80c9048fc0c7dde010c3a04c10c2375120bdccf7d0bcac9980b3b29c50afbd8690adbde0a0a9c93e20a793f610a62ab610a30aa1809e55db2099ed23e099799590927f3810849dec507b124c3071a2ce306f0925b06d70825068a09420688babe06826b150677762505dd39e605c11257057bcf6d056f48040522caff04b31ed004526f9b0448d5c1043461480426c71d03e9406b039794dc02f5b340029e16610246814a024300af01e1ba8a0195937601835d88004ffb9f003acb790022e109
  | 7, 1 => 0x1dd249691db92c141d7eff041d75e61d1d46b45b1d460b6b1d33f5791caaaa001c97d6841c15b67e1c1589381b0a404a1adfe8f81abd67381a82fa8c1a6b4c6a1a696aa7197999ff1915eb2818a4c7c7189e2ee9181a379d18001ea817dc1c8916db7f7316d829c5168ae8c5166572a016271ed516240f771611a0b6159bfdc415305cda14ea7bb814e0da38146a7c1714434963141fb10a1419a79a13ba575813a6dd79136fdd0013297e29130f648412ed93d412aec0c512a1a1b51281cdb6127be2811265c3e41248742711cd6d18118d7d02113053e610eb18c910b17692108f1c1a1073f56f104bdd320ffbd7170fe997a60fda9a230fc4a0730fc1d765
  | 7, 2 => 0x2d578cd62d3552852d1735ef2d03e7782cd4e71e2c6fcd2b2b9a8b902b54063b2b38122f2ad64cb52aceddb12ac68f342ab932e82a2066f42a0d1381299002db2976e96129393d1428f0df8128ad9bc3288dd2eb288a566828660554281a2ea12811799b2807713227d1ae4527cfb289277196c1273b117826b563b326b2373c266d42fb25f0359b25d4852425d3415825b99624258d5f1a25766b7a24df927224bb70b92473ad6c2420e3c12411ffaf23e2a3b0239236442324ef2822f948e222a311202223bc60221bc6ba21cf419621ce1cd021a06618219683de20a4507320a1c3632093a4e4208092b21fcd2b3c1f651b911f322d051f19c5201e8e5d9d
  | 7, 3 => 0x3d2882b23d1b46dd3cd807f53c8b43fb3c44c73b3c158d403be49b6d3bd9b6213aa1b8e43a77b5fb3a494eff39b1ea9e38d53f8737c7548837a2cac637a129d9377d4acf3773a7e33730ec5a36b7d024369c0db73678938f36718875360b03fb35f1c01c358b3703357fbbab3524711534d6029834962eba343d4f8633dddaa3337b7f1532e77d6232bc052f3262f4763230be0f31e1595831bb417c31b6646a319bd5f3319ab3c331462f533142256b311d6c3030dcfc7e30da3fdc30d9bef030af5e1330767365304ec623303723a72fd98af02f9baa662f5bc6922f2487f92edd7f2b2ed8ef742e860de32e6de54d2e18623d2dcf93c32d72e2442d5c703e
  | 7, 4 => 0x4a62c2744a5a2a3a498a070b4972061748e521c648ab861b4868e9ca4851158d48321158482e1006482521fd47e1757c47aad2c247a81bf647966b0d477a5fea4738feb746d3e75946b6497646781b29460910b74599ce3e45809c34456fb25b452cde5c44fa793f44e6209d44a033d844973674443f96fd44245901441556864409b9a343f1f7a043e1cb8943e1761243c3140e43a4fcfb4367aa36432be0c5430face442fe1bca42fcd5a942b3499842a4b0784286e61242456ade42320afb420dc9dc41c9244c415319f940cf7426406793184046821b3ffc07c33fdffe533f0a329c3eef28183eb031a63e9ceb933e9116663e35e1c33dbe02ee3d5c4f11
  | 7, 5 => 0x58940552585786535824e0dd58184bbd57de6a1d57c6e1855791e2dc5777cea1577448b05720dc4b56993e44566d951b564eb84856070c0255f478e555c567d755a7fa1154d3a57d54cd922254770704545fa040544d4c38543b1b7e53d73df253d26a3153c73c3b53c5d88153c47032538d78095347070c532741b25327169e5308f85552ae257c527c605e5272b600522625f6521a1fcc51449c3b50e60e3150d7ef0b509e2a72508ee08e502bc4c1500478884fe663394fd615864fbb742b4f4de7214e78d7e54e6d27864e6097be4e512d4c4e23e99a4dc382314cfec69b4cfa8e854c972a004bd96dd64bd7e4f54b69fbff4b2d99164ab06d274a9c32b9
  | 7, 6 => 0x69d6a21f69ab241d699ca8fb697352c86961bc7c68f0eefd68add1606834f96e6832e56a6821ca8767c7c82c66efdb82669f674f6665cff066567d87662814ed6621498c6607eb856600138165faca7c65e9e6a065aa7423645df104642ef58963f767eb63ed952163bd171d6343fae762af6863626a9694625dd27c623bccc661edbe7261ea944261e8cc6d61db615f61b97ea161b09bd86176476c61514f5461207abb60414c0f5f8acc445f461ece5f0a44045ebe8ead5e465ed65da1f2245d8062f95d6c7f955d4da9835d40929b5d1e316b5c6e4fd55c47964f5c1db37e5c1c56565bf5339f5bb5f70a5ba2f97c5b3c70635a7d95e15a6e4fdd5a13f218
  | 7, 7 => 0x7ccb61ea7cbf509d7c9c52ea7c6240497c2bec087bdcd5d27b567dcb7b0b1dbd7a85b0d679bce49d79b6e7707971a78278e525f8789de964786c09c277b9c3d9778473f2773c97ea76eeed3775f2275975cb591775be473575a0041f75714c897531c3067518f29d7508d37b74f5413874a4a9a27410acdd73b24c56739790a7736cf984735806d573219a49731c181e72f7286272a2fbe872275e3071d837d871b7310771603a847126c46a7114dc037086dc1a7056e26b6f9721486f71e2c06f6716306f34c2846f1cbb056ef27ee26ee21e516e554f0f6e2285416d70cf326d6f51c86d3844306ce6df076cb756f86b040d926abe9ef36a3a69f869e471de
  | 7, 8 => 0x8c550ab58c20145e8b740f5c8b331ef98b0d86438afaf3268af918c38acfbab48a8660bf8a6d406c8a54ff948a3928a08a1ebba489fb61c489c00c6a89b87f4d8975406588fa7a9888ddb8338888cdb288815e628858c32488274b64876edd0187445748873ef154870766a18694dc7a86862a6285ee8b3585c6024085bd644385a879cc858c65f3850fcaf684d04d8a84bfebbf84a4768084648cf8843782a583e7462d83d2d7e783a38011830ec0e582d8e5ee820f01ad81b803b181ac5d6b819da441815c7e448159bce5814f5b2c808833d9803e445a803c990d8036878f80327da77f60a47b7e5a81eb7deae80d7dc08ed27daaf8de7d6f640b7d348a47
  | 7, 9 => 0x9f14d9f29ed6bb759e2920019e08062b9d45e36b9d3b62e29d276f679d1306dd9c47d9cf9bb2e7929bb064ff9ba075279b45bb099b316b3a9b0e65c69b08d4bd9b0425989af62c479a628de89a1e6ef299d6b05a99d0684099a552bc9939d1f797136dcd966a1cc49658b6879645942c962fd79195ff7d8b95c43f959557b57d94bf102d948d1b5a9485eef49483b6979433a37d941d36989417714794130c5693cc2d50930a9d4592e4acf692de5b0092be44de92b283bf92b0942492653eca914fdc2e914be82c912fc65d90a15b3a904c76e68fc384db8f790a838f4af5ef8ea78e558da981408d57879e8d411deb8cf0a4b88ceecd918ccd5bc68c98499d
  | 7, 10 => 0xb33a19ddb2e8fccab2e6e4bbb2c0fda7b276a19db232ce0ab21890b6b0cc2df9b0cbb99bb0a6e93cb09d6d6fb0069cadafffb2bbafb1593faf83877aaf766393af3324abaed8045baed0579fae530961ae38882eaddb47ddac7207deac5cd7d1ac0ef6a9abd6004fab6c4f5faafac7beaa5eb48faa22713ea9e33225a9867d0fa9185217a8cca52ba8af4aaba8635f09a848c192a7e0c9f4a75a4858a65ae4e8a62dc610a5686012a4ee29d4a4cca1d9a45ece40a4366437a3e3a3d4a39632c3a38d8013a38376dda382ce38a3718ab1a31cedc4a2a84284a200108ea1f9631ea1cc941aa16cb89aa122a5faa0e1db48a02e36639fe3905f9fc314519f40e439
  | 7, 11 => 0xc552f127c4c9ff1cc4c80807c4a1b2ebc42896b5c3d9d05ac38f1860c3010519c2f499afc287e8e3c2506a58c248ac4ec1bc2d9fc19ec3dec19476cec15b8df5c153218ec12e3d16c12a75c6c0d1923cc0a9615bc088876bbf4931bcbf09814dbee92960bed00d3bbddc06f1bdd251cfbcf96fd1bce032fabc4ad189bc2ed5aebbeafd46bba89d0cbaf50576baf2877fba9a65efba90b6dcba0ba503ba092a3fb9f187c3b926eda0b9141b11b88d0137b877a6dfb87006b2b811fe8cb7fba859b79ef818b692e60eb66b5ee0b5de5248b5cc1513b5a5c83fb5294f51b503ee60b4dee913b4b0331bb4a345aab41bbc33b3dcf008b3b5720bb3abf849b360fc2c
  | 7, 12 => 0xd9ebe216d9eb4b62d9ac0ecdd94585b4d92bddf6d8e90294d8cd9503d8b2c1c0d8777d58d7fe6122d7ce106fd7394339d6fe2aadd693a7e6d65c341fd61af8a0d61a8bb0d602e184d5c03b83d5471f4dd5331849d4e304f7d4217940d4146066d3745eb2d21abc17d203127ed1d5583dd1a38f8ed147803cd120c853d10d01d0d0c44a96d08dfc7dd0883b85d04ed22ecfe9c7c6cf8cabe2ced01159cece06cece714f3dce50fcb7cdf80a09cdf3492ccd6763f7cd369313cc344ac0cc2a31a9cbdf4309cbb4391ec9f74afac984a57dc9291754c923b0d9c8c031b3c898fb48c7eb2737c7e8ca1dc736c699c70bc02bc6b99aaac6aa1c15c699d2a7c61f3ec3
  | 7, 13 => 0xf30533caf2d8f0cef196b857f101bad2f0e9bb5aefbfd686ef5f09a2ef344208ef1a62aeef1413a6eebc100eee7f3f11ee5c34f6ee313c75eddf4c51edc4e8feed14b22eec90099dec2c59faebf4053aeafb2b76e9b6029ce997b4a0e831fd2ae823b276e80ec6d8e7c777e8e7a809bee757d43fe667d941e57c804be5759cb2e52547e6e5192bfae4903812e43c12ede3fc604be15c489de0c44111e0c12df3e06c12bddf2711e1ded40d36de517e8cde468380dd95d224dd57e45edd103480dd091dcfdc615555dc582466dc53dc5fdc022c88dbda9a61dbbdb402db24b3dedaf55cd6da777da0da6a5d9fda646798da31c41dda2f790eda04e16cd9fdde7f
  | 7, 14 => 0xffb4e11bff97a8b4ff1d68cafeb5c926fea6e6dafe699968fdf7a2abfdc89f22fdb58aeefd1a2740fcc33284fb9a4f04fb7b466ffb3033ddfb03ecfdfadd277afad5c09efac0b714fa22ef69fa085acbf965f40ef8c6da7ff78759aff6fb1869f6c3dfbaf6276331f5afdb9cf474f4e0f38df3c5f330aca7
  | 8, 0 => 0x16ad4a9d161811d7161294371484b2c813de6fe0137c5e25131562ff1196a12e1192a59d111a75c610fdd09910760914105479e9104096851014a98b0fcb86ea0fb9340c0f5de4e50f382b650f1bad3f0ec94a8f0e8a0dfa0e77106c0e107e540d675e970bbce9a50bb2919b0b6201960af8f7cd0aec62ad0ae8b5080a9af8750a6fdf3f0a6f98d20a29ee6509e8e81b096d9bfe08c88fd50898d1d5086695d807a7bc6d074b1df40721632806a68121069b532b0699ef71069887220692b0f0067451a105dd0f45056b7ee3045e5ecb03ba252103ac05fb0347f75502da057302aa2c7601530c86014ceed50134aeae0125443c00f8008a0097992100129f28
  | 8, 1 => 0x2f3657392eb0ecc22eace2da2e2a94bb2db176aa2da8b60e2d59c7c62c45e6092a9326082a588ae22a10aeda2a0f982b29caa603297809672900159f289f700728314ca327b38b422778c0922719a316262c1dc5261bb10c25f8905a25f5b13925d77e3f257712d82553ee6a25158e6225043cff24fb752024d0685024ab29c923fadb5a235af30a2213e6242204df7821a341bb21814d44212965ff2044e622204368b81f01414d1eb9832b1d92b5e31d6c1fb11cdb15f51c9cea741c7f3b0d1c4769b81c35d36c1a230b441a18c27b198c172919737e3f18fc2bdd18f5607c18e8732c18d42a7118cee16c18bdfd901828870d17edb7fb17d60fe216d7facf
  | 8, 2 => 0x46afca7b465be23a45925bce4587833a45869aaf4584ab14453955ba4512d96544b5adc5443ea4c84423f31e4403dd4d42979bcb41e3505d41747712414957f6412dd17d410b1584407d98303fca41613fc4bba83fa172b63f2921a53ef5c3a13dcf0a163d41575c3d1844153c94235a3c4957553ba069b23b5575523b2cda143a7596cf3a5027c63a186e3839d01b423968f36a395a415238bf820737ac5e56379402af37788d703738a3e837313baa36bb5d1d36a6eed7368e6936348c1aa1343095343406cb2633ae9ee6339a82963375c16a335c4ac9333582b03306949732ca8fb33151069c30e8d2673094a5c2307f0fce3026c29e3021189f3008a137
  | 8, 3 => 0x6401b5886355b1e86336512862dab39d62965ee16285702f62579e6a62073b9b6127205160c3f6415fa68a355f92bf5a5f461ece5f30eec15ef7a1445ee104db5eaa173f5e9555dd5e40664f5da438325cf6882e5c5a93ff5c201ce35ad73d045ab4e0e4596c832c58f366f6589300e3569814a9566197035656e528561855eb55731af653f6bcea52a0ab9552972b41523e62ec51e8f0e250e229755019fa5b4fe71dcd4f0fc0d54e748c174e47b5894e1f52f44e19d1f94ddcebad4dd83c884d5120a84d36a4d84ccadc764c7969ac4b14e1ba49e784bd49ca5cae4919ab1c48d3947b489856854846596647957815473f318a4737f9d84707ba6d46e72346
  | 8, 4 => 0x7efe48997ef8f9737eb359f97ccb61ea7c9bf2567c58bc6d7bfd2e447ba1906f7b9448a37b6d12387ada217a7a9f47b679dfd71b798db19a78596561779e160c777a3777771be95a77062ffd76fcada576ade74a76632f5075c8b09f759b81937524814874656899721d48ac7213adfd71f0158c71a4242b717b6a4c71024e1670b01de170a668bf709fbbe26fcd86c16f9c64bc6f1ee8796f02ec9e6ebf14366e7cb3fc6e3e654e6dc69e6f6cdd412f6cc59eb36bfb04906be832016b94e3776b441da26b43952e6ae6157c6acfbf496a73920b69f98afc69a00e0468ffa0e667844a0b67775c9a6707666a66c043b466b106f865bafbab659514976506e4fa
  | 8, 5 => 0xa12698c2a098ffee9f64208d9f0070ea9ea688459dcf42669caba1a89c6bcb909b06141a9a9b8ed89a2beb2f987923359850973b9849b3a297f95ed697af137b93985801938482b592e3abd491a824269125957c9080f8a99069e914902eb5bd8f2c3b568e91caf28e266f1b8d4b94908d3e748f8d05db0d8cbf62528c8025bd8c7e27fa8bbd19848ba1abf38b86d8b08ad278128a381935897f297d88ef0f9088eea2a088decccb887843b28865b095881b363d8708458e86f5903086e54a55864875a285b3918d84eed30784ac1057841b972c8322e91e8260c2d28253f14e81a4284981a21dbe80cc20f980c7601c8095214a805f9f387f09d3257f0861b0
  | 8, 6 => 0xc87014b4c68e6e48c5e37b74c582d7b5c555e4a6c4fa8af9c4a18408c4046ad6c3bf2fb9c31ff422c2bdae96c234bc8bc1ea4233c02d20a1bfd8f253bfd4e29abf51f4f1bf09814dbec64265be0f40b5bd4d5651bd36c251bc6bb049bbfc0a71bb44909ebb1df5b5b9b58ef8b99f49eeb94b8d15b8952947b85fc2e5b78735c0b6fade0db6ed99bfb5722d51b3c6505ab30ee269b288f80bb26bbfa4b1f6156cb17afdcab0cbb99bb05c1fbdae6e65f4ae4f5d5fadd55705acf70659abdc4597a9f5aba2a9cf2f59a8ccce6ba82b96f0a818ad7ca604c397a5d94abaa5ace300a5a25ef5a5057e81a293ed76a2332092a20858f8a1ee799ea1535601a1304be6
  | 8, 7 => 0xfe507ab9fd848417fd7049a9fa6a81fdf9a7fe49f98a6066f94c3219f92ad25af854b324f8187555f7aed2c1f6f86ff1f6b5e279f4e1e0ccf42730e9f31a990bed96e081ea9b6b78e98be714e94caa7fe5bb9452e5323557e48f586ce322dd13e30b3a97e0ec792de030872edfeb4cdfde6ea280dda2f4a1db3a1c44dadb8822d9f86016d88dad14d84a826ad5cd5fd2d46a9aced375da53d354a9a2d119a912d08d4304cee9cd6ecdde573acd57117ccd3cc130cbea0218cb8c4a92c984a57dc8f82667
  | 9, 0 => 0xf712bbb8f29e5851d1d5583dcac1ceebbd43afc2b966c7e0b12491a9abfee94aa317a06f9c1145b498064c477ccb61ea7c58bc6d7a06afc57508d37b719a59556c89a5e868ffa0e65cc9c2923d0c30253b39c785390b27213369383a2d735ea60dab53f4051279dc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x9532040302000c81009430200119100d43020004003894302000c810012302001d8254403020000032040206000c80684030200000640842010000000040103000dc26440302000c860095302001d9100d43020001632040302001cc42440302000dc2544030200000000401050011c30484301000c932040302480953204040200000000401040011c2544030200000250412000004004894302001d0304843010000000000004000004648420100000154102000001e1009430200099100d43020009815410300480d921014401
  | 1 => 0x1630440302001c8434403020000000041100000d510012302000dd1001230200000058c8202000001009420200000640c1201000161000e302000002100e2010000000000005001d91000a302000950684030200016068403020001e1000a302000d5068403020001e10012302000d5100d4302001d51000e30200000460c1201000001000e2020000021012201001941000a30200000000401060004002812302000c81000a3020009505840302000000000000000000230402060011c36414301000d9210143018609532040402
  | 2 => 0x320402020001e1000e302000590100a302001c836440302000406540a302001c135440302001cc45440302000000000e10000000610952020000010012202000d91000a30200000000121000000000000003001c532404302000403600a30200000000061000000006840202000000000a1000001510012302001d4314043020000030484201000c91000a3020000000084100000000584020200000000c1100000c50100a302001d44344030200095100123020010d1000a3020001610012302000400280e3020000035484201
  | 3 => 0xdd1000a30200000210142010000036414201000dc214043020000000000006000001000a2020000032004202000406500a3020001665440302000000089420200000254c8202000000588420100000320942020000004084201000c91000e3020000000000002000c11001230200119654403020004006909302000c50100e3020004003812302000000389420200000320122020010d1000e302001151000a302001c4254c8302000161000a302001c83140430200000000c8106001c830440302001d436440302000550100a302
  | 4 => 0x1c125440302000951000e302000dc05440302000d51000e3020000042440202000dd1000e30200000430842010000010114202001d510012302000000008c106000951009430200040048d430200000068842010010d32040302001c143440302000dd254403020011d324403020001e100d43020009d654403020000065484201001c5454043020011945440302001151000e302000003200620200000450842010000043040202000951000a3020000060484201000550100e302000dd26440302000d51000a3020011d36440302
  | 5 => 0x1094202001d51000a302000402600e302000d81000a3020001e264403020000036040202000c910012302000002544020200040028d430200000650842010000046095202000d9100943020000004894202001d532040302000c906840302000d932040302000dd654403020011d2544030200016454403020010d06840302000000008010000059010d43020005505804302000dc654403020001e464403020000035084201001191000a3020001632440302000003200a202000002541620200000264402020001643440302
  | 6 => 0x100000010122020000032402202000003044020200000454402020000000084101000000100e202000006500a20200000008122020000000016101000003544020200000434022020000031404202000000080e20200000000c1101000004644020200000000101010000036095202001d43244030200000454842010011d354403020011d65440302000002101620100000324c8202000006504020200115068403020011c254c83020000000010100001951000a302000162544030200016354403020001636440302
  | 7 => 0x61010000045402202000000280e20200000058022020000020440202000003244020200000434c820200000100d42020000065440202000000000a101000001548420100000354d4202000000000a102000000540a20200000211142010000005804202000004540e2020000001812202000000580e2020000005440202000000180e202000002540a202000001540e202000000580a2020000043484201000003540a20200000320022020000041404202000000281220200000620c120200000000141010000036440202
  | 8 => 0x4044020200000018d42020000025402202000003540220200000620c520200000058c92020000000048101000003040a202000000180a20200000058c52020000005812202000006210d202000000590d20200000210d4201000002540e20200000010d42020000000004105000003540e20200000001091020000003812202000000080a2020000036484201000000010c1010000041484201000000000e101000001640a202000000100a202000000000e102000002549420200000048d420200000000c81020000015404202
  | 9 => 0x6540a2020000025404202000003600a2020000035404202000003240a2020000025412202000004340a202000003541220200000000941020000045404202000004640a20200000154122020000005895202000003240420200000058d5202000003640a2020000043404202000002600e20200000000121020000032412202000000009510200000028d420200000314842010000031412202000003040e2020000005915202000000001610200000058062020000005855202000000001210100000000041030000043440202
  | 10 => 0xc51020000000081102000000011510200000000d410200000001051020000000085102000000000610200000000d51020000000015102000000010d10200000000c110200000001011020000000004102000000005510200000000c910200000000021020000000040102000003240e202000004340e202000004540a202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 52 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x200
  | 5, 0 => 0xc0382c17048582a09048502612038441c10078381a0904830160a048200e06028100602
  | 5, 1 => 0x78982c2507090460e0583c440f10884401f0f07436040e06c3419
  | 6, 0 => 0x1b8d812351a0c4123319018623007824122f070b812160283c5a2c158a83a291403c1e27
  | 6, 1 => 0x1389092480511c8c2f2289c48062210c8441200fc7c3d028f0723b1a8e8720f1b0e02c0f
  | 6, 2 => 0x2a82448160b03c145424814a652130249c51200901e482813c9c0f268ac9816258a09439
  | 6, 3 => 0x1e8b8c4612f1008e602f8900c0f1617cbc532e970925b2d0181e590496082161a95cac2b
  | 6, 4 => 0x31bcdc4b121ac2c6d361a49216321acd469340d81267331501e2f32990923d318a85449
  | 6, 5 => 0x3f0d0e4093e83cf80d081ecf4243c9e0ee763a9d0e624258d812720a8401409281c41c70
  | 6, 6 => 0xb09114891b9f8a6314421d088642a11064732a088e4b408380c801a89cfe7d098246a62
  | 6, 7 => 0x2f8242093208a85010281941e9204a442c47481611e354709cf43d1703ca88d07231167a
  | 6, 8 => 0x18a6cd69a27a54e8241ea6530971912c125d0705c644e120242206158352c8404a54b894
  | 6, 9 => 0x4c8244e42238a0bc560b28c7c4251008827a508f9409f122783455258dcbe9d07170589c
  | 6, 10 => 0x421584e7a161581e362c29c2ca6159b8b016030d862241c8181e12529ac122b422654849
  | 6, 11 => 0x3a0bc1eae56ab156562f1c0962f24920124f0803d265c49aa892a9540592a840783c800f
  | 6, 12 => 0x5c2dd6cb535994e8180509114b425acc2c38591ad62165810090161797c2c0e57a652639
  | 6, 13 => 0x32a641ec36130484c0070587a35030597e0f07834aa095f2f436565e2ec48ba422e41e06
  | 6, 14 => 0x65aac2cca152941e2864b209c4220b1c7cc42f9201e2807921261604b18641f62834aac4
  | 6, 15 => 0xce1a9e82c7a160a020cd04940a8cc048c4a03d
  | 7, 0 => 0x2b0aca0da6c8f49cd8120acb00f50b5dacd512139a8d323941a44727b44a0541234198cf
  | 7, 1 => 0x67958a8e02995048502837dbc061a9d0acdd6426db83d1e924a0562835c96db381407a36
  | 7, 2 => 0x12344484e730b1ca7a7238c481627090a8b8710909c48120a050e22814c6ce16a8909e3d
  | 7, 3 => 0x7217c92ed760904805709e848362a0acacdf7009056eb238907a707513dd24774368b0e7
  | 7, 4 => 0x2a38dbe247ab402c701211db45023bd06a1616150e02479bc8ac843d11de2f077bb88e24
  | 7, 5 => 0x6fbf1b4fb74151f4350b3e5f0585095ca03d12141c04e2c09090701a8a9eef6381e8e024
  | 7, 6 => 0x640e4b0098191d363d2991e045880c019c242a091b4da7f8d46afe7e824924e078f5ee0f
  | 7, 7 => 0x12138547b8493ce0da2709210d16813a0e93830b20a7a2c3709c587d8908e7a1a9509d04
  | 7, 8 => 0x2c44e24702c11e22d0721c1a2ed80c421e2c7c140f50e868ae18092a092070b244288ed6
  | 7, 9 => 0x8c45448098b9c22c24383c0f6241216054702495890166e37c2d148a9c048fd380905714
  | 7, 10 => 0x2813e18fc07825be3d7d13a39041a960f4d723922120f079201f1b12469ef098cb8c6cda
  | 7, 11 => 0x238f4727a509206a5323c1c9cf012150904e38378a0da85c023c3a6d0aca89b239c07b1d
  | 7, 12 => 0x38024e0e3120acb024124847a701205855206e158480f7b4164035839e9b91f1214dbf04
  | 7, 13 => 0x92924b07a15824a6ce1b4906a496d090e0d525c8e32da07891ef221240db22b1a9506ad7
  | 7, 14 => 0x29bedb505299e8f42c12091f1093d1c1ac35121c048249313a2e2b721c048d1272e09024
  | 7, 15 => 0x381249e2b383e01e3d2f9eca053239c09f0c3a0aa4e540b38048eb3db7ce053259620256
  | 7, 16 => 0x7b94049176d0ac7a247603e323d8c93db450960909c356d4ac9f2a28431d05494ae250de
  | 7, 17 => 0x3a091bc352c1586a8464092612f2a4ba403d25b64d28c15b6e5aa12a0f4a6240795092e0
  | 7, 18 => 0x153d9913025ba212fa1a9c267327dc85b4fa1b0902cde989222a5371400487b2b14cac54
  | 7, 19 => 0xb14202471c8f40c2b38368f69b270d6680f15c95b4792814cbe243a12448da3a8acf4f6
  | 7, 20 => 0x6f91d42241236812243814e45351a8f4f62407b4090d6120900d1549bf533146f890be56
  | 7, 21 => 0x780d60048498909cd17994de60f1aa6c48476d1ed9c4827368f47a124002ce04211c487a
  | 7, 22 => 0x3a36cb03d3d8d49eda6d36a40501617c6cfb7a0d49f193848a6c703db6db6356a8d5ace3
  | 7, 23 => 0x9c158e1053d12e40506a9e856249b9606a93838d5ee3576c1cf44f6d36854546d37cb0da
  | 7, 24 => 0x34ec480f9bb6880fa1238d70f892ad5f4da2411cac562438c90f89d4e62a7a3a3f5bf14
  | 7, 25 => 0x421e9b8249f0adf4b878121473d124f06a396a8d5bc5670494900f2f9e8487029859a27b
  | 7, 26 => 0x6d93a7e742492c90351213cbf20120a1fa5327cb4543d824c0f45329ae051051c8d50850
  | 7, 27 => 0xb5006a937426456da158aca6db3a1ea441691121b4f40b405b4d51a9ecac7015bdc90b8
  | 7, 28 => 0x17120670f4564f3d368a942161206cd16d4307ada6d14ce0164203ca64f865060ef8
  | 8, 0 => 0x1250dfe2412494494396b7e8cdf821521b438c94048241ed14494479d0e4a351ac946ada
  | 8, 1 => 0x6d410490412090a62429b7c494aa4cb46b4b298906b4a79d2690df1209048539bbce8f25
  | 8, 2 => 0xa83cc48246fd1c9d04a7d0e9d2b120929a4979c109c241237e98d1a3b7dbe357b50ca053
  | 8, 3 => 0x821c048351209202241235a44241211e445312091a2243809048dfa21c29c24123cdecdf
  | 8, 4 => 0x121c0a8ff120d5ff476fc107a53a58d4a8df120907a241237e9a501209048df95890492d
  | 8, 5 => 0x12092a45029b7ce0241ed0e0e53928904947121c28cda96cb5ad44968904870689620951
  | 8, 6 => 0x1237c4901a394e8f378251ce03d121386a701237c4901a235848df823cc4854a3d11a345
  | 8, 7 => 0x92d1c4835a6c3448df92d36884e383cc6a2438090a63523bce89436f91e9b44798d64b25
  | 8, 8 => 0x9115232df12161bed6a8b7c7adf6fb7e945880d21bf5223890a94d38544483da651a4a24
  | 8, 9 => 0x6fbce4a702c4b64a2492d40e14779b58492d1a89048f3689c298538214de64e1237c4943
  | 8, 10 => 0x23c128a7092d0c49373851c4943968d64a5480891e6df298d5bef66fd165750a18904870
  | 8, 11 => 0x1214e4adf2c14e86dfa64b6087092caea2359291e8870a5520f719913cc6b2b3d9c1e749
  | 8, 12 => 0xa98908e356fcae9424823cc4870838d5bf476d0d4a6da12540a6581253613046fc10e0df
  | 8, 13 => 0x6fbcca6243851e4a7b3dc1ce14396b5a5b1986891b45068d460f2da24104824820d4494c
  | 8, 14 => 0x273ce9337a1c35bedf1a8d5bf45a849644246f94c6b2d79b7e8f0179c1e5b4782141b4df
  | 8, 15 => 0x14383b7e452d9294db4532714e08df383ce0850
  | 9, 0 => 0xe0df381c0e0703837c4824381c1be243837c48246f9c0e024381c0e070
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 1000003 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 7 s ws hint
  | 1 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 4 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 5 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 6 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 1000003 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 1000003 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 1000003 zs symsG zs (hk 1000003 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 1000003 ys h symsG ys (hk 1000003 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1000003 pool6G cutHitH s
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
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 87 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 87 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_448 : ∀ i, 448 ≤ i → i < 460 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 448 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 460 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)) (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448)))))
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
private theorem z7_592 : ∀ i, 592 ≤ i → i < 607 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 592 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 607 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 256 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 25 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 25 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920912777349857556303164997632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [16, 12]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_103140__k11_aux

theorem PEqualNP.Outside.V_meta_103140__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920912777349857556303164997632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920912777349857556303164997632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_103140__k11_aux.upper, PEqualNP.Outside.V_meta_103140__k11_aux.lower⟩
