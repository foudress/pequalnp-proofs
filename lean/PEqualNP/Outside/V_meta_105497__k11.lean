import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105497__k11_aux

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

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffffffa0a00000aaaa000000000000ffffffffa0a00000aaaa000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfca0f080fca0f080cc000000cc000000fca0f080fca0f080cc000000cc000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffa0a08080aaaa000000000000ffffffffa0a08080aaaa000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffff0a0f000aaaa000000000000fffffffff0a0f000aaaa000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffca0f080eeaa0000cc000000fffffffffca0f080eeaa0000cc000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_117
def pairsG : List (Nat × Nat) := [(17, 49), (21, 53), (21, 85), (32, 96), (33, 49), (33, 97), (36, 100), (37, 53), (37, 101), (48, 49), (48, 112), (52, 53), (52, 116), (64, 96), (65, 97), (68, 100), (69, 85), (69, 101), (80, 112), (81, 85), (81, 113), (84, 85), (84, 116)]
def r1sG : List Nat := [17, 21, 21, 32, 33, 33, 36, 37, 37, 48, 48, 52, 52, 64, 65, 68, 69, 69, 80, 81, 81, 84, 84]
def r2sG : List Nat := [49, 53, 85, 96, 49, 97, 100, 53, 101, 49, 112, 53, 116, 96, 97, 100, 85, 101, 112, 85, 113, 85, 116]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [76025574011232, 40773287764017]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5cff578e
  | 5, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cc000000cc000000cc000220022002200220022002200220022cc00cc0000000000cc00cc000000030003000300030003000300030003088000000880000008800000088000330033003300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3aa05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 118 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0f039b41b7003ff18e6718c0003ffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8f4bbb4bb7adfff7ae6719c854bfff56c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_117 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_117 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_117 roots_117 goal_117 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_117 goal_117 := by
    have h0 : isConstB dom_117 goal_117 = false := by decide +kernel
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

end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 6 := S_117.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(7, 71), (10, 26), (11, 27), (12, 76), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (18, 26), (19, 27), (21, 85), (22, 30), (23, 31), (23, 87), (24, 26), (25, 27), (28, 30), (28, 92), (29, 31), (29, 93), (67, 71), (68, 76), (69, 71), (69, 77), (69, 85), (70, 71), (70, 78), (72, 76), (73, 77), (74, 78), (74, 90), (75, 79), (75, 91), (81, 85), (82, 90), (83, 87), (83, 91), (84, 85), (84, 92), (86, 87), (86, 94), (88, 90), (88, 92), (89, 91), (89, 93)]
def r1sG : List Nat := [7, 10, 11, 12, 13, 14, 14, 15, 15, 18, 19, 21, 22, 23, 23, 24, 25, 28, 28, 29, 29, 67, 68, 69, 69, 69, 70, 70, 72, 73, 74, 74, 75, 75, 81, 82, 83, 83, 84, 84, 86, 86, 88, 88, 89, 89]
def r2sG : List Nat := [71, 26, 27, 76, 77, 30, 78, 31, 79, 26, 27, 85, 30, 31, 87, 26, 27, 30, 92, 31, 93, 71, 76, 71, 77, 85, 71, 78, 76, 77, 78, 90, 79, 91, 85, 90, 87, 91, 85, 92, 87, 94, 90, 92, 91, 93]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [31985783753754]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3ace65e2
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f0ffffffff0000000000000000ffff000000000000ffff0000ff00ff0000000000ff00ff00cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaf0f0f0f00000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x23c8d6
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
  | 0, 0 => 0x3c00fde79f9ffffff800003ffc001ffe00f00fc07e07f833bcc2077e7c0dc8ee5b6543c00fc00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2bd57ffe79f9ffffffd12567ffe821ffea6faafe57edff973bccabf7e7c5dc9ee5b656bd57ff44959
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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

namespace S_119
def pairsG : List (Nat × Nat) := [(7, 71), (17, 49), (19, 51), (21, 53), (21, 85), (23, 55), (23, 87), (32, 96), (33, 49), (33, 97), (34, 98), (35, 51), (35, 99), (36, 100), (37, 53), (37, 101), (38, 102), (39, 55), (39, 103), (48, 49), (48, 112), (50, 51), (50, 114), (52, 53), (52, 116), (54, 55), (54, 118), (64, 96), (65, 97), (66, 98), (67, 71), (67, 99), (68, 100), (69, 71), (69, 85), (69, 101), (70, 71), (70, 102), (80, 112), (81, 85), (81, 113), (82, 114), (83, 87), (83, 115), (84, 85), (84, 116), (86, 87), (86, 118)]
def r1sG : List Nat := [7, 17, 19, 21, 21, 23, 23, 32, 33, 33, 34, 35, 35, 36, 37, 37, 38, 39, 39, 48, 48, 50, 50, 52, 52, 54, 54, 64, 65, 66, 67, 67, 68, 69, 69, 69, 70, 70, 80, 81, 81, 82, 83, 83, 84, 84, 86, 86]
def r2sG : List Nat := [71, 49, 51, 53, 85, 55, 87, 96, 49, 97, 98, 51, 99, 100, 53, 101, 102, 55, 103, 49, 112, 51, 114, 53, 116, 55, 118, 96, 97, 98, 71, 99, 100, 71, 85, 101, 71, 102, 112, 85, 113, 114, 87, 115, 85, 116, 87, 118]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [94790318764384, 42980900954161, 91492840857649, 94726412918855, 75965745541461, 76025606648672, 38839779800416]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 5
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf3df7d21f2a4c382c6d694cdb79bfad0863ed0da
  | 6, 0 => 0xfee325e5f90f2afef4c54830eda32f29e8643f11e1bfe3c0d3ddc970c25207f164980b294728b3340803c1fa
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000000aa000000aa000000aa0000a000a000a000a000a000a000a000a0ff00ff00ff00ff0000000000000000ff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff00f000f00000000000000000
  | 0, 1 => 0xff00ff00ff00ff0000ff000000ff000000ff000000ffff00cc00ff00cc00ff00cc00ff00ccff00ff00f000f000ff00ff00f000f0f000f000f000f000f000f000f000f0aa008800aa008800aa008800aa0088f000c000f000c000f000c000f000c0aa00aa00a000a000aa00aa00a000a0
  | 0, 2 => 0xf000f000f000f000f000f000f000ff000f000f000f0000000000000000000000000ff00ff0000000000ff00ffff00ff00cc00cc00ff00ff00cc00cc550055005500550055005500550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x41ad45520d212a9062415482398aa4188205
  | 6, 0, 0 => 0x8310685622c41395883104b361ac41915a241ac25620d628159e41ac41620c4131588b105c562346b095984188256
  | 7, 0, 0 => 0x83588256
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd800000007e000e0006c079fffff8000000000007ffff80ffc007f8007ece30e6671c650d8ed006db7ff03f00000000
  | 0, 1 => 0x7ffffff003ff807ff81fff0e7ff1c7ff03f07fffff9f03f0787e0790d80c006187ff03007870079000e0006db79
  | 0, 2 => 0xfc0f8781f86f03f00000000fffff800007fce30e7ffffe5f2712ff92480
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5d8402aa497e549e4286c079fffffd55b6d1ab69bfffffaeffc407fa497ece32e6671c655d9ed2aedb7ffffffd55b6d1
  | 0, 1 => 0x2aa492e003bf805b681fff6e7ff5d7ffffffffffffff4bf4787e0795d96c2ae597ff4b6478740795d9ed2aedb7f
  | 0, 2 => 0xb40b8781f86f4bf4505a051549640000051ef7bffffffefa2612d512480
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 21 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 21 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 21 then wireAt i else 0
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
  | 5, 0 => 0x830645f1
  | 6, 0 => 0xb6e2ddb38dbc531266c2c4d1623d3b8f4c026c32
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x80100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 8 := S_119.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33003300330033003300330033003300, 68, 76)] (by decide +kernel) (by decide +kernel) low_117

namespace S_127
def pairsG : List (Nat × Nat) := [(7, 71), (10, 26), (11, 27), (12, 76), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (17, 49), (18, 26), (19, 27), (19, 51), (21, 53), (21, 85), (22, 30), (23, 31), (23, 55), (23, 87), (24, 26), (25, 27), (25, 57), (28, 30), (28, 92), (29, 31), (29, 61), (29, 93), (32, 96), (33, 49), (33, 97), (34, 98), (35, 51), (35, 99), (36, 100), (37, 53), (37, 101), (38, 102), (39, 55), (39, 103), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 49), (48, 112), (50, 51), (50, 58), (50, 114), (52, 53), (52, 116), (54, 55), (54, 62), (54, 118), (56, 57), (56, 58), (56, 120), (60, 61), (60, 62), (60, 124), (64, 96), (65, 97), (66, 98), (67, 71), (67, 99), (68, 76), (68, 100), (69, 71), (69, 77), (69, 85), (69, 101), (70, 71), (70, 78), (70, 102), (72, 76), (72, 104), (73, 77), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 112), (81, 85), (81, 113), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 92), (84, 116), (86, 87), (86, 94), (86, 118), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121)]
def r1sG : List Nat := [7, 10, 11, 12, 13, 14, 14, 15, 15, 17, 18, 19, 19, 21, 21, 22, 23, 23, 23, 24, 25, 25, 28, 28, 29, 29, 29, 32, 33, 33, 34, 35, 35, 36, 37, 37, 38, 39, 39, 40, 41, 41, 42, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 48, 50, 50, 50, 52, 52, 54, 54, 54, 56, 56, 56, 60, 60, 60, 64, 65, 66, 67, 67, 68, 68, 69, 69, 69, 69, 70, 70, 70, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 80, 81, 81, 82, 82, 83, 83, 83, 84, 84, 84, 86, 86, 86, 88, 88, 88, 89, 89, 89]
def r2sG : List Nat := [71, 26, 27, 76, 77, 30, 78, 31, 79, 49, 26, 27, 51, 53, 85, 30, 31, 55, 87, 26, 27, 57, 30, 92, 31, 61, 93, 96, 49, 97, 98, 51, 99, 100, 53, 101, 102, 55, 103, 104, 57, 105, 58, 106, 59, 107, 108, 61, 109, 62, 110, 63, 111, 49, 112, 51, 58, 114, 53, 116, 55, 62, 118, 57, 58, 120, 61, 62, 124, 96, 97, 98, 71, 99, 76, 100, 71, 77, 85, 101, 71, 78, 102, 76, 104, 77, 105, 78, 90, 106, 79, 91, 107, 112, 85, 113, 90, 114, 87, 91, 115, 85, 92, 116, 87, 94, 118, 90, 92, 120, 91, 93, 121]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [31985783753754, 59473859665969, 94881519704652, 66169429378842, 82648545709152, 25491794119706, 94760875077959, 61788561820698, 77163773899104, 76025606648672, 32088960688177, 76068657896007, 81544639624544, 76236679354951, 73835174244704, 75965876822101, 25491794124849]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 4
  | 6 => 142
  | 7 => 961
  | 8 => 840
  | 9 => 52
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdfe86c49371406fe20f653a50198ec37
  | 6, 0 => 0x7d3fa48c7ba8597c789afcba72d5b7cb7000c8856f9f8e056ed5488d68e3c37e67b5a76965f288a26545455564fab14063d6780861d5f1ff61a161385fe39a845f563c245e322b505e0cd01e5c97860c55f473285341ad4c531e2864514f748e511940e450a88b0f4ffd3d014fcf62524fa415504d3ed54c4a5047894a219f004733439045d1d9e0434a3152403360e13ed28b7b3e6c35413db8981a3701c37133354f042fe0a2e12fa152162f12d3422df124ba2c0753bf2a62f90b29c8cb73298ffe9a25e81a00258e8d74244e43c51d8613a11c0d1ed41a8415d7190c1b0d141ebd3d0c792ae60aac3ef00960ff8309412d99080017c804c0f1b500e1c254
  | 6, 1 => 0xe32cafc5e314d02fe1f139dee0fc45cfdf4548b4ddd24052db56a5aad70cadb5d6f8c8c6d35bda4bd12d4ba0cf7caaeacf07bff8cd7e540fcc64c6cacb6b438ac789a822c755bbecc405e489c2483ff7c001035dbe89cdc3bcf5a770bca7cd84b98972ceb5aa436db3d276a7b36cc8c7b2b15729b25b4aecb1c02771b19fd703b12a0789adf4fb33aab446dcaa5e2456a9b5004ba7f8547ea43f753ba36f7707a3233ff3a296240fa0f9ee2ea06045da9e731fde9de3aed49be009f69aa0f1cd934510cc91cdb4fc8f7344128dd942608d07e7708cf978fa8cdb9e198b72df238b588d408a51950688412aec8666fb608647d490845818ae8287cbff7e07901b
  | 6, 2 => 0xfed4bfaafed3f6a6f6ba2a1ff5d78a13f3015782f2dafabef1005d57ed7aec5aed6d1646ed1bc378ec6c7353ebc22e38e6c9c847e508611d
  | 7, 0 => 0x13cca60e13aface3137d159a126ee6ee12373fbc122445001217d218120d0f3e116af141111164b510d0e74110c2f5051090d4931019c3b40fdc72e50f3385cf0eda3acc0e68cf550e3a65150e18e35e0e150fb00d69f8b30c8b7cfe0bfe21200bfd43840b033bd60ad0b24e0a899ff40a6e173a0a35e04f09ec861709380fd4091783d608ff05a508b8619108b20ca8089a90f1081f7bf40800c97f07c4f17b07b3f6a5076ca8b5074f5184074862a906e6a5af068504fc064302cb0630f1ee060a6a3f060964100575471604c274a204bc78390478f22604597f0c0409a9b2037b898703652a7202f6ee5302af43b602287e6b01c1d4af00e3454100ddacaa
  | 7, 1 => 0x24b2ba81248b05f6244f18fe23daaaca23981680231151c222ee679722d2918721fca9e3216d20eb213bcf5820d9d26220d7c669209fd9b12095c482208cfc25207ba2a32003596b1fa8382e1ee4a5a61e4bb9171df2154f1d3c2d0e1d1043301cf51ab41caf01861cadccc41c1b4f211bf5e1041be51b771b637a221b5765041b2429571a9dcbab1a95aa831a8af6b41a35a33b19a7969619a372361960133a195e111b193520121931313f190c087618fa936918f726151883f6f61874ded0185335d21827dd8517f36915178610e316f67437166030cc165ad6cc161db57d15e1007b15c963171586ebcc154ba2b4148bcc92141ebd3d1404aaa313db80c4
  | 7, 2 => 0x3652973f35d31eca35d2ac59347febe2347ab70e3422af8e335a973e3315346132f7a62632d0113432b0d2f1328181fc327dfa05326985013154b121310bf02630f62e7f30e893b3305d900f303cc2742f4f3ae72f3605002ec3067e2ea2529b2e31ebd12df7d7e62dcef4e22db8c1c32cc663a72ca479e32c76e7bc2c6d3bcb2bb7946e2b895bc02b87e9732b6264c42aeab0122aaf75172a9d14172a23f4e029ef0c8229e3487528f9aa7628f4c9af28e7344628d519c928ab0abf28a985ec2899f5ac2891e9e227fd4f11278b7ca527658a052763609f275bfc0327240e7a26bde4b6267a268c265d765726041914259602d12592bbe8254d36b024f5ea68
  | 7, 3 => 0x481a5d4d475c615a472df71a472c79c2468e74ce4552fee7453a990044f1bd3d449cab7f446036eb445e0ad84434ab20441b8145439b6892437d31f94361a93f42cd217342cc11f3428bfec14234e402421dfd1941ee1c4e41c9edef4183e57e41774a6941322ff0406ff8b6406732c94062af313fe77fc03f61959f3f0d88523efcf6153ea0d5ee3e9ab4e33e5784fc3e43a00d3e0eeced3df1af803de04a3d3db7b0323da1925e3d8a41553cd24bcf3cabcc2d3c9c18253c799cf33c1464d73bbfd1513b8dcaae3b8014423af7f12a3abf5c353a7021c33a6e72be3a5a8dcf3a12801f39ab11f439529d4538d3cc2238095fd837ffac0337235dc336e9b4de
  | 7, 4 => 0x598bd12758abd5f657d5f08357b3b76857896fd0577cac46571c0e9657105f8757070c4f56b5173b563cbfc7563011c755e8acb955e5f96d556ef3b354c5c3a1548979ee542b245f5428944e53fc49d053caa52a53b74a9a53387eaa530a146a52fbda2752e892b352ab43455205269551fa356a51ea0e22516870d55127d9685105728150dcb16350d6549e50a88b0f4fdfb32d4fce385c4f9d39db4f594f494f3dc68f4d974eeb4d745a754d5727714d51dbb64d2438794cf7253d4cafc42b4c83a5fa4ba1a81c4b6671c54b4d97c54afb74aa4ad913654a77870c49dd75b74982a83a493c112548eba98648a6f85548a074f0484b38dc48471d16483e998a
  | 7, 5 => 0x68fe19c468c27bcd68afb5526889e073688551f26810395f67dfa940679e9220676907366747949566fc8cd366e391a566b227d9669befb866645d63662a61c765f834e665f288a265ec53c765a0717364e7d4c5647e4f746403b65764010962638280e96368653462ccf2c462c373396275014362497b9d620cfb8261c4ca096107235260ad96c65fc444005fb4f8915f8fe6f15f8fb3395f88f1b45f57bf115f13bdfb5e60fb0d5e588f0c5e087dba5e0501665d448e255d2738d75d04cb7e5c09abb45bf685265bf3cfaa5bc1c96e5bb8ca865b839fc65b5bdba75b2b97465ae63bb05a9addfb5a7e8a5c5a3f1ea55a25d2055a1bef2859c7dc1a59b50b98
  | 7, 6 => 0x7af61b537a180f4e79f31e18795538f87929a61479241d717915424778b16541785591a87780824676f2570575cef48f75ae762f7567283f754a76b374a65cec746eb0957431295d73950a937318b35071e9d2a17199e6aa715faa2e70c409cc70abd6ca708f8134708c04e07060791570509656703d20ac6fe18a426e93a4626e7d88a06e2bd4996e295eb96e0aa3406def1a866d9299316d3864836cf2899a6cd6c8606cc2c48c6cb7c3606ca2f2a26c7766d76c15e9156bdbbe3f6bc734426ba464f66b7f01cc6b7def1f6b34f9f16b181bb96b12ba756af397156acca3e36ac05b686ab5e7476a924c7e6a91573a6a71bd546a31dc9469ea68f5698a675c
  | 7, 7 => 0x898c180c89602e07895177728949df09890870db88f0527d8850a2258822531b880cee8687fb68ad87ef607b87af6dbb875bae16873df436868e905286543c5d8647bd1d8576cc7385325e868496e31e848f9194847892e483f8cc0c83d55b4e83b1fbbd836a64388327345183134f6282f8a7a782af60f182688dbc82649a208159c4538146080f80b062338096d1e380761e008056f25480199cab80174aec7fc4f01f7f7740317f570ff07f1ebabe7ed72b9e7ec7e80d7ebd748f7e36f1407e1cc0b37e0913087df8c43d7d6c15fc7d58310d7d3698b97d0d2faf7cea26557c9094a27c716c6f7c6de0167bfd909a7bf5e21c7b6994847b2df68d7b224694
  | 7, 8 => 0x99a96ef6999572f6995eda82993a630598d142879886f9ef981f8bc497b68f5e97acbdb197457b0a97332a1496ec295d96c84868966c1a70965daa899631d63d961636ea95e0fb97957fab21953208b394b35c5a9434956f93da54a193c53f13933652cc9334d6a19303171f92cbdb9a928f37499274984b926503fb92562fbc922d24ac9181ae30913362cd912d01219113a2ba90faa97290c20f4b8f4c2bd98f4736618f212ce38eef412e8ed7b53c8eac1c1c8ea617348e8f31768e0bc07a8deb1aab8de12f728d6196138d44168d8d32f1478d2a907c8cd964bb8c7cc56f8c384a368c0003358b7973b78ace89978a6c67b38a344baf89d827e989a81592
  | 7, 9 => 0xadbefb81ad78068bacbd1471ac9565f9ac5bd2c7ac294578ab6b9f0daafa63baaa9420a4aa5056b2a9f31830a9e134e3a92d13a9a7ad766ba79333fca6a46309a5bae45ca5b70c88a5a23351a52c683fa4e76e44a4cde5cda4bc5e18a48ac15ca474ba55a454e127a3b4049ba3233ff3a2d4b0bba2d128c4a21bb82fa20951b7a1f1abc9a1d88848a1d49452a1cdfa4aa1c4a359a1b2eee7a13bc272a12d1aaea11191f49f73db939ef5815a9ee8402f9ebf4db09e57715f9e2165459d8b78239d1992669cc06a8a9cacdeca9c663a479c542b6c9c1e7cf09be8896a9b69b2ca9b02a3d69af31c0a9a8f70539a552cae9a1f04419a1ae87b99d39a8b99be6726
  | 7, 10 => 0xbda6d551bd816734bd58cf16bc21c0afbbc5da1cbb144307bade83e6bad1e529bab069ccba8a9739ba7e2584ba0ae387b9b0e6b0b98972ceb94cd0e8b9375b9fb9012b50b89a4bd5b864182bb846c6edb840d969b7ae08a2b754e947b73af671b6e288a1b6d0dfbbb678c9cab673bd26b5ffc42eb5f12616b5aa436db57b861fb55bb435b5582c3eb530286ab504c5f9b4dfba77b4b13997b47b05edb45d2689b4098ec8b3269d65b2df2d80b2de4f3db1d7143db1bad7c1b12b8a76b12a0789b071a3a1b03607c1afc067caafa095e0af9c5338af750a15af5c0aa0af476e04af24759caf18598aaef9a38eaea20834ae532b4aadf88a58ade2d942adcb1738
  | 7, 11 => 0xcdd451a0cd74111fcd679067cd3d5fe9cd2dcdf1cd12cf75ccf611f9ccf20270cc88d239cc7f1d10cc478247cbedf5bbcb97b22dcb214f4fcb176c72cac62a48c9544dabc952a32ec945605bc8ec387fc8df6f7dc8ab8a9fc8844109c860ef47c83d4718c7ff40e8c78033b1c7383d11c72e71cbc6d7d67cc66150c4c639282cc56630fac537b708c526a1a9c5032641c4a4259ec45e17b7c45af3f8c3e25d53c3569fdbc3455f8dc3418c63c2f8a71bc28f84f6c27ba007c1dcdf04c18604b2c16ce0f6c1609695c0b3ed53c0a2ffc0c07bc497c03691f8c0252a30bff94b15bfdddbd3bfc0ef26bf6b8354bf2e94b3bf198673bec49acdbe786b37bdc78934
  | 7, 12 => 0xdbbbd8b2db8828b0db2d59dedb2c0f0edb126aabdaeafa2fdae5e63fda208f12d9c529f5d969bdaed95692e3d92f797bd8fdc39bd8efed87d8c02ba6d7c9d0fdd75efef1d74fbb92d74b9fccd72631afd725df11d71006a7d6aa6eaed63ff00fd6377cd4d633f60ad61ca357d600ba5dd5723b89d53e2f9dd52ac7ead4faffb6d4a4a88dd4a27a0dd46da0e1d42dbc0fd42cda16d40d082cd3bef083d3bc8600d39c51fed382411ed375e21dd3628d8ed353abe1d30e7a80d29feb48d28a48fcd275bea4d24a3b68d202a09cd1a91410d14ba1afd130158dd0f9b3c2d04e8caed02833bacf1a2b4acf1008b0cf03fb04cf007eb0cefcf6b9ceb9b6ddceaf8706
  | 7, 13 => 0xedb5ee6dedb54efbedb1d2a7ed8889f2ece241e9ec649995ec1a5c24eba35667eb5b6847ea86bbddea27aeb4e9f35729e9d6bf0ce9d2a346e9c8c069e93d17c1e9061e23e8eb90d0e83f33b2e7e61875e7d97a98e7889a4fe5e99108e5d3c32de5ba54d6e5a54dede53c10bfe4d9244ce4d7559fe4cb9d88e3d9d697e2646d41e25b2778e23d0160e20e9720e1ed1569e13de105e13b2f97e123dac1e0f8803fe0dd078ce0db54b5e02ea024e01c9ac7dff0c459dfdf2583df7e4a35deea97d0debad3e1de8e167bde842ec3de7b799bde6f68a2de5dd1ffde50faa1de02e232ddd6be4add749ccbdd4c2fc8dd455094dd1950dedc9f5b07dc9d7196dbef145f
  | 7, 14 => 0xffcb5020ffa1947eff8e5b83ff873e38ff3a73d5fed01455fecbb93dfdc22a3efd9c6aa0fc792c06fc6db308fc5978d2fbb3eaeffb9fd784fb7b65c8fb763187fb0a665dfae2a6fffab6d046faa06856fa6d2ca9fa0eb0fff9deadd5f9b23920f976400af928661ef905cab7f874c9fbf8534844f8029c7af7aedcd5f78595cbf778a92bf70c3badf6fbec46f6be1b59f6819ca5f64c611bf62f1631f5d73308f55976bbf4e9bda0f4e3d6c4f4c404daf4959a9af494a606f47418e3f417d57ff3f424f1f3c5772ef2d5091bf270447af264f621f1ee5b8bf19ff405f0efa983f0e6f45bf0c94cbff0b3f493f05a6807f043c8f6eefdf988ee5c41c7ee0f2c2a
  | 7, 15 => 0xffd52eb8
  | 8, 0 => 0x11a74fbc1134d98b10cf47f7100ddd37100673930ff72b020fd78a7a0fc3b1df0f8b0a810f0eb80d0ebf39420e0815b50dcb36fc0dadfa5a0d82bce40d7d6c860d3268a60c773f860c5d09e50c51f0e90c3965cf0bfe0a830bb540450b0609310ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f5109d68ccf08f35af2088e2d4807db97c807c4f17b074f5184072f7f9a0703f3cf069910f8068504fc0674480d06313f630630f1ee05dedabf053879fc052a6dd704c063540449746d03b7b653039fa6b5034fb32f0335e21d02c61e3b029f3d0302794b7801dbcf0801701e9d012c95250109c30d00ddf2a30028e6e600274461
  | 8, 1 => 0x23d66c012386ef39237cdf7522a83ace227957f722643afd224ab55921fceae321bca95920d7c66920d53b2f20d44a152073dbac1f598dcd1ec5cdd51e52e8751dedaf2f1d29cf891cf51ab41ceb37d71cca14431c8ec7671c4f9d401c429a3b1bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51a8a871e1a69146e1a017ca419cec22119adf713191da051190c087619056fde18d249fc18668b021827512417beeb92179e925316fa6d0e168f19c1166637bb15ecdf7b1526407d14e4c63813e03d4013d5d67113b9b29913b0aa691398ef50137f559c13753dcd13741cbf136e7e0313172ba712afea60127e0843120d0f3e1203cd3d12034bf411aa665d
  | 8, 2 => 0x327bf053326090e2321af59831e4c1ee31cd2cc231a90883316461b0313616a930f8a76830ef0df930be633530bd70413061e1e02efa42272ee480802ecb0af82e8161812e5ad0f42e4ff8b42e4d59812de250752dc2dfc42dbc729b2d85324f2d0125432cb9b1a42cb507312c54b4db2b7606152b6a57012b61d0852b44983c2b1fd4852ae1f8ba2adb030f2a709c152a4383fa2a23fcd82a134ad929cf964b29c1469029bd37e2299e18fb298a64c92946da27292cd5a028f9aa7628d33cda28c93b4a286ba29d281f543527b71d74277001772629e4ba2617efd52603f20d2592bbe8258b0893254a64ef25050bbd24ebbc0224582c842456a3632406283b
  | 8, 3 => 0x44a1f9124464ac9d443d19be4340ea8c431145a4426ce2424210a9cf41bedf38416b83fa41579f7d4129e34b41063c8740fbaa5140c7e70740bb7374404f1c0b404bf1993fa2db913f6bf1183f3c68383ef803273ea9d6383e95daab3e70b6583dd5d1c13dd234a33d6ce5633ceb48163c5a87423bef7fd43b7a38d33b20111c3ad1ad2e3ac240543ac0c3fa3ab903833a93fdb63a5d6d8d394fb8b438e1339038b5980338066d96379bce5137839df3375cae673758d8c136b8da2f3674907336703f8936650291360b263135d682b235758c3a353ad8eb351f28e73517af45342ef2dd3415ef49340a2dc333fa8a6f33c660013380ffa732f7a62632b0d2f1
  | 8, 4 => 0x5a85d80d5a5db14f5a3189ca59ae262458afec95586cdc5d5843cc14583a9aa157273c375709eed656cab36256bc14ea563eb45255eec6f455cccda35408293353fc49d053af9a6d53a138d552f4ce4052c743405288adbf5287781551e8ca4851755fe35169f3c25146eedb50a5f51e4fd860234f3dc68f4f23b3f54f0792e54ef8d9b44ee79c974ea4dd984d8b8bdc4c976bcf4c197ce34beff0934b8bd0864b7de22049e3d24e4999d4f84982a83a4979bcf248c49ed048812873485d335648262bfc47aa8650479eb2bf4747e7a84729fcca4719203d467d24f3465f8381460f73274601619d45c7f056455186bb454ab35b451c491b44fac76444bce07c
  | 8, 5 => 0x6c7230226c6fb5386c3fb0cc6c2af9786be59fe46ba28d866b6945db6aad1ab56992b6f76990f250698745fb697b9b7e686b79bd67fd978d67c38335679d2e7c670c27f966a00faf668492776673a3f36633c4bb65f288a265a3f96a65a0717365386bc5650d018564fe0ced64981988648b31c7640b0b21632cf89862e4a8246256236e61c4ca0961aab76f61437d3a6123ef47611f4c956119ebcc60e2837260de9ed75fe8db155faa0f485f8fb3395f42f66a5f0070025efb95e65ed814615ec4e5225e76f40d5e46c38d5e10b92b5df314645d9313835d5a6afc5d220a4f5cf92bd15c99a7b05c83f2055c4f4d0e5c09abb45b642e405b104e755abc8ed0
  | 8, 6 => 0x7e29734e7df89e587dd906fd7dbe67387cd1c3137c5139427be7163e7be06ce07ba151157b71e4607b6994847b4f81ea7b34b1e67b0689127b0410d47a915ed17a7d51517a4a86af79eed83c79eac4a4796de2c778e8b0d5789c2ad6781bbe887780824677666fac7761408c771805597703944876f5200b7656ba3b7610422375ae762f75a33844757c98e9757993917546e97a74a65cec748f851c7433b9e77432ac4a73f2d57473d6544573ce2ab673c806ee739aba4d737e3fee7340ec5072f0848b723112c2712eded37124643070c409cc709f29e06ffad12e6ff842d26fed42076fe72bac6fe334a96def1a866ddf9bf86dc9ac696db13d6a6d7021b1
  | 8, 7 => 0x971576b39631d63d956f33f7946db52f9403e07a93ef512a925f47ca924c0e4492271bc39222e770916cbbed90f3b9b090bdf75290af3f80904481bd9016997d90063eec8f7e85b78ea617348e6174548d8d8c8c8d7d2b808d6196138cf5db518c564a1f8bfe1f158bf9ac1f8bd5dd3d8af104c38abc432d8a80765f8a31c075891d8b73890870db87eccaff878f7c00873abcfc873a781286ca8c49869920c38679d8ee863e8dca85e9baae85ac8cf98552cf17848e733984833e2e84554d6184515c628379858d8335bccb82912c5380f8674380bf2f298096d1e380761e008059a2527fdacc907fd0a08c7fb76cb07f4caa8d7f07cb617eb1fcf27e439ce0
  | 8, 8 => 0xa850758ba8249728a7d6ccb2a7b45779a787170ba7325707a6c36e48a641cd3da6132c8fa5b90342a50c4a0fa4df6420a4dddfcfa4bc5e18a493f4f9a4219285a3bc95ada34944c9a31aba40a2dc573ea2856c09a22ad984a1f93924a12d1aaea1227608a11191f4a0879d3aa0580e3aa01ea3699fdffdca9f7083209f665d639e7fde839e6b37349e57715f9e3da5289ddc40279d7dd3be9d5b548d9d4346a79cc887c49cacdeca9c702a6a9c35912b9be8037b9b53d3019af4a6149ac5a49b9a24df759a1f04419a1ae87b99f3538199e605dd99a889eb9980045f99563c299953801d98a02c33988a940b9856c76d98183d3a97ac1cb9973ed5bb971b78fa
  | 8, 9 => 0xbe9151c1be33af47be137c31bde04f65bd29a123bceb6dddbc4588b9bbe65413bad1e529ba9d028bba7e2584ba6412eaba5dd02cb9c254c7b95728e1b94a71c2b917cd8fb8c5c946b8a6039ab7f3667ab7bcff6cb7304f88b6e81122b6cc9902b6ad522db5f3d32ab54ee1f2b5416367b398956eb3294770b3030af2b2fefee4b2eae545b2840b19b1c03c6db1b9b89cb12b8a76b0ba412eafe6373aafb0ccd5af18598aaedf1bd4ae13f666ad2b887facfa78fdacd12ef0ac905a35ac857047ac0707d9ac040c56ac03c689aba938e9aba80171aba72f48ab623f55ab5143c1aaf8f363aaab0016aa83b7faa9dcb0daa9167427a89c5e09a87d0737a854886d
  | 8, 10 => 0xd170931fd134612bd0a58c92d0a04b2cd0198869cf7e006acf539ec1cf2bfc21cd75390ecd3d5fe9ccf611f9ccaea0ebcc5e2bf6cbc2a3a1cb9ed109cb61fcc4cb56f0a8cb4cccc0cb0bf4d2caff024acaea6e3dcacc134fcaada87dcaa8a944ca6f605dca247a61c95ae30ec9544dabc93813c2c88e04d1c8056c20c78ef939c749d4ecc6961c3bc5d12534c5b466f5c5abd254c56e85b2c4fea445c4d96a24c4c3a943c3c94e1ec35c2706c31a71ffc2e1d632c2838668c267a10bc25b793ec24a4dcbc2054b3fc1c961a3c1c7c6d9c1c2c016c1a17268c1162fb5c05ae385c0277fcec01f313fbffa6377bf203be4bf05185fbf043721beaa9bedbe91cc00
  | 8, 11 => 0xe945017fe815afe5e7b46f4be7a23e5ee7919837e7484ecae646e807e60659a2e5b9d19ce548998ee5439b84e4fa4eb6e4f1973be4ee52bee3e7eb29e3db6be9e27ec387e1daa23be15a8946e145aa89e11b01c6e10884fde06c94e1e052c65fe04b7191dffc3c88df995cf2df7e4a35df333469deea97d0ded08536dec9a6b6ddcd7784dd2676c2db9cc1d4db1f1e4fdb1011a3da3e4308d9ce1a0cd980a4dad92f797bd909a4cbd8bf007fd76b586dd7575791d744e4e4d70629ebd6d9413cd64c5e49d5a17579d56e1b5dd53e2f9dd513ef94d4faffb6d4950c5cd46d5c29d4289873d4029aa7d3360f72d303e22ad2ef3c3dd2e7ae7fd292fa8ed18f0176
  | 8, 12 => 0xfc959272fc53be82fc481500fbd7cab9fbb7c077fba678c4fb7f6cb6fb443382faea3f8cfa3b72c5f886cad6f80e543ff7965a78f7705476f6b1a46cf5fca222f5d284e5f5b7f4c5f589f083f52ca743f4ea3e47f4d53b27f4a87c20f43ab31cf3f7ad9df3c5772ef3b5d1abf2d80fa1f2d2750bf284aa95f27bd459f2721ab8f2355aabf1b3c92ff1551f9cf110d2ecf0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbff09436cef08bbb4af023cf4befced22eef8f5aa1ef602a22ef56e089ef463ff4ee9ef714ee573222ee43f5cfed4cb68cec02065ceb9a0147eb693e5beb5d2db6ea6b2033ea5ac554ea52f08fe9f35729e9c11186e98519f3e955a311
  | 8, 13 => 0xffa1947eff8781e4ff1600c5fe1aa226fe02d276fdcbb131fd3f6a72fcfd74c7
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c9544dabc56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d51755fe34d8b8bdc475dbbe84328eb013f2081f13dd5d1c136c21e2330be63352efa42272a92cbe4227957f719d9378513753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffffffff0a0f0a00000000000000000cccc0000cccc0000cccc0000cccc0000aaaa8888aaaa8888aaaa8888aaaa8888ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00cccc8888cccc8888cccc8888cccc8888aaaa0000aaaa0000aaaa0000aaaa0000fffffffff0f0f0f00000000000000000
  | 0, 1 => 0xff00ff00ff00ff00ff00ff00ff00ffaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a033333333333333333333333333333333eeee0000eeee0000eeee0000eeee000088888888888888888888888888888888ffff0000ffff0000ffff0000ffff0000ccccccccccccccccccccccccccccccccaaaaaaaa00000000aaaaaaaa00000000
  | 0, 2 => 0xffff0000ffff0000ffff0000fffffffffffff0f0f0f0fffffffff0f0f0f0aaaaaaaaafafafafaaaaaaaaafafafafaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccc8888cccc8888cccc0000cccc0000ffffffffffffffff0000000000000000
  | 0, 3 => 0xcccccccccccccccccccc0000cccc0000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccccccccccc0ccc0cc00cc00cc00cc00000000000f0f0f0fffffffffffffffff00000000ffffffff00000000ffffffffccccccccccccc0c0cccc0000cccc0000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffffffff00000000aaaaaaaa00000000
  | 0, 4 => 0xff00ff00ff00ff00ff000000ff000000cc88cc88cc88cc88cc88cc88cc88cc88ffffffff000000000000000000000000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5fffffffff0f0f0f0ffffffff00000000ffffffffff00ff00ff00ff00ff00ff00ffffccccffffccccffffccccffffcccccccc8080cccc8080cccc8080cccc8080
  | 0, 5 => 0xffffffffaaaaaaaa0000000000000000f0f0f0f0f0f0f0f00000000000000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee33337777333377773333777733337777ffff0000ffff00000000ffff0000fffff0f0f0f0f0f0f0f0f0f0f0f000000000aaaaaaaaaaaaaaaaaaaaaaaa0000000055555555505050505555555550505050
  | 0, 6 => 0xfffffffff0a0f0a0fffffffff0a0f0a0ffffccccffffc0c0ffff0000ffff0000ffff0000fff00000ffff0000fff00000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0000000000000000ffffffffffffffffccccccccccccc0c0ccccccccccccc0c0fffffffffffff0f0ffff0000ffff0000ffff0000f0f000000000000000000000
  | 0, 7 => 0xfc00fc00fc00fc00fc00fc00fc00fc00aaaaaaaa55555555aaaaaaaa55555555ff00ff00fc00fc00ff00ff00fc00fc00ffaaffaaffaaffaa000000000000000055555555555555555555555555555555ffaa0000ffaa0000ffaa0000ffaa0000ff00ff00ff00f000ff00ff00ff00f000aaaaaaaa88888888aaaaaaaa88888888
  | 0, 8 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f555555555f5f5f5f555555555f5f5f5fcccc3333cccc3333cccc3333cccc3333ffffaaaaffffaaaaffffaaaaffffaaaaffffffff00000000aaaa000000000000ffffccccfcfcccccccccccccccccccccaaaaaaaaaaaaa0a0aaaa0000aaaa0000aaaaaaaaa0a0a0a0aaaaaaaa00000000
  | 0, 9 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa0000000000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555000000000f0f0f0f00000000fffffffffffffffffcfcfcfcccccccccccccccccccccccccc0c0c0c00000000000000000
  | 0, 10 => 0xff00ff00fc00fc00cc00cc00cc00cc001111ffff1111ffff1111ffff1111ffffaaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0555577775555777755557777555577775555aaaa5555aaaa5555aaaa5555aaaaffff0000fcfc0000ffff0000fcfc0000ff00ff00ff00f000ff000000ff000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000
  | 0, 11 => 0xf0f00000f0f00000f0f00000f0f000000f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f05a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5555ffff5555ffff5555ffff5555ffffcccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ccccccccccc0ccc0ccccccccccc0ccc0fafafafa00000000fafafafa00000000
  | 0, 12 => 0xf0f0f0f000000000f0f0f0f000000000fffff0f000000000fffff0f000000000cccccccc33333333cccccccc33333333aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a099999999999999999999999999999999fff0fff0ff00ff00ff00ff00ff00ff00ffffffffff00ff000000000000000000ff00f000ff00f000ff00f000ff00f000
  | 0, 13 => 0xcccccccccccccccccc00cc00cc00cc00fffffffff0f0f0f0aaaaaaaaa0a0a0a0ff00ff00ff00ff00cc00cc00cc00cc00ffffffff0000000000000000fffffffffffffffffafafafaaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a00000000000000000fffffffffafafafa0000000000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f
  | 0, 14 => 0xaaaa5555aaaa5555aaaa5555aaaa55550000ffff0000ffffffff0000ffff0000aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8ccccc0c0ccccc0c0ccccc0c0ccccc0c0aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0ffffffff00000000ffff0000000000005555555555555555aaaaaaaaaaaaaaaa0f0ff0f00f0ff0f00f0ff0f00f0ff0f0
  | 0, 15 => 0xf0f00000f0f000000000000000000000aaaaaaaaaaaaaaaaaaaa8888aaaa88880f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fffffffff00000000f0f0f0f000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c00f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0afffffffffffffffff0f0f0f0f0f0f0f0aaaaaaaaaaaa8888aaaaaaaaaaaa8888
  | 1, 0 => 0xfcfcccccfcfcccccccccccccccccccccfffffffffffff0f00000000000000000ffffffffffffffffaaaaaaaaaaaaaaaafafafafafafafafafafafafafafafafaffffffff00000000ffffffff0000ffffdddddddddddddddddddddddddddddddd44444444444444444444444444444444fffff0f0fffff0f0ffff0000ffff0000
  | 1, 1 => 0xfffff0f0fffff0f0fffff0f0fffff0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffffffffffffffaaffaaf0a0f0a0ffaaffaaf0a0f0a00000000000000000fffffffff0f0f0f0ffffffffaaaaaaaaffffffff00000000ffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000
  | 1, 2 => 0xf0f0f0f0f0f0f0f0f000f000f000f000fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0f00000f0f00000ffffffff0f0f0f0fffffffff0f0f0f0ffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffffffffffffffffffffffff00000000
  | 1, 3 => 0xffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffffffff00000000000000000000ff00ff0fff00ff0fff00ff0fff00ff0fffffffff0f0f0f0f0000000000000000000000000f0f0f0f000000000f0f0f0fccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc0f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 1, 4 => 0xffffffffffffffffcccccccccccccccccccccccccccccccc0000000000000000ffffffff00000000ffffffff55555555ccccccccc0c0c0c0ccccccccc0c0c0c0cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ff0f0f0f0f0f0f0f0f0f0f0f0f0f00000
  | 1, 5 => 0xfafafafaf0f0f0f0fafafafaf0f0f0f0fafafafafafafafaaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000f0f0f0f0000000000000000fffffffffffffffff0f00000f0f00000f0f0f0f0f0f0f0f0fffff0f0fffff0f0f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0
  | 1, 6 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a005050505050505050505050505050505f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000fffffffffafafafafffffffffafafafa
  | 1, 7 => 0x33333030333330303333303033333030030303030f0f0f0f030303030f0f0f0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaafffffffff0f0f0f0ffff0000f0f00000ffffffffaaaaaaaaffffffffaaaaaaaa55554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff
  | 1, 8 => 0xffffff00ffffff00ffffff00ffffff00ffff5555ffff5555ffff5555ffff5555555500005555000055550000555500000f0f0f0f0f0f0f0f0f0f00000f0f0000ffffffffffff0000ffff0000ffff0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaf0a0f0a0f0a0f0a00000000000000000
  | 1, 9 => 0xaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa000005555000055550000555500005555f0f0f0f0f0f0f0f0fafafafafafafafaf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0fafafafaf0f0f0f0aaaaaaaa00000000ffffffffff00ff00ffffffffff00ff0011111111111111111111111111111111ffffffffffffffffaaaa0000aaaa0000
  | 1, 10 => 0xffffffff0f0f0f0fffffffff0000000000ff00f000ff00f000ff00f000ff00f003030303030303030303030303030303ccccccccccccccccccccffffccccfffff0f0f0f0f0f0f0f00000f0f00000f0f000000000f0f0f0f000000000f0f0f0f00000ffaa0000ffaa0000ffaa0000ffaaffff0000f0f00000ffff0000f0f00000
  | 1, 11 => 0xf0f0f0f0f0f0f0f0f0f0f0fffffffffffffffff555555555555555555555555555555550000000000000000ffffaaaaffffaaaaffff0000ffff0000ffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000050505050f0f0f0f050505050f0f0f0feeeeeeeecccccccceeeeeeeecccccccc
  | 1, 12 => 0xffff000000000000ffff0000000000000000000000005555555555555555ffffffffffaaffaa0000000000000000cccccfcfcccccfcfcccccfcfcccccfcfffccffccffccffccffccffccffccffccaaaaaa88aaaaaa88aaaaaa88aaaaaa88ffffffffccccccccccccccccccccccccfffffffffff0fff0fffffffffff0fff0
  | 1, 13 => 0xffff8888ffff8888ffff8888ffff88880000000000ff00ff00ff00ff00ff00ffffffa0a0ffffa0a0ffffa0a0ffffa0a000003333000033330000333300003333ffff1111ffff1111ffff1111ffff111100000000555555555555555555555555000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff
  | 1, 14 => 0xafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaf00fc00fc00fc00fc00fc00fc00fc00fcf5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f000000f0f0f0f0f0f00000f0f0f0f0f0fffee0000ffee0000ffee0000ffee0000cfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffffffffffffffffffffffff0f0f0f0
  | 1, 15 => 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0ffffffff55555555ffffffff555555555555555500000000555555550000000000000000ffffffff00000000aaaaaaaafcfcfcfcfcfcfcfcccccccccccccccccc0c0c0c0c0c0c0c00000000000000000eeeecccceeeecccceeeecccceeeeccccffff0000ffff0000ffff0000cccc0000
  | 2, 0 => 0xcc00cccccc00cccccc00cccccc00ccccfafafafaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaa88888888fffffffff0f0f0f0ffffffffffffffffffff0055ffff0055ffff0055ffff005500000000000000003333333333333333fffff0f0f0f0f0f0ffff000000000000
  | 2, 1 => 0xffaaffaaffaaffaaffaaffaaffaaffaafffff0f0ffff0000ffff0000ffff0000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffffffaaffaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ffffffff0000ffff0000ffff0000ffffffffc0c0ffffc0c0ffff0000ffff0000
  | 2, 2 => 0xf0a0f0a0f0a0f0a0f000f000f000f000ccccccccccccccccccffccffccffccffffaaffaaff00ff00ffaaffaaff00ff000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0aaaaaaaaaaaaaaaaaaaaa000000000000ffff0000eeee0000ffff0000eeee0000f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f000
  | 2, 3 => 0xffff000000000000ffff000000000000000000000000000000000000ffffffffaaaaa0a0aaaaa0a0aaaa0000aaaa0000f0f0f0f0f0f0f0f0c0c00000c0c00000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f000000000ffff0000ffff0000ffff0000ff0000000055ffff0055ffff0055ffff0055ffff
  | 2, 4 => 0x3333222233332222333322223333222233333333333333333333000033330000fffffffff0f0f0f0ffffffffa0a0a0a000000f0f00000f0f00000f0f00000f0ffcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f00f0f0f0f0f0f0f0f0f000f000f000f00aaaaaaaaaaaaaaaaaaaaffffaaaaffffffffffffffff0000ffffffffffff0000
  | 2, 5 => 0xffffffffa0a0a0a0ffffffffa0a0a0a011111111333333331111111133333333ffffffffffffffffff00ff00ff00ff00ffffffff555555555555555555555555f0f0f0f0f0f0f0f0f0f0f0f0f000f000ff00ff00ff00ff00ff33ff33ff33ff33aaaa8080aaaa8080aaaa8080aaaa808033333333333333333300330033003300
  | 2, 6 => 0x33223322332233223322332233223322afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affffffffffffffffa0a0a0a0a0a0a0a0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffffffffffff000000000f0f0f0f
  | 2, 7 => 0xf0f0f0f0f0f0f0f05050505050505050aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00f0f0f0f0f0f0f0f08080808080808080f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f0fff0fff0fff0fffffffffffff0fff00000000000000000ffffffffcccccccc0000000000000000
  | 2, 8 => 0xfffffffff0f0f0f0ff00ff00f000f00000000000f0f0f0f00000000000000000ccccc0c0ccccc0c0cccc0000cccc000055555555555555555555ffff5555ffffff00ffffff00ff00ff00ffffff00ff00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffff0000ffff0000ffaa0000ffaa0000fffff0f0f0f0f0f00000000000000000
  | 2, 9 => 0xf0f0f0f0f0f0f0f0f0fffff0f0fffffaaaa8888aaaa8888aaaa0000aaaa0000aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a80f0f0f0f0f0f0f0f0fff0fff0fff0ffffffa0000fffa0000fffa0000fffa0000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffff0000ffff0000eeee0000eeee00000f0f0f0f0f0f0f0f0f0f0f0fffffffff
  | 2, 10 => 0xeeee0000eeee0000eeee0000eeeefffffffff0f0f0f0ffffffffc0c0c0c0ffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f00000f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cfafafafaf0f0f0f0000000000000000055555f5f55555f5f55555f5f55555f5f
  | 2, 11 => 0xaaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaa00000000555555550000000055555555555555555555555555555555ffffffffccccddddccccddddccccddddccccddddaaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0fffffffff0f0f0f0ccccccccc0c0c0c0
  | 2, 12 => 0xfefe0000fefe0000fefe0000fefe0000fffffffffcfcfcfc0000000000000000ff33ff33ff00ff00ff33ff33ff00ff00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0ff00ff00ff00ff00ff00ffffff00ffffffffffff0f0f0f0fffffffffffffffff5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f
  | 2, 13 => 0x55005500ff00ff0055005500ff00ff0f0f0f0f000000000f0f0f0f00000000fffffffff0f0f0f0fffffffff000f000fcfcfcfcf0f0f0f0cccccccc00000000ffffffffffffffffc0c0c0c0c0c0c0c0fc00fc00fc00fc00cc00cc00cc00cc00f0f0f0f0f0f0f0f0a0a0a0a000000000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0
  | 2, 14 => 0xafafafaf0f0f0f0fafafafaf0f0f0f0f00ff00ff00ff00ff00ff000000ff0000fffffffffcfcfcfcfffffffffcfcfcfcf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050f0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000
  | 2, 15 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00ffffffffffffffffaaaaaaaa0000000000000000000000000f0f0f0f0f0f0f0f00ff00ff00ff00ff00cc00cc00cc00cceeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaccddccddccddccddccddccddccddccdd0000ffff0000fffffffffffffffffffffcfcfcfccccccccccccccccccccccccc
  | 3, 0 => 0xcccccccccccccccc5555555555555555fffffffffffffffff0f0f0f0f0f0f0f0f0f0000000000000aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050fffffffffffff0f0fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0a0a00000a0a00000
  | 3, 1 => 0x33333333333333333333333300000000000000000000ffff0000fffff0f0f0f0f0f0f0f0c0c0c0c000000000ccc0ccc0ccc0ccc0cc00cc00cc00cc00f0f0f0f0000000000000000000000000ff00f000ff00f000ff000000ff00000000000000333333330000000033333333ccccccccccccccccffffffffffffffff
  | 3, 2 => 0xffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ff03ff03ff03ff03ff03ff03ff03ff03cccfcccfcccfcccfcccfcccfcccfcccff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c033303330333033303330333033303330fcfcfcfcf0f0f0f00000000000000000f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfc
  | 3, 3 => 0xaaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a055555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fffffffffff0fff0ff00ff00ff00ff00ffff0f0f0f0f0f0fffff0f0f0f0f0f0f
  | 3, 4 => 0xaaaaaaaaaaaaaaaa8888888888888888f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0fafafafaaaaaaaaafafafafaaaaaaaaafffffffff0f0f0f0fffffffff0f00000ccccffffccccccccccccffffccccccccffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff
  | 3, 5 => 0xffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaae0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
  | 3, 6 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffccccffffccccccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0000f000f000f000f000f000f000f000ff8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ff0fff0fff0fff0fff0fff0fff0fff0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 3, 7 => 0xffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaa00000000aaaaaaaa00000000aaaaaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000ffffccccccccccccffffcccccccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaff00ffffff00ffffff00ffffff00ffff
  | 3, 8 => 0xffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc000000000000000000000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaa00aa00aa00aa00fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0aaaaaa00aaaaaa00aaaaaa00aaaaaa00a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffffffffccccccccffffffff00000000
  | 3, 9 => 0xffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff0000002222222222222222222222222222222233330000333300003333000033330000fff0fff0fff0fff0ff00ff00ff00ff00ffff0000ff000000ffff0000ff000000
  | 3, 10 => 0xffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeff00ff00ff00ff00ffffffffffffffffffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafaf0f0f000f0f0f000f0f0f000f0f0f000ffffaaaaffffaaaa0000000000000000
  | 3, 11 => 0xa0a00000a0a00000a0a00000a0a00000fffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cccc0000ffff0000cccc0000
  | 3, 12 => 0xff55ff55ff55ff55ff55ff55ff55ff55f0f0f0f0f0f00000f0f0f0f0f0f00000eeeeeeeeeeeeeeee0000000000000000fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfcf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0000000ff000000ff000000ff000000ff00000000ffffffff0000000000000000
  | 3, 13 => 0xfafa0000fafa0000fafa0000fafa0000ffffffffffaaffaaffffffffffaaffaaffffff00ffffff000000000000000000ffffffffffffffffffaaffaaffaaffaa33333333333333330000000000000000ffffffffffffffffcccc0000cccc0000ffff0000ffff0000ffff00000000000033333333000000003333333300000000
  | 3, 14 => 0xffff0000aaaa0000ffff0000aaaa0000fff00000fff00000fff00000fff00000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfc00550055005500550055005500550055
  | 3, 15 => 0xffaaffaaffaaffaaff00ff00ff00ff00fffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffc0c0ffffc0c0ffffc0c0ffffc0c0fafafafafafafafa00000000000000000000000000ff00ff0000000000ff00ffffffaaaaffff0000ffffaaaaffff0000
  | 4, 0 => 0xffffff00ff00ff00ffffff00ff00ff0030303030303030303030303030303030000000000000000000ff00ff00ff00ffffffffffffffffff8888888888888888ffffccccffff0000ffffccccffff0000fffffff0fffffff0fffffff0fffffff0f0f0f0f0f000f000f0f0f0f0f000f000fff0fff0fff0fff00000000000000000
  | 4, 1 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafaf0f0f0f0f0f0f0f0ececececececececececececececececfffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00ffff0000ffff0000aaaa0000aaaa0000
  | 4, 2 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000ffaaff00ffaaff00ffaaff00ffaaff00ffffffffcccc0000ffffffffcccc0000aaaa0000aaaa0000000000000000000000000000cccccccc00000000ccccccccfcfcfcfcfcfcfcfc0000000000000000fffffffffffffffffff0fff0fff0fff0
  | 4, 3 => 0xffffffffffffffffffffff00ffffff00aaaaaaaaaaaa0000aaaaaaaaaaaa0000fafaaaaafafaaaaafafaaaaafafaaaaaffffffffc0c0c0c0ffffffffc0c0c0c0eeeeeeeeeeeeeeeeccccccccccccccccfff0ff00fff0ff00fff0ff00fff0ff00ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fffafffafffafffafffafffafffafffa
  | 4, 4 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10030300b00140a00c09020075010030180500140400c02004005
  | 6, 0, 0 => 0x1003048200041060100a00c1f04c0060100a00c1e04c0060100a00c1d04c0060700a00c0904c1b60100a00c1a04c00602803064090601060280302413060006010030241305c0060580400c060141060100a00c090540060100a00c090500060100a04c0d03c00601003048110041060100a0240e03c0060100a00c0e034006
  | 6, 0, 1 => 0xcc0400c120300b60100a00c3204c006010030300b0402e60103100c0904c30602803024080bc2e60100a00c2d02c00601003048010b0106010030480904c2b6028030a8090a42560100a00c090a00060100a09c0904c0060100a00c2604c00608c030241305c2560100a00c0909010608c0a0880904c1060102100c0604c006
  | 6, 0, 2 => 0x10030240e05c00602803024290942e602803048090f81060100a00c0204c0060100a0f40904c00602803048090603c6010120080103c106010030243b05c0060103a00c0904c00607004028030241360100a0e40904c006010030480c0e01060dc0a00c090201060103600c0904c0060103500c0904c006028030d00904c106
  | 6, 0, 3 => 0x100a00c0911800608c0a00c09100256010030484504c1060104400c09004006028030243b06c006028030241310c2e60100a00c4204c0060cc0400c120080160100904c0f05c0060100a00c0904c0060100a00c0910400601003008010402e60100304c0d05c0060100a00c09100006010030300904c0060100a0fc0904c006
  | 6, 0, 4 => 0x105200c0904c0060100a1440904c0060100a00c0914000607004028030243b6028030241813c4e6010031340904c106130030480904c1060100a00c120244b602803024131282560100a00c4904c4860cc0400c120180560280904c0f06c006010030300b11c10601003018050402e60280304c0d06c006028030240e06c006
  | 6, 0, 5 => 0x100a00c090380060100a00c5a04c10600c120300b06c1060100a00c5904c006028031600904c006010030080111c106070040280904c0f60100a0245704c0060100a00c090ec006010030480b1581060100a00c09154006070040280304c0d601003048061501060100a00c0904c07607004028030240e6010030480914c106
  | 6, 0, 6 => 0x1980a00c0904c006010030180511c106028030486504c1060100a00c091900060100a00c1218c10608c0a1880904c10608c0a00c090ec25608c0a00c0904c6160100a0241303c0060100a00c130340060106017c090501060100a00c5e0241360100a00c0917410601003048021701060100a00c1204c5b602803024180b84e6
  | 6, 0, 7 => 0x100a00c6f04c0060100a00c091b84e60100a0246d04c00600c0904c1706c006028030480904c6c60100a00c091ac6a60100a00c090386960100a00c090140060100a1800904c00608c0a0241303c2560100a00c0904c68608c0a00c130342560100a00c090a40060280319c0903800600c120080106c1060580400c0c02c106
  | 6, 0, 8 => 0x700400c0904c17601003048091dc1060100a0243b03c0060107600c120241360100a00c091d40060100a00c3b03400602803024400942e60100a00c7404c0060100a00c091cc0060580400c020041060287200c0904c00600c120180506c1060100a00c1202471601003024131c0106
  | 7, 0, 0 => 0x100a00c1220881041c3305804028030240e70108000c0904c101fdc04028790241303c2e70100a00c120247e041c04028031240904c0070100a00c0904c7d041c04028031f00904c2e70cc04028030247b04dc0402803024131e81070100a00c0204c47041c04028120240e03c10708c0400c0904c17041c0402803048060141070100a00c7904c0d0b9c0402803048091e0107
  | 7, 0, 1 => 0x2280a00c1202408041c0422403048091408870100a00c1221c13041c0400c120081305c1070100a00c1202415041c160100a00c0904c867010030300904c47041c0402803048092144e70cc04028030a80904dc04028030a8090a41070100a00c1202414041c04028032100903810720c0a00c1202413041c04028030243b0402e70100a0fc0904c47041c04028030480904c007
  | 7, 0, 2 => 0x100a00c12024850f1c33058040280904c0f70cc04028032380904dc330100a00c0904c4f70100904c4703c17041c8d0100a00c79024137010890280302413001c040fc120241305c1070100a00c13034250b9c040288c00c0904c1070588b0100a00c0904dc33058040280304c0d70cc0402803048090edc0400c130344705c1070103a00c1902413041c0a00c120b40b06c107
  | 7, 0, 3 => 0x10032540904c17041c1c0100a00c0904c1072400a00c120243b095c940100a00c090ec1070100324c9204c17041c04028032440904c1070100a180120243b041c0400c120241305c107058040280307c13041c160100a00c1e04c1070100a00c7902413001c90028030a80904c2570108f00c5f1d013041c160280319c0904c0070100a0241303c250b9c0a00c12024180404e7
  | 7, 0, 4 => 0x108900c1202413279c040e8030482604c1070100a2741202413041c0402803024130409c70100a00c0904c9b001c0a00c090ec4706c107010030489a04c99041c04028091b47b04c1070100a00c0904c98041c0400c970241305c1070100a00c0904c00139c160102100c0604c1070100a00c09038100b9c00010030241305c0060100a2580302413001c0a1c80304809140107
  | 7, 0, 5 => 0x58040282702413041c040c40a00c0904c007058040280309813041c04028030480904c8672940a00c1202413041c0402803024a404c0070100a00ca304ca2041c04028030241526c1070100a00c0904ca1041c04110030240111c1070100a00ca002413041c040280304c0d0402e70100a00c0904c9f041c0400c1202402004107234040280302413095c330100a00c120240e7
  | 7, 0, 6 => 0x10a90280302413041c23028030480904c2570100a00ca804c0d041c0001003048060141060100a00c121bc3b041c160100a00c0904c69722c04028030480904dc04028120246d0ec1070cc040280304813035c0422403048090ec8870100a00c120a40d041c03048090ec1706c1070580319c0904c17041c3a00c120241306c107058040280302428041c160100a00ca704ca67
  | 7, 0, 7 => 0x100a00c120140d041c040280317c0904c007010030480904c56041c33010030241311c1770104400c120245c041c0400cb4024132cc1072c80a00cb104c47041c0400c0904c1726c1072c004028030240e041c0400caf0241305c1070100a00c092b8102b5c23028030241306c1070100a00c0904c102b1c040280302413040ab70100a00caa024130b9c04028120242903c107
  | 7, 0, 8 => 0x100a00c121d03b041c04028120240503c1072c804028121b413041c0a1c803048090ec1070100a00c12024bc041c0a00c120081306c1070100a2ec0302413041cb80cc04028030243b72e80a00c120200d041c0402803048092e41072e004028032dc0904dc9002803048130342570100a00c9507c13041c8d0100a00c0904c1070100a00c092d8b5041c940100a00c13034107
  | 7, 0, 9 => 0x10c600c12024c5041c040280302413310107010c300c120243b041cc20100a00c12024c170100a00c0904c10301c0a0fc120241306c1072e80a048090200f041c0402803048132fc10705804028030b40b041c90028120241303c2570100a00c0904c10001c0402803024132f81070280304c0d11c1b041c940100a0241303c1070100a00c0904cbd041cb200c122c41305c107
  | 7, 0, 10 => 0x5804028030243b001c0a00c932481306c1070100a00c12024131a5c04028030241332c1070100a09c9502413041c0422403048130348872e00400c0904c17041c03048130341706c10732804028121bc13041c04028030480b3241070100a00c1202428041c0402803048093204e70280904c4703c1b041c0431c0a00c0904c0070108f00c5f02414041c030480c0241306c107
  | 7, 0, 11 => 0xcc0402803048090a5c160103500c0904c1070100a00c0914047041c0400c12024013381070280325c0904c1b041c330100a00ccd0241370100a00ccc02413041c04224120241303c8870100a00c84024b6041c00028030241306c0060cc0402803024130b9c120241303c1706c107028032540904c1b041c0402803024290402e705804028030c813041c040280329c0904c007
  | 7, 0, 12 => 0x2400a00c0904c250b9c0400c120245005c107058040283902413041c0402803048d404c1070100a00c0904cd3041c0a00c090ec1b3481070100a00c09014100b9c0402860024130402e70287200c1204c0d041cb80cc040280304c0d7010030480904cd1041cca0100a00c0904c007010030482d0300b041c0423cd000c0904c1070108000c5f02413041c04028030480933c107
  | 7, 0, 13 => 0x5804028030240e001c0402822048090ec1070cc940100a00c0904dc330100a00c120240570cc04028600480904dc0430c0304813034107028720480904c0f041c04028033601311c10735c040280302413041c4400c120240106c1072e0330100a0241303dc16010030243b05c1070100a0480904cd6041c160103a00c0904c1072e80a00c09020100b9c040280324813354107
  | 7, 0, 14 => 0x380040280302413001c2302803024130402570cc0a00c0904c4706dc04028030241337c1070100a00c12024de375c0430c120241303c107010dc00c1202401041c0a00c0904c1b26c107058040283d02413041c040280302413000a67010db00c1202413041c0a00c12024133681070ccba0280304809021cba0100a00c0904c0072400a00c1202429095c040280302413364107
  | 7, 0, 15 => 0x58040280300813041c160100a0241303c0070100a00c8e02413001c0402803048e404c1070100a00c6f04c100b9c04028091b4130402e70100a38c0302413001c0422403024132202e70100a00c12024e2041c04028120ec0d03c10700c0904c1706c100b9c0402803048e10ec1072e00402803024bc041c0400c123601305c107058040280304c0d001c0402803048090ec007
  | 7, 1, 0 => 0x10030a80904c17041c043ac030480904c107058040283f02413041c0402803048093a8107010030480904ce9041c16010030240e05c1070cc04028030486f04dce800c120241339c1070100a00c090ec47041c330100a048091b41370100a00c12024e6139c04028030480904ce570100a00c092144f139c0400c091ec1305c1070cc030480904c1706dc040d4030480904c107
  | 7, 1, 1 => 0x10ef00c1202401041c04028031d0130402e70280904c0f06cd2041c00070040280302413608c040280302440041c0a1c803024130402e70108f0280302413001c160100304c0d05c10701003048090ec17041c0402812024133b81072e00a00c0904c1b041c04028030481f140107010ed00c1202401041c16010030300904c1070280304c0d06cd2041c0400c12018133b0107
  | 7, 1, 2 => 0x100a00c1202454041c0a00c12024180ec1070100a0480904cf5041c230100a00c0904c107010c300c0904c100b9c330287200c12024137058040241303c17041c0400c8e0241305c1070100a00cf40243b041c0400c0904c4f05c1070100a00c0904cf3041c043c8030480904c1070100a00cf102413041cf00100a00c0904c0070100a00c120240e001c040282204813034107
  | 7, 1, 3 => 0x28030480904cfc041c04028033ec13040fa702803024130604f041c33010c300c120241370100a00c0903847041c0402803048850344e701003048f901813041c0402827048091401070100a00c120500d041c043e0030480904c1070100a00c3b034100b9c0402803024f711c1070100a00c1204c0d001c8f00c5f0241306c1070100a00c12024f6041c330100a00c121d0137
  | 7, 1, 4 => 0x100a00c1303447041c0402803064090ec1070110200c1202413041c040280304813404a670100a4000302413041c16028030243b06c1070100a048092140f139c04028033fc092d81070100a048090500f041c04028123841303c1070100a00c0904c3b001c0a00c120245006c1070cc04028030483b035c04028090ec0f0402e70100a0480904c0f001cfe02803048093f4107
  | 7, 1, 5 => 0x100a00c1207c3b041c04028030481e0ec1070100a00c1202440041cca08c0a00c0904c1070100a00c0904c4a041c0400c120300904c1070100a00c09418100b9c0400c790241305c2e70110502803024130b9c04028032100904c007058041100302401041c04028030243b040ac70cc04028120243b03dc0400c120240e05c1070100a00c1202504041d030100a00c0904c107
  | 7, 1, 6 => 0x2247200c1202413221c000100a00c0904c0060110e00c0904c100b9c04028032540904c1070102100c120183b041c04028034340904c1070100a00c120250c041c040280329c7b04ca670100a00c0904c2e2b1c04028030490b0341070100a00c120250a041c8d0100a00c090ec107010030480904d09041c0442003024130402e7010030490704c17041c0400c1204c0d05c107
  | 7, 1, 7 => 0xcc16010030241305dc160100a00c091181070100a00c0904d14041c04028030480944c1070100a00c0904c0e001c04448030480904c1070cd110100a00c0904dc04028034400904c1070104400c1200801041c04028120250b03c107028030247b04c1b041c0402822024130402e702803048130600d041c33028030241306cd270290f00c1202418041c04028030243b040007
  | 7, 1, 8 => 0x100a00c0904c000b9c04464030480904c107010030480904d18041c0a00c2a0241306c1070100a00d1702413041c04028030491604c1070100a00c1229c3b299c330100a088120241370100a09c120243b041c0402803024f7040ac70100a00c0904c00121c0a0480904c1803c107010030241305c250b9c0402803048260ec1070100a454120243b041c16028030240e06c107
  | 7, 1, 9 => 0x100a00c1904c0d041c040280321c130402e74811f00c120243b041c160280304c0d06c10702803048090ec1b041c04028030243b3481070100a00c092142e139c0a00c12024134782570100a00c120251d041c0402803024140402e70100a43c0302413001c04028130340f0402e70100a00ce104c100b9c04028030251c04c1070100a00d1b02413041c04028034680904c2e7
  | 7, 1, 10 => 0x100a0241303c102b1c04028030240e0400070100a00c0904c001a9c0400c5f024134901070580a0241303c1b041c0a00c0904c4f06c1070100a00d230243b041c0411003048090041070cc040280304809051c040280304c0d040ac70cc040281204c0d03dc330100a00c1238413708c0a00c6702413041c0402803024134881070cc04028030243b0b9c040280304809484107
  | 7, 1, 11 => 0x58040280302450041cca0100a0482604c1070100a00c1204d28041c04028030481349c107234040280904c0f041c04028030250b0402e72c0040280302413001c040280304c0d0400070100a1801202414041c0400c0904c170402e70100a00c1204d26041d250100a00c0904c1070cc04028030241311dc04028030242911c107234040280304c0d041c04028030241326c107
  | 7, 1, 12 => 0x100a4a81202413041c0a00c790241306c2e7480040280302413001c04028030240511c1070100a1800904c47041c0402803048094a41070cc04028030480942dc0402803024ae2d81070100a0241303c10001c0402915048130341070280302413060100b9c04028033ec9204c10702803048090381b041c33010030480904c1770100a00c1202446041c0400c120242905c107
  | 7, 1, 13 => 0x580402803024134c1d2f02803048090201074811f00c1204c0d041cb80100a00c0904c10702803048130341b041c33028030480904c1870100a00c13034d2041c0402803048134b81070002302803024130958ba028030240811c1070100a4b41202413185c0402803064090201070100a00c120252c041c160105200c0904c1072400a00c0904c47095c04028034ac0904c107
  | 7, 1, 14 => 0xcc040280904c0f0b9c2302803024130942e72e8030480902017041c0402803048134dc1074811f0480904c0f041c9000c120241305c2570100a0241303cd2041c0402803025364d41070100a00c0904d340b9c94010030241305c107010030480901417041c04180120241305c10701133028030243b041c0402803210b60341070cc040280304c0d0b9d320113100c12024137
  | 7, 1, 15 => 0x100a00c6f04c47041c0402803024134f01070100a00d3b02413041c040280307c130402e70108f00c5f02413041c0402803078130402e70100a0246d04c47041c330100a00c190241370100a00d3a02413041c040280324c0904c0070108900c0904c47221c330580a00c0904c1b700c0904c4705c1b041c160100a00c0904d3970100a210092d80f041c0402803024134e02e7
  | 7, 2, 0 => 0x100a00d4202413041c0a00c12024182d81070100a00c1202450041c04504030480904c1070cc04028030481f04dc0408403018130402e70cc04028030481e04dc160100a00c091541070103a00c120243b041c0402803024130414070100a00c123e40b041c0402803024134fc1070100a00c120253e041c330100a00c0904cac70cc042a40a00c0904dc0402803048094f4107
  | 7, 2, 1 => 0x100a4540904c100b9c0a00c0904c1b0414670105200c1202413041c230100a00c090ec1070cc04084030480604dc0a00c670241326c1070cc0402803048092f1c0402803514130402e7010030486f04c17041c040280325409140107234330100a00c0904dc0402803048740501070100a00c1202544041c160100a00c090ec107011430480904c17041c04048091b41305c107
  | 7, 2, 2 => 0xcc04029150480904dc160100a00c5904c107011330280304c0d041c0400c120301302c1070100a00d4a02413041c0402803024132d80070100a00c7404c47041c04028030480904d3070100a00ca704c2e299c0400c125240904c1070100a09c0904c100b9c0a1c8030241311c1070100a00c0904d48041c0402803098130402e70100a00d4702413041c330100a00c0904c007
  | 7, 2, 3 => 0x100a00c12024134e5c0400c121d01305c107011330280904c0f041c04028030ec0d11c1070102100c1201805041c7200c120241305c1072e033010030241305dc0402803048020ec1070100a00c120254d041c0402803024135301070114b00c1202413041c330100a09c12024137010c300c0904c47041d2047c03024130402e70cc04028030482604dc0a00c0904c1b0402e7
  | 7, 2, 4 => 0x100a0243b11c0f041c0400c12030090ec10705804028030240e041c0a00c12024080402f70cc0402803210092d9cca0103a0480904c107058940280302413041c04028030241353c1070100a0fc120243b041c0402803024133202e70100a00c120254e041c334811f00c120241370100a00c091ec13041c33028030480904c1b702803048090a41b041c330100a00c0904cd27
  | 7, 2, 5 => 0x580400c0904c17001c0a00c120240506c1070100a00c0904d52041c04028030b40b0402e7028600480904c1b041c0402803024130415170100a00c932483b041c160100a00c130341070100a00c120243b041c04224030481f04c887010030483b03417041c0402803048091541070103a00c1204c0d041c04028030a80904c1070100a00c1202550041c330100a00d23024137
  | 7, 2, 6 => 0x100a00c0956013041c330100a00c120b40b70100a00c0904c2f0b9c040280302413004007010030480904d57041c040280325c090ec1070100a00c0904c4f041c0402803024134c09b7558040280302413041c04554030241355010708c040280304c0d041c000100a00c090ec006010120243b03c17041c0402803254090ec1072500a00c0904c1b041c0423c030241354c107
  | 7, 2, 7 => 0x100a00c12024f7041cb80cc0402803024bc7028120246d04c1b041c900100a00c0904c007224030480904c1b221c04028030240604c00700c0904c1706cd2041c160280319c090ec107010030480956817041c0a1c8030481f04c107010035640904c17041c04028220241311c1070108909c1202413221cb2010030480c04c10708c040280904c0f041c040280306409004107
  | 7, 2, 8 => 0x100a00caf0243b041c04028030248511c4e70100a00c0905047041c04028130344703c107010220480904c17041c04028033841311c1070100a00c1256c13041c0400c12030130341070cc044cc0a00c0904dc0402803048090381070110f00c1203009041c04028030241311c0070100a00c120b438041c0a00c121bc1306c1070100a00c0904c6e041c160100a00c09190107
  | 7, 2, 9 => 0x101204c0d03c17041c04028032541303410701003048e104c17041c04028030241302c0070100a00c1209801041c0400c090ec170402e70103a00c0904c100b9c0400c120241305c0070287209c1202413041c040480c0241303c1070cc04028030243b11dc0a00c12024085741070100a00c090ec9b041c0402803048095701070100a00c79024130b9c000100a00c09038006
  | 7, 2, 10 => 0x580a00c670240e041c3301003048090ec1770cc040e8030480904dc0a00c121d01306c107584040280302413041cb202803048b10ec1070100a00c9704c0d041c040280321009580107010030480204c01041cb80cc0a00c0904c1b7010030480957d5e041c370100a00c0904c107070040280302413001c0400c120248505c4e7000040280304c0d00180400c120241405c107
  | 7, 2, 11 => 0x28030483b0341b041c160280319c130341070cc230100a00c0904dc04028030250b11c10702803048090a410095c040296504813034107028030480921418139c3305804028030241370100a43c1202564041c160100a00c090a4107010030241311c17041c0402803024132782e7011330280302563041c000100a0241303c0060100a5881202413041c04028950241303c107
  | 7, 2, 12 => 0x100a00d6802413041c16028670241303c1070100a00c120300b041c16028030241306c0070104400c120040d041c0402803048091901070100a00c2d02413001c0402803008130402e70100a00c090389b041c8d0100a00c0904cac7028030241306047041c0400d670480904c1072500a00c0904c9b041c160100a00c0904d6670100a00caf0240e041cb80100a00c090ec107
  | 7, 2, 13 => 0xcc040280304c0d11dc0402803024400402e700c120241306017041c0400c0c024130402e70100a00c0904c10519c040280304c0d26c10701044048090040f041c330100a00c120081370100a00c0904d69041c040283f024130402e72e00402803024130b9c04028032bc13034107058040280302405041c160100a1800904c107010030480942c17041c0a048090ec0f06c107
  | 7, 2, 14 => 0x100a00c0904c100b9c9402803024135b81070cc040280904c4703dc33010030480c0241375b4040280302413041c04028030256c04c1070100a00c095ac130b9c04028095a8130402e70100a0241303c9b041c04028030243b4fc1072c8040280302413001c0400c13034170402e70cc040283f0480904dc04028af0241303c10740c330100a00c0904dc0423c0317c090ec107
  | 7, 2, 15 => 0x10440280302413001c160100a0246d04c1070cc040280324c9204dc330100a00c120241370100a00d7102413041c160108900c0904c8870100a00c1202429041c0400c190241305c1070100a00c1202570041c1600c0904c1706c1070100a00c1f04c47041c04028030781311c1070100a0480904d6f041c3301003048130341770100904c0f05c100b9c04028033340904c107
  | 7, 3, 0 => 0x100a0480904d76041c04028030251d0402e7010030481f04c17041c0400c120781305c1075d4040280329013041c04028030480904d6670cc040280325c0904dcb80100a00c130341070102100c0604c47041c0402803024130340070100a00d7402413041c0400c0904c17040ac70cc040480904c0f05dc330100a00c950241370100a00d7302572041c160100a00c6f04c107
  | 7, 3, 1 => 0x100a00c0921413001c0a00c120248506c4e70100a00c125e813041cb80100a0241303c10702803048090501b041c0a048130340f06c1072340400c0904c17041c0402803024130003075e404224030480904dc04028d000c0904c0070100a00d7804c100b9c0a00c090ec1b0402e70100a00c095dc13041c0a00c120241306c0070100a00c123603b041c0402803048a704d387
  | 7, 3, 2 => 0x100a4b40302413001c04028030247b0ec1070cc0a00c120243b06dc330580a00c67024137010030241305c10001c0402812024135f0107010030497b02401041c0400c12018130141070104400c09004100b9c040280329c1311ca670100a00c1902485041c04028270241311c1070100a00c2604c47041c940100a00c0904c1070100a4540904c47041c040280304809014107
  | 7, 3, 3 => 0x10270480904c17041c04028030a8090ec107010030482604c17041c0402803024136001070100a00c120257f041c0402803048095f84e7011150480904c17041c330104400c120240170100a00c0904d7d0b9d2047c030241311c1075d4040280302413001c0a00c0904c4706c10705804028031d013041c160100a00c091cc1070108f00c5f04c0d041c04028030480958c107
  | 7, 3, 4 => 0x618040280304809215c0400c0904c17348107058040280302475041c1c05804028030241370100a00d8502413041c160100a00c3b0341070100a00c1202584041c330100a00c0904c9b70000400c120300b041804028030480960c107608043400302413041c04028036040904c1070100a00c121400d041c0423c5f0241303c1070cc04028032bc0904dc0400c1229c1305ca67
  | 7, 3, 5 => 0x100348c0904c17041c160100a0243b03c1070100a00c8e0243b041c04028030244f0ec1070108900c9502413221c040298a024130402e701003210092d817041c04028120245003c1070cc0400c0904c170b9c04028030241300088702803048b104d89041d880100a00c1261c1372c80a00cb104c100b9c040840a00c0904c0070108900c1202413221c030480904c1706c107
  | 7, 3, 6 => 0x100a048d804c0f041c0400c0904c1734c1070cc04028036400904dc04028030642604c1070100a00c1204d8f041c04028032380904c2e70280304c0d06c100b9c0400c12024136388870100a00c0963413041c0402803630130402e708c0a00c0904c1062dc040290f00c123601070100a00c971bc13041c04028030b40b11c1070ccb202803048b104dc040280304802004107
  | 7, 3, 7 => 0x100a0247b04c0f041c0a00c0904c1b040ac70cc0a0480904c0f06dc0402803048136481070100a00c091ac13001c160100a00c0e0341070287200c9502413041c0a00c190241306c1070100a00c1202473041c0400c120b40b05c1070100a00caf024b6041cb80cc04028030241370100a00c7b04c0d041c3302803048130341b70280904c0f06c100b9c040280302413041917
  | 7, 3, 8 => 0x113300c0904c17041c160100a00c0904c0070100a00c09140100b9c8d028030241306c1070cc0423c0317c0904dc040282a0241303c1070100a00c1265013041c0402803048091d410707004028030480904dc04028030483b034107028030481f04c1b041c0a00c120781306c10705804028090380f041c040280364c0904c1070100a00c790243b0b9c04028030a813034107
  | 7, 3, 9 => 0x103a00c0904c47041c1602803024133481070100a00c0904c17001c330100a00c120245070100a00d9602413041c230100a00c0904c007058040280302415041c0a00c0904c1b040007058040280302485139d820100a00c0904c007058040280302414041c160100a04c0d03c1070100a00c8e04c0d041c2100c120181306c1070100a00c1313c0d041c04029950480904c107
  | 7, 3, 10 => 0x100a1880904c100b9c0402803360130402e70100a6640302413001c0a00c1229c1306ca67028270480904c1b041c0423c6017c0904c107028030482604c1b041c046600a00c0904c1070100a00c090ec250b9c0402803024131842e70100a00c0904d972b1c040288e0241303c1070100a0241313c0f041c3305804028030243b7010030243b11c17041c0402803048092142f7
  | 7, 3, 11 => 0x690040280302413041c16010030241305c1070cc0a00c0904c1b0b9c00010030480200410601003049a304c17041c04028030480e0341070cc0402803048d804dc04028030249204c007010030480904da2685da04140a00c120241370100a00c120259f041d1f00c12024136781070100a00d9d02413041c0402803048096701070100a00d9b02413041c04028036680904c107
  | 7, 3, 12 => 0xa00c84024b606c107
  | 8, 0, 0 => 0x100a00c840241311c1080100a00c930489204c1080100a00c126980904c1083280a00c120241306c1080100a00cfb024130402e80100a00c12024130402f80100a00c12024133b01082c80402803048090ec10805804028030241326c108010030480957c1305c10800004028220480904c1070100a00da50480904c1080580402803024130404e80100a00c0904c3b11c1080100a47c03048090ec1080100a0480904c4703c108
  | 8, 0, 1 => 0x100a00c126a00904c1080104402803048090ec1080100a00c0904c010402e80100a00c1225c0904c1080000402803048092144e7000040280304809050107000040281204c0d03c1070000402803048e104c107010030480904c3b05c10800004028030243b0402e70100304809018130041082c804028030482d04c10800004028030480904c0070100a00c122540904c1080100a00c120241369c1080580402803024a404c108
  | 8, 0, 2 => 0x100a00c123e40904c1080cc04028030480904c0180100a6ac030480904c10800004028030241311c10701089028032540904c108028030480904c1b040a680100a00c092b8130402e8010030480904c1739c1082e80a00c120241306c10801021028030480604c1080100a00c12025aa04c10801003210120241305c10801089028030480904c108000330100a00c120243b70100a00c120243b0341080100a00c126a40904c108
  | 8, 0, 3 => 0x100a00dae0480904c10862004028030480904c1080100a00c1202413638108058040280317c0904c108028e300c120241306c1082400402803024130402e86b404028030480904c1080100a00c12024850ec1080100a00c09018130402e8010030480904c175781080100a00c790480904c1080580a00c1219c0904c1080100a00c120b4130341080100a00c12025ac04c1080100a00c120253604c1080100a43c030482d024108
  | 8, 0, 4 => 0xcc900100a00c120241384800a47c030480904c1080100a00c120241339810800004028030480942c1072400402803048090a41080100a00caf0480904c1080100a00c12024130404e80cc0402803048090181380100a00c092141313c1080100a43c030241311c1080100a47c03048130341080100a4b403048090ec1080000400c120241305c1070100a00c0904c470402e8011af028030480904c1080100a0482d0241303c108
  | 8, 0, 5 => 0x10032d0120241305c1080100a00c12024135741080100a00c1202413688108000040280304c0d0402e72c804028120241303c1080110f00c120241305c1080100a00c0904c0b0402e80580431c0a00c0904c108010030480904c170402e80100a00c12024130409e80000a00c12024130601070100a47c120241303c1080100a00c12024135801080cc04028030480904c4782c80402803048130341080100a00c120241326c108
  | 8, 0, 6 => 0x25004028030241311c1080100a00c12024136cc108000330100a00c1204c0d7000040280904c0f0402e70100a00c120243b040dd8058040280329c0904c1080cc04028030480904c0b80100a00db20480904c1080100a00c120243b0408880104402803048130341080100a6c4030480904c1080100a00c126c00904c1080102102803048090ec1080100a00c12024130403c823c0a00c120241306c1080100a00c12024012d8108
  | 8, 0, 7 => 0x4028030481f04c1070100a00c2d024130402e800004028030481e04c1070100a00c126d00904c1080100a00c1217c0904c108328040292d0480904c1080100a00c12214130341080100a43c03048092141080100a00c0904c100b98b8000040280302413040ac72e004028030480904c108000330100a0480904c0f70100a00c123840904c10801044028120241303c10800004028030640904c10700016028030241306c107
  | 8, 0, 8 => 0x100a00db50480904c1080100a47c03024130402e80104400c120241300410800004084030480604c1070cc04028030482d0241380100a048092141303c1080100a00c120256b04c1080cc044140a00c120241380008d0100a00c0904c1070100a43c030640904c108028030480904c3b06c1080100a4b403048130341080100a00c12024130e010848004028030241311c108328160100a00c0904c1080100a00c0904c0811c108
  | 8, 0, 9 => 0x100a00c12024136241082c80402803024130402e8011be028030480904c108028030480904c1b6f41080100a00c126f00904c1086ec04028030480904c1084800400c120241305c108011ba028030480904c108010030480904c0805c1080100a00c126e40904c108011b800c120241305c1080100a00c12024136dc1080108f00c1217c0904c10802803210120241306c1080000402803024130400070100a00c126d80904c108
  | 8, 0, 10 => 0x100a00c1204c0d0408880100a00c930241311c108380160100a00c0904c1080100a00c120243b20410868004028030480904c1080000402803048a704ca670100a00d73048090ec10801021028030481303410800004028030482604c10700004029150480904c107058040280302413040a680cc040291f00c12024138011bf028030480904c108058ba0100a00c0904c1084c8330100a00c120241382340402803024130402e8
  | 8, 0, 11 => 0x100a00c0904c0d0402e80100a0480904c0f0408880100a00c120243b05c1080100a0e8030480904c1080100a00c12024134d41080100a00c125ec0904c10801021028120241303c1080104402803024130402e80012047c030480904c10770004028030480904c1080000a00c120241306c10705804028e300c0904c1080000402803024133481070100a00c1229c0904c1080580402803048090ec1080ccb20100a00c12024138
  | 8, 0, 12 => 0x28030480904c1b0402e80cc04028030480904c0d80cc0402803048b70241380100a00dc30480904c1080100a00c12024137081080100a00c12024137041080cc041100a00c120241380100a00c120243b06c108000040280348c0904c1070100324c120241305c108308330100a00c120241380108902803048091401080100a43c030482604c1080cc040293100c120241380000402803210092d8107000330100a00c0904c2e7
  | 8, 0, 13 => 0x100a00c120240102c1080100a71c030480904c1080100a4b403024130402e80100a00c1202413041c680100a00c0904cb611c1080100a00c120247b04c108028030480904c1b7141080100a00c12024920ec1080cc04028030241311c1080100a00c09214130402e80100a00c12024134901080290f00c120241306c1080100a00c12024137101080100a00c12024135f41080100a00c12024b10ec1080100a00c1202413040ad8
  | 8, 0, 14 => 0x100a00c1204c0d72810848004224030480904c1080100a724030480904c1080100a720030480904c1080100a00c12024133041080cc040292d00c120241380100a00c120a80904c1080cc0400c120241305c1082e804028030480904c1080100a00c0904c100b8fa83c0160100a00c0904c10805804028030480903810800004028030482d02c1070cc0402803048092141380100a00c120241354c1080580423c0a00c0904c108
  | 8, 0, 15 => 0x100a00c1204c0d05c1080100a00c1202413041d080100a00c0904c102202e80102102803024130402e80100a73c030480904c1080100a00c120300904c10873804028030480904c1080100a00c127340904c1080580402803048130341080100a00dcc0480904c1080100a00c12024134781080100a00c120241372c1080100a00ca30241311c1080100a00c120241337810838004028030480904c108010030480904cb605c108
  | 8, 1, 0 => 0xcc04028030480904c8880108902803048090ec1080100a00c1204c0d06c1080100a00c12024136781080cc040840a00c120241380100a00c0904c47288108011d4028030480904c1080100a00c12025d304c1080100a00dd20480904c1080580402803024130ec108000044cc0a00c0904c1070100a00c127440904c10805804028120241303c1080100a00c8e0480904c1080100a00c120241313c1080100a00c1202413140108
  | 8, 1, 1 => 0x75c04028030480904c1080102102803048090141080100a00c12024132d41080108f028030480904c108010030480904c172cc1080100a00dd60480904c1080100a00c79048090ec1080100a00c0904c0111c1080100a0480904c0f06c10805804028032100904c1080100a00c122080904c10800004028030243b11c1070100a00c12024852d81084800a00c120241306c1080100a0480904c0f05c10875404028030480904c108
  | 8, 1, 2 => 0x230100a00c0904c1070100a00c120255f04c10801044028030480900410824004028030241311c1080280324c120241306c1080100a00c090181311c1080100a4b4030486f04c108010030489a0241305c108000160100a00c0904c1070100a00c790480904c2e8010030480904c0105c1080100a00c120243b0404e83c004028030480904c1080000400c120243b05c1070100a25803048090ec108000040e8030480904c107
  | 8, 1, 3 => 0x4028030480204c1070100a00c0904c170402e801089028030481303410808c0402803024130402e82400400c120241305c1080100a00c12024130ec10801003048090181305c108058040290f00c0904c1080580402803024130402e80100a00c120243b0402580100a760030480904c1080100a00c12024130406180100a00c0904c100b87f80100a00c12024131701080110f0e8030480904c108058040280302413038108
  | 8, 1, 4 => 0x76804028030480904c1080100a00c79048130341080cc04028030480904c17801089028120241303c1080100a00c12024133541080100a00c12024136f41080100a00c0904c1b0402e80cc0a00c120241306c1080100a00c1202413404108011d9028030480904c1080100a00c12024130942e80100a00c840480904c108000040280304c0d11c1070100a00c0904c0b11c1080cc160100a00c12024138010030480904c4705c108
  | 8, 1, 5 => 0x100a1e4120241303c1080000400c1204c0d05c1070100a25803048130341080cc04028030480904c1b80100a00c09248130402e8010030480904c0b05c1080108002803024130402e80100a00c120241357810877404028030480904c108000040280904c4703c1070100a00c1217c090ec1080000400c120300904c1070100a00ddc0480904c108028030480904cb606c1080100a00c092c4130402e80100a76c030480904c108
  | 8, 1, 6 => 0x100a0480904c0f0404e80100a00c12024137841080100a00c2d0241311c1080100a00c1202413038108028030480904c1b041e08000000100a00c0904c006000040480904c0f05c10700004028032540904c1070100a00ca70247b04c1080cc0402803048092481380100a00c120241377c1082c0160100a00c0904c108011de028030480904c108000040280324c9204c1070100a00c1204c0d0404e80cc0402803048092c4138
  | 8, 1, 7 => 0x100a00c12024137141080100a00de40480904c108010030482d0241305c1080100a00c1229c090ec1080108f0280317c0904c1080100a00cb40480904c1080100a47c030241311c108011e3028030480904c1080100a00c12024130402e80100a00c1204c0d0402580100a00c0904c47040ac8480160100a00c0904c10801155028030241311c1080100a00c127880904c108010c702803048090ec108000040280325c0904c107
  | 8, 1, 8 => 0x100a00c12025ea04c1080100a00c1217c130341080100a7a4030480904c1080111f00c120241305c1080000411003048090041070100a00c1204c0d7a01080100a79c030480904c108028030480904c0106c1080108902803024130402e822804028030480904c1080100a00c127980904c1080000a00c120243b06c1072c804028030241311c108000160280319c0904c1070100a00c1202413041e580100a0480904c0f040258
  | 8, 1, 9 => 0x330100a00c0904c4770100a7b0030480904c10825004028030480904c1080100a00c0904c0d11c1080100a00c1202413041eb800004028030241326c107010c6028030480904c10801044028030241311c1080100a00c79024130402e83280402803048090ec1080cc042240a00c120241380100a00c12024080404e80100a00c0904c475501082c80400c120241305c108058040280324c0904c10800004028032bc0904c107
  | 8, 1, 10 => 0xb202803048b104c107010c702803048130341080104400c120241305c1087b804028030480904c108028030480904c4706c1080100a00c0904c100b84e80cc04028030480961c1380cc04028031e4120241380000400c0904c170402e70100a25803024130402e82400a00c120241306c1082c80402803048a704c1082c004028030480904c10802803048090181306c1080100a00c1202413041ed80100a0485f0241303c108
  | 8, 1, 11 => 0x100a00c122a80904c1080100a00c12024de0ec1080cc160100a00c0904c1080100a4b4030241311c1080cc04028030480904c4e80100a00c120243b040a6848004028030480904c1080100a00c12024137c01080100a00def0480904c1080100a6e0030480904c10800033010030480904c1770cc040289600c12024138010030480904c0d05c1082e80402803048090ec1080100a00c092141311c108620330100a00c12024138
  | 8, 1, 12 => 0x100a00c12024130a41080112d00c120241305c1080cc04028030480904c2580100a048a70241303c108010030480904c1726410801003048092141305c108000b80100a00c0904c1070000a00c1204c0d06c1070100a38c03048090ec1080100a24c3f0480904c108028030480904c0b06c1080580402803024132d81080100a00c0904c100942e87c804028030480904c1080100a00c1229c130341080100a00df10480904c108
  | 8, 1, 13 => 0x11f5028030480904c1080000423c0317c0904c1070100a00c5f024130402e87d004028030480904c1080100a00c0904c470408880100a088030480904c1080100a00c12208090ec108011f3028030480904c10832804028030481303410801021028030241311c1080100a00c930480904c1080280304809214130601083f804028030480904c1080100a00c1219c090ec1080100a00cff0480904c1080000a0480904c0f06c107
  | 8, 1, 14 => 0x10c702803024130402e80100a00c1202413338108000160100a00c090ec1072e80a00c12024130201082e8040280304813034108011f8028030480904c108000040280304809140107010030480904c170408880100a00c12024130141080100a7dc030480904c1080102100c120241305c1080cc04028030485f024138028030482d0241306c1080108f02803048090ec1080100a7d8030480904c1082e0330100a00c12024138
  | 8, 1, 15 => 0x100a00c1219c130341080000a00c0904c1b0402e70000402803048d804c1070100a00ca7024130402e805804028030480904c0080cc0431c0a00c12024138011fb028030480904c1082c80a00c120241306c1080100a00c1202413041fa80100a00c12024132d81082e804028120241303c1082240a1c8030480904c1080100a00c1204c0d72c1080580402803024130041080cc04028030480904c1080100a00c12024137e4108
  | 8, 2, 0 => 0x5804028030241311c10800004028030247b04c10700033028030480904c1b70100a7f4030480904c108028030480904c0d06c1080100a00c12024135c81080100a00c84048090ec1080100a00c1202413041e082400a00c12024130402581100a00c120241306c1080100a00c1228c0904c1080cc0402803048a7024138058900100a00c0904c10805804028030240604c108680330100a00c120241387f004028030480904c108
  | 8, 2, 1 => 0x100a00c12024130420080100a00c12024132cc10800004028030a80904c1070100a7fc030480904c1080100a00c123ec0904c108028030480904c1b3481080100a00c0904c4705c1080108f0280304813034108010dc028030480904c108000160100a00c09038107010030480904c17041a183280402803024130402e80100a00c0904c100b8ad80100a00c12024010404e80100a048670241303c1087f804028030480904c108
  | 8, 2, 2 => 0x100a00c122680904c1082e80402803024130402e80100a00c120241300410801202028030480904c1080108900c12024130408880292d00c120241306c1080100a00c092c41311c108000160100a00c130341070108f028120241303c1080000402803048090ec10705804028030241302c1080100a00c0904c4706c1080ccca0100a00c120241380580400c120241305c10802803048092141306c1080100a00c128040904c108
  | 8, 2, 3 => 0x10ed028030480904c1080100a00c1204c3b0341080100a43c03048090ec10801003048092c41305c1080100a00c0904d9711c1080ccba0100a00c120241380100a00c120243b0402e80100a00c12024ae04c108010030480904c1706c1080100a00c12024135f8108000160100a0241303c1070100a72403024130402e800004028032380904c10700004028030241313c1070100a00c0904c100b8a680100a00c092481311c108
  | 8, 2, 4 => 0x100a00c8404813034108010ef028030480904c1080100a0480904c3b03c1080100a00c120241381410805804028030b40904c108028030480904c1b0408880100a00c120241381010801203028030480904c1080100a048a70246d04c1080840a00c120241306c10824004028030480904c10801003048092481305c1083a00400c120241305c1080100a38c03024130402e80cc04028030480904ca680cc04028030480904cc18
  | 8, 2, 5 => 0x1089028030241311c1080100a454030480904c108010c602803048090ec108754330100a00c1202413800004028031e40904c2e70cc0402803048670241380100a210120241303c1080100a00c12024133241080000402803048090381070100a00c123600904c1080100a00c12024138181080100a79c03048090ec1082e0330100a00c0904c1080100a00c67024130402e80100a00c120241311c1080cc04028e300c12024138
  | 8, 2, 6 => 0x4800402803048090ec1080100a00c12024080ec1080108900c120241305c1080120a028030480904c108328040290f0480904c1080100a00c790241311c1080cc0423c0a00c120241380580402803024130400080100a824030480904c1080100a00c094d81311c1080100a00c12024138201080100a00c120241331410800004028030481303410701207028030480904c108058b20100a00c0904c1080108f02803024130402e8
  | 8, 2, 7 => 0x580a00c120241306c1080100a00c1282c0904c1080100a00c120b40904c1080100a00c0904c3b0402e80100a0480904c0f0402e8010031e4120241305c1080000402803024130942e70100a00c0904c470404e80003305804028030241370580402803024130341080000400c0904c4705c1070100a258030241311c1080100a43c0304813034108010030482d0300904c108058041100a00c0904c1080100a00c1204c0d0402e8
  | 8, 2, 8 => 0x100a00c0904c470402584c804028030480904c1080cc04028030480904c3b8028030480904c1706c1080100a00c84024130402e8010030480904c170404e80100a00c1202413040ac80100a00e0c0480904c10805804028030248504c1080109600c120241305c10801155028030480904c1080100a00c120248504c4e805804028d000c0904c1080100a00c120640904c1080100a00c12024130501080108f028600480904c108
  | 8, 2, 9 => 0x10030480904da205c1080100a00c120241383c10823404028030480904c1082e80402803048090041080cc0402803210120241382c804028030480904c1080100a00c1204c0d041eb85d4160100a00c0904c10883804028030480904c1080100a6c4030241311c1080120d028030480904c1080100a00c93048090ec108058040292d00c0904c1083f80402803048090ec10801044028030480204c10801089028030480904c888
  | 8, 2, 10 => 0x100a00c12024135501080100a00c1204c080341080100a00c120250b04c1080100a43c03048090201080100a00c5f0241311c1080100a00c12024850404e830804028030480904c1080100a840030480904c10801089028030481f04c1080100a4c4030480904c1080100a00c124680904c1080000402803024130402e70100a00c120241304000802803048092481306c108010030480904c170402580100a00c0904c475b8108
  | 8, 2, 11 => 0x100a340030480904c108010c3028030480904c108010030485f0241305c1080100a00c12024133481080100a43c03024130402e848004028120241303c1080100a00c12024b60ec1080100a0480904c0803c1080cc0402803048090ec108000330100a00c120241370000402803048090a41070100a00c122dc0904c10805804028030241304088801044028030480904c108480040280304813034108058040840a00c0904c108
  | 8, 2, 12 => 0x90028030480904c2570100a00c9304813034108028030480904c1b848108000940100a00c0904c1070108f028030487404c1080000402803048090141070100a00c12024130421180100a00d230480904c10801089028270480904c1080cc040290f00c120241380100a00c84048092d8108010c7028030241311c1080cc04028030480904c2e85e404028030480904c1080100a00c120248504c1080100a258030481e04c108
  | 8, 2, 13 => 0x1021028030480904c10801003048a70241305c108028031e4120241306c1080100a854030480904c10885004028030480904c1080100a00c0904c474d41080100a00c12024130421380100a24c120241303c1080000a00c0904c4706c1070100a4b40325c0904c108010c700c120241305c1080100a00ca70241311c1082240a00c120241306c1085d404028030480904c108000ba02803048090201070100a00c120243b5c8108
  | 8, 2, 14 => 0x5804028030241305c1080100a00c1204cb60341084800402803024130402e80100a00c12024134d010800004028030486f04c1070100a00c0904c080402e8608160100a00c0904c108028030480904c1b0404e80100a00c12024010ec1080cc0402803048130341080100a00c1202413040dd800004224030480904c88732804028030241311c108000030480904c1706c1070289600c120241306c1080100a00c1202413040888
  | 8, 2, 15 => 0x5804028030249204c1084bc04028030480904c1082400402803048090ec1080100a00e170480904c1080100a00c0904c47040a680100a00c12024060ec1082e804028030241311c10801133028030480904c1080100a0480904cb603c1080100a00c12024130421680cd200100a00c1202413824004028030a80904c1080cc04028030480904c0883280400c120241305c1080100a00c12024130413880cc04028120241303c108
  | 8, 3, 0 => 0xcc040280324c120241380100a868030480904c1080000430c030480904c1070100a00c1202413041a18010030480904c17040a682e80400c120241305c1080100a38c030241311c10800004028030487404c1070100a00c93024130402e861804028030480904c1080000a1c8030480904c1070100a00c84024132d8108000b80cc04028030241370100a00c120243b11c1080100a864030480904c1080100a860030480904c108
  | 8, 3, 1 => 0x2c804028030480604c10805804028030480904c108010e300c120241305c1080100a00c12024135901080100a00e1d0480904c1080108f02803048090501080100a00c12024130407f80100a00c1229c13040a6800004028030483b0341070100a00c12024137281080100a00d730480904c1080100a00c120240b0ec1080100a00c670241311c10887004028030480904c1080100a00c1286c0904c108028030485f0241306c108
  | 8, 3, 2 => 0x121f028030480904c1080cc0402803024130402e801003048670241305c1082e80402803048092141080100a00c120241305c1080100a00c120241387810800004028120243b03c10708c04028030480904c1080100a00c120243b3f4108000160100a00c0904c0070100a00c120b41302c10860804028030480904c1080100a00c1204c010341080100a43c03048090041080100a00c12024082d81080100a00c120243b314108
  | 8, 3, 3 => 0x88004028030480904c10805804028031e40904c1080100a00c1204c0d11c10802803048a70241306c1080108f00c120241305c10801080028030480904c1080cc04028030480904cb680100a00c120b4090ec1083a004028030480904c1082400402803048130341080100a00c1202413320108058042240a00c0904c1080100a00c0904cb60402e831c0a00c120241306c1080100a0480904c0103c1080108f028030241311c108
  | 8, 3, 4 => 0x16010030241305c107058040289600c0904c1080100a00c120241365c10824004028120241303c1080100a00c120262204c1080100a00c1204c0d8181080000a00c0904c1b34810788404028030480904c108
  | 9, 0, 0 => 0x100a00c1219c0904c1080100a38c030480904c1080100a00c1202413040a682e804028030480904c10832804028030480904c1080000a00c120241306c1070100a00c1229c0904c108010c7028030480904c1080100a00c1217c0904c1080100a00c12024130402580100a00c12024130404e80000400c120241305c1070100a258030480904c1080100a00c790480904c10800004028030241311c10701089028030480904c108
  | 9, 0, 1 => 0x24004028030480904c1080100a00c120240604c1080100a00c12024130041080000402803048090ec1070100a00c12024132d81080cc04028030480904c1080100a00c930480904c10848004028030480904c1080100a00c12024130201080100a43c030480904c1080100a00c12024130402e800004028030480904c1070100a00c840480904c1080100a00c12024130ec108000160100a00c0904c1070108f028030480904c108
  | 9, 0, 2 => 0x5804028030480904c1080100a00c120241304088801021028030480904c1080100a4b4030480904c1080100a00c120248504c108000330100a00c120241370100a00c120241303410801044028030480904c1080000402803024130402e72c804028030480904c1080100a47c030480904c1080100a00c120b40904c10800004028120241303c1070000402803048130341070100a00c120241302c1080100a00c120241311c108
  | 9, 0, 3 => 0x100a00c120249204c1080100a00c12024b104c1080100a00c120241306c1080100a00c120241305c108
  | 10, 0, 0 => 0x4028030480904c107
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x7800000000000000000001c7c00000001ce000000001e70038039b8000600003060c30e6ef70a00000000001ffffffffff8000000fc000ffc000fc00fffc003fc00ff01c7c70000c01ce60c186001e7617803980000000000000000e6ef40007e00007fc000000000000000000
  | 0, 1 => 0x3fff003fff03ff0003ffc03ff00800000003c0000066cdb6dc1d8647f1c1c0f1f8ff18c3871c7ff0c431c71fc0000000738000000737fe00000e0e000180000c1830c0038cc2fffff8000007fff8000001ffff8000e3e3f0e0700e73c78e3800f3bce0000000000000019b36db0000000
  | 0, 2 => 0xffffff0000ffffffc0000ff81f80001ff07fffffffffff1f87e7f03ffff1e7c0003366db6e7eff2fc01cc000f0000019806c07377b91e00e6e3079a0000cd9b6db9bbdca81f80001ff071f07f01f81f1f87e40e3e38000600e7000000000f3801ffffffffffe00000000000000000
  | 0, 3 => 0x38f8fc381c039c000000003ce0001c007e1c0001c078f1c0001e079c0e003f0e0000003c7800000003cdf81ffff803fffffffffffffffffffffffffffff00000000003ffffff81c7c001c0001ce000000001e700000000001e038003f80d80f8ec3f20000000000000019b36db0000000
  | 0, 4 => 0xfc000ffc000fc000000003fc0000000707e000c000078f186001c679c000000000000000000000000000038032398f0a383f98cec4f0f659303f00003fe0ffffffffffc0000007e0007fe0007e007ffe001fe007fbffffff0e073ffffc78e38fffffce071f000000007398006000079d81
  | 0, 5 => 0xe00e6e3079a0000000000000000001f80001ff00000000000000000038e3fbfcfe780e73f7efbee6fffeff8e0e3fffcff8c67cf9e7ff8627afffff0000000000ffffffc0000ff81f80001ff071f07f01f8000000038039b8c1e680003366db6000000007e000070c1fffe64c9248c08068
  | 0, 6 => 0x780fffffffffffe3b0fcfffff801c007fff8000001ffff803ffc00000003fffc000000fffc001f81ffff803fc7c1fc07e00381e0600000000000fffffffffffffffff81c7c001c0001ce78f1c7001e7787ffffc00ff83fffc000000ffffc0007e0000000000000000000000000
  | 0, 7 => 0xfc0000e000ffe0003e000ff0ff8c8e7c32800066cdb6c32211a800003f00003f003fff000f8003fdf81cdff8f34000000000000000001ff191cf865ffff32649246442357e0730000007e000000001ffde803f0000000003f003fff000ff003f0001c1c0003000019b36db0071985
  | 0, 8 => 0xfc0ffffc01f1c1f01fc0fc1c0f037fffffffc3fffff99324923e279b80e3e00f1f8c0e703871c700f3831fffffc60f35ffff9b36db7ffff95000000000000000000000000000001ffc7e1c0e01ce78f1c7001e779f80398001e000000000000e6ef40000000000f0000019b36db0000000
  | 0, 9 => 0x3f00003fe00000cc0360383b0c8f00737183cd0000000000000000000fc03ff007f8f8007f03ff8fc00c00001fffffffffe00000000001ffe00e6e3079affff32649246442357e07fffe00f80000000001ffffffc0ffe3f0fff00e73c78e3800f3bce0700000700000000000000000000
  | 0, 10 => 0xfc00000000f1e00000000f30e380fffffffe31ffffffe32007ff800038c1e000003366db6e6ec32a3fe323fffcffffe7cf9e78c8847a1ff19e3079affffcd9b6d86442ca81ffc0000007fff8000001f1ff003f0000000003f000000000ff00001c01cdc60f3400000000007377a00
  | 0, 11 => 0x3f00000000e3e00000003e3f0007e07fffe00ff1f07f01f81f1f87e78ff9b8ce1eb8f80ce62761e134d83fe33ffffffffffffffff8c885ff038f8fc381cfc630e1c71ffc310c7fc0381fc018fc1f80fc0e0fe0f840e003f0e0000e73c78e3800f03ce00000000001c7c1ff37fb0000000
  | 0, 12 => 0xe3e0fe03f00000000000000000007fffff01f800000003f1c1c0f1f8c0e73c78e38ff0c431c01cdc60f3400019b36db70761911c7e1e0c079fc63c3871c4678cc6fe0007fe0007e007ffe001fe007fbf0003ff000000000000000000001f8000000001f801fc00007f801f8
  | 0, 13 => 0x38f8fc381c0000f1e00000000f301f80001ff0000066cdb6dc1d8647f0003ff00000003c7800000003cc0000000000000000000007ffffffe3fe6e33ffa0000cd9b6db9bbdca800000003c00000000000000000038ff9b8cffe80000000000000000007e00007fc0383e03f81f8381e06
  | 0, 14 => 0xe00e61cf865000032649279bbd35000007fffffffff8000001ffff80000383801e600003366db6e0ef32a071f00070000739e007000079de1e00e60007800000cd9b6db9bbdc8800000000007fff800000000000007fc6473e1940003366db6e6ef72bf81fe007fc0383ffc07e00381ff9
  | 0, 15 => 0x3f0000000000000000000000000700737183cd000060c1861cddee17f03ffff007ffffccff27f1f13cdc00000000001c7c1fc07e0000000003f00003fe00380f00380003c0f0fe07fffe00f800000cc06c0c06813fffffffffff8f83f80fc0f8fc3f3c01cdc0003000019b36db7377b85
  | 1, 0 => 0x3ff8fc381c039cf1e38e003cef3fffff801ff0000000000000000003ffffffffffc0003366db6e6ef72bc7fcdc67ff5c7c1ff37fb7f7fbfd00000000000ffffffffffc0000ff8fffcfe7c3efffff9f3cf233e77bc0e06070e0100e70c1820800108c5ffffe007fc1fffe0000007fffe00
  | 1, 1 => 0xfffff003fe0fffffe03f03fffffc81f80001ff071f07f01f81f1f87e7f03ffff007fffffffffffffffffe00000000f01f801fffedb7c761f900000000000fffffffffffe3f0fcf00737183cd7fffffffffe0000003ffffffffffffffc000000ffffc01ffffe00000000000000000000000
  | 1, 2 => 0x3f00003fe0e000fe00003e000fc7ff807ffff07ff07ffff81fff87fc0fc0000ff838f80000000f8fc001f81ffff803fffffffffff8381e0603ff8fc3ffce3fcffe3fe3e3feff81c00001c0001c07801c0001e07840fc0000ff838f83300d80f8fc323fffffffffffffffffffff8000000
  | 1, 3 => 0xfc0ffffc01f1c1f01fc0fc1c0f037ffff800000000000000000000003f0003ff007ff003fff03fff003fdf81ffff803e00000000000000000fc0ffffc01f000000000001c0f0301c7c7fffff81ce7fffffe01e77fc00003f0e0700003c78e3800003cff81ffff803e383e03f81f8000000
  | 1, 4 => 0xfffffffffff039cf1e38e003cef381c7c7e1c0e00000000000000000000000000003ffffffffff19108d4070000070000739e3c71c00781e1ff8fffff81f1f9ff1ff8fc1fcff38007c7e000e000e00f0070000701bf03ffff007ff1fc3ff1ffff0fc3c07e00007fc1c7c1fc07e07c7e000
  | 1, 5 => 0x3f00003fe0e3e0ff9bfdbe3f0fcf1ff3719ffd000066cdb6dcddee5400000001e0000000000000000001f81ffff803e00000000000000000fc0ffffc01f000000000000000007fffffffffff1f00000001f1f80000fc0000ff83fffff80fc0ffffff207e00007fc1ffc7fc3fe3fc7e1f9
  | 1, 6 => 0xe3e0fe03f03e3f0fc800000003c000006601b01c1d864470064730014707c019009010080407e01ffffffc7c1fffffffc7e1ff00000003fe00000fe03f000000fc81c7c7e1c0e7fffffffffe01e779c000000000000e73c78e380000001c7fcdc67ff5ffffffffffff7fbfd
  | 1, 7 => 0xfc7070007e0fc630e00703fc310c7e07fffe00f8e01800e00e0e0781bfffffffe1fc7ffc07f27f0713c0c00000000f0000019b36db7377b9503f00003fe0ffff0000003e3f000700737183cd7ffffffffffcddee547fc6470e013fffcc1820819108c407e00007fc1fffffffffffffffff
  | 1, 8 => 0xfffffffc000fffffffc003ffffff7ffff8e7c32ffff9932493ffff9a87fc64000003fffc0000001910801f81ffff803e383e0000000381e00fffff000000ffff0000003ffff00700737183cd7ffffffffffffffffc000000000000003366db6e6ef72a00000000f0000000000000000000
  | 1, 9 => 0xe00e6e307800000cd9b6039bbdca800000e7c328000193249200001a80fc0000ff838f83fe6ff6feff7fa07e00000f01c7c1fc06c07c7e1f903f00003fe00000cd9b6d80000007e0007fe0007fffffffffffe007f871c04030187f18c0810411900011ffffffffffe00000000007377a00
  | 1, 10 => 0xfc0ffffc01fffffffffffc00000001fff801ff001ff8001f8001ff807f001c0f000c700c0070070700400071f1f870380739ffffff8079dff03f00003fe00000fe03f000000fc81f80001ff000000000001f1f87e400003ff1e680003fffdb600003fe07e00000001fffe0000007c7e000
  | 1, 11 => 0xfc0ffffc01f1c1f01fc0fc1c0f037ffffffffffffff993249232211a87fc6473e19400000000000000001fffffc60f35fffe0000007fffe00fc0e6000000ffff0000003ffbd007ffffffffff80000000001ffff803f03ffff007c707c0190090703c0c071f1f870380739fbf7df0079de7
  | 1, 12 => 0xffffffc000000000000000007fff993249232211abf039bff1e6800000000000000000071f1fff03e0739e3ff1f8079de7ff8f8fff81cff9cffff8e3ffcefff007371800c000066cd861cddee540e3e3f0e0700e73c78e3800f3bcfffe01ffffc1fffffffffffffe1ff
  | 1, 13 => 0xfffffe00018ffffc1830c3ffffc281fff801fff81ff8001ffe01ff807ffffc001e03ffff300d80fffff2200000078fc600001c38e38000018fffff00c061ffff0204107ffff040ff8c8e7c32ffff993249232211a800003fffffc0003ffffff00003fe00001ffffffffffffffff80001ff
  | 1, 14 => 0xfc0ffffc79f0000cd9b6db9bbdcaf00737fe3cf800066ffb7fcddee5c0ffe000fff00ff0000ff800ff80207e00007fc1fffffccfe4fc7e1f9fc0ffffc01f000001fc0fc1c0f037fc7f0000007fce0000001ffff803f03ffff007c7e7fc7fe3f0703c0dffffffffffffffffffffffc7e1f9
  | 1, 15 => 0xe3fe6003fe0e3e0fe03f03fbfdfc8ff8c8e7c32ffffffffffe32211a800000000003fffcc992490000001ffffffffffe00000000007377b9503ff8fc3ffc039cf1e38e003cef381c00001c000000000000000000038e3fbf0e0700e73c78e38e6fffcfffffe000001fffe0000000079c00
  | 2, 0 => 0xfc381c0000f1e38e00000f3f00737183cd000066cdb6dcddee5400000000003ffffffffff0000001c01cdc60f3400019b36db007198503f00003fe0ffffffffffffffffffffff801c32ffff8000493ffff80000000000003f18c3871c7ff0c43007e00007fc1fffe0000000000000
  | 2, 1 => 0xfc0e6ffc79afc00ffff6dbffbdfffffff8000007fff8000001ffff8000e00000fe038e03f80f80f8fc3f3f81cdff8f3400019b36db7377b95e00e6e3079a0000cd9b6db9bbdcaf00737183cd00006601b01cddee4400003fffffc0003ffffff00003ffffffe007001fffe0000007fffe00
  | 2, 2 => 0x780e000fe00003e000fc01c7c7e1c0e01fff8f1ffe01fff9ff0003ff0003f003fffdb6ff003fdf81cdff8034380003f81b0381a06e00e6e3079a0000000000000000071c7f0000007fff8000001cdff8000fc0000ff83fffffffffff8fc3f207e00007fc1c7c1fc00007c7e1f8
  | 2, 3 => 0xffff00000000000000000000000000000000001fffffff80398001e000000000000e6ef40007e00007fc00700000000007800000000000780e3e0fe03f03e3b0fcffffffffffff1f07f01f800000003ffffc000003fffc000000ff0000007e33fffffe07ffffffff80085ff
  | 2, 4 => 0xfc707030782fc630c1861bfc31087e38381e3f1fe318000001fe188000fc0000ff83ffffffffffe0ec32200001ff803e000003f81f800000603f00003fe0e3fcffe3fe3e3f0fcfe07fffe00f8e0000fe0000e0001b8039b8c1e680003ffffffe6ef7ffffffe000001ffffffffffffffe00
  | 2, 5 => 0x780fffffffffff83b0c8fe38381e3f1fe318102083fe18863ffffffffffff003fff000ff003fc3fe3239f0cbfffe64c9248c8846a03f00003fe0e3e0fe03f03e000fc7e0007fe0007e31fffe38ffe18ffb803980000000003000c00e6ef703f8e0e078fc7f8001c38007f80018
  | 2, 6 => 0xfc00603c782fc000e1c61bfc310c7e07fffe3cf8e0fe6ffb7fcfdfe5f8039b8c006800000660360603409ffffffffffe00019806c0707619103f00003fe0fffffe03f03e3f0fcfffff8000007ffffffffffffffffc00000000003fffc000000ffffc01ffffffffffe00000000000381e06
  | 2, 7 => 0x3f00003fe0e3e03200900604034700737183cd000066cdb6dcdde8038039b8c1e680003366000e6ef72807e00007fc00001800600007018103f00003fe0ffe3fe1ff1ffff1fc81f80001ff071ffff01ffff1fffe7ffc03ffff8000000000000000000071f1f8703800000000000000000
  | 2, 8 => 0x3f00003fe0fc00fffc003e000fc01f80001ff00000000000000000000e3e000e0000e7000000000f38003fe3239f0cbffffffffff8c885fffc000ffc000fc00ffffffffc00ff01f80001c0071f07f01c01f1f87e7ffffc000003f000000000ffef40007e00007fc000000000000000000
  | 2, 9 => 0xfc0ffffc01f1c1fffffffc1c0ffff007370000c00000000001cdde8038039b801e600003360db0e6ef72bf81ffff803e3ffe03ffff83ffe07fffe6000000ffe00000003fffd0001f80001ff07fffff33f93f3f97efffffc0000000e70000000e6ffc01f81ffff803e383e03f81ffffffff
  | 2, 10 => 0xff3f9e0000fdfbef80000fb81f80001ff07fffffffffe01e0787fffffff007ffffc07f03fffffc0df81fe000000383e0000000381e00fc0ffffffff1c1fffffffc1c0ffffe07fffe00f800e00f007000070180fc0000ff80000000000000000003fe33fff0fffffe67f93f8c8846e
  | 2, 11 => 0xe00e6ffffff0000fffffff9bbdff800007183cd000066cdb6c00006547fc6473e194000000000019108d43fe3239f0cbfffe64c924fffffff038f8fcf87d039cf3e79e403cef7f00737183cd00007ffffffcddee540fc0000ff838f83fffffff8fc3f207e00007fc00739e3c71c00781e1
  | 2, 12 => 0xe3ffe000000e3fc0000003fbff0001ffc7e1ffe000000000000000003f0003ff0003f18ffff1c7ff003fdc0001c6000000019b36db7300194000000007800000cc0360383b0c8fe0007fe0007e007fffffffe007fff03ffff007ffffffffffffffffffffffffff0fffffe67f93f8f89e6e
  | 2, 13 => 0x3fff003fff03ff000092403ff00800000000000e0f80fe07e00000000fc0000ff83fffffffffff8003f007e00007fc00739e3c71c0000000fffffffffff0380f00380003c0f0800007e0000000078f000000007980fc0000ff800003300d80000000007e00007fc00701f807c0707e1f1
  | 2, 14 => 0xfc0ffffc01f1c1fcdff6fc1c0f0301fff801fff81ff800000001ff8000ffe3f0fff3fffffffffff8ffbfe07e00007fc1c7c1e007007c7e1e11ff191cffe5fffffe67f27e7f2fd81f80001c3071f0190048030201a00fc0000ff838f83f80fc0ffffffe3fe3239f0cbfffe64c9248000000
  | 2, 15 => 0xe00e6e3079a0000cd9b6db9800ca7ffffffffff800066cdb6c000000000000000000707c07f03f0703c0c07ffe007ffe073800071c0079c01e38fee3079a039ccd9b6db9bffca81ffcfe1c3e81fff8f1cf201e779c00003ffffffffffffffffffffffe071f1f870380739e3c71c0079de7
  | 3, 0 => 0x39cf1e38e003cef38ff8c8e7c32fffffffffffffffffc0fc0000ff838f800000000000001c01cdc60f3400019b36db7ffffff1ff19003860ffff32009006442347ffff801ff07fffffffffffffffe40fc0000ff838f83fffffff8fc3fe07e00007fc000000000007076000
  | 3, 1 => 0xfc70703c7e3fc630e1c71ffc310c0000000000000007fffffe00007fc0fc0000ff800e03c00e00000000007001f870000001e3c00000001e600000000000000000000000000007e0000000007e000000001fe00003f1c1c0f1f8c0000000000ff0c430071f1f87039fffffffffffffffff
  | 3, 2 => 0xfffffffffff1c1f01fc0fc1c0f0301f80001ff071c07f01c01f1e07e7f001fff000ff00ffff007ff007fc071fff8703e073fe3c71f8079fe703f00003fe0e3e0fe03f0003c0f0fe38001e3f07e30070e381fe180600fc0000ff800000000000000000007e00007fc1c7f9ffc7fc7c7fdff
  | 3, 3 => 0xe00e6e3c7fb0000cf9f7df9bbdce800007fffff8000000000000007fc0fc0000ff838003f80d80f8ec3f23fe3239f0cbfffe0000000c8840003f00003fe0e3e0fe03f0383b0c881f8c801ff2f1ffff01f93f1f97e7ffc03ffff83f003fff000ff003fdf81ffff803ffffe03f81f8381e06
  | 3, 4 => 0xe00e6e3079a0000c1830c0038cc2800000003c071f07f01f81c1d86478039b8c1e6b8f83fe6ff6e6ef72a07e00007fc1fffffffffffc7e000038f8fc381c039cffffffc03cef3fffffffffff80007fffffe00007fc00003fffffc0000000000000000000000000001fffffffffffffffff
  | 3, 5 => 0xffffffff81cffffffff8e3ffffff81ffc7e1ffe71f07f01f81f1f87e78e3fbfcfe7bffffffffffe6fffefffffffffffe0739e3c71c0000000ffff8fffffcfffcfffffe3fffefffffff80000001ce000000001e70038039b8c1e680e73f7efbee6ef72a07000007f000701f807c0707e1f1
  | 3, 6 => 0xe0000e307800000cd9b6039bb0caffffffe1c0e01ce78f1c7001e779c0ffe00000038ff0000000f8ff80007e00007001c7c1e007007c7e1e1000ff00001f001f00000fc000f0001ff0701ffc71f07fc1fe1f1fe7f7f03ffff007ff07ffff03fff03ffc07000007001c7c1fc07e000781e1
  | 3, 7 => 0xfffffffc79affffffff6dbfffffffffffffffffffffe6cdb6dffffe578039b8c1e680000000000e6ef72bffffffffffe0739fbf7df737fff7fffff000000ffffffffffc00000001c7c7e1c0e7ffff8f1c7001e779f8e39b8cfe680e03f66fb6e6ff7ebf8001fffffff801ffffffff801ff
  | 3, 8 => 0xff8feffff9eff9cffffefbffffffffffffe1c0e000000000000000003ffffc0000000000000000ffffc01c01cdc60f3400019b3000730019403ff8003fe0e3fcfe03f03e3fefcf0073718000000066cc001cddee5000383801e600003360db0e0ef32a071f1f87039ffffffffff8000000
  | 3, 9 => 0xfffffffffffffff00000000000007fc7c7ffc0e7ffffffffffffe77ffffffc0000038f80000000f8fc001ffffe000001f8000000007f80000e000603078200000c1861b9831087e3838000007e318000001fe18803ffc03ffff83f003fff000ff003fdf8000000001fffe0000007f80000
  | 3, 10 => 0xfffffffffffffffffffffffc00ff71fff7f9fff71fe7ffdffdfdffffff0003ff0003fffffffffffffffffffffff87039fffe0000007fffe00e38feff3f9e0000cd9b6db9bbdcaffffffffffff1f07fcdfedfdfeff40fc000000038f83f80000f8fc3f1fffffc60f3400000000000000000
  | 3, 11 => 0x383b0007ffff8000007fffff01f81ffff803ffffff0e073fffffffffffffffce071f1f87039c7f9ffc7fc0079de7fffffffc000fc00fffc003fc00ff7fffff183cd7ffffffffffffffe578039b8c1e6bffff366db6e6ef72a071f0000001fffe0000000079c00
  | 3, 12 => 0xfff19fff865fffffffc927fc42ff01f8000000071f07f01f81f1f80038e3fbfcfe780000000000000000007ff1f87039c7f9e3c71c7c7fde7ffffffc3ffcffffffe3fe3ffffff81f800003c071f06601b01f1f86440000000fffc0000000fff0000003ffffffffffe00000000000000000
  | 3, 13 => 0xe3fe6000000e3e00000003fbfd007e0737fe3cd7ffffffffffffdeffffffffff000000000000000000001ffffffffffff801fffedb7ff7bfffc70703c7e3000000000000000007ffffffffff81ce000000001e7003ffffc000003fffc000000000000000000000001f8c61c38e38000000
  | 3, 14 => 0xe00e6000000ffff00000039bbd007ff800000007ff00000001fff8003fffff8cffebfffffe6ff6ffffffbffffffffffffffffffffff377b95ffffffffffffffff1e38e3fffff38007070000c7fffffffffe01c6617fffffffffff8ff3ff8ff8f8ffbfe07e320070ca07fe0001248008400
  | 3, 15 => 0xfc0e6ffc79afc00fffc003fc00ff01f800000007fffffffffff1f8003ffffffffffffe73fffe38fff3bfffffffff8001ffffffffffffffffefffff003800fffff003803fffff0f1ff3719ffd0000000000000000000fffc00fffc000000000000ffc03ffffe000001ffff9b36db7fffe00
  | 4, 0 => 0xfc000ffc000fffffffc003fc00ff003800003f070300700381f018060000000000000ffc000fff00ffc03ffffffffffe00018306180071985fffff000000fffff1e38e3ffff007fffffffff07ffffffff81ffffffc000000000038f83f80fc0f8003f1ffe01ffffc000000000000000000
  | 4, 1 => 0xe00e6e3079a0000cc0360383b0c8ffffffffffffffffffffffffff803ffffffcfe7bfffff7efbefffffefc7fcdc67ff5c7c1fc07e07c7e1f9038f8fc3f9c039cfde3ee383fefbfffffffffffffffff01f81fffffe7f0003ff0003ff83ffffc0ff003fdffffe00000000000000007377a00
  | 4, 2 => 0xfffff003fe0e3e0fe03f03e3f0fcfffff801ff0000000000000000003f039bff0003f003fff000ffef7fc071f0000001ffffffffff8079c00e00e60000000000000000000000001c7c7e1c0e0000000000001e779c0ffe3f0fff000000000000000001fffffffffffffc1ffffe07ffe1ff
  | 4, 3 => 0xffffffffffffffffffc003ffffff70073000000000066cdb6dcdde8038ff9b8c1e6b8f83366db6feff72a07000007001ffffffffff80781e1e38feff3f9e039cf1e38e003cef3fff807fe0007ff07ffe001fff87fbf0003ff1e03f003fffd80ffec3fffffcdfffff5ffc1fffffb7fffbff
  | 4, 4 => 0x7fffff183cd000066cdb6dcddee57fffffffffffffffffffff00f3bcfc01cc000001fffffffffff377a00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdbfb7b7ffff9252ab56db64220ac93c7c24000025ce285082057e729b8279b802a609297162cb2e6ef70b2492b2548afffffffffffa223200fd248ffd120fd08fffc003fcc6ff13c7c74044c25ce68d186057e769f827990008009295122492e6ef509b7f6f6fffff24a556adb6c844159
  | 0, 1 => 0x2db7002edf02f70003ffc033900e04d35187cd1252e6cdb6dc9dce4761c1c0f1d8ed18c3871c7d40c431cf3fc900400df7aa9524977ffea6208e0e008980084c1830c08b8cc2fffffa401007fffaa54925ffffa989e3e3f0e2712e73c78e382bf3bcf00109040824494b9b36db2223200
  | 0, 2 => 0xb7fdff0000ab56db40000acedfdbdbffffffffffffffff9fcfe7927bbac3e689297366db6e7eff2fc13ccc21f10494b9916c97377b95e09e6e30f9a24a5cd9b6db9bbdcaa5f9112bff471f07f01f81f1f87e49e3e3a022612e73468c302bf3b4ffffffffffff24a556adb6c844159
  | 0, 3 => 0x278f8fc389c4b9cf1e38e0afcef393c347e1c4425c478f1c0057e379c9e3e3f0e2712c63c78a282bb1bce48090900000db5aa9524937bbea66db6a6d5ba800000000002eee6ff93c7c7e1c4e25ce78f1c7057e779d26c88957ea38683f80d80f8fc3f32492b2548af6defdfbfffa223200
  | 0, 4 => 0xfd248ffd120fd08fffc003fcc6ff12c747e0c4c24c678f186057e779e492564a915e494aad5b6d0000000a9276731f1a717598cec4f0f6593dbfb7b7fffffffffffffff5339acffb6efffabbffad7fff6dbfe637fbffffff0ea73ffffd7aebafffffce4f1f0d011109739a1460815f9da7
  | 0, 5 => 0xf2df7f3afdf9252ab56db6022088a5f9112bff44120550168121105679e7fbfcfe79bef7f7efbeeffffefb0e0e2feecf68c65cb9e7ea06258fffff4802009252000000242200025f9112bff471f07f01f81a1985678279b8c3e689297366db6c4ce62236c2229e0cbb6b464c9248c08068
  | 0, 6 => 0xdbfb7b7ffffffffffffffff3f9fcffffffe1d4e7ffffaf5d75fffff9fffffd200803fffd52a492ffffd4c4c890904881c7c1fc07e021a2c06000000000006dad54a9249bddf5313c7c7e1c4e25ce78f1c7057e779fffffffffffffffffffffffffffffb7f6e00040124a40000004844000
  | 0, 7 => 0x6d248fd5120e908ffe0003ecc6ff46946472a191252e6cdb6cbaad9abf4923ff4483f423fff000ff31bfdfb7ddffbf75200156ac9248441591f6191cf065db5a32649246442357edf72401007ed6aa54925ffffa9bf4923ff4483f423fff000ff31bfd411c9c41934494b9b36db3373b85
  | 0, 8 => 0xb40ddda80171c1f01fc0fc1c0f031fb2cae7832edad193249236231b89e3e12f158d2e716ad5552bf397dfffffd61f35ffffbb76db7ffffb79249592a457b6f7efdfffd1119007fffffe1d4e6def78f1c7177f779f8279b8c3e689297366db6e6ef72b8134d461f34494b9b36db6267311
  | 0, 9 => 0x4bf22257fe8a2e0ee03f03c3b0ecf04f37187cd0000448924901104452fc8a4a085f8f815554adf8fc1412492a4ab351fffea952492223359e09e6e30f9a490899324922662999202424000000000000000566329bfffffffffff6f7befdf7dbbfbbfe0716168713804214285140040141
  | 0, 10 => 0xfd248ffd120d908fbf4002ecc6ff0c300dbfeffc82155ab6da20005678279b8c3e689297366db6e6ef72a3ec323feacfb6b474e9a68c8847a1f619ab0d9adb5a9932490644299fffffa401007fffaa54925ffffa9bf4923ff4483f423fff000ff31bfdc13cdc61f34494b9b36db7377b95
  | 0, 11 => 0x4bf22000200e3e05401203e3f0505a06eed400bb8d92aaa95ad0e8282adb1319c1cb1d14ce62761e134d83ec337ffbffb6b576edb68c8857b278f8fc389c2631a54aaa91211a0c9c12935c45abc1f80fc0e59e0f849e3e3f0e2712e73c78e382bf3bcf049090448a5cfcbff37fb2223200
  | 0, 12 => 0x2400002440e3e0fe03f010110004924a8012207fffff55fa4888c80128e4a458cd12e73c78e38904a031c13cdc61f34494b9b36db727739138ee1e0c8f990c6c3871c4cb8cc6ffb247ffab07fa47fff681fe637fbfdb77ffd5de494aad5b6d90002b1fa490daa241fa11fd50007f98dfe
  | 0, 13 => 0x278f8fc389c4b18f1e28a0aec6f3edfdbdbffffdb7bf7effffe9dcf67f4923ff44836423efd000bb31bfd2492b2548af24a556adb69598ca6fbff7f7ffffb6f7efdffffdbbdeee04d35187cd000044892490110447effdfdffffe494aad5b6d90882b297e444affd11c9b5555a94bc5f5f
  | 0, 14 => 0xe09e654f26524a566cdb6f9bbd66000005bfeffb6d6ffffffedeeffff8279b8c3e689297366db6e6ef72a4f1f0d871109739e1470815f9de7e09e6e30f9a24a5cd9b6db9bbdcac924ac9522bffffffffffe888c8007d86473c196dbdd9b36db7667599681badafbd0383f5555a90381f5f
  | 0, 15 => 0x4bf2200020082400000002422000704f37187cd1252e6cdb6dcddee56d03776a005d747c47f03f0f13c4d2492b2548afe7e5feaff6a0220004bf22257fe8c3c0fa03d02e3e0fcda06eed400b8a0b80ee07e0c06813fffffffffffcfcbfd5fedf8fc3f3c13cdc41d34494b9b36db7377b85
  | 1, 0 => 0x6fffafc3a9ccbdcf1e38e2efeef3fffffffffffc92955ab6db2110567ffffffffffedbdfbf7ffff6ef7bbd7fcdcefff5cfcbff37fb7f7fbfd9249592a457ffffffffffd1119001ff7cfe7c7eedef79f3cf277e77bc1c06070c0112c60c1820809108c5ffffedaffd1fffffd57e97ffffff
  | 1, 1 => 0xfffff6d7fe8fffffeabf4bffffffedfdbdbfffff9f97fabfdbf1f87e6d03776a005df6fd57f4bf6f77d4db374d6fbf75fb5bfffedb7e7f3f9000000000006dad54a9249b1d950796fbf9d7effffffffffff899cc47ffffffffffffffffffffffffffffffffe90040124a40000004844000
  | 1, 2 => 0x4bf22257fe8e340fe02d03e2e0fcfffb57ffff47ff47ffff81fffb7fd2fc8895ffa38f83f80fc0f8fc3f36c9bbb548afffffffffffa3a3e066fffafd7ffcebfcffe3fe3effeff81c10121c4421c07801c0051e07852fc8895ffa38f83f80fc0f8fc3f3fffffffffffffffffffffea67359
  | 1, 3 => 0xb64dddaa4579e5fabfedfc1c0f037ffffed532bc92955ab6db2110003f4923ff44dff423fff02dff31bfd6c9bbb548af24a556adb6800000024048480000000000000000c060313c7c7ffeffa5ce7dfbefa57e77fc00002d0e2700002850a280000283681bbb5002e383e03f81f8201200
  | 1, 4 => 0xfffffffffffdbdefbf7df6efeeff93c7c7e1c4e010850a14500100506492564a915fffffffffff4d56c44071616871389739e3c71c14791e1b78fdfeb89f5f9ff1ff8fcbfcff39206c6c000a040e00f0070060701ad03776a005cf0fc17f0bf4707c0c97e444affd1c7c1fc07e07c7e1f9
  | 1, 5 => 0xcbfa6a77ffae7e5ff9bfdbf3f9fcf5ff373bffd5372f7cdfededdef7502488843e2000022009008088223681bbb5002e202402a816800000024048480000000000000000000007fffffffffff9f97fabfdbf1f87e52fc8895ffa3bfb7faafd2fffffffb7e4e4fffd7efc7fc3fe3fe7e3f9
  | 1, 6 => 0x61a05401201a1d050204911087c410506601b01c1d8644500646200146068019009010080497e456fffffc7c1feaff6fc7e1f900000257de80000aa02d000000acdbe7eff5e6fffffffffffedfeff9c082424080512e73c78e380042001f7fefefffffffffffffffff7fbfd
  | 1, 7 => 0xd8707014760b4630e0870b50310c5a026a540018a01800e00e0e0381ad93776a815c797c07f27f0703c0c81244421f10494b9916c97377b95dbfb7b7ffffffffffffffff3f9fcf96fbf9d7effffffffffffcddee547d86470c0136d68c1820819108c497e444affd1dfdbfd57e97ffffff
  | 1, 8 => 0xfffffffd320fffffffd24bffffff7ffffae7932ffffbb76db7ffffbb87d8642000036d684080001910845681bbb5002e383e03f81f8381e06fffffdaa657fffffffffffffff53704f37187cd36d6eeddb6ddfffedc0000000000092951224926667508936444abf5100015404804844159
  | 1, 9 => 0xe09e6e30f8824a5cd9b64b9bbdca800000a78328000112249200001212fc8895ffa39f97fa2fd2feff7fa97e444abf51c7c1fc06c07c7e1f9cbfa6a77ffaa6e5ef9bfdb5339acffb6efffabbffffffffffffeefff86180403018641080810411000011fffffffffff6defdfbffffb77bdd
  | 1, 10 => 0xb64dddaa457ffffffffffd111900016db801764017b8001fa4019c806400140a000c500c00700704004004f1f1f871389739e3c71c15f9de74bf22257fe88240aa02d024220aca4d9112add40000000000171707e400002df76e80002ad592400002b3b7f6e000401fffea952497e7f2a0
  | 1, 11 => 0x240484800000c0d00a80481c0f037ffffffffffedad5dbb6db33315ec7d86473c19649488912491000091fffffd61f35ffffbb76db7ffffb7fffff480200ffff54a924bffff5336db536add40000000000177737fcd01656200146068019009030180d4f1f9fc793cdf7bfbf7df37fbfe7
  | 1, 12 => 0x92a4570000ab56db40000000000000000024840810000122108bffffffffffe494aad5b6d90882b24f1f1fd713e9739e3ef1e95f9de7ffaf8fff9bcff9cffff8e3ffcefff04f37185cc1252e6cd965cddee56df3f7faf37f6f7befdf7d2bf3bcfffffffffffffffffffffffffffff
  | 1, 13 => 0xfffffe80a98ffffd5ab2cbffffd38049100054400528000924019c807ffffda43e23ffff72ad92fffff6e00000078ac600001428a28000018fffff48c261ffff56ad34fffff57069040628102484081000032211a8000009566a0000000000000002b32492b6ffbffffffffffffa223359
  | 1, 14 => 0xf49fffb8f9f34b7cddf6ff9bbdcaf04f379c7cf9252e6efb7fcddee540b6c800bb700bd0000ff800ce002b7e666bffdbf7f5fccfe4fc7e1f924048da8017000001540b40c06037fdff2401007fdeaa54925ffffa9ad83776a805d7e7fc7fe3f0743c0dffffffffffffffffffffffe7f3f9
  | 1, 15 => 0xebfe6657fe8e7e5fe8bf4bfbfdfecfb4ecf7a3bffffffffffebaad9a8490444281176d68c992490000000db6d4dab750000000000059549dd6fffafd7ffccbdcfbe3de2efeeff81c10121c440100500140001005079e7fbf0ea71bef7d7aebaeffffcfffffe900401fffea952497fffea6
  | 2, 0 => 0x25048fc389c4908f1e28a0acc6f3f16f37197ed5372f7cdfedcddee5400000000001b6b552a4924446401c13cdc61f34494b9b36db7377b95dbfb7b7ffffffffffffffffffffffffffa41122ffffaa54db7ffffa980000000000090841020824404401b7f6e4affd1fffffd57e96a67359
  | 2, 1 => 0xfdbeeffdfbafdadffff6dbfffffffffffa413207fffff55fa5ffffa992ec8895fea38e83f80f80f8fc3f3fffffffffff6defdfbffffb77bddf2df7f3afdfb6f7efdffff9bbdcaf04f37187cd1252e6cdb6dcddee5649256dff7fe494aad5b6d00002b3ffffed87511ffffe957497ffffe7
  | 2, 2 => 0x49b22255fa8e100fe02403e2e0fc93c7c7e1c4e25def8f1d7457eff9ff4b33ff54cbf6b7fffdb6ff77ffd68199b50024381a03f81b0381e06e09e6e30f9a24a5cd9b6db133988fbeffa401007fffaa54925dfffa992fc8895ffa3bfb7faafd2fcfe7f297e444affd1c7c1fc07e07c7e1f9
  | 2, 3 => 0x92495000000ffff54a92491119000000000000000000000000566329b82799843e209297322d92e6ef72a97e444affd18781f407a05c7c1f94bf22257fe8e3e0fe03f03e3f0fcffffffffffff9f97fabfdba198567ffffd200803fffd52a492ffffd4c048236ffbfe04a556adb68000159
  | 2, 4 => 0xd8707030702b4630c1861b5031086c38381e3b1da31870e38fa8188636fededffffffffffffffff4ee7b20000125002e000002a81680000004bfb2b57ffcebfcffe3fe3e3f8fcda06eed400b8e0d00fe05a0e0301b8279b8c3e689297366db6e6ef72bfffffb54cafffffffffffffffea6
  | 2, 5 => 0xd2db7b3afdffffffffffff93b9c8ac38180e1b0c82101020832010063ffffffffffffd6bfffb6dffb9bff3ed3b3de8efb6b576edb68c8846a4bf22257fe8e3e0fe03f03e3f0fcfe9247fe8907e94fffe105fe6bffb82799802a209297122c92e6ef70bb0e0e078ec768841c38a2ea04018
  | 2, 6 => 0xd830603c722b4210e1c61b50310c7a4fffdc7cf9e5fe6ffb7fcfdfe5e8031308004810140660360603409fffffffffff65e5deaff6f8761d9dbfb7257fe8fffffeabf4bf3f9fcfffffa401007fffaa54925ffffa9800000000001b6b552a4926f77d4dfffffffffff24a556adb6c9c4d5f
  | 2, 7 => 0x4bf22257fe8c340ba02d026260bcf04f37187cd1252e6cdb6dcddee578279b8c3e689297366db6e6ef72a97e444affd10581d407a058741d94bf22257fe8e7e1fe0bf0bf3f1fca5f9112bff471f2ff01fa5f1fcfe7ffffffffffe494aad5b6d90882b36f9fbfd79bf24a556adb68040141
  | 2, 8 => 0xdbfb7b7ffffff5afffedb7f2e0fca4d9112add40000000000121105649e3e1b0e2212e73c28e102bf3bce3ec3239e0cbb6b464c9248c8846afd248fff577fd08fffedb7fcc6ff25f9112bdd471f07f01d01f1f87e7ffffd200803fffd52a492ffffd4db7f6e4affd124a55405a04844159
  | 2, 9 => 0xb40ddda80171c1f01fc0fc1c0f03704f370054c1252e2c5965cddee178279b843e609297362db2e6ef72b681bbb5002e397e03fa5f83a3e06fffee480200ffed54a924bffff5325f9112bff475f47f11f81f3f97efffffd200803fffd52a492ffffd4d681bbb5002e383e03f81f9799ea6
  | 2, 10 => 0xb73d9e0000a952cb00000a8edfdbdbffffffffffffffff9fcfe7fffff6a085ffffd57f4bfffffd4d681ba900000383e0150090381e06b40ddfffdff1c1fabfedfc1c0fafda06eed400b8c0f00fa07a060701b2fe9a9dffea0902ac4b6490882b23ec333de0efb6b466e9368c8846a
  | 2, 11 => 0xe09e6f7ffff24a5efdffff9bbdee800005186cd00004489248000044434820314080000000000019108d43ec3239e0cbb6b464c9249d98cee278f8fcf8fd4b9cf3e79e4afcef7f04f379d7ef9252f7effffcddee552fc8adfffff8f83fd5fedf8fc3f3b7f6f6fffffb7bdf7efbedc7d1f9
  | 2, 12 => 0xefffe480200effd54a924bffff537ffffffffffc92955ab6db2110567f5937ff558ff5affff1c7ff35ffdc0189c60a24494b9b36db7333b94c09a6210f8824a5cc8b64b93b9c8fe9247fe8907e847ffe001fe637fad93776a915fffffffffff6f77d4d7edbbbde0efbebe67f93f8f89e6e
  | 2, 13 => 0x2d33002acd02520000924022000c804ac9400b8e0f80fe07e08048036fededffffffffffffffffcfe7f297f656afff997b9f7c7bc4865159fffffffffffd3d2fb57db6e3e0fcb69247ea89064847df000176637f92fc8895ffa28b83b80fc0d0cc2b297e444affd1c7c1fc07e07c7e1f9
  | 2, 14 => 0xb40ddda84173cbfcdff6fd1d1f03016db80176f817b8001ffe019c807fffffffffffffffffffffffffffe97e444affd1c7c1fc07e07c7e1f95ff3b3dffedfbfafe67f27e7f2fd85b0002383061a0190048030201a12fc8895ffa38f83f80fc0fbfdbfe3ec3239e0cbb6b464c9248800048
  | 2, 15 => 0xe09e6e30f9a24a5cd9b6db9bbdcafffffffffffdb7bf7effffa99cd6400000000000303402a0120703c0c05b6e005dbe05ac0007be8065001e79feeb0f9a6fbdddbb6dbbfffdb93e7cfe1c6ea5ef78f1cf257e779c00002dff7fdb6b7ffffff6f77ffe4f9f1f879b997b9f7c7bc15f9de7
  | 3, 0 => 0x498c50a1040adce530fb0c8e7832ffffbb76db6feefbb92fc8895ffa38f83f80fc0d0cc2b3c13cdc61f34494b9b36db77fffb71f6190c7060db5a32209006442357fffffffffffffffffffffffffffd2fc8895ffa38f83f80fc0f8fc3f297e444affd145c1dc07e078761d9
  | 3, 1 => 0x483020143202421040820b50310c000000000000000000000000000012fc8895ffa30f03e80f4090c82b24f0d1f871109611e3c50015d8de7024000024408240aa02d000000007e92436a8907e847f54001fe637f920c08050c80000000000090080304f1f1f87138df7bebd75d37fbfe7
  | 3, 2 => 0xfffffffffff9e5fabfedfe5e2fafa5f9112bff471e07f01e81f1f07e7f4937ff448ff42ffff007ff31ffc4f1fbf8713e973fe3c71f95f9fe74bf22257fe8e3e0fe03f03e3f0fcec38101e3b05a30070e381a8180612fecad5fff20942ad0b6890882b297e444affd1d7d9fd47e87dffdff
  | 3, 3 => 0xe09e6e3cffb24a5cf9f7df9bbdce8000012acd40000000000000005652fc8895ffa38f83f80fc0f8fc3f23ec3239e0cbb6b464c9248c8846a4bf22257fe8e3e0fe03f03c3b0eca5f9992bff6f1f97f01f93f1f87e7ffffffffffffd6bfffb6dffb9bff6c9bbb5002ffffeabfa5fa3a3e06
  | 3, 4 => 0xe09e6e30f9a0084c9934d28baccaa16911097e471f07f01f81c1d86478b79b8cbf6b9f97fe6ff6e6ef72bb7f6f6ffffffffffffffffe7f3f9278f8febcdf4b9cfbf7df4afcef3fffffffffffc92955ab6db211056400002dff7fc0002ad5b6d00002b32492b2548afffffffffffb7bbea6
  | 3, 5 => 0xffffffffbbcffffffffaebffffffb7ffd7ebffe71f87fa1fd1f1f87e7df7fffeff7fffffffffffeffffeffffffffffffb7bdf7efbec865159ffffafffffcfffcfffffe3fffefffffffa401006def285082177f729b8a7dbccbe79bef7f7efbee6ef72a872444a7f10c741f807c0747e1f1
  | 3, 6 => 0xe0962e30f8824a0cd9b6039bb4caffffffe1d4e6def78f1c7177f779dbffe9200803aff1528490fbff94c97e44487511c7c1e807407c7e1e100095000017001700000fc00090035ff172bffc71f27fc1fe1f5fe7f7f4b77ff44dff47ffff03fff33ffc07840487991c7c1fc07e0347a1e1
  | 3, 7 => 0xfffffffdfbaffffffff6dbffffffffffffffffffffffffffffffffffd82589842e200000000000a2a932bfffffffffffffffffffffffffffffffffdaa657fffffffffff5339005be7efe1c4e7ffffaf5d74dfeff9f8e79b9cfe699e97f66fb6eeff7ebfa491fffbfffa11fffdb6ff98dff
  | 3, 8 => 0xffbfeffffbeffbdffffefbffffffffffffe1d4e492950a14512110505b6da92008000000000000bbb994dc13cdc61f3448019b349273549956fffa6d7fe8ebfcfea3f43effefff04f37181801252e6cc925cddee518278b843e608293360db0e2ef32b6f9fbfd79bfffffffffffa263341
  | 3, 9 => 0xffffffffffffffffffffff5339acfff7efffefffffffffffffffeffffffffd200803cfc9500480f8fc141ffffe900401feb4a950007fdcca6c010603070224210c1861b1031086c3838001005a318204105a818803ffdabffffa3fd23fffb40ffb9bfffedba900001fffea952497fbbea6
  | 3, 10 => 0xfffffffffffffffffffffffffffff7fff7fbfff77fefffdffdffffffff4923ff4483f6b7fff492ff77ffdffffff87539ffffebd75d7ffffe7e79feff3f9e26b5eddbefb9bbdeaffffffffffffbfbffefffffdfeff52fc88954c838f83f80480f8fc3f1fffffd61f3524a51224924844111
  | 3, 11 => 0x4092200020020a0440120383b0407ffffa413207fffff55fa5ffffa9bffffffafb7ffffffffffffffffce4f9f1f879b9d7f9ffc7fc35fbde7fffffffd320ff5afffc003fee6ff7fffffdd7effffffffffffffffedfcb7df8c3e6bffff76edb6e6ef72b6f9fa900001fffea9524937fbea6
  | 3, 12 => 0xff659fff165ff5afffc927fcc6ff25f9100132071f07f01f81f1f82839e7fbfcfe780842a54b2c80882a2dfff5f87539d7f9ebc75c7dffde7ffffffd7ffcffffffebfebffffffa5f911087c471f06e01b01f1f86c40000000b37c0000000b6d0000002db6d4dab75000000000004844159
  | 3, 13 => 0xebfe6400200e7e5548924bfbfd527fffffffffffffffffffffffffffffffffff4c82494aad500090882b1ffffffffffffffffffffffffffffd870703c76390420a1451640200c7ffffffffffedef7dfbefb77f77ffffffd200803fffd52a492d4ce4012080a05088768c61c38e3a202200
  | 3, 14 => 0xf2df7400200ffff54a924b9bbd427ffb52401007ff42a54901fffb29bfffffbdffebfffffeeff6fffffffffffffffffffffffffffffb77bddffffffffffffffffffffffffffffd967af9566fffffffffffecdcee17fffffffffffeffbffdffdfbffbfe0482200408a04a40001248000000
  | 3, 15 => 0xfdbeeffdfbafd08fffe493fee6ffedfdbc9532bffffffffffff9fca83fffffffffffff7bffff7dfffbbfffffffffeeefffffffffffffffffefffff6c3a88fffff4aba4bfffff3f5ff373bffd412055896c9211056402488002a2000000000000088003fffff940c25ffffbb76db7fffea6
  | 4, 0 => 0xff6ddffd120fffffffd24bfddfff2438100a3b050300700381a0180600000000000002940004920046401fffffffffff25add7afbed9759ddfffffd82214fffff5ebaebffff537fffffffff47ffffffffa5ffffffd2d80095d5838f83f80fc0f8743f1ffed5ffffd1248156ada04844159
  | 4, 1 => 0xe09e6e30f9a20a0cd1369383b0c8fffffffffffffffffffffffffffffffffffcfe7bfffff7efbefffffefd7fcdcefff5c7c1fe27f27c7e1f9679fafd3f9c6bbcfde3ee3affefbffffffffffffffffffffffffffffffd923ffd583ffa3ffffc0ff75bfdffffe9004016dee8912497b77a84
  | 4, 2 => 0xfffff6d7fe8f3f2fe03f03e3f0fcfffffb6bff4492955016812110567f6fbbff4c83f6b7fff492ffffffd6f9fbb548afffffffffffb7fbea6e09e64002000000000000202200012c34360c4400000000000576379dbffebf5fff20942ad0b6890882b3ffffffffffffff5fffff6fffedff
  | 4, 3 => 0xfffffffffffffffffffffffffffff04f36103091252e6cdb6dcddea13aff9b8c3e6b9f97766db6feff76b2796b6d79bfffffffffffb67b3e1e79feff3f9e4b9cf9f3cf2afeefbfffb57fe9907ff47ffe901fffb7fbf6dabff7ea3f6a3fffd80fffdbfffffddfffff5ffdbfffffb7ffffff
  | 4, 4 => 0x7fffff587cd5b7be6cdb6deddee57ffffffffffffffffffffffffffffe5befa54caffffffffffff377a84
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 547 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 547 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 547 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 547 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 28
  | 7 => 316
  | 8 => 323
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xff873e38e4791643e186d800ddd6be4ad917d7ead4ec7c64c7203ea9c5ea765e8d42ed36878170d5838976287fc4f01f7ebb9ab77c8eff50765cddc572a1b5b2727b8fd27154b3705c0568c3330a556732d01134316da8762f94bfe522e8094b1ee9cfb81ee4a5a61d5434190a3b479e
  | 7, 0 => 0x2dc2dfc42d8fa4172d3c4e342cb9b1a42c5edd722b49c7542aff625129d8b8d1293a71f927b71d74274327e3249ed59223d66c0122776461211c5a1e20d44a152086e9f02014f6c6200418631f83d1e61ec5cdd51e8d2ca81e52e8751ceb37d71cbc460c1c9b82401c71e4881beae5841bcad3701a4e36e41923043019011df917e741201749637516fa6d0e16d9da4614ea121414974cef13f7d32513b0aa6913a9910b12dfbd1b12a578e80cd12b4c0c51f0e90894833f0891d3ec075497ea072f7f9a0703f3cf06702c4b05ea760e05adbcb60508f76c048ef24e02f837d302dd727602d6b5970285c8da026b0ef801701e9d014ec4c101452fa9010c7b6f
  | 7, 1 => 0x63e0daa362feb19d62ed7c3f62551a03624cbc8961dfb50660c2b5c85fe8db155f68a1e55e248cf35e21f32a5dfc1d035dd1ec855ca815a85c6f7e7f5a85d80d59d4ccb3567c598e543448ec53e2c52952d17e2151755fe3508cb8124f794c924f0792e54deb8f024acb698b496f69e748d1af4747fa249146ed84de46bbe03845c7f05645553f8844e89d0943c02be14128b858401e74e23f53cc433f0028873d6d90453c5a87423bdd40a63b30234f399419c3395d73d238548d83364f0eb9352a871634fe19b334b1ebf2342ef2dd341521d833dc524a33a2557d338ca33330f8a76830c1874830c0c03f30be63353061e1e030166e862f9746aa2f2ce4cc
  | 7, 2 => 0x8e4a8ecf8e112fb38da15e9c8c5bedf68be79df08aa6c8a88923114b880948ff87e6404787df43fd87c5dd098645f255861c2e0f84bb531e848e986f84554d6183e6ada883b5fb248395fa128303b9378159c9f0809a223980980f6f8031dae57ff077797f16c98d7da6bff47d6d98b07d475ee27bc7bc8f7b4e07a07a7d515179f6d08479a807f8796f777578c5c47778273e62776d562d7746b30e7713c9a17654765275b65fd374d11cd373dba2437340ec507332ee94725cb80171bb686171b92228706a167b6ed9ebf36dc9ac696cf2dada6c15587f6a5d6d8d6880bd9d6811d691679d2e7c65a3f96a64e4a61b64b2fce3643c4cfc640b0b2163e67dd5
  | 7, 3 => 0xc6ca3cd4c61e73d1c509dd94c49aaf2bc3e0e389c1ef4465c11c134cc047c27ebfd91259bf9f4a40bf96f89dbe31eb63bc4588b9bbc864ccbb34bab4bb3418a8bace1b3bb88774feb7a1f54db78e6097b777c4cfb5c738d6b3e0c6e7b3dc40a1b398956eb30c7f63b2754e97b17be717b044a1abaff01394ae1cc239adc0bf04ad94f1f2ad89a750ac9d4b7eac65e7a8ac52b293aa1d5a1ca9c19100a89574a1a84c7657a50c4a0fa4dddfcfa38c8de9a29e7d11a1bba7cca1af4b50a0d8e4b19fdf00ec9f9ed0dc9dbfc3e49d09b6859a9a9c9d9a5a1d3398ede31198b731ef979656a296673857956f33f79537d78c9148ac6d9066cae38ff1716e8ef38f19
  | 7, 4 => 0xffb2aaa9fd3f6a72fb99d0ddf9f8a5f3f9b12052f9973a36f882ce78f746a627f72cb833f5edb246f5aa601df4a87c20f498790ff48dc47df3e928d1f0af8180f0a4b23fef04a3ddee573222ee232b98ed853575eb693e5beab87239ea5ac554e668c321e6663b98e485ba91e43165f4e08e32fbdfdf8bdfdfc005fcdedfcd84dda7b50cdc48edbadc31a644dbebb762db57c61adae8fa02d9ec8cf9d9bea2ced9a827dbd7eff94dd7ef4a94d79fc674d70629ebd64c5e49d6037abbd4e71ac7d3e96be5d3e17c61d181a991cfd87c68ce4da72fce143b7dcd88a925cd333cd1cd09af41ca9be243c8b49109c861f688
  | 8, 0 => 0x3d421e443cecc7523c82caf53c1a0eb13958a0f3378e462f36c21e2334f24128343d60ba31caa44b315793512eaf12402d8fa4172b6edaf12ad6a3842a92cbe428e43b1e287751382337f35b21d1e5fa20e76f15209f67771f6c42e51f5f298b1f233dd11f1de2f31d6cc1251c4397801aea0a4d1ac0a68719d937851795e897165c071915d5932115c9f8f4143b447a12859ef011f56dd811f2fca41133706110fb98ac0fccaf800f3fa5900ebc67fb0dd52f760c0d30c80a1fa6d609b19a35090539cd089092cb0833f081076dbcc5074f616d068a02260542e9eb04d92638036a186102aad2c502364b0c0207384501203cb5011ae94c00e490f2001a2430
  | 8, 1 => 0x6ecbe70b6e9f6f316ce1db266ccba2d86be756ea6bdfc9916ab65cf36aa615616a64da1869dfb63469a020e9692997356905f1de687be4eb65a9e554658d4dec6589e6d0653f837663edca6b63e0daa362c0d36d623d59bb61ea5a3f619d587e615fcb715ffebdc45f9c88fb5dd1ec855cd9d4965ccd19515ad63cb15ab1743c5a659f5157071c3856f6dacc55ca6f1f54faa4b6547a381d536d36bc53064a7252d9dbb35259d3f64fb656414f47666b4d654bd94d1f0d0a4b68370a4a3e1242493fdda948729a87475dbbe84732c7a146710d2045189047446de8f64328eb0143007ac44273a13c41a5e610412705513ff68f7c3f2081f13d5b38783d4653de
  | 8, 2 => 0x9b2729919a6fb15599b0d3c29917c933980b9786973e175396d0746a96bfd52d95cf9faa95beaa3695a5e40294ba15be9422854893ed392e92e93b1e92e0a5cc92b76c1d92251e768fd5b8278ed83cbc8dbb17a38d7050208cf9d90f8ca08ee28b313f378af523a28a59084f887fc31784a4eb09847d64f583f51b8581a96b4a81825f1681544ac5805cdfa17f4e6f717f3218677e66cd0b7e29b6107d7af2fe7c5b23ec7bf5a68f7be224367b9511f57b4906297a73dcc57a72d59578bbf1df78684b4e77f911f8775fe21d769239d8758352767506df3b74b531aa744b2fc673f5bfea716e180b709007b36ffb47d66fefbffa6fdeeb236efb5b9c6ee24f84
  | 8, 3 => 0xcbf8a2e1cad798a1c9d63b18c9a9074bc7b2b977c74fc98cc665ab70c467ff31c401c7bcc397ce49c2f82f95c28895cfc23db30dc0b1d38bbf932072be46a967be3cff8dbcfc50b1bcb2b5c1bca76cc7bc61b383bc493651bb73ec4ebaf6b536bac7e909b91526ddb8d96746b87c35b6b873dd03b777c4cfb7687b7fb6c6f64cb6b87180b3a73663b36f1e86b359fd8cb2f317fab29d1a79b270e6dfb1c7f7b8b1835a13b08cb4d5aec60e88adb40031ad236b49ab8343f3aa8f5ebaaa179779a873edcca7451c10a69ea38aa54897d8a4df4548a44f8f04a390573ea2b5914ca0cdf1f5a02f27be9ea809f79e2ebeaa9d99e6009d88b8ae9d74f3089c2db848
  | 8, 4 => 0xfbb07c3ffb8c9ad2fad91c3efa8ae9a3fa15893bf9cf5244f98822def9305a69f8213c27f7e6f7f4f6ba45b7f65a6128f60d202bf50052a3f4062968f3481209f2d76f2bf1585dc2f11ca230ed407379ec49cb77eb6e52dfe9b0e5b2e98d012ee90c618ae71ca81ee6c9add1e6b6c017e682d354e5b3348ae57b7d34e48b24f7e39c45fae2b31bb3e2699555e1b418c1e02ff8c6dff6d8e6dfdf8bdfdfdc66f4dfb9ecf3df752a01df632782de2301cddd4e61d9dcdb46dbdcae7700db22e5a3da67937eda3bba91d8a178c2d8a058a1d85ec19bd7202886d54d50f2d4e71ac7d3803890d2ef6187d2cc32a8d220727dd12c9509cee4c0d7cdfdc547cd087d4b
  | 8, 5 => 0xff4ee851fea82cddfdae81a5
  | 9, 0 => 0x3d421e44343d60ba31caa44b2eaf124015d5932112859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x180202003004072884901800c0101001282019442480c006008080094100ca2124060025040000600808009410060010406002504032884901e51092030010020400200408004a080000941000012820000200408004a080000941000018020200300404004a08000094100
  | 7, 0 => 0xca21240600000000000000000000001000000039442480c000000080000000000000020000000000000000009410000014206000000000007081e51092030000c206000000000003081800000000000000200000004000000000000003000000020002840c0000000800941000000000000000000000000000000000
  | 7, 1 => 0x20000000c000000080000000000000079442480c0000001800000010028820600000004000908180000002000000020003840c006008180016103000000060005840c00000000000000000100206000000000000000000941030001420600000004000000000094100000000060000000000000018000a103
  | 7, 2 => 0x4a0818000000100024206000000032884901800000020002420600000004000000180000000000000000003840c0060080e5109203000000000000000400a208180000001000000039442480c000508180000003000000000005840f2884901800000000000000000000004000000100006103
  | 7, 3 => 0x600000004000000180109103000000000042440c00000000000a103001282000042440c00a408180000002000000060000000c000000100000001001282018042480c004a08000000003000000000042440c000000080000001001802060000000c0000000800941000002c2060042440c004a08000094100
  | 7, 4 => 0x20000000c00000000010910300000002000000080000000000841030010820600000000000000000000000000000000041440c00040818000000000000002002504000000000000000000000000600250400000708180084103000000000025040c00070818000e1030000420600000000000000080000001
  | 7, 5 => 0x1002060000000c000708180000001c018a40600000000004a08000000000000142060000000400000010000000000000000003004040000000800121030000000200000004000908180000000000000040000000c0002081800000010000000200000004004a08000000001000000040000000c000000100000001
  | 7, 6 => 0xca21240600000008000708180000000000242060001840c000000100004103000000020042440c00000000009410000180206000000000000001000000010000000000000004000000180004103000000000002040c00000018000000100004206000000000000000000000000029020000000004000000100000000
  | 7, 7 => 0x4a08000000000000000000002840c000000080006103001282060000000000000000000000000128200000000000000000001481030002c20600000000000000100000003000000060000000400000008000000000000002000000000000000000021030000000600000004000000100002103
  | 7, 8 => 0xc0000000000000000002c20600000004000000100000000000000060001840c000b08180094103c0212406000000040000000001441030000000000000000004a0818000000300000006000000000000000000000010000000000000008000508180000000002122060030040c000000080002103
  | 7, 9 => 0x600000000004a080000941000000000000000000004a081800c01010000000200000004000000080002103000000000005840c000108180002103001282060000000000000000000000100000004000000040000000800000000000000000000000000908180094103
  | 8, 0 => 0xc000000100000000000000060000000400000018000000300000006000000040000000800000010000000200000004000908180000000000000000000000400000008000000000000002000000080000001800000010021220600000004000000080000000000000000004840c000000180109103
  | 8, 1 => 0x600000004000000180000003000000060000000c000000180000000000000060000000c000000180000003000000060000000c0084881800000030000000600000004000000080109103000000000000000800000000010910300000006000000000000001801091030000000600000008000000000000001
  | 8, 2 => 0x6000000040000001800000010000c2060000000c000000180002103000000060000000c000108180000002000000060000000800000008000000200000002000000000000000000000010000000200000004000000000000003000000060000840c0000000000000010000000600000004000000100000001
  | 8, 3 => 0x5840c000000180000002000000020000840c004a08180000003000000000010040c0007081800000000000000000000000000000180006103000000060000000c000000100000003000000000001840c0000000800000000000000600000000000000180000003000000000000000c000000000000003
  | 8, 4 => 0xc2060000000c0000000000000000002c2060001840c0000001800000010020a20600000000000b08180000000001282060000000c000108180000000000000000025040c000000180000001000000060000000c000000080000003000000020000840c00000018000000000000004000000000001081800c0103
  | 8, 5 => 0x2c2060000000c004a081801091030002c2060025040c000000180000003000000020000000c0000000800c51030012820600000004000000080000002000000040000000c000000000000001000000060000000000030818000000000000006000000000000001800161030000000400000008000308180000003
  | 8, 6 => 0x600000000000708180000003000000020021040c000000000000000000000000000000000000000000a103000000000000000c0000000000000010012820600000000000b081800000030000000000000000000000080094103000000040000000c0000000800000000002c20600000004000000000000001
  | 8, 7 => 0x20000000c00000008000000000000002000000000000000000000000001c2060004840c000000000000001000000020003840c00000018000a1030000000600000000004008180000000000000060000000000000018000a103000000060000000c000000180000001000000000000000c000000000000000
  | 8, 8 => 0x60004840c000708180000003000000060003840c000000180000003000000020000000c000908180000000000000020003840c000508180000003000000000002840c000000180000003000000020002840c000000180000003000000020000840c0000000800121030000000200000000000000000000001
  | 8, 9 => 0x20004840c00000008000000100000006000000040000000800000030000000000000000000000180000003000a82060001840c0000000800000010021220600000000000000080000001000000000003840c0000001000000030000000600000000000000000000000000000020002840c00000000000a103
  | 8, 10 => 0x4000908180000002
  | 9, 0 => 0xc000000180000003000000060000000c000000180000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 2 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 142 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 142 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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
private theorem z7_960 : ∀ i, 960 ≤ i → i < 961 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 960 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 961 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464))))) (range_split (range_split (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576))) (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)))) (range_split (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832))) (range_split (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896)) (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960))))))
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
private theorem z8_832 : ∀ i, 832 ≤ i → i < 840 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 832 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 840 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400))))) (range_split (range_split (range_split (range_split z8_416 (range_split z8_432 z8_448)) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 (range_split z8_528 z8_544)) (range_split (range_split z8_560 z8_576) (range_split z8_592 z8_608)))) (range_split (range_split (range_split z8_624 (range_split z8_640 z8_656)) (range_split (range_split z8_672 z8_688) (range_split z8_704 z8_720))) (range_split (range_split z8_736 (range_split z8_752 z8_768)) (range_split (range_split z8_784 z8_800) (range_split z8_816 z8_832))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 52 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 52 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282366919895087301564256104986181632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105497__k11_aux

theorem PEqualNP.Outside.V_meta_105497__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919895087301564256104986181632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919895087301564256104986181632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105497__k11_aux.upper, PEqualNP.Outside.V_meta_105497__k11_aux.lower⟩
