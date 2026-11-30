import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111371__k11_aux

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

def dom_92 : Nat := 0x111111110000000011111111
def goal_92 : Nat := 0xff00f000ff00f000f0000000f0000000ff00f000ff00f000f0000000f0000000
def roots_92 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_79 : Nat := 0xffff000000000000ffff
def goal_79 : Nat := 0xf8c0f8c0f8c0f8c00000000000000000f8c0f8c0f8c0f8c00000000000000000
def roots_79 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0xff008800ff0088008800000088000000ff008800ff0088008800000088000000
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xffc0f0c0ffc0f0c0f0000000f0000000ffc0f0c0ffc0f0c0f0000000f0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffc0f8c0ffc0f8c0f8000000f8000000ffc0f8c0ffc0f8c0f8000000f8000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffc0f8c0ffff0000f8000000ffffffffffc0f8c0ffff0000f8000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_92
def pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (20, 28), (24, 28), (24, 88), (68, 76), (72, 76), (72, 88), (80, 88), (84, 92)]
def r1sG : List Nat := [12, 12, 20, 24, 24, 68, 72, 72, 80, 84]
def r2sG : List Nat := [28, 76, 28, 28, 88, 76, 76, 88, 88, 92]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [26441032420380]
def xsM : List Nat := roots_92.map (· &&& dom_92)
def goalM : Nat := goal_92 &&& dom_92
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6fe31625
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888800000000000088880004400440000000000440044020202020000000002020202111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 93 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc70db89fe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe77ff9bff2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_92 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_92 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_92 == dom_92) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_92 goalM u ys) : RunD dom_92 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_92 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_92 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_92 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_92 roots_92 goal_92 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_92 goal_92 := by
    have h0 : isConstB dom_92 goal_92 = false := by decide +kernel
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

end S_92

theorem low_92 : Lower dom_92 roots_92 goal_92 5 := S_92.noCircuit

namespace S_79
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (11, 75), (12, 76), (13, 77), (14, 78), (15, 79), (66, 70), (67, 71), (67, 75), (68, 70), (68, 76), (69, 71), (69, 77), (72, 76), (73, 75), (73, 77), (74, 75), (74, 78)]
def r1sG : List Nat := [6, 7, 11, 12, 13, 14, 15, 66, 67, 67, 68, 68, 69, 69, 72, 73, 73, 74, 74]
def r2sG : List Nat := [70, 71, 75, 76, 77, 78, 79, 70, 71, 75, 70, 76, 71, 77, 76, 75, 77, 75, 78]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [76155294796870, 80561830577740]
def xsM : List Nat := roots_79.map (· &&& dom_79)
def goalM : Nat := goal_79 &&& dom_79
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x8d990af8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff00f0f0000000000000f0f0cccc000000000000ccccaaaa000000000000aaaaffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 80 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7c07c078f780f9cd9ab7ff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ea7cafbf7a5f9dd9ab7ffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_79 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_79 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_79 == dom_79) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_79 goalM u ys) : RunD dom_79 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_79 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_79 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_79 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_79 roots_79 goal_79 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_79 goal_79 := by
    have h0 : isConstB dom_79 goal_79 = false := by decide +kernel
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

end S_79

theorem low_79 : Lower dom_79 roots_79 goal_79 6 := S_79.noCircuit

namespace S_91
def pairsG : List (Nat × Nat) := [(11, 27), (11, 75), (19, 27), (24, 88), (25, 27), (25, 89), (26, 27), (26, 90), (67, 75), (72, 88), (73, 75), (73, 89), (74, 75), (74, 90), (80, 88), (81, 89), (82, 90), (83, 91)]
def r1sG : List Nat := [11, 11, 19, 24, 25, 25, 26, 26, 67, 72, 73, 73, 74, 74, 80, 81, 82, 83]
def r2sG : List Nat := [27, 75, 27, 88, 27, 89, 27, 90, 75, 88, 75, 89, 75, 90, 88, 89, 90, 91]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [80371912481624]
def xsM : List Nat := roots_91.map (· &&& dom_91)
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd9658948
  | 5, 0 => 0x7083f37a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c000000000c0c0c0ca0a0a0a000000000a0a0a0af0f0000000000000f0f0000f000f00000000000f000f0080808080000000008080808f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 92 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc71e8d37f03f03efb8041fff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcd75e9d77fabf7ffff8555fffaa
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_91 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_91 == dom_91) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
  scr dom_91 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_91 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_91 roots_91 goal_91 6 := by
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

theorem low_91 : Lower dom_91 roots_91 goal_91 6 := S_91.noCircuit

namespace S_94
def pairsG : List (Nat × Nat) := [(6, 70), (12, 28), (12, 76), (14, 30), (14, 78), (20, 28), (22, 30), (22, 86), (24, 28), (24, 88), (26, 30), (26, 90), (66, 70), (68, 70), (68, 76), (72, 76), (72, 88), (74, 78), (74, 90), (80, 88), (82, 86), (82, 90), (84, 86), (84, 92)]
def r1sG : List Nat := [6, 12, 12, 14, 14, 20, 22, 22, 24, 24, 26, 26, 66, 68, 68, 72, 72, 74, 74, 80, 82, 82, 84, 84]
def r2sG : List Nat := [70, 28, 76, 30, 78, 28, 30, 86, 28, 88, 30, 90, 70, 70, 76, 76, 88, 78, 90, 88, 86, 90, 86, 92]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [28648679164956, 28683173119516, 81475769080920, 92419479968844, 26441066104348, 81424431979590]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa5aab0eb
  | 4, 0 => 0xcd62eda4bf783504
  | 5, 0 => 0xe73071bdb90f893e6316dfdb2e160aa01aa9a8a31a75e0b1
  | 6, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888880000000088888889551155100000000155115512aaaaaaa8000000000000000555500000000000055550000aa00aa0000000000aa00aa0154000000000000015400000282828280000000028282828554455440000000000000000
  | 0, 1 => 0xa0a0a0a0000000000000000000015554000000000001555402a802a80000000002a802a800000000000000055555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x6215443104
  | 5, 0, 0 => 0x463155032175543175b60317a5504179550843175
  | 6, 0, 0 => 0x431755
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 28
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x361cd9379fdffff000f80fe0078f1e000f00c060ff379000
  | 0, 1 => 0xc0600007f01ff870e1000fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x763cd9fffffffffa95fd0feaafcf7ead0f6ad2f5fffffa95
  | 0, 1 => 0xd2f09502f01550308100056a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf609eea87b1311cf0955c821
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_92 roots_92 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 7 := by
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

theorem low_94 : Lower dom_94 roots_94 goal_94 7 := S_94.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (11, 27), (11, 75), (12, 28), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (19, 27), (20, 28), (21, 29), (22, 30), (22, 86), (23, 31), (23, 87), (24, 28), (24, 88), (25, 27), (25, 29), (25, 89), (26, 27), (26, 30), (26, 90), (66, 70), (67, 71), (67, 75), (68, 70), (68, 76), (69, 71), (69, 77), (72, 76), (72, 88), (73, 75), (73, 77), (73, 89), (74, 75), (74, 78), (74, 90), (80, 88), (81, 89), (82, 86), (82, 90), (83, 87), (83, 91), (84, 86), (84, 92), (85, 87), (85, 93)]
def r1sG : List Nat := [6, 7, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 19, 20, 21, 22, 22, 23, 23, 24, 24, 25, 25, 25, 26, 26, 26, 66, 67, 67, 68, 68, 69, 69, 72, 72, 73, 73, 73, 74, 74, 74, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85]
def r2sG : List Nat := [70, 71, 27, 75, 28, 76, 29, 77, 30, 78, 31, 79, 27, 28, 29, 30, 86, 31, 87, 28, 88, 27, 29, 89, 27, 30, 90, 70, 71, 75, 70, 76, 71, 77, 76, 88, 75, 77, 89, 75, 78, 90, 88, 89, 86, 90, 87, 91, 86, 92, 87, 93]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [28652973283355, 80630818489932, 27844663450712, 93523334092870, 27553445727260, 27588005600283, 81428722964555, 80371912481624, 93815391853638, 91324277278283, 26750453488412, 27587973109788, 93523303341132, 80622262175307, 80371979656280, 92419531545414, 27588006790683, 73732128775238]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 3 => 3
  | 4 => 10
  | 5 => 181
  | 6 => 808
  | 7 => 542
  | 8 => 41
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf705c41ee877437b15618d87
  | 4, 0 => 0xfc600d81f96bd585e2cceaceb5e67e6a9bee867b63c05fd75a4839d25531df3436f279ca294a578d
  | 5, 0 => 0x5e4435c65de5792f5c931bc85a2e060c58a22cda543a243850917ada503c90674eb9e1984e1bc86c4d64969b4ba33be44b74a3de4b4bf72e4b4559974ae5ed2a4a0adf2c48faffb446eccf9d4655042d45df835945af847b452fbda34020122b3ead407c3e6008923de2e1af3c09e2713a2028bf3616009d31bab14330fb672d30459bd52c9011aa2b79b3a22a9e58ee29962dee2885b98126809f462399bc252335bcbd22a11a23229d3c7b2130c9eb203be4f71f9096091e0868961d8f6a761cc9c3af1c97e4ba1b57c957186e5d5b184349331481f14612b0ec28121ff024100577f10fa675000f18171a0e9919cd0cc85abb0b3126cf06a25ade0412021b
  | 5, 1 => 0xac368b05ac297902abc159e4a9a60376a3ad1583a2da55dca2517d61a20177579ddbdd599d87934a9cb9acd79bda92af9a6fcff9999e593f987056a997f1ae31968e716c95b387f89549dd5993d4c7eb933021d1910f2b6791012a9d8f952c2c8f7504128e8a3bb98e5b7dc28dde56df8cb864fa8c3515b989a7494b89096abe879c57dd8728e83b8623226b855d748f83657f2a818cf35a8148be7b7f1afd4b7ee6f56d7db721f67d7cfae87cc8fff27c4ccec27a316ea279822af378b194df778f645d76d81b9276c2cb77739181fb72dd0702726d6883706fa21170375a277018e6947011c2b56ee2d3fa69ba2616691aa93a6626713e6353e13e62b17794
  | 5, 2 => 0xffc9d7e9fd4f5f94fd321da6f903efb2f877a33ef6688090f5a4339bf40791daf2d892b1f0e1bf00f0b8330ef097abc1ed763637ebca7fafeb6299b7ea004fe2e60d9a06e510ff45e4d0f7a4e2205865e0fe27e3e0fc9fcddf554119dc77e8b1dade4401d7fd36e3d7f80322d7801000d759ce8fd679b197d66caeffd2720010d26530ddd13d9efdd13cb9b9c9cf4870c97a3827c82edbaac702d58bc6d6d84fc3faacb4c2d87c32c1d34f0ebadf44adb9f122a9b764bc5cb666a1e7b5538688b4b41d1db44e027ab1e905d1b0afa7cbac5330b5
  | 6, 0 => 0x19a475de197740cd18f126be18e414bb18e09bda18450dad1839160d1819ae8b171e67371612ce01159486cc151f5a3914eefdd8148938c21447cdbb13df1b0412de1b3d110ca2451023bad90f9570600f0c191a0ebc13100e932d170dce4c490dae7a030d36c6170cefc3850ce2143c0c729ca20c4e72860c4850720beacc560b76d9b80b4037a30a74f9390a6f3e810a4b57080a2fb105095e3a4b0940f75608d63b2908c80078085fb2a008569f1407e28b48072194ba06f51ab606dfb0e00680adef064b589b047f89930467474a03f3f24f03dd2a1403d26075036aa1b803490d250306a25002f002dd02c261f6027fb1a1020479120101af7e00976cc7
  | 6, 1 => 0x2a96c03d2a8ff1692a6dfc232a547412299c8569298dbf5d293b6294292fcd2f28f37dc828a414db27fefbb127ef6918279d40fb2797e404272d84f72725347126e673d42625e9c025deed3a25b068ec25abd4f325806a0e253a3d5024af94bf24a9b65f245091ce23da77a823213da02304fa7e22f69df522e1bba1229b8dba2296f552226f260421fe1f1f218a9399215718902100473620bf4d8920a58c602049ccb52019cdd71fa07d9c1f10b7fb1ec42b311e7098df1dd6fe441daaf7f61d617d701d5c35fd1d317e921ce3869a1c70647e1c48b1b41bcfa8b11bae19731b92973b1ac5c5e21a7c2df71a32e75b1a2cc17f19c5d05a19c0001219a7bd61
  | 6, 2 => 0x411ec91540d3745d4097a27740663ffe402c464a400582c83ff0bf2a3fc656a93fc0c04c3f2d7a083ee0ba983ed86eea3d24b5253c5b550f3bfc14da3b4f1a3d3b260eb83a5f11df3a4575563a34e5e63946c3e238cbc76e387ad40837ee134137e97eb937815a803689e42935e154fc359e54fe355dc7303506897634e9776333d7e38733b190ac339be3ff332fae6d332c74c132bd202232b2fc9331aefee330fd1f7130b5486d30486669304855e62fe952f52fbf84122faf4e862f93a8752ee041fa2e7e81fb2de401b32dbb1c112d6e05102d360ef52cfe803b2c9f7d4a2c3f955e2bd121be2bbd928a2b7f1a3b2b4589712aeef45a2acf70862a9e58ee
  | 6, 3 => 0x531bde3b51fd8f3851522072514264ee5102e8dd50a3fc1c50925af250338ef64fd4aa944f961c714eba4ca34eb3b98d4eb029d74e3346e14db954264d8e00504d8d9ddf4d61e09b4ce564964ca42dac4c955ff54c09ad644c04c33d4bdd528f4b7d75ed4b242bec4ad7cd1c4ac6cb854ac528fb4a833eba4a20779b4a0bf856496fe70f494d1d5648e9240f48db84c048c4049f48bcc8b248906fe6485e5ddd484822e3471baddb47037f7446af49ed467c6ab54664ce1146392d8c45f8addc45bd8fb54585dfaf450fc42f44d1a1604476e43c444c2ea44432066643f5cd9f43504ded431cda9942d54070428b958142763d7f41e68be241dd2e32416964ff
  | 6, 4 => 0x64d99760647893d56449202f642698dd6423f14664229d47640ec39663d3bb0663af9dce6362c660627f5016623cfe5f623293d6621b795061a5f87c619331976175f99e611419696107cd5e60e7ae0660c22d93608d6bc7608aa67b603815ad5fef6dec5fd338bf5f90e5905f8d889a5ed599bd5eaae2525ddfd9325da51c825d5cc2525d43c0305d24a3bd5cee90aa5cc8854d5ca8880c5c4553575ba6253f5b6cd2ae5a978a165a8100c05a30d1f05a1f208b5a1c8c3b5a0254355944135f594107f85895ba2a58827a725882131657b09c5c57a017df57978a5b5752d81c5613bef254c4e069549bb7fe548a0f2b54814428547be5b8542733c65407fcba
  | 6, 5 => 0x7ae664077ae3afc479a043ba79927e5f7983716e792b055478fabe40786dd54b77ebc288776ad20176a26c53766d475376113f2c75bd360c75bbc354755dd77074f9d4d474c6840f74b06c807478e5047442aa737438795e7422d82d72c2d0b072afbadc726045977234d1877204c12b713424b070e9576370cbb8da706fa2117022ca076f8b6cc56f6e6cbb6f4ac0156ecf20496e4e12536e2dad716e2ad3766db83dd96da784356caa48526c572c8e6bcdd7d26b9a148a6b522de46b1ceda76af0bf3e6acecc1f6a9b45d56a21daf168f40fcb685fd79467f5f3f7673b19016738b49366f9cdce66b3a110668281786630a5f9660eddb765f407fe65b2b378
  | 6, 6 => 0x9055a457902f90439015d7978f866c7d8dfd28398d8311248d5593488d33c8608d2bb17f8c95b77f8c73be048c507f278c4ecdb38c2416488bfa5e958bd8a2cc8b7230ff8b5f1e668b1871f28a4f72c689d7c19d89411142891f5935881a3cf18693c25e867c0df585f4096085603f23853a32878519bfaf843489688404f94183d52acc83d2a93383c3ebdd83946b5682982cd5827fb76781d25cea813a240c804fa14b80345e3c7fab780c7f85d4dd7f6b87e17eff94aa7eb45e237eaeca167e6b46457e5dc15e7dfc14687dc213717db691417dacc2ec7cc013aa7ca500cd7c871dc67c6bc0b37c6110b97c2563cf7c22f71d7bbed9167b72e41e7b53b586
  | 6, 7 => 0xa4ec834ea46b1537a3cb9247a2ef5d5ea2d24b70a2d12ce0a28d7d29a1fb57eaa1e9978ea1da3c54a1bc0666a18ed664a18e89d1a15b03b3a1402a3fa0a3db02a0583cf8a03c04a6a026b41f9fdd01b59f593cf29e754cfc9e64f6109dfad3a99ddbdd599d397dda9cb9acd79c78e6ff9c21c0199c12b3289bd393bb9b7e7eb49b7ca6cb9b70917c9ad5686f9ac2323f9ab02a4099f941ac99c2083c998d00c19964075e994aad6398fd0b2b97ed192a978e163997297c1396beac2d96890bc3966c36169663304c95f7e3c59581607a95698f7094780a02945b6c0593d7927f93285ba492edd929926f0e8091da01cf914a482790ec3d3b908358cb907773fa
  | 6, 8 => 0xb64a972ab63fda60b58cbb4eb55df8ddb4f0807eb4e14c88b4bf74a6b4768aeab4025e7ab3ab12feb3a8ef69b38f3b21b363d6aab34ae595b2c926e6b2ad8870b267803fb242e5a3b1fcb8e5b1ea595cb1a89138b148803cb10d9f4cb0f84247b0c423d5b03e592cb0370d80b03359c2afcc3795afc8d858afa71131af98d97aaf2f8a87af020a17aeb35802ae6d2b44ae545511adfbabaead023225acdc496cac5330b5abf8068dabd92fbdaba70315ab2b97acaaf03a5baa1eb192a9f3fa27a9dcc2cca9c20f2fa94cbbcba9380d0ca8beb3d0a82e7678a81eceeda7fbe538a7db5abaa71567f2a6ef3d14a669f92ca6646c86a63ab4d3a6056995a536e1eb
  | 6, 9 => 0xcb01f51dcada9dd8caca4517cab26fd0caa014e8ca89e492c9bb876fc9518416c8b57ebfc84f22e5c8445d43c819a5d8c7efee25c7c79396c707f0ebc6bdc393c5e6de2dc5808df7c5352492c514e8c5c4e1e4d8c4a1dd37c44c588bc443d615c24fd18ec1f13df8c15314d6c1407a42c0ff389dc076922bc0669343c03a28c2c02dc1e3bf3b4100bf2626acbecd57bbbe0be885bdc7ec7abd497cc1bcf72c20bcf44e55bc92f95cbc8aa1c1bc772772bc52f1bbbc229728bbfcbf7dbbb1f3a1bb8b39adbaddd072bac76949babe6fdaba1f3254b9fc01eeb9a2eb08b9a2527cb81eed5db7ce1c76b7a088e3b76f8ad1b750f593b73699ccb716efa7b6bdd136
  | 6, 10 => 0xe09b5e94dfc121d7df97a2bbdf554119df4869c4df118185dee23375ddf24abfdda73404dd21aa75dcd87b89dc4ecc2fdc319436dc17a5b0db45a5e1db1ceaf6da9b4b0dda639218d9f1e1d4d97c6100d9667cead94c6222d90779f9d8d9d761d8cc28f9d8c24bcfd8b4ff03d7b9a8f0d7134e4bd6a5b9d0d6a04acbd68108ebd64df4c2d63ee6f2d6396623d5ee6c4fd5b797ccd53c9b58d520d972d4519ecad450ad03d39697c6d3759a18d2ce69fbd22f0e5dd20e72b4d1ce9b1ad193f059d1914bd1d0689154d00e7cf7cfc60438cfab51edcf4e1116cedd832bceaa5719cdea7aa7cde144aacdc82b96cd4979aacc833be1cbc0d01dcb97a333cb4df58a
  | 6, 11 => 0xf128e1ebf1123d3af07ff9c0f012ddf1f00c776af002ea1aefdfab3defd93267efb56f6cef775a93ef6d15a0ef2a0122eeec3aa2ee478f13ee387533ee024525edd694feeda6f5d9ed763637ed73bcc7ed1c4de5ed032edcecf06c1feced596fecc4c239eca4fb6cec0120c9eb0fbc7feaefea39eaaa62e8eaa8e792eaa254c7e9bcf93de98c5760e88ecbb2e7e69698e7e35cece7b6696fe7286f17e6734071e665e70ee5d439b6e5950409e52d9c9ce44a90a0e41ac3a1e3faf15be3656fe4e3356a26e29ae9dee26981c6e2541684e1eced74e1e82701e1c8923be1b56866e18b96bee16857e1e1566575e145bd57e10be18ee0f5c244e0ca784fe0c17091
  | 6, 12 => 0xffb0ec2ffef02400fec2e081fe0435abfe040581fdf6a045fde06894fdbbc656fd33ed47fc88d7effc0d3baafb1bb63cfaf02906fab7b6d4f9efd643f97300b3f9673d95f95eda95f8e8ee91f8acb5caf87dae09f8073618f7d47fd5f7609b65f7017048f68252c8f661e504f62dbccbf6078bb6f58143c5f456f396f452d6d9f3c3ac06f3936851f38d25b6f3468523f344fd0df1e563fdf1c58c81f13998d3
  | 7, 0 => 0x196cd320190cc45517fbcf3217895f36174e6b561684de2d163c85b415e5d71f15a1f170148a45731337def3131f0c001300940012f5508c12cfd5151256497e1217cb7710862e00102d7ff910023e110e9a74930db9142c0d99f7c90d8c9dfd0d0da5660cab34810c5cdc820c3db0a10b902f880b314bd10b2e44050b1f91c90a6f3e810a67b3180a60d6fc08cd4ee10867d8f5085fb2a00837428407d5570507c5325806dfb0e00680adef0508a24a0495e428047f89930421776103ad0bbb0322074c031c933902242b29022053050211eb80020810bc01a3e0d9017914a9015ab502011093880106568700c88a750091e9c0006b69f70032e6cf0007b398
  | 7, 1 => 0x34d9166134aa89de340b82d033ee395432b06b5f323162b33178bb00304fade52fe0c5022fa9eda22f71e4bb2ee77eef2e89c77e2e88f3c52e63b11b2e5611df2e42afd62d7731b92d40ea3e2cdb0d5a2cb64a292bf01aa12b87f3742ac6843e2a8288332894ea32278417b126902afb2661c30525f2d2ef25e6147c257e1ff324af94bf247f5a9e24675ead23ed28fb232e4dfb22f69df522edc02c22bb8fd9224723122145977f20f270ef2046c0262045feb6202dbc6d1fe26bd31f7580731f6cca271f3820c51ebaf9e21e6c86fb1e376b501e13370b1dd6fe441d9f61db1d617d701d317e921cb732851c86d34e1c7324611b40aeae1b105db81a3de146
  | 7, 2 => 0x574253cc567a63a654095ef153e30ad053a74003534c5fca52a6e01851cfeb9751b368b95193967350338ef64f999d244f2c5ccf4ef623904ea2c2ba4e5a15a94e41d3604c7bbd904c6da0b54c59ab5d4c4c7ffa4c03057d4bba73754bb1e73a4ba55e744b1424ae4aa3283c493e9618492052cf48d241694812457b480c041b47a634444664ce11452feca743c7f6fd42d540704203796941e9521b40bda40b40a8b60f3ff00e5c3fad44e53e3af3c93e3054693e03ce1d3d43f7053d2e166a3cdf1d7d3c9cdd323c9cd1523c809ff13c494b563bfc7fb33bcb541f3b981ee43b5260b63a19465239b48ded397b308b397216353912865b38feec04354e0353
  | 7, 3 => 0x784626b577d36893775efbcc76d25531765f8bb7763d1ba975656fe2755dd77075459527744e3c4c73aac67373558dd272f21ec072b9588b724e37d171d942d070f1eba870de6fb5707f123a702836726f8c1d706f6a92d96f4ac0156e54711a6e509c496e49b52f6dee302d6d2678db6c677dcb6c6644106c476c936ba9885f6a7f570e68fcf8f568341ff067ee7c7167db26c567bfdca4673c37d1670d3da96642ec2865e7777464d78d5f635a9ce3627d5854606291bc5fd35d485ee34fbc5eaae2525dbcacd35da51c825d3a95795ccd79aa5c93ce205c6f5d255c43cfa75c31f64c5bb31a575a8628155a30d1f05a24ebf2591a7b9858c4e47557dd450d
  | 7, 4 => 0x914c46aa9119d44c90f8204c90abafd68ffeee818fedbe848e11b4498dab35188d2c0d048c8f4bb38c2416488c1c8bfc8bf885018bdde98a8bda6eb38af65cba89c2629889796c3e89235b8a889c27af87ff5c0b8766cf198728ca3f86bd7a1186a95067869009f9864abbef8627751285e9de9d85d64f288567869f84d6df138497020183ffe23783d52acc83bce88383ab731982cd69ba82a331038298bfd4828fb82e826b27478214c6ed80d06db98085d4708040fabf7fb0708f7f9a60ed7f6d2bc17e9f89ce7e728dc17e1635127df908f97dacc2ec7d4367107c500c197c164f9a7ba4794e7b83743f7add976c799caff57983716e78a5680f78804690
  | 7, 5 => 0xb422845db3fb2876b3243e9ab2ad599eb2854fa6b1ca5fe8b1a19a32b0b06958b030e20eb00ae9a6afc39c3daf94b0f9af7f30faaf020a17aebbe826ac80f262abd398e1ab930aa3ab8f6908ab306617a9f3fa27a92f41bba91c086ba8beb3d0a8261669a7c2754fa79f17efa72643bba6646c86a626c2dea5cf3feaa58bfb1ca4a77a57a4a41a72a40dfc4aa258f0b7a23fb249a21f0369a1fb97eda1c42cbba123fa69a0e921909d19036c9bcda5109b7ca6cb9aa54d9b9a9e9d6c9a91f85d991e1b819839b5f4980424f197ed192a979aaee6966708d9952d4d4c9487aded9447707d942043d893ded9fb93844491937eb994931a7e0892613ec491731cc0
  | 7, 6 => 0xd4d22553d4d159abd3621606d310e1b3d20849b8d1f2683cd1d2fc04cfa0a52fce99a031ce62da9bce0e8324cda249bfcd262db2cc1be8d5cb3bc658cb10debeca9cbf4aca7a90afca612a65c9b7e811c95f4ce7c84bd911c819a5d8c7b7c5a3c7b77c2bc6cc8c14c5f3703ec4e4473ac4a31d34c483856cc4522614c3f4eb9bc2727bd2c250dff4c19977cec113c4adc06078cebfaef835bf972fc8bf2626acbef3de48be3b3695bc52f1bbbc32db97bc0a6c6fbbd60094bb6450a7baf23439baaba8f4ba018b47b9f4a67bb9bf8a75b9a2527cb99d88efb995bff2b97543bdb94ccc53b94a8c52b8d85f8cb7d8ef77b6d73b30b6bef8e7b642d45bb60dfb4e
  | 7, 7 => 0xf34e5e17f2e361a6f1f4ce40f134a5bef08d1eeaf0660ed2f01813edeef3821eee8cf8a3ed59a62aec03eb5debee68c8ea97411be976a105e9265c6ce82d7fd7e784f898e6c60049e63e0d27e6113ecee5e875bae5580a5de53fc814e53d6a9ee516c73be4bc1a0de4776b9de4506f26e4382cdde3c4d7e2e30cfa0ae1f7d269e188350fe15f6412e15b4994e102880adfeb8736df695baddf1ace28ded190a6deb7cf7dde99ae29de7714cdde21ce5dddc02713dd46188ddd22fb18dd1989f9dcc1b1aadc60e246dbe94161dbd9ce0cdb75ec66db6244bfdb58dbc6da978025d9667cead946ee51d82f3b6dd7d7d0ead7c334a0d765a3d1d5ee6c4fd4fda851
  | 7, 8 => 0xffef714fff9279abfe90c564fe78831bfe33e125fe31c273fd8f075efd430fd9fd104010fceab207fcd07350fccecc19fcb6f0a9fb26c824fb1bb63cfae1db0dfa02247af8b4fa4ef852e3b6f82cccb8f815f340f795e053f73ee847f629cd70f5cf717df5c1f7cbf58b4f82f5748c36f45a1e55f38e1a97
  | 8, 0 => 0xfe90c564fa27f0cbf0660ed2efc707c4ec0b32d9e63e0d27e4506f26dee9d2efde7714cdde02a806dd0337f1dc0183aadbe94161d6cbe2acd309f04abf6890afb94a8c52b6d73b30b146d476abd398e1a3407d8c98d50eed981c673a937eb9948d056f3f83d52acc7fb0708f755dd7706e68de9264d78d5f635a9ce359870de04bba737539b48ded305b944b263adc022045feb61a9ed4b00ab1a8840837428402205305
  | 9, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffc0ffc000000000ffc0ffc0f8c0f8c000000000f8c0f8c0ffffffff0000000000000000ff00000000000000ff000000f8f8f8f800000000f8f8f8f8ffff000000000000ffff0000f800f80000000000f800f800ffc0ffc00000000000000000
  | 0, 1 => 0xfff0f0f000000000ff000000ff00ff0000000000f000f000cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaafcccfccc00000000fcccfcccfaf0faf000000000faf0faf0ff00ff0000000000ff00ff00c0c0c0c000000000c0c0c0c0
  | 0, 2 => 0xfffa000000000000fffa0000c8c8c8c800000000c8c8c8c8c3c3c3c300000000c3c3c3c3f000f00000000000f000f000c8c0c8c000000000c8c0c8c0fff0fff00000000000000000f0f0f0f000000000f0f0f0f0888888880000000088888888
  | 0, 3 => 0x333333330000000033333333fa00fa0000000000fa00fa00c8c8c8c8000000008888888800ff00ff0000000000ff00fff0f0f0f00000000000000000ffccffcc00000000ff00ff00ff00ff000000000000000000fafafa0000000000fafafa00
  | 0, 4 => 0x33003300000000ffffffff0f0f0f0f000000000f0f0f0f88c888c80000000088c888c80000000000000000ffffffff88cc88cc0000000088cc88ccfff0000000000000fff00000fc00fc0000000000fc00fc00373737370000000037373737
  | 0, 5 => 0xffcc000000000000ffcc0000cc00cc0000000000cc00cc00ffccffcc0000000000000000ff00ff0000000000ff000000cccccccc00000000cccc0000ffff00ff00000000ffff00fffafafafa00000000fafa0000ffff00000000000000000000
  | 0, 6 => 0xfff0fff000000000fff0fff0cccccccc0000000000000000cccc333300000000cccc3333ffff000000000000ff000000c8ccc8cc00000000c8ccc8cc0000ffff000000000000fffffffafffa0000000000000000ffff000000000000fafa0000
  | 0, 7 => 0xffffffff00000000ff00ff000000ff00000000000000ff00aa00aa0000000000aa00aa00a8a8a8a800000000a8a8a8a8f0f0f0f000000000f0f00000aaaaaaaa00000000aaaa0000f0c0f0c000000000f0c0f0c0ccc0ccc000000000ccc0ccc0
  | 0, 8 => 0xff00fa0000000000ff00fa00ff00ff0000000000fa00fa00fafafafa0000000000000000cccccccc00000000cc00cc00fa00fa0000000000aa00aa00fafa000000000000fafa0000fffffafa0000000000000000f0c0f0c000000000f000f000
  | 0, 9 => 0xffffff0000000000fffffff0f0f0f000000000f0000000ffffffff00000000ffff0000f0f0f0f000000000f000f000f8c8f8c800000000f8c8f8c8ffc8ffc80000000000000000fffff0f00000000000000000f00ff00f00000000f00ff00f
  | 0, 10 => 0xff0000ff00000000ff0000ffbb00bb0000000000bb00bb00cccccccc00000000cc00000005ff05ff0000000005ff05ffcccccccc0000000033333333ff00ff0000000000cc00cc00ffaa000000000000ffaa0000f0f00f0f00000000f0f00f0f
  | 0, 11 => 0xaaa0aaa000000000aaa0aaa0f8f8f8f80000000000000000ff00fa0000000000fa00fa00aaaaaaaa00000000aa00aa0088cc88cc0000000088888888773377330000000077337733ff00f00000000000ff0000000f3f0f3f000000000f3f0f3f
  | 0, 12 => 0xfafafafa00000000fa00fa00070707070000000007070707ffc8000000000000ffc80000f0a0f0a000000000f0a0f0a0f0f0f0f0000000000f0f0f0fcc33cc3300000000cc33cc33ffff0000000000000000ffffffffff0000000000ffffff00
  | 0, 13 => 0xabababab00000000abababab555555550000000055555555fafafafa00000000fafafafa88ff88ff0000000088ff88ff00cc00cc0000000000cc00ccff00ff000000000000ff00ff00ff00ff00000000ff00ff00ffffffff00000000f0f0f0f0
  | 0, 14 => 0xaaaa888800000000aaaa8888050505050000000005050505fffffcfc0000000000000000ffffffff00000000000f000f555544440000000055554444ffffffff00000000fafafafaaaffaaff00000000aaaaaaaaaa88888800000000aa888888
  | 0, 15 => 0xffffaaaa00000000aaaaaaaabbbbbbbb00000000aaaaaaaabbbbbbbb00000000bbbbbbbbfffff0f000000000ffff0000ffffff000000000000000000ffccffcc00000000ffccffcc033303330000000003330333ccffccff00000000ccffccff
  | 1, 0 => 0xffffffff00000000aaaaaaaaff00ff0000000000ffffffff0000000000000000ff00ff00ffaaffaa00000000ffaaffaa050f050f00000000050f050faaffaaff00000000aaffaaffaaaaaaaa00000000aaffaaff550055000000000055005500
  | 1, 1 => 0xffff000000000000ff00ffffffff00000000ccccccccaabbaabb00000000aabbaabb333033300000000033303330cccc000000000000cccc0000000033330000000000003333333333330000000033330000ffccffcc00000000cccccccc
  | 1, 2 => 0xff00000000000000ffff0000aaaaaa0000000000aaaaaa00ff00ff0000000000ff00f0000a0a0a0a000000000a0a0a0aff00ff0000000000ff00ffffffffcccc00000000ffffccccfff0fff000000000ff00ff00323232320000000032323232
  | 1, 3 => 0x50005000000000005000500555555550000000055005500ccccc8c800000000ccccc8c800ff00ff00000000ffffffffffff00ff00000000ffff0000ffffc8c800000000ffffc8c8aa88aa8800000000aa88aa88fafafafa00000000aaaaaaaa
  | 1, 4 => 0xaaaaaaaa0000000088888888ffeeffee0000000000000000444444440000000044444444aafaaafa00000000aafaaafacccccccc00000000ccffccfffafffaff00000000fafffaffaaafaaaf00000000aaafaaaf050505050000000055555555
  | 1, 5 => 0xf8f8888800000000f8f88888aaaabbbb00000000aaaabbbb00ff00ff0000000000fffffffa00aa0000000000fa00aa00fafaaaaa00000000fafaaaaaffff000000000000ffffffff0000000000000000ffff0000cccccccc0000000088888888
  | 1, 6 => 0xff00ff0000000000ff00cc00faaafaaa00000000faaafaaa050555550000000005055555fffff0f000000000fffff0f0f0f0000000000000f0f00000cccccccc00000000ccccffffffffaaaa00000000ffffaaaafcfcfcfc00000000fcfcfcfc
  | 1, 7 => 0xfffffafa00000000fffffafaffff00f000000000ffff00f0aaaafafa00000000aaaafafaaaaaaaff00000000aaaaaaffddccddcc00000000ddccddcc333333330000000033003300f0f0f0f000000000f0f0ffffffff003300000000ffff0033
  | 1, 8 => 0xcccccccc00000000c8c8c8c8cccccccc00000000dddddddd000f000f00000000000f000fffcccccc00000000ffcccccc00000f0f0000000000000f0faaaaaaaa00000000aaaaffff555555000000000055555500faf0aa0000000000faf0aa00
  | 1, 9 => 0xf0c0f0c000000000f0c0f0c555055500000000055505550ffffffff0000000000ff00ff00ff00ff0000000000000000000000000000000033333333fffcfffc0000000000000000a888a88800000000a888a888fffafffa00000000fffafffa
  | 1, 10 => 0xffcc000000000000ffccff00f00000000000ff00f0008888888800000000aaaaaaaaaaaaaaaa00000000aa00000000000f0f000000000000ffffaaeeaaee00000000aaeeaaee0000ffaa000000000000ffaa003300330000000000330033
  | 1, 11 => 0x55445544000000005544554488aa88aa0000000088aa88aacccccccc00000000fcfcfcfc00000000000000000f0f0f0feaeaeaea00000000eaeaeaeacccccccc00000000ffffffffffffffcc0000000000000000fff0fff000000000f0f0f0f0
  | 1, 12 => 0xaa00aa0000000000aa000000ffff005500000000ffff0055bbaabbaa00000000bbaabbaa0000fff0000000000000fff0ccc8ccc800000000ccc8ccc8ffff000f00000000ffff000fff00ff0000000000aa00aa00f0f0f0f000000000f0fff0ff
  | 1, 13 => 0xfffffff00000000000000000ffff00cc00000000ffff00ccff00aa0000000000aa00aa000000000000000000fff0fff0ffff000000000000ffff00ff000000ff00000000000000ff000055550000000055555555f8f8f8f80000000088888888
  | 1, 14 => 0xffc8ffc800000000ffc8ffc8babababa00000000babababafafafafa00000000c8c8c8c8f0f3f0f300000000f0f3f0f3fefefefe00000000fefefefeaa00aa0000000000aaaaaaaaaaaaaaaa00000000bbbbbbbbffff88880000000088888888
  | 1, 15 => 0x55505550000000005550555ff00ff0000000000ff00aa000000000000000000ffccffcc0f0f0f0f000000000f0f000000ff00000000000000ff0000333333330000000000000000ffffffff00000000ff000000f5f0f5f000000000f5f0f5f0
  | 2, 0 => 0xfffffafa00000000aaaaaaaafffffafa00000000fafafafaf888f88800000000f888f888ffffaa0000000000aa00aa00fcf0fcf000000000fcf0fcf0ff00ff0000000000fc00fc00f0fff0ff00000000f0fff0ff00f000f00000000000f000f0
  | 2, 1 => 0xff00fff4f4f4f400000000f4f4f4f4555555550000000055550000aaffaaaa00000000aaffaaaaaaaaaaaa00000000fafafafa0f0f0f0f000000000f000f00cdcdcdcd00000000cdcdcdcd555555550000000044444444
  | 2, 2 => 0xf0f0f0f0fac8fac800000000fac8fac8ffffff0000000000ffff0000545454540000000054545454ffffffff0000000000330033303030300000000030303030333333330000000022222222030303030000000003030303
  | 2, 3 => 0xffffbbbbaaaa00000000bbbbaaaa0000000000000000ccccccccffffffff00000000c8c8c8c8fafac8c800000000fafac8c8faf0faf000000000aa00aa00ff00fc0000000000ff00fc00f0f0f0f000000000ffffffff
  | 2, 4 => 0xffff0000000000000000ff00aa0000000000ff00aa00eeeeeeee00000000eeeeeeeefcfcfcfc00000000cccccccccccfcccf00000000cccfcccf00ff00ff0000000000ff0000000f000f00000000ffffffffffffaaaa0000000000000000
  | 2, 5 => 0xfff0f0f000000000fff0f0f0fffff0f000000000f0f0f0f0ffeeffee00000000ffeeffeeffffffff00000000fcfcfcfc0000f0f0000000000000f0f0ffffffff00000000c0c0c0c0ffffffff00000000cccc00000c0c0c0c000000000c0c0c0c
  | 2, 6 => 0xffffffff00000000f000f0000f0f0f0f0000000000000000ffffffff00000000ffffff00ffaaffaa0000000000000000ffffcc0000000000ffffcc00ff00cc0000000000ff00cc00ffffffff00000000fffff0f0fffffff000000000fffffff0
  | 2, 7 => 0xffffcccc0000000000000000ffffffff00000000ffccffccfffcfffc00000000fffcfffcfffffcfc00000000fffffcfcffffeeee00000000ffffeeeeffffffff00000000ffffccccfcfcfcfc00000000f0f0f0f00f000f00000000000f000f00
  | 2, 8 => 0xffffff0000000000ff00ff00ffffcccc00000000cccccccc3300330000000000330033000f0f0000000000000f0f0000ffaaaaaa00000000ffaaaaaaffffffff00000000eeeeeeee000000000000000055555555fffff00000000000fffff000
  | 2, 9 => 0xffccff0000000000ffccff00fcfcfcfc0000000000000000ffffffcc00000000ffffffcc0000cccc000000000000ccccffffffff00000000ffffaaaafcfcf0f000000000fcfcf0f0aaaaaaaa00000000ffffffff000055550000000000005555
  | 2, 10 => 0xffffffff00000000f0f00000ffffffff00000000fff0fff0ffffcccc00000000ffff0000ffffffff00000000ffaaffaa005500550000000000550055fcfccccc00000000fcfcccccfff0ff0000000000fff0ff00ffffffaa00000000ffffffaa
  | 2, 11 => 0xffffffff00000000cc00cc00333300000000000033330000ffaaffaa00000000aaaaaaaaffffc0c000000000ffffc0c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x403014c080300180802003
  | 4, 0, 0 => 0x3810060540205026054010041a1240204420004078381a0c4010240c0540202c14054010240600402004100540101c02054
  | 5, 0, 0 => 0x245211068a1400270102422105000081223130154000208894380550009004111187140022048442c05500010420806015400090204440055000103c110f815400040f0442c05500008221d0e0154000407034181b500008341108065400040c0441a0550005c12110b015400020485418055
  | 5, 0, 1 => 0x81220130154000408840323650002406081901540009020442c05500024223506015400091a0442c0550000822330e015400090b098640550000812110b0c54000204844200050000812030684940009180442c055000bc222e060b54002c088ac18285000a81211118154002401024221d5
  | 5, 0, 2 => 0x24841106905400020f0441a12500008124008015400021f8442c1950002422161f01540024010442c1c500010220d1e8b54000204844782d500024760d1d0a14002f1c8b81805500008722e060b5400020480c222d5000882838060154000208840382d5000103c0d13015400021b8041a055
  | 5, 0, 3 => 0x812391e01540004058447a0550009004090884d400020480c720550011c841106815400021c8403805500024221d19015400040a0e018055000088c1106915400020884c3805500010224406065400091d8ac18285000a812110b01540034089101819500044461c19015400040883486055
  | 5, 0, 4 => 0x242210190b540002049302c055000240803040154002c1d8341828500010222e060b5400020492c720550000822230e0154002f04844202d50000812110b1294002c088341849500024081613015400022403418055000080e090181540002048502605500010720d1e815400240102472105
  | 5, 0, 5 => 0x10220d2a01540024048442c3250000812110b0494000208880380550000812110614d40004089481836500008124b08815400020a0347a1250009004090888d400510f0441a05500024a00d060154001e088349e055000109c0d060654004d048442c28500024601106915400110b07064055
  | 5, 0, 6 => 0x1022230e015400091c8406405500090081e0883540024010242220500008980d1e86540059088347a05500010722e06015400090884c640550000812102c015400570883418055000bc12390801540002048e4202d500010141406815400220a0341812500010220d2b015400040895418195
  | 5, 0, 7 => 0x1022560f81540060020442c05500008283806049400020a034be1250000812010401540409018200a5e600010280d0604940004088580a1950000822160e015400022e8441a055000081211080b540009020443a05500008980d2e06540002261101819500008225b0e015400020896838055
  | 5, 0, 8 => 0x10220d06001400020482c1405500024222019015400040885838055000240811080b54000204834186350014412110b01540009088589e055000a822230e01540004260341819500008226206015400021189838055000d0980d06065400090888c6405500024220d06185400240102422165
  | 5, 0, 9 => 0x2408390801540009088586405500008120833015400090204426055000bc12110b0154000210844182d50000812110b0b5400220f0441a0550000812110b10540065048442c055000901204088594000f08834181950000812640b01540002160442c0550001c081108015400170f0441a055
  | 5, 0, 10 => 0x88c110b01540002048e42c055000100211068154000208834186a500008d2110683140009079a01a0c50009004090b099400040f0441a05500008ce110686540002070347a1b50000806080e015400020f0441a315000088e110b0154002a0885838055000082c260e01540002048404c2d5
  | 5, 0, 11 => 0x2089b0d605500008123b0b01540009020444605500008121313015400240102406085
  | 6, 0, 0 => 0x8126d088580ac0001024220d398158000001024221602a800043f048442c056000081272088580ac0001024220d3881580009020441a7002b000126d0689864056000081211118700ac0001024da11068c5800091a0441a3d02b000040908834de05600024080d370980ac0012008121e0883580009368c0220d02b000540d0609838056
  | 6, 0, 1 => 0x240811220300ac0001024220c3c81580002049301a6e02b0001204368441a056000082278061ac0ac00048d0220d2e015800091a044880c02b0001211069dc64056000441a0c2781432c00010242026028d980002048441a7602b0001234368441a05600008121106830eac0001024220d061d180002049a0221602b0000409368443e056
  | 6, 0, 2 => 0x8120d3f8980ac0001024220d3f0158000908834fa3202b000f404088b8180560000812140683024c00010242216028658002204844181f02b0009a0908834dc286001f01211069b80ac00010441a3a0e0158007a17824221002b0000811068300a7b600008f409088405ac0008834dc1c1901580009020441a5c02b0000811068400a196
  | 6, 0, 3 => 0x8121106a1c8ac0011024220d2f8158000204844ac1f02b000c002048442c0560021804850883418c000121012110b01580002048441a8302b000126806830641b600090041106a0838c0030010220d0801580002048441a8102b00004110688c3805600024220d400c80ac00010242216028a18007a04844203202b00004093684470056
  | 6, 0, 4 => 0x24220d060f80ac00010451c0c0e0d980024010441a0c0e30005409088350405600008121106a340ac0001024220c460158000908a2c188a02b0004802048441a3a60008812111c0300ac0012024220d370c98000204828221302b000040906a084c05600008222b060700ac0001024220c4481580002048441a6e093000040908a2020056
  | 6, 0, 5 => 0x2468110607c0ac00048441a941901580002498441a0c02b0012409458304c0560009008110683032c0004964220d06015800021f8441a3d0cb0000491088341819600024220d1e8f80ac0012008220d1e8718000204844189002b000041a088341819600024220d0623c0ac00268b0220d060a1800021f8441a0c0cb000120c0f89864056
  | 6, 0, 6 => 0x8220d4c8700ac00010fcda11068658002a048441a3d02b000126d088347c0560000812114c07c0ac0012008da11068718000206899281c02b0001204088303e056000912e090883418c00048102216060158000908834204f02b0000409260341819600024220d4b0c80ac0015024220d0601580009050441a3202b00004950883418056
  | 6, 0, 7 => 0x8f4091c8400ac000102422163b0158000204834b82602b00004110807c38056000081244060980ac004e0087e110683180009020441a9802b000124c06830640560026c1211068300ac0012008121115831800021f8441a5c0cb000040936845200560000812111c8400ac0004810223d0f815800021f844880c0cb0013402048442c056
  | 6, 0, 8 => 0x9c04090883418c0004810220d3b0158000408834201c02b000047a170304c05600008121106a800ac0001024220d4f81580009021b4221f02b0001204368442c05600008121106a780ac0001024da114e8158005108834181c02b0004860020441a0c6000a8126d088340ac0001024221f3b01580011068309e1c02b0000009020442c055
  | 6, 0, 9 => 0x240803088340ac0012008120d132518000204844fc1f02b0000409020442c05600024081106a940ac00010441aa40e01580009089f43e3202b0001204088e018056000081211518300ac000102422160e0158002204834182602b0000409018443e056000081203088580ac0001288220d0e01580002048441aa102b000120408834be056
  | 6, 0, 10 => 0x85811068400ac00048109c0d060158000208831501c02b0004851048441a0c6000901211068309ec001200812110807d80009088341832093000120408834780560021848040883418c00010441aa70e0158000203824221002b00004090883418a6600010220d3701432c0012008121106a65800090f0441a3202b00004090883418006
  | 6, 0, 11 => 0x96008060700ac00010255e110681580002160441a3a02b000043f088303e196000081268068f436c0001024220d5701580009088303e3e02b000c00408834dc0560009004110607c38c00010441a0c568158000204ab0220d02b00008110683032366000081211069b00ac00120240811068418000204aac221f02b00154a9048441a0c6
  | 6, 0, 12 => 0x8123d0f8980ac0015024220c0f815800040883418190db0016809598347a056000081211590300ac00048d01a0c130158000902044101002b0007e0408834181960009008110683038c005880812110b01580002048303e2602b00004110685838056000081216060980ac0017824220d080158003f1a0441a0c0cb000040908834202d6
  | 6, 0, 13 => 0x812115da000ac00048101a3d13015800020484418ba02b0005e1106830380560000004090b0980aa00120081211062a18000204ae41a0c02b000041106830382d6002e01211068300ac00048102255060158004d048441a0c24b00004b708834180560000812b60887c0ac00048101a0c1301580002048441ab502b0004802048441aa76
  | 6, 0, 14 => 0x85811158300ac0001025801106815800bf01024221602b000040906898ec056000081211440306cc000103420260e015800021b8501a0c0930017c11068303805600024220d5e8c80ac0001024da1f1301580002048441abc02b0000409148441a05600008126d0b0980ac0026824760d060a18001106a08383202b00012045b0441a056
  | 6, 0, 15 => 0x441a3d0e0c80ac0001024060d1301580002048354a2602b0000409260347a056000900409088342cc000000812030401540024010b0220d063000220d0607064056000081238060980ac001200812b0040318002a08834201c02b0001204368344c05600024220d1d0c80ac0001024220d608158000204834be2602b0001211069b89e056
  | 6, 1, 0 => 0x8126d08b1c0ac000102422c6060158006d08834383202b000040926034b805600008124c220300ac00010501a0c628158000408834dc1c02b000482f048441a0c600008120d1e0980ac00013101211080158004d048441a3d143000120408834ee05600025660d0630c0ac003e024220d1e81580002048441ac202b00004113707c38056
  | 6, 1, 1 => 0x8121106b380ac0001044201c35815800020883418cd66300004090883196366000086e14068400ac000102422800f81580002049c8220d22b00012111583064056000240811069f40ac0001024220d0632980024010241a1013300004090f0441a05600008120b088400ac00010241611648158004d049b4220d14300004c80f0441a056
  | 6, 1, 2 => 0x90040d0609838c000102c220c0e0158002f048441a9902b00008110694818056000081201088340ac0001024220d1e84980002048441a9916b0001204088350005601024061106814bce0001024d00c0f86d8007a04810221002b00004091c8342005600024228e060c86cc0012024220d060c9800020884038051b300004090883418126
  | 6, 1, 3 => 0x85811069b80ac005a025660c0f8158000208835a41c02b000482a08834181c600024220d063440ac0001025600a068158000208a08461c02b0000409018440a36600008222e063400ac0004810d00d0606d8002401024226e0fb0000409068319e056002d00409088580ac00010fc1a0c1306580009068304c3e02b0004809088347a326
  | 6, 1, 4 => 0x9ac11068f40ac0012008121106b558000204828221f02b00004110608c3805600024080c0f8980ac00048441a99190158000208834fe1c02b0005409068304c05600008123b068400ac0012024da11068c98000906899283202b0000439068303805600024081106b500ac00120240811069b980002049b4220d093000121106831a6056
  | 6, 1, 5 => 0x36848020484420c0012008120b0883180002048441a0c6cb000041106a08380560000812d80683036c0004810220d4b015800021d834181c02b0001204050441a05600024081106a500ac0011024220d0604980002048ec1a3a02b000480204844203660002422100f8c80ac0017824220d37015800090883418d702b000040908834dc2d6
  | 6, 1, 6 => 0x9004091c83418c001200812dd08831800023d084220c02b000120426034180560013412110607c50c00011e812110b0158007c04844181f02b000220c0f8706405600008120d3b8980ac00048d0980d0601580024010dc280d063000040906831b81b60000822db068700ac0001024980c0f815800021b824060d02b00000020888c38055
  | 6, 1, 7 => 0x812e0068300ac006202408110801580002048ec560c02b0000409069f44c05600010220d0601432c0001024220d6f81580009088354e3202b0005411069b838056000081218088340ac001a0441a0c028658009208a2c181c02b0004802048441a7f600008220d6f0700ac0001034dc260e0158000001024221d02a80004110683038056
  | 6, 1, 8 => 0x881211068400ac00010241a80130158000902044fa1f02b0004802048441a82600008f409080980ac00011b4220d0e0158000204878221f02b0004802048ec1a0c600024220d063900ac00020441a3d028658000204878221602b000040936845c6056003881211068300ac000484418a819015800040883418e102b000040907034181b6
  | 6, 1, 9 => 0x9004090883418c000102416113701580009020441a0c09300058110683064056000256008060c80ac0017824220d060b580004368441a050cb0004809088303e32600024081e088340ac0001024220c0f849800240102422db06b00004110697038056000081221040300ac0001024220d728158000208910181c02b00004091c83532056
  | 6, 1, 10 => 0x10220d063a80ac0001024220d7481580002048441a5f093000040908835d005600024220d060c85ac0001024720d3701580002049b4222b02b000042c08835ce056001800811068f40ac00010dc280d37015800e6048441a0c02b00044110683038056002700811068300ac001224812114583180024010241a6e13300012110685864056
  | 6, 1, 11 => 0x102214068f40ac00010fc980d0606580086020441a0c02b001d609088341805600090040908834b8c00048342026190158000204ac0221602b0000409088e0181260009004090891018c00010441c0d1e81580002048352c2602b0000409050344c05600008126d08a386cc0012008126d0883580060021b4220d02b000040908a382c056
  | 6, 1, 12 => 0x99009088580ac00010254411068158004d04834182614300012113707c6405600010220d410700ac00068304c1c1901580009088347a4f02b0004822048441a0c60000812b0088305ac0001024220d76815800091a0441a1002b00004114107c3805600090047a088b818c0001024760d370158000276024220d063000120f0883418056
  | 6, 1, 13 => 0x10220d060700ac0001024220d7881580002088f43e1c02b000040908835e005600144126d088340ac0004810220d1d01580009368441a4f02b000040908834cc056000d0220d060700ac000102422100c8d980002048441a0c77b00004110607c38056000082216060700ac00010dc3c1106815800ee08834181c02b000040908a603a056
  | 6, 1, 14 => 0x8121106bd40ac00011b4221f0e01580002048e41a0c16b000046d0885838056000242210190146cc00010243c0d1301580004088347a1c02b00004097a034180560000004110b0700aa00010441a710e0158000001024221016a800041106a603805600008127d0f8980ac0002044181f028658000204bcc221602b0004802048441af26
  | 6, 1, 15 => 0x82238060700ac00013e4220d0606580004368441a1c02b0004809068304c326000081242088580ac00010441a5f0e0158000905844183202b0000409018340a1b600008120d0609824c0001025f011068158000208834ec1c02b000040908b943e05600008583b068300ac00013dc12110b0158000204845ec1f02b0005e091c83418056
  | 6, 2, 0 => 0x81267088340ac0001024221002be98002401024223d0fb00004093684550056000085811068300ac002680812110b01580022048441a6e02b000123906830640560009012340883418c000100c220d0e0158000902044560c02b000041106a9438056000900409088303ec0030010220c0f815800240102422160630006e140683064056
  | 6, 2, 1 => 0x9fc11068300ac0001024220d060b58002401024da110fb00004090f89928056000900409368442cc0001024220d06105800027e824220d0630004809020441a3d6000004802048442ca00010241a0c7e0158002a0883418fb02b000042c088347a05600008220d1e0700ac0012008121106a6180009020451c0c1b30004809020441a0c6
  | 6, 2, 2 => 0xbc1211068f40ac0012024086d0883580009020344c9402b0000409088347a2d60000a020d064000ac001200812110697d80002161b4220d02b000040908835fe05600024220d410c80ac00010fc220d080658002c0883418051430004802048441a76600010220e068300ac00048441a101f015800091d834183202b000480208834201c6
  | 6, 2, 3 => 0x8126d0883482c00150441a820e0158002401024061106b000540908834200560014412110607c0ac0012008121106a958000001024221302a8000409088580a45600024220c0f93c0ac000102422106801580009020441a9902b000040d4109838056000900409088e018c0001408220d0601580002558441a1c02b00012116d83464056
  | 6, 2, 4 => 0x81306088340ac00000081239080154000204c14220d02b000040908836080560000812112203032c0001026066d068158002401024220d1e3000040d060983805600008120d1d0980ac0017824da110681580002048441a4302b0000411040403805600008126d088345ac0004834dc26190158000902044201f02b000220d060707c056
  | 6, 2, 5 => 0x242244060c80ac00150441a3d0e01580009368441a3202b0005404088341805600010220c0f8700ac0002034182602865800025b0441a1c02b00004090a0e018056001e85e11170300ac000111c220d0601580002068f44c1c02b000047a088b8182d6000a8220d060700ac00048d0220d370158009201024221602b0000409088360e056
  | 6, 2, 6 => 0x9004090882020c00010241a0c8501580024048441a0c1f30000409158304c056000088e6d088340ac00151b4220d0e0158007a088b8183202b0001204088354e0560026c220d060700ac00011b41a260e01580002048442c8702b000480204aac220d600024220d2e0c80ac005f8248411068158000204846120c02b00004090883610056
  | 6, 2, 7 => 0x900409068f44cc00010681211080158002415024220d063000040908a084605600008120b088f40ac007c810220d0606580002048441b0d02b000041106c303805600008126d08c240ac006d0081211080158000204a3818261b30004802048341826600180080d060980ac00010441a770e015800090204418a802b000480204c2c220d6
  | 6, 2, 8 => 0x812110607c5ac0012008126d0689980002048e41a3d02b000082108834180560000812680684036c0004810220d0b0158002c020441a0c02b0000411069f438056000088c11068300ac00048116008060158000208834190f0cb00004370a0347a056000901204088303ec001200812b6088358000204c38220d02b000042c088303e056
  | 6, 2, 9 => 0x81211064440ac00120081211069dd8000236918220d02b00004090883504056000241a0c1313c0ac0001024201f1301580009020441a0c16b0000437048442c056002d012b3068400ac0001024100c880158000208835001c02b000047a0884038056000081211080145ac0017824220c0f8158000204835322602b000041e088340a196
  | 6, 2, 10 => 0x8f439170300ac001b888280d06015800021f8441a6e0cb0001211069b87c05600024220c0f8c80ac0012008220d370718000908858183202b0000409088341913600024080d080980ac00011e81203088158000204844211202b00004091d8347a0560000004090888c0aa00288241a0c130158000234034181c0db0000411069b038056
  | 6, 2, 11 => 0x81316088340ac000203418260e01580002048445c0c16b00000090885864055004540811068300ac0015024220d370158002a088303e1c02b000121106a606405600008121106c500ac00120081211069f5800023d024223c02b00012111e87c6405600008181f130700ac0003810220d06015800b459834181c02b00004840f0441a056
  | 6, 2, 12 => 0x24220d3b0c80ac0008834201c1901580002048354e2602b000051908834180560009004090883500c003d010220d1e8158002401024221602b000126d0887c6405600008220d4b0700ac0001028220d0e01580009368442c3202b00048023d024221060046004098b83418c00010441a940e0158000902044dc1f02b00004092603420056
  | 6, 2, 13 => 0x9168095983418c0026824220d1d0a180009018441a3202b0000409088586405600024220d528c80ac00011301a0c0e015800040f0441a0c02b0002e09368441a056000242238060c80ac005880812115401580092049b4228b02b0000409062a04c05600024220d2f8c80ac0026824220d080a18007c048441a1002b00004090883634056
  | 6, 2, 14 => 0x24080b088300ac0001024da11220158000002078220d02a8000409068584c05600368040908c7418c00010b01a0c13015800021b850181f02b000040908c702c056000081211849d80ac00048441a3c190158000001024222002a8009a110683038286001f0220d060700ac00010263611068158002401024181f1330001204088400a366
  | 6, 2, 15 => 0x812113f87c0ac0012024220d080c980037020501a0c02b0000811068300acc60000812110684024c0012008121106a598002401024141106b000c004088352c0560000812390607c0ac00021b43c11068158002401024220d4a3000040908c783e056000881211068f40ac00010242252060d980024048101a0c13300004093684440056
  | 6, 3, 0 => 0x8220d0607024c0026824222b060a180002048441a5602b0004802049301a0c600008081e088340ac009080812110683180002048441a5402b0004409368441a056000bc120d060980ac0001024220d43c81800020f0441a1c02b0000409068304c2d6000240839068300ac00048441a0c8f8a1800023d1b4222e02b00004113e87c38056
  | 6, 3, 1 => 0x81211918300ac00010441a0c9101580009020441a8202b000120d060986405600024083b068300ac0001024220d060c5800021b850700c02b0000409050501a05600090f8090883418c0001024d00d3706d8000908820203202b0007e1106830641960000812114107c0ac00120441a0c0e0c9800021b8501a5f02b00004091d8303e056
  | 6, 3, 2 => 0x900409089f43ec0001024dc1f13015800095b0441a3202b001680959834dc056000241a3d130c80ac000481022db06815800b4160441a0c02b00004091c8b818056
  | 7, 0, 0 => 0x4810220d0601436e0001024220d4c0158040908835041c02b8001204088341805601024220d061d80ae3f04810220d06015c0409930441a0c02b8000409088f43e0561200812115983418e0908c941a0c19015c040934044181f02b824220d060c87c05701024da110607c0ae0204846480d06015c0409368442c0c02b80012340883418056
  | 7, 0, 1 => 0x24086d088340ac02048441a0c02c9dc0409368441a7602b80812110607c0a197010260211068300ae0001024220d3b0158040908834181c02b808f40908834dc05700008220d080700ac0001024da110f81580002049b4221602b0001204088347a05604810d011068300ae000000812110b01541204368441a0c02b808120d0609864057
  | 7, 0, 2 => 0x268081211068400ae02049b4220d0e015c040908836520c02b80812d8088341805701024220c0f81450e000102406110681580409020441a3d02b80812110607e2405700008121106a940ac2401025601106831c12040883418050cb808120d0609a500570000812111c0300ac0908834100c19015c4802048451c0d0638081211068f438057
  | 7, 0, 3 => 0x812ab088340ac4d010441a0c0e015c121106830652b02b93404090883474057010241a8b060980ae6004810220d06015c002401024220d083210120408834180570102422b3069b80aeb4048441a0c19015c04090883418dc02b80812ab088341805701024086d088340ae6001024220c0f815c040908836540c02b8090809088303e057
  | 7, 0, 4 => 0x1024220d080980ae7a17824220d06015c047a048441a0c16b80813030883418057010441a0c0e4000ae0001024220808015800021f8441a0c0cb00812b6088341805700024220d060f80ac0012008220d060718040908850181f02b80812110703418057010265c11068300ae0296824220d06015c0409068304c051b3808132c0883418057
  | 7, 0, 5 => 0x2408110607c0ac4d01024222b06015d7e02048441a0c02b80004095b0441a05600008120d1e8980ac0015024220d0601596202049b4220d02b8081268068304c05701024da0d060980af2f04810220d06015c0409580441a6e02b82408110a0341805700008120d060980ac021f8241a0c13015c040908834191f02b808121147034dc057
  | 7, 0, 6 => 0x980081211068300ae021b824220d06049c040902044181f02ba48041106830380575f808126d088340ae0204845100d06015c5402048441a0c02b80812110607c38057010241a0c1301432e0001024da0d130158484d01024220d0639e812110683064057010441a0c130700ae02048441a0c1f015d2402048441a1002b8081211470354e057
  | 7, 0, 7 => 0x120081211068304ce60010241a0c13015c048404834182602bcd4040908834180571200952090883418e02088350e0c0e015c000208834dc1c02b008120d060980a287011e812b0088300ae02048441a0c02cd1e6602048441a0c02b8081332088341805701024da11928340af3101024220d06015e302401024220d06382408110683038057
  | 7, 0, 8 => 0x11e81239068300aeb401024220d1e815c0411068303e1c02b8081221088341805701024220d0632c0ae02048441a0c9c015c9a02048441a6e02b808122c08834180571224804090883418e0001024220d4001596802048441a0c02b80812119b8341805700008f409088400ac02048441a0c62815c04090883418059b3800040908834fa056
  | 7, 0, 9 => 0x10242278068300ae00048101a0c130158043708834181c02b8081339088341805700008120c0f8980acb401024da1106815c00b404acc1a0c02b2c41204088341805712008121106a1c18e00120081211069b9812b008834183202b8086e090883420057048451c0d060c80ae020883418cd0e015c0002049a01a0c0db2c40409088303e057
  | 7, 0, 10 => 0x10fc124c068300ae020483418260e015c9a02160441a0c02b8240811928341805701024220d0630c0af1501024220d06015c047a048441a0c02b890040908834200579d8081211068300ae2401024220d0607dc0411068b8181c02b8001211068406405601024220d370980ae0203824220d06015e7402048441a0c02b8000409050441a056
  | 7, 0, 11 => 0x9e0081211068300ae09020441a0806015c047a049b4220d02b808121e0883418057120086e090883418e021f8441a0c02865c480208834181c02b808121106840640570013412110683050c003e024220d060158001106830383202b248040908834dc05715024220d060700ae02048101a0c13015c047a048441a3d02b80004092603418056
  | 7, 0, 12 => 0x9012110683064c02048450e0c54015c0002048441a0c0930086e090a0341805701024220d0601598e6001024220d4b015c040908acc1a3d02bad00409088303e05701024da1e088340ae029e824220d06015c9a0908834183202b80004090f0441a0563e0081211068300ae2401024220d17031c041106830383202b8000409089f43e056
  | 7, 0, 13 => 0x10264a0d060980ae0208835040c0e015c480204a14220d0638086e0908834dc057048441a0c130c80ae0204ac0220d1e815c4802048441a0c1938098809088341805701024228e068f40ae02048441a0c02c81c0409580441a0c02b8081211470341805701025f211068300ae029f024220d06015d6809020441a0c02bac40409068304c057
  | 7, 0, 14 => 0xa00081211068300ae02049a0220d08015c4802048441b1d063808220d060700a367010441a0c0e1ac0ae02048441a100286dc000208835041c02b24812110683064057010fc1211068400ae023d024220c0f815c04c8048441a0c02b80812b0368441a057010241611068300ae0208835160c0e015c04090883418059fb808126d08a381a057
  | 7, 0, 15 => 0x8220d1e8700ac02340441a0c0e015c046d08834181c02b8081211a103418057010441a0c0e01436e0264024da1106815c4802048441a6e02b80004110683038056010fc220d060700ae02048441a0ca0815c121106a1c183202b80812f3088341805700024220d370c80ac02049a01a0c0286dd542401024220d0639e812040883418057
  | 7, 1, 0 => 0x150c1211068300ae2401024220d060d9c0409088342005143824220d0607c640575a008120d060980ae00011b4220d0e01580409068304c059b3808f409088b8180570102422b30607c0ae0204bccda1106815c040908834dc3202b890040908835160c701024220d06014f6e00020441a0c02865804090883420050cb93404091d83418057
  | 7, 1, 1 => 0x1024220d065140ae0001024228e060d98002401024220d063090043f048441a0c7001800811068300ac6001024220d08015c040936908220d02b9340409088347a057010241a0c135100aeda12008121106831c04040883418050cb8000409088ac180561200812118b83418e020483418269c015c9a02048441a0c02b808220d060700a197
  | 7, 1, 2 => 0x30008220d060700ae09020451c0d06015c048408834181c02b825f204088341805726808126d088340ae0204ac0220c0f815c9a090883418051438004802048441a3d61b824220d060c80af1801024220d06015c4802049a0220d0638081211a30341805701024228e0607c0ae2401024da1106831c0411068303805143890040908834181b7
  | 7, 1, 3 => 0x1024220d065200ae0208834181c7d815c000204844201f02b00812110683220057011e8120d060980ae02048441a3d13015c4802048441a0c0cb80a8e090883418057620240811068300ae0204844280d08015c002401024da1106b024220d170306405701024220d060148ae00010241a264a0158040908834190f02b82408b00883418057
  | 7, 1, 4 => 0x1024220d3701436e2430008121106831c043f048441a6e02b80004110607c380561200908090883418e9201024220d1e815e922401024220d0638001204088342005601024da11068148ae24048441a0c19015c4802048441a0c14380822140683038057490081211068300ae02048441a0c02849c0051048441a0c02b0001211068309e056
  | 7, 1, 5 => 0x1024220d063340ae8612008121106831c040408834181c02b8081211069b80a1972680812110607c0ae0204d28220d06015c480204844280d06380a0211068303805701024da1106a1c0ae0001024220c5401580409020441a1002ba480409368441a05700010220d060700ac0204ac0220d1e015c040908834201c02b808126808834dc057
  | 7, 1, 6 => 0x10dc1211068300ae02048441a0c0c8d9c0409368441a1f02b808126d088342c0570009012040883418c0001024220d0b0158040958034182602b800042c088341805601024220d3701450e00010256008060158040947034182602b80812110607e8a057000900409088303ec8428824220d06015c9a09020441a0c02bd0c12040883418057
  | 7, 1, 7 => 0x10dc126d088340aeb1010441a0c0e015c120408834182602b8000409068404c0561200812040883418e02048441a0c0c86dc12110683064051b38087e090883418197048441a0c195300ae2401024220d06071e9602048441a0c02b80812110607c4c057000bc1211068300ac0001024220d060b580437048441a3d02b980040908834dc057
  | 7, 1, 8 => 0x812113707c0ac02048441a0c02d39e9a02048441a0c02b8001211068f464056000081a0c130700ac9204810220d06015c0409368441a2e02b8081211470300a367049a0220d060c80ae2401024220d06015c126d08834183202b824220d060c80a1b700024220d060c80ac3f048441a0c19015c0409088501a6e02ba480409088303e057
  | 7, 1, 9 => 0x122c404090883418e02048441a3d19015c4802049b4220d02b824220d060c80a197010250a11068300ae02a7824220d06015c041192834181c02b800126d088346405604810220d438300ae0004810220d370158002a08834181c02b0900409088347a05701024220d06015f4e3711024220d06015c040908a1c181f02b80812b0088300a367
  | 7, 1, 10 => 0x42024220d060c80aeaa01024220d06015c00021b8501a0c02b008220d040303805704810220d0607c0ae02048441a7f06015c0024010241a0c1330000409058441805601024da11068c80ae0204810220d37015c04090883418d002b8a804110683038057a80081211068300ae00010242210028d98040908834dc1c02b9340409068304c057
  | 7, 1, 11 => 0x5a1341211068300ae0001024760d060158040908834195302bad00411068303805701024220d062280ae3704810220d06015c0409a90441a0c02b808121106a0818057000081211069fc0ac021b824220c0f815c4802048464a0d06380812110694818057000081239068300acb401024220d08015cc00908834183202b80aa2090883418057
  | 7, 1, 12 => 0x15501211068300ae00010241a6e130158043f048441a0c02b8900409088303e05701024e411068300ae021b824223806015c0409368441a8b02bb680409088341805700024220c0f8c80ac021b824220d2f815c4802048441a08063800040908b6c1a05649008120d060980ae09020441a2e06015c0002048441a8202b02422140683064057
  | 7, 1, 13 => 0x122d004090883418e02049a0220d1e815c040908834180524b8082278068303805701024220d1e81436e2404810220d06015c0409368441a051b38087e09088347a057012441211068300ae0204844181f02be9c0409340441a0c02b808f409088342005758808121106a1c0ae0049024228b060158041a048441a0c02b808120d438304c057
  | 7, 1, 14 => 0x10241a0c0f8980ae02049b4d01106815c04090883418050cb8087e0908834b8057490081211069dc0ae00010242244060158043f04844880c02b824220d060c80b277011e8220d060700af5501024220d06015c040908834180516b8000409368441a056010fc126d088340ae02049c8da1106815c121106830383202b80812110607c64057
  | 7, 1, 15 => 0x300081211068f40ae0208acc1a0c0e015d3802048441a0c02bd6004090883418057010242357068300ae6001024220d06015c043704834182602b8081211068f40a28701024da110681432f4901024220d06015c0022048441a0c02b00812115983420057015581211068300ae00011e8222e0601580409088347a050cb808121106831c2057
  | 7, 2, 0 => 0x241a0c130c80ac0204b58220d06015c040908836b60c02b9800409368441a05701024220c0fd680ae02048441a0c75015c0484049b4220d02b808121106d6418057010256011068400ae0208834181c02b31d6802048441a6e02b80812114703420057010241a2e060980aeb1048441a0c19015c0409368441a05143890047a048441a0c7
  | 7, 2, 1 => 0x7e091a0441a0c02b80812110607c0a1b70000812110607c0ac021f824220c0f815c04b008834181c02b8000409088581805612008120d060980ae023d024220d4c815c0409088501a3d02b8240811068300a367430081211068300ae02048441a9806015c041147034181c02b80a5e090883418057
  | 8, 0, 0 => 0x9004090883418c4d01024220d06015c000208834181c02b00004090883420056010256011068300ae02048451c0d06015c040908acc1a0c02b808f40908834180575a0081211068300ae02048441a0806015c040908c941a0c02b8000409068304c056588081211068300ae0204810220d06015c040908834181c02b80012040883418056
  | 8, 0, 1 => 0x1024da11068300ae02048441a0c0286dc0002048441a0c02b0087e09088341805701024220d060146ce02048441a8b06015c040908834183202b8900409088341805700024220d060c80ac02048441a2e06015c0437048441a0c02b8081211068303e05701024220d438300ae0001024220d3701592402048441a0c02b8081211068304c057
  | 8, 0, 2 => 0x409088303e056010242214068300ae6001024220d06015c0484048441a0c02b8081211068300a28701024220d0601432e0001024da110681580002048441a3d02b00812680883418057
  | 9, 0, 0 => 0x4090883418056
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 58
  | 6 => 67
  | 7 => 67
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fc07ff8fff0000000078fffffffff80000000000007f80000fc003f007ffffffc0007fff0000000000000ffc003fc00000000
  | 0, 1 => 0xf0003c7f80000003fc00000ff00f3803f079f0fcc87330e65cce0f3803f079ffff0073c0e7efff003fc07f80ffc0000000078f03
  | 0, 2 => 0xfc80007fff0000c00030079f0f00c7c00ff8f030000000000ff00000000078f0ff03ffc0000000f0003c007eff30c00030061c0e
  | 0, 3 => 0xf0c7fc0f860f00007000e00ffc0c00030061c0effc03f807f003f0003c00000000f3fc3ff80ffc003fc00000000fc87000e7fffc
  | 0, 4 => 0xf0c03c7ffffff0fffc3ff8100c0c00030079c0f0000007ffffff0f00038079c0ff000007ffe0000038007000ffcf3fffcff860f0
  | 0, 5 => 0xf00007ff90000038007000f0c0f3fc38000000003fc07f800000f3803f079000ffc03fffff003fc873f0e7f000ffc0000000000
  | 0, 6 => 0xf03ffc7ffefff0f380380000000f07fc70790f0ffc0007f800000f00038079f0f003fff8000ffffcbfff0000000ffc0000e7f000
  | 0, 7 => 0xffffffff80ffc003fc00000ffc0007000e00ccccc00330065ccef0003c007e000cc87330e650000000000078ff30038007078f0f
  | 0, 8 => 0x7007f80ffc003fc00e00ffcfc873f00000000f3803f000f0c0007000e00cccfc80000e7f000ffc73f00000000000000000ff0
  | 0, 9 => 0xffffff807fffff0003c0000000ffffffffff000f0003c0000ff00c00030079fff0c3fc30000000ffc03c00000000fc0038001ff0
  | 0, 10 => 0x3fff800030007c00f80cfc0f3803f000000fff8fff1ff0030f38038f860f0003fc07000f0ccc80007fe5000f03fc3807e00c
  | 0, 11 => 0xc007300e64ccefc003f00000000007000e00ffccc87330e00ccc0f00038061c0ef0fffc7f863f00000007f80000ffffffff8700c
  | 0, 12 => 0xfc873f0e00ffc03ffc0ff800000c00007ff9000c000300064ff2f0003c7f8100cf0f83c7006f0cffc0000000fffffffc07fffffc
  | 0, 13 => 0xccc7f30fe5cce3378ccf19a331fc873f0e7ffffffc03f807fc0f0f00038079003003fc0007f003ffc03fff80ffcffffff807eff3
  | 0, 14 => 0xcc80030e65c0e0378c0f180000fff83f8000000ffffff8001000337800f19a301ffffff8e7ffffffc73f8e65cce0c00030e61c0e
  | 0, 15 => 0xffc7330e65ccefcc7ff0e65ccefcc7ff0fe7cfeffc03c7fff000ffffc000000000f3fc3fff9ffff0c7fc0f86000fff83ff07ff0f
  | 1, 0 => 0xffffff8e65cce003fc07ffffff0000007f80ffcccbff37fe5ffe0ff8c3f181000ffc73f8e7fccfcc87330e7fccf0038c07180330
  | 1, 1 => 0x3fff8000ffcfffffff079f0ffcc73f0e67ccef007fc0f860f00f000070790000007fc00000f0f0c7fc0f860000f3fc3f079f0f
  | 1, 2 => 0x7fff000cc87000e65ccc003fc07f80ff00c87030e0100c003fc07f80ffffff803fffff0ff03ffc7f80ffcf0873c0e060f0
  | 1, 3 => 0x38c071800003378ccf1803300f00037079f0fffc03ffffffffffc03fffff000ffc0037ffff0f0c07030e61ccefc873f0e65cce
  | 1, 4 => 0xcc87330061c0ecfbff38000000033800f018301fc873f0e7fccf0f3803f07ff0fffc73f8e7ffffcfc7338e65cce0378c0f19a331
  | 1, 5 => 0xfc0003007fc0ecc87ff0e65cfeffc03f807ffff0007000e00cccfc87330e7fcceffc0007ffffff0000007fff0000f38038061c0e
  | 1, 6 => 0x3fc07f80f0ccc87330e65ffe0378ccf180331ffc03c7fffff3f00000007e0000f3803f079fffffc7337fffcceff383ff07ffff
  | 1, 7 => 0xffc73f7ffffffffc03c7fff003cc873f0e65fffcc873f8e65ccf0f38c3f1f9f3ff0c7fc0f800f0f0003c007efffffc03c7fff000
  | 1, 8 => 0xf38038079f0f0f3803f1fbf3f0fc00380010000f3803fff9f0f003fc3800000ccc87330e65fff3378c0719a330f007000e7eccc
  | 1, 9 => 0xf3fc3ff8100c3038cc719a331ffffff807f003ffc03f80000000000000f860f0ff3fff80000000c00030061ccefcbfff7ffffff
  | 1, 10 => 0x3fc38000fff0000007f80ff00c00030e65ccecc87330e00000003fc38000fffcf87338e7dccf003ff30000ffef0c03c0006000
  | 1, 11 => 0x338c0f198331cc80330065c0e0f3803f07ffff0000007f8100ccc87330e7dfcf0f3803fffffffffffc38000000f03ffc007eff3
  | 1, 12 => 0x7000e00000ffc00cffff001cc87f30fe5cfe003ffc0000fff0c38037079f0fffc003ffff000003fc00e00cccf0003c007fff3
  | 1, 13 => 0xfffffc0000000ffc003ffff0030007000e00ccc0000007ffefffffc0007fff00300003f80000030038ccf19a331fc003f0061c0e
  | 1, 14 => 0xc3fc37ff9ffffc873f0e67cfefc873f0079f0ff0c03c007eff3ffbf3ffe7ffff0007000e65ccecc87330fe7cfeffc0030061c0e
  | 1, 15 => 0x3378ccf19a001003fc07f80ccc0000007ff9fff0fffc3ff81000ffc000007f000f0c7fc0000000ffffffff80000f038fc71feff3
  | 2, 0 => 0xffc73f0e65cceffc73f0e7ffff0c00030061ffeffc7000e00cccf0383c707efff003fc07000ffcffc03f807fff3f0003c007e003
  | 2, 1 => 0x7f003f3383cf07eff33378ccf19a000ffc7330e7fccecc87330e7ffff0fffc3ff8000c0f78c3f1f9f0f3378ccf018301
  | 2, 2 => 0x7eff30c07030e79fffffffc07fff00033380cf01a331ffffff8006000f0003c00060f0f0c7fc0e040c000c7c00f80000
  | 2, 3 => 0xffffcc7330fe7cce0000007079f0fffffff8079f0ffc80030e7ff0ff0073c0e00ccc0038007f80ffcf0003c7ffffff
  | 2, 4 => 0x3fff80000000007007f80ccccfbf33fe7dfcfff383ff079f0f0ff803f079f0fffc03f807f0000fc003fffffffffc7330000000
  | 2, 5 => 0xf0003c7ffeff3ffc03c007eff3cfbff3fffdffffffffff07ffff00003c0000ff3ffffff8078f03fffffff0790000f3803f00100c
  | 2, 6 => 0xffffff8000ff00fffc38000000ffffffffffffcccbff30000000fff8007ffff0c0038007f80f0cffffffffffff3fffffc7ffffff
  | 2, 7 => 0xfff8038000000fffffffff9fffff3fffffffffffff83ffffffffffff33fffffcffffffffffff0fff383f807eff3003fc07f8000c
  | 2, 8 => 0xffffc07f80ffcfff803f079f0f0007c00f800f00fc0007f81000cc87337fe5ccefffffffe7dfcf000000719a331ffc0007fffff0
  | 2, 9 => 0xf3fc07ff9ffcff383f8000000ffffc3fffffff0038038000f0fffffffffffcceff003c707fff3cc87337ffffff0038cc8000331
  | 2, 10 => 0xffffff807e000fffffffffeffffff803ffff000ffffffffe5ffe33400c801a001ff3803f07ff0ff03fc07ffeffcfffff37fffffe
  | 2, 11 => 0xfffffff000f0cf0c0000f86000ccbff30e65cceffc0007ffff03
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffd1b7fb6fffffffffffc950aabaae4807faf554fd1b7fb6fffffffe4807fff554a81b6a36afffcffffffc950aab
  | 0, 1 => 0xfff6fdffffff7aaffea6daeff85f3917f279f0fcc8f331e65cceff3b7ff6ffffffd9f7fbefffffaaffea7fafffc551015a078f03
  | 0, 2 => 0xffe4807fff5545d1917b279f0f55d495a978f03a0126824aeff05d1917b279f0fffffffc950aabf5127da4feff34c09131261c0e
  | 0, 3 => 0xa0c6e80d860f0a89f6a3eafffc5d19179271e0f5500158050003f5127d8050aa3fffffffffffffaaffea4900aa8fd9f6a3effffc
  | 0, 4 => 0x36af5540aed825b0100c5d09179271c0f00000036af5545d09179271c0fffe4807fff554aa3b6a76afffca2e6e84d860f0
  | 0, 5 => 0xffe4807fff5540a39027229f0cffffffc950aabaaffea7fafffc5f3917f279f0fffe495ffff557fd9f7fbefffffffe4804950000
  | 0, 6 => 0xfffffffffffff5f3917c050a0b5f226872795a4ffe4807fff5545d1917b279f0f001b7f8000aabffffffc950aabffe4807fff554
  | 0, 7 => 0xfffffffffffff001b6a0000aa8888f221e25ccccc0b331665ccef5127da4feff3cc8f331e65ccef5127da4feff35f3917f279f0f
  | 0, 8 => 0xaaffea7fafffcaaffea7fafffcfd9f7f8850aab5f3917f279f0fa89f6a1e25eecfd84003eff554ffffffc950aabf5127da4feff3
  | 0, 9 => 0x551b7f8050aabf5127da4feff3ffffffffffffff5127da4feff3fd1b7fb6fffffffffffc950aabfff6fdc950aa3a0126824aeff0
  | 0, 10 => 0xaae495ffaf557a8cfea1fa7cfc5f3917f279f0f576095c1500035f3917c4d6a5baaffea7b29faceee4807fef554f5090224fe558
  | 0, 11 => 0xcc8f331e65ccefd1b7f8050aabaaffea7fafffccc8f331e65cce5d09179271c0fa2f6e86d8e3f0aaf6e87fafff40aed825b0100c
  | 0, 12 => 0xfd9f7fbefffff02e4804900000ffe4807fff554e4127924eeff2f5127d9251aa70a39027229f0cffe4804950000ffffea7fffffc
  | 0, 13 => 0xcccfb31f65cce3370cce19a331fd9f7fbefffff5d09179271c0f5500158050003aaffea4900aa8550015b6ff557ffffffedfeffb
  | 0, 14 => 0xcc8d131e65c4e0260804100000ffffffc950aabffffffc950aab337084e19a311fffffffffffffdd8f379e75ccfcc8d131e65c4e
  | 0, 15 => 0xffefb35f75cceeccffb1f65ceeeccffb1fe7cfefff6fdffffff7ffffea4950aa8fffffffffffff00c48009000005f3917f279f0f
  | 1, 0 => 0xffffffdf75eefaaffea7fafffc00000036af554eefffb7fefffe0260804100000dd8f379e75ccfcc8f331e65cce2270c8618a330
  | 1, 1 => 0x1b7f8000aabfffffffb79fafcc8f331e65ccea0c6e80d860f05f2000727950400026800000a0a0c6e80d860f0fffffffb79faf
  | 1, 2 => 0xaae4807faf554cc8f221e65cccaaffea7fafffc088d021a0100caaffea7fafffcfffd97fffff5ffffffffffffffa086680c860f0
  | 1, 3 => 0x2608041000003370cce19a3315f3917f279f0f550015b6ff557ffe495ffff557fffd97fffff5fcc8f331e65ccefd9f7f9e75eef
  | 1, 4 => 0xcc8f331a61c8effffffc950aab133004e018301dd8f379e75ccf5f3917f279f0ffd9f7fbefffffcc8f331e65cce026080618a110
  | 1, 5 => 0xfd091336ffd5ecc8f7b1e65cee5500158050003a88f223eafddcfd8f333effddeffe4807fff55400000036af5545f3917d271e0f
  | 1, 6 => 0xaaffea7fafffcec9f7b3eefffe0270ccc100221fff6fdffffff7f5000024fe5505f3917f279f0fffefb37fffddeff3b7ff6fffff
  | 1, 7 => 0xfffffffffffffffe495ffff557cc9f7f9e65eefcc8f379e65ccf7f79dff3fbf3fa0c6e80d860f0f5127da4feff3ffe4807fff554
  | 1, 8 => 0x5f3917f279f0f5f3917f2fbf1f0000000000000fffd97fffff5f0009020000008cc8f331e65cce3370c8619a330fd8f223effddc
  | 1, 9 => 0xaed825b0100c3370cce19a331ffffffc950aab55001580500030000000486050ffffffc950aabcc0b331665ccefffffffffffff
  | 1, 10 => 0x1b7f8000aabaaf6e87fafff44c09131665c4ecc8f331e65cce0009020000008dd8f379e75ccf001b7b0000aaa0000000000000
  | 1, 11 => 0x3370cce19a3314c09131261c0e5f3917f6fff5f0000001201004dd9f37be7dfcf5f3917f6fff5fffffffc950aabffffffedfeffb
  | 1, 12 => 0x888f221e25cccffe484ffff555eccffb1fe7cfe001b7f8000aab5f3917f279f0fffe4807fff554aaffea5f25eecf5127da4feff3
  | 1, 13 => 0xffffffc950aabffe495ffff557aaefa25f25ccc00000036af554ffe4807fff554000015800000300104ca08a331fd1b7f9271eaf
  | 1, 14 => 0xfffffffffffffec8f7b1ee7cfefd9f7fba79faff5127da4feff3ffbf7ffefffff888f221e25ccccc8f331ee7cdeffed935b71c0e
  | 1, 15 => 0x136084c110001aaffea7fafffc00000036af5540aed825b0100c5500000050000a0c6e809000a0ffffffffffffff772fde5feff3
  | 2, 0 => 0xffffffdf75eeffffffffffffffec1b7b36efffeffefa25f75cccff3b7ff6fffffaaffea7fafffcf5127da4feff35500158050003
  | 2, 1 => 0xf7327de4feff33370cce19a331dd8f331e75ccecc8f333eefdde0aed825b0100c5f7997f379f0f3370cce118321
  | 2, 2 => 0x24ae550fd9f7fbefffffffffea7fffffc33304ce09a331ffffffc950aaba0026804860f0a0c6e80d040e000c4800900000
  | 2, 3 => 0xeccfb31fe7cde0000003229504fffffffb79faffd9d17befff5ffd9f7f9e75eefaaffea7fafffcf5127db6ffff7
  | 2, 4 => 0x1b7f8000aabaaefa27fafddcdfbf37fe7dfcfff3b7ff279faf5f3917f279f0f550015805000300000036af554ffefb3495088a
  | 2, 5 => 0xfff6fdffffff7fff6fdedfeff3ffffffffffffffffffffffffff00127d8000aa3ffffffe978fabfffffffb79faf0a2902520100c
  | 2, 6 => 0xffffffedfeffb0aed824900008fffffffffffffeefffb4940aaafffd827ffff5caafd827faff5cffffffffffffffffffffffffff
  | 2, 7 => 0xfffd97c950a0bfffffffffffffffffffffffffffffffffffffffffffb7fffffdffffffffffffffff3b7fe4feffb0aed825b0100c
  | 2, 8 => 0xffffea7fffffcfffd97fb79f0fa0c6e80d860f00ae4805b01004eeefb37fefddeffffffff7dfef000000208a110fff6e87fffff4
  | 2, 9 => 0xffffea7fffffcff3b7fc050aabfffffffffffff0019178000a0bfffffffffffffff327df6ffff7cc8f333eefdde00104c8000221
  | 2, 10 => 0xffffffedfeffbffffffffffffffffd97fffff5ffffffffffffff1100048010001ff3917f6fff5fffffea7fffffcfffffb7fffffe
  | 2, 11 => 0xfffffffb79fafa0c4800d86050eefffb5f65eeefff495fffff57
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 348 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 348 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 348 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 348 then wireAt i else 0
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
  | 4 => 2
  | 5 => 41
  | 6 => 431
  | 7 => 334
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x59eff31e3bcbcf83
  | 5, 0 => 0xff1402e3fe955a6bfdb25139f2df304eec0120c9da2b1c5bd8c65fc3d88438e1d7134e4bd0d60dd2d0996e0ad0884f81cc633682c6aa8ed7bb7d624dbaddd072badb3c22ba003e60b4bf74a6b0ebb3bca8866b3ca7e0c8458ded8c298d244b807984e7c675bbc3546a67580465c1fcee5956dbfd5568bfc4551775ad53e0e8d650a3fc1c48c4049f3c6ce6c636f79d4a35bcc53b2c6cfe4e2398f7bc1ab20c41047f8993
  | 6, 0 => 0x24c899ac23ed28fb23823642232e4dfb22d7fab322a5f6b42209441921b73a4320fcde8020f0995f2045feb61cb7def31c1c4bf61bfdb1331be1b86d1bb2a7941aa769ce1a6b7b7c199098eb196cd32018a95c601801e665179929e216673d1f163c85b41635a70f162eb0081589300e14d7e998144042841391f0bd1367fd081337c8a112fe3cd4124ccfb611cf43e610d498160f574f140e888be30e787ecd0db9142c0d450a750d0da5660bfc40af0b902f880a3becf90974d91a08f8516e08b8c2d107c5325807a99317074b8e6c0711dcb205813dda0508a24a035b8c52032bd219031c933902205305017914a9011a11b80107101300be46510007b398
  | 6, 1 => 0x47996e7e47610e4547583e6946970277462365474592e281455d893f453ed49a444b85404370fa37428e716141e9521b41db393940eaa7804053c5f6401ac5c74011d69e3ff00e5c3faf89603f8ba27b3ebae1653e39add83d43f7053ceb51493aaba37b3a7d28f53a29d0373a1946523a114e1d39ec334539721635390384f83845a51b36e2cd5f354e03533480507e345e85a033507c783263468d318974dc3178bb0030d2c54d2fafd4b32f9ce7202efa43c72e8379062e6b3fd02e3be0cb2e28c69a2d9aa6282d8ac6512d2c44852c041ad42b0e608b2aee0b502aa84ae729fb38b029f30e6f29efb55b29dff57029784a0a2967ca402894ea32286b7a03
  | 6, 2 => 0x6a28b0386a0bd4d369e4ddc36831a40767fc572167e9eac0675fd2ed66a214726618cf326588d54764d9b0c064beb02a64a99672645f069463dd58df6259b0206257b21761576eeb614a231f60b37d08600340db5e5643055db14e2c5d869dd05d0405205b89d7005b28c65759f7349359e281ef59d9cc2e596f2cce59352cdd58d99a345836f9ce57dd450d56a90125550b547d5503942a54cd3d9b54ba951552f45c7c5259078c51b40dff51b368b95193967350fa818a50f21c7c506be08f4f5a01224eb8e1eb4e7c22544e5a15a94ce91cc24bb072024b6cbefd4b0486d34a636c744a383d97493e9618488b00f1486f99fb482f42f8480c041b47ffd2ce
  | 6, 3 => 0x95498e099487aded93ffdcf092896fdd92613ec491731cc090b0d8f190991d5b9044caa68d8a200e8d1506cb8bdde98a8b3e7fef8a58c31488bbcd4f87aaba5286e8317c86bd7a11866e421f85f4bb5084121c8183ffe23783b8bcfe83ab7319838e027e82ff5c7182e263ee8293255e827e665682652daf8240c1f3820513c980d06db97ff8dc907fc45dc07f54a1917f01a1ef7cd60f3d7bddfbed7bc306737adf28a879d738a9797079a2784626b577bf654575eb2c8e75d702fe73da725173d6785372f21ec071d085746fad73756f6dfc346f3ac0d56ee990216e6f67b86e68de926e664a426c94a5db6b9523a36af1adca6abe84b26ab89d546a3bb3f4
  | 6, 4 => 0xb9383736b8dc6fabb887e1c1b7164f6fb6d73b30b6ae082eb63ac59fb627ea56b6176c5eb5837528b52df598b4e56c45b4900952b31e69b7b2e117bab2d609ceb2ad599eb2ab37feb1fa03f8b19e67f7b16974afb14c7f3fb13f6506b10e8490b0d49ca2b01961c8b01160cbaf7f30faaf5265bbaf3f9e18ad4ed288ac40d22daaaac494aa45edcda96f57b7a92f41bba7c2754fa6f63fd2a5918495a4d003ada41a6701a3d170d5a3be25f3a398c28fa1bd6152a172ededa168edbda0c84abca0546c529f7223e19e2506ba9df78a709cc4deb19c72b6379b5f3ce79aff3d699960fc1d993dbab498e3c98d984812c3981c673a966be5b79669b40b95d8117f
  | 6, 5 => 0xe0b73143e02e67d2dee9d2efde2454f5ddc65de0ddb3911add90358bdd46188ddd204527dcf9f34ddcdca5e9dcdb2251dcbd8fe4dcb4eb66dc60e246dc0183aad9c4da5fd82fb858d817352bd7d7d0ead575192ed56e43a3d552a954d549080dd4d159abd4607150d3fc9538d2b015e1d283dffdd2752e99d0c5872bd05043d1d006b11fcf7a33a3ce9d3e20ce99a031cdd42cd1cda56a6dcd262db2cbbe8375ca612a65c8871d95c7b7c5a3c7ab1318c6af7915c6862452c5a703a2c58b8041c4d33c57c4cee043c3e76c6ac2fb24fdc11d5d39c0b44874be7a1803be3b3695bd636ca5bbca377cbbc625e4bb5d0ccbbaaba8f4ba4ca603b9bf8a75b9a5c9a2
  | 6, 6 => 0xff49e895ff1be598ff13a5e2fed0752ffe90c564fdb2209efd456101fcfaa944fcab477dfc6a3ed2fb87f633fb5bcf11fa977f8afa6712a4fa080fb3f91b4feef8b2c402f80bd8b2f74e5c64f553b444f4b86f8cf4428aa6f43fad94f4356bf3f3aad792f165b019ef8007caeec83648eda52365ec5ef04aec205dd1ec03eb5deab5c8bbeaaa0215e976a105e9388858e84059a2e8214730e68e8887e68e6ef9e6298117e5b359a9e5580a5de462fae6e4506f26e241ae7ce0c3fcd9
  | 7, 0 => 0x3343e390332f810533244f15315bc645305b944b2f003c332e6b3fd02d5908b82cad3b7b2c31e18b2b3c69d52b2af3e02924972429232b4728af9a5f288ed4c228207c61281d78b0276bf29426569c102651b39b263adc02258025e124ff4721229309582147b2fd1d8723f51ce086db1a9ed4b0199e7aa517c56feb16a42e16160eed0415db4d20157f099d15742f591481e5d813f27ec2122a023411cf43e6100b99e30feebe940f714b620da4b7a20c317dcb0b817cc60b7766c70b37431a0abef0e30ab1a8840a04aa7a0974d91a08990917084ef3d5076bf6f607617b5007117bf606bfb200064f30bf041e4780032711fa0276dc470270056701776b38
  | 7, 1 => 0x6767c1cc65714b3262662c9d61d5f95c60f12cef5fe90dcd5fd5ebf55f72562b5f5b611c5d06666d5c8a06e65a6d6e2f5a44be38598824d559870de05978f4fe577a95a054eff27d5473cee3543796e853eb07ff53b5c66e52ead60552954aba518f7ded4fda7b884f7aedc34c722d774c1223b34bd03ee84a7aa79a49fb344e48ca1dbc482f42f847996e7e46b480734598d9b844a68c4043f0258643ae2f5e42f0cef84213961c41e17bd84190ca34414ba75e407123da3ebae1653eb16dc33e6c6bd73e4b3d223d56bdcb3d2617ac3caaa86239e59e3b39aab1c139a2473c38aa7fc7386a8eda37c4265637209aee371254d235a7d874352057f3345cc566
  | 7, 2 => 0x95545abb93858abe92e6c63c91cea01a910650fa901bf6448f24d3da8f0f263d8e6a34898e39e6cd8e26592d8d8a200e8d373c838d056f3f8cdbff108cdb68298c3cc8988adcc43d8aaa592c8a07c28589ce2f2488c15f1d884e22da873c58ee8590226a852d218484db178a82a8d641822e62ac81f5d0b581b6bb1f806fb2f17fa5dd3b7e82f4ee7a5445877a44b4617a359cf777eef944775efc727751bd6d76d0251c7646de6b75a041517504c40274a00f5773e7d5d773da7251737efb7371f85f95719a8c95706a02ee6f9ad2516e6be5196e68de926e5f80a26db588ec6d8cab316d61b8066d3410946ca457a0694bdd7b69333d946824fd29681b1772
  | 7, 3 => 0xbffa5c0dbf6890afbeef7125be892f6dbe35be4cbd8aa3d9bc8e4b0dbc320ea2bb198632baa25494b8a236eab8108679b7ed6f75b5315adcb50bed72b4aa0870b45de1d4b42f23bbb371c355b1fd89f4b146d476b03fe7b0aea8c2a4ae6cf235ae166edfaddfa7d0ad062f98ac697835ac5f927eabe1eb54abc8c376aaa2a43aaa43ac89aa03678ea789cb4da7352f85a6aaa7a9a62fb2c9a628ccd1a501be4ea41c08bfa3407d8ca2e17a9ba2aa32e5a0c8261d9e2506ba9dcb88ec9cc284059bcc592d9bbd5e329b53526c9af294439a6431699a1d8b969a04723f99d2a7f498d50eed98393037981c673a97d73f9a9707c62896f25d5696c4d50f95756ef6
  | 7, 4 => 0xf49540dcf487fdd5f37fab4af2af5709efe662c2efc707c4ee2e736eedc9519eec7677dbec0b32d9eafd5c43eab5c8bbe75050e0e6298117e5de32c4e5d76e0ce587600ae552236de255bf92e1c290e3e117a08be0f2ac9be0eaf74bdfdbb9f7df1d8cc7dee9d2efdea34f60de02a806dd45bceddd0337f1dc0183aad9d450ead9b431f1d92f6d67d8b22d4ed89c0bcfd6e48293d6cbe2acd6b9b840d640fc17d62fc9aad6131b26d606fc28d5f23f8fd5c3a1fcd55b2a88d3d61630d309f04ad18a09cad17bb78fd0a5b099ce5562d0cd6949b4ccb413c7cab81a0bc9465139c8ab6b18c7f93595c6e0ea5fc59157cac2e15360c2dac1d6c2c2ef33c023419a
  | 7, 5 => 0xfebadb2afe541c63fc8cfd35fbce96c6fb2b4d89fa69a470fa27f0cbf95b2466f928bfa5f89d5a13f7c46a27f7bd8086f6fa701cf5993204
  | 8, 0 => 0xf37fab4ad89c0bcf91cea01a681b1772315bc64502700567
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x101000000006100000000e10000000811000000012100000000a10000000c810000000000020000002100000000000300204c82000000000000000000410200510812000000040100005408120000000401020000000001c851081300c854081300
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x20
  | 5, 0 => 0x1084232063188441144211ce210cc51884411062
  | 5, 1 => 0x210ce210922
  | 6, 0 => 0x129886a90242d0c10910139ec71daa1314b2a10a
  | 6, 1 => 0x6b05211de81298b6150810a2c131027b44f131c2
  | 6, 2 => 0x43c4a14d8c7084290908109a8108a85b0457298e
  | 6, 3 => 0x4318a131105384c6218243dca431828a04868a02
  | 6, 4 => 0x1c84c8cd8d5084a6084c609ac149886322a1210c
  | 6, 5 => 0x10a2c18988509a25304c1896f129939b1486144c
  | 6, 6 => 0x1294c528421314e1084814582109084210f8894a
  | 6, 7 => 0x6b58f6a8455a1124210213d0d7084a1484a42c47
  | 6, 8 => 0x109426084294dcc6084e6a1025a1021310c4104c
  | 6, 9 => 0x53145529a861da83484c92e4b530ac5098a63dc3
  | 6, 10 => 0x60e4a14d826318250a711284850a4d1a9e85962a
  | 6, 11 => 0x9090a1204a629882a248131cc6210a6490c6c053
  | 6, 12 => 0x12a4c12942521428884c521021086f120428a228
  | 6, 13 => 0x908109ac1218240842
  | 7, 0 => 0x589826214863d888a10842848521025290c4310e
  | 7, 1 => 0x12208609025310e1204d6210f6204b63112434a8
  | 7, 2 => 0x12112121828b10c409086284c4310f60a4c6098a
  | 7, 3 => 0x4098c109081090a5218c6a1085b04c128424094b
  | 7, 4 => 0x5214c4310a4224a6210874502420484085140988
  | 7, 5 => 0x620484204863448631cc52962421489218d4084f
  | 7, 6 => 0x7b142608485084c4218c721ea421484210853108
  | 7, 7 => 0x6290c9a04a6210a6894a58a281098a1290c92188
  | 7, 8 => 0x13d884090c149c25084a13051529ca109485204a
  | 7, 9 => 0x521084214c129884218a5310c42908121488b10a
  | 7, 10 => 0x1aa1216c6094c12902
  | 8, 0 => 0x10842108
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 7 s ws hint
  | 1 => checkCutEntry dom_92 roots_92 5 s ws hint
  | 2 => checkCutEntry dom_91 roots_91 6 s ws hint
  | 3 => checkCutEntry dom_79 roots_79 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
private theorem z5_176 : ∀ i, 176 ≤ i → i < 181 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 181 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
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
private theorem z6_800 : ∀ i, 800 ≤ i → i < 808 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 800 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 808 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))))) (range_split (range_split (range_split (range_split z6_400 (range_split z6_416 z6_432)) (range_split z6_448 (range_split z6_464 z6_480))) (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split (range_split z6_544 z6_560) (range_split z6_576 z6_592)))) (range_split (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688))) (range_split (range_split z6_704 (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 z6_800))))))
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
private theorem z7_528 : ∀ i, 528 ≤ i → i < 542 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 528 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 542 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 41 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 41 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 10 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 10 := S_95.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000ffffffff00000000, 16, 48)] (by decide +kernel) (by decide +kernel) low_95

def target (x : Fin 7 → Bool) : Bool := (340282366920862266918028347591727513600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_111371__k11_aux

theorem PEqualNP.Outside.V_meta_111371__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862266918028347591727513600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862266918028347591727513600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111371__k11_aux.upper, PEqualNP.Outside.V_meta_111371__k11_aux.lower⟩
