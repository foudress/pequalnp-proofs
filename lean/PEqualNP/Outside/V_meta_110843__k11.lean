import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110843__k11_aux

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

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xf0f0f0f0800080008000800000000000f0f0f0f0800080008000800000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffff0000aa000000cc00000000000000ffff0000aa000000cc00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffff0f0aa008000cc00800000000000fffff0f0aa008000cc00800000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_111
def pairsG : List (Nat × Nat) := [(15, 47), (15, 79), (36, 100), (37, 101), (38, 102), (39, 47), (39, 103), (43, 47), (44, 108), (45, 47), (45, 109), (46, 47), (46, 110), (68, 100), (69, 101), (70, 102), (71, 79), (71, 103), (75, 79), (76, 108), (77, 79), (77, 109), (78, 79), (78, 110), (96, 100), (97, 101), (98, 102), (99, 103), (104, 108), (105, 109), (106, 110), (107, 111)]
def r1sG : List Nat := [15, 15, 36, 37, 38, 39, 39, 43, 44, 45, 45, 46, 46, 68, 69, 70, 71, 71, 75, 76, 77, 77, 78, 78, 96, 97, 98, 99, 104, 105, 106, 107]
def r2sG : List Nat := [47, 79, 100, 101, 102, 47, 103, 47, 108, 47, 109, 47, 110, 100, 101, 102, 79, 103, 79, 108, 79, 109, 79, 110, 100, 101, 102, 103, 108, 109, 110, 111]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [78233086144356]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb1d79c79
  | 5, 0 => 0xc44eb2
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000ff000000ff00cccc0000cccc0000cccc0000cccccc000000cc000000cc000000cc00aaaa0000aaaa0000aaaa0000aaaaffff000000000000ffff00000000f0f00000f0f00000f0f00000f0f08800000088000000880000008800ffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | 6, 0, 0 => 0x1f5a06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0fc1f83ccc798f3c0c41883aa3746ebff001ffc00fbff7f80040083ffffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0fd1fa3ccd79af3c0d51aa3aa774eebffaafffdffffffff80550aa3fffff55e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 7 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 7 := S_111.noCircuit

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

namespace S_127
def pairsG : List (Nat × Nat) := [(15, 47), (15, 79), (25, 89), (26, 58), (27, 59), (27, 91), (29, 93), (30, 62), (31, 63), (31, 95), (36, 100), (37, 101), (38, 102), (39, 47), (39, 103), (42, 58), (43, 47), (43, 59), (44, 108), (45, 47), (45, 109), (46, 47), (46, 62), (46, 110), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 120), (57, 59), (57, 121), (60, 62), (60, 124), (61, 63), (61, 125), (68, 100), (69, 101), (70, 102), (71, 79), (71, 103), (73, 89), (75, 79), (75, 91), (76, 108), (77, 79), (77, 93), (77, 109), (78, 79), (78, 110), (80, 112), (81, 89), (81, 113), (82, 114), (83, 91), (83, 115), (84, 116), (85, 93), (85, 117), (86, 118), (87, 95), (87, 119), (88, 89), (88, 120), (90, 91), (90, 122), (92, 93), (92, 124), (94, 95), (94, 126), (96, 100), (96, 112), (97, 101), (97, 113), (98, 102), (98, 114), (99, 103), (99, 115), (104, 108), (104, 120), (105, 109), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123)]
def r1sG : List Nat := [15, 15, 25, 26, 27, 27, 29, 30, 31, 31, 36, 37, 38, 39, 39, 42, 43, 43, 44, 45, 45, 46, 46, 46, 48, 49, 50, 50, 51, 51, 52, 53, 54, 54, 55, 55, 56, 56, 57, 57, 60, 60, 61, 61, 68, 69, 70, 71, 71, 73, 75, 75, 76, 77, 77, 77, 78, 78, 80, 81, 81, 82, 83, 83, 84, 85, 85, 86, 87, 87, 88, 88, 90, 90, 92, 92, 94, 94, 96, 96, 97, 97, 98, 98, 99, 99, 104, 104, 105, 105, 106, 106, 107, 107]
def r2sG : List Nat := [47, 79, 89, 58, 59, 91, 93, 62, 63, 95, 100, 101, 102, 47, 103, 58, 47, 59, 108, 47, 109, 47, 62, 110, 112, 113, 58, 114, 59, 115, 116, 117, 62, 118, 63, 119, 58, 120, 59, 121, 62, 124, 63, 125, 100, 101, 102, 79, 103, 89, 79, 91, 108, 79, 93, 109, 79, 110, 112, 89, 113, 114, 91, 115, 116, 93, 117, 118, 95, 119, 89, 120, 91, 122, 93, 124, 95, 126, 100, 112, 101, 113, 102, 114, 103, 115, 108, 120, 109, 121, 110, 122, 111, 123]
def mpG : Nat := 0x3fffffffffffffffffffffff
def pool6G : List Nat := [50981787086692, 50840824928570, 115815090840688, 95920431195225, 118052245944921, 103617383064634, 50712261114415, 56535430358128, 84796568582735, 103488011854937, 63133022244666, 60607748989999, 116780936356976, 84796566561871, 50712261780527, 103591781688378, 116953257957744, 78233086144356, 101413290989924]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 10
  | 6 => 297
  | 7 => 1103
  | 8 => 662
  | 9 => 39
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf6445f5ae80a91644a221c0a44d40efb36ccde252430d7d2225b5f581602362a115c05130f55e0c8
  | 6, 0 => 0x20083ef41f05c2681e9f2ddc1dc834b31db437791d7b666a1cf88f811cb5cd011c3ef1e418925888185fc28317f6bf5a16acae38161e79d51540e3401486977c146de57c13d034a8139381df1348e38e125e925711fb253c11cc76e710c158f010613b5a100e5818100087bc0f7935cb0f4445360d42ef720d40be1b0c70d6520bce1c190b39fd0f0b2cbf290aa64aaa09dd5c2c098b7226093d9a560863b3ff0808b1a806e46e1a06bc3f620641cbc4061ee6bc060ea40705e643470518e21504eb2c55047c4d100425aabe0424e03b04164b0103eb20ac024d935302132b2d020811230207ef2c01f2ba4a01c6b55201294fc500bef6510058debb0018019b
  | 6, 1 => 0x42655ab0424fae90423adf9041e9ba9a416a98c94132c759410b3a7f3fdffb1e3dc8c2183d9b873f3d5c99593d4adaa13ca619353ca60a5a3c6509683a9ff4ea39ae47dc390a9d5b380da3c337b555da3731181a3701c3713605044335f2943a358bcbd43486a13a34660d3d343574fc33e5e0d132048cfe31255631303a05e3302f06653017fb3d2e8a85c52e8638c72d5d059d2d01a0e22c5aabf92c0753bf2ae3a6f12a8f57ae29e880c228f5b1f228c8976827cb222b277a4f47275e69d92743063726ebbd4a26ba059f26b1db3025eb0a8d2595c2112571854f24f5051123aab2d323013fdf22c79ef822b3aba221b7d72220d1ad1220cae53f20c22818
  | 6, 2 => 0x7183a33070ce9ca46f6609b36e954bad6d9857e86bea73236b2291a66aebe5e56a22ec2769843af268223d0b67a0e497659c8adf64d7ee4964d6f5566324eb3c62f87f2862d8219e6207663f618d1b3260a975a8601e514f5f7a1b795f1ccff45e0cd01e5c7a160f5aee292a5a4285cd5a1d800959dc7d0d594311d4591270ca574051ba55ea166655217fe754a06e12535aabdf520797155083ac3750306b704ffc6e7e4febebbc4f7aebf44dfd2a944da5737a4d2c6f354c489f864c1573b74be4e92a4b77ad054a722e714a4150294a219f0047e8dd6347b0a73e47571cdb46f2ac16459a6b1c44d79c8d446c0596442f1a904320af3f42c1095d42912947
  | 6, 3 => 0xabf47c4faa36fc99a75b62a4a6a10af6a55a897ca4d06aaea4635603a348c4faa3324df9a1d039e3a038174ba0270da69f565e539f10b2649bda2ff19bac10fa9b359ee39aef8e7b9a86cc2899a1eade99855f439948af81963fd0fb946f9cfc94473f0e943610e791c6628990d93f10905ef4038f9c8d7d8f34ffe18e427e658cf978fa8cd8f7328cb02a658b72df238b24c0c4881aec0987350a05865e3c67859b2774858214c6836f92b4836b2d9e80a79a677fc6f6717f49363b7de191a77c2d56747b687da87a78f95779cd74b178bcbed2789afcba788989d376e0827276d43c5375a14cd6757427f17529401a75212808733b7cc471fb1f4671c0fdb4
  | 6, 4 => 0xf490ecd5ebe6640cebc4faa1e750de15e704dad0e639d85ee39a2deedf4548b4d908d56ad814b55dd755e02bd3960f1fd1ab802fcaca242fca7bb90bca132439c85693b8c77fc5a7c6f4f36dc5d69b55c51a61c8c31917dfc18e893ec001035dbfe6d724bfdddb97bf557c39bee06fdebe74452dba0d62a4b6abb9aeb4c423b5b32de9fdb2ca3b6ab169cf96b1454f7fb088981caf61c332af27f2bcadaa7b49acb41e7b
  | 7, 0 => 0x79798d6076ca8b5074f5184072f7f9a0703f3cf06eb5efe06931115067e8d7006702c4b06477c68062a64c9060a6a3f05c4722905adbcb60593684105549b7a0534e27e052a474c0508f76c04f27c6e04d04f7504c9cdcd04c274a204b758f40469870f045d2b9c03d63cb303ab2eb5037b898703652a72032b7c5c0313303702f6ee5302dd727602d6b59702cd2a1102a8b1740285c8da02802b10027a56cc02608f5601d9bbc601c8edaf01c0a2e701b30eda019d61e401701e9d014b17eb0145ee08010903cc00fe0bba00faa88400e40cbc00e3454100ddacaa00d9abd000bd337000b9ea4b009d1b8c007c5079007add30006f4674003debbf0013caee
  | 7, 1 => 0x1265f56512373fbc1217d2181210122411ed677b11a581a2119b4df511523d8b1145afce114315eb1137c776112d69cb11191dab10c2f50510b8574d1099bed01090d49310856c471055792e101383e80f544ec70f4c529b0f3ec5f50f3ad1d20f1c36880ee442100e9ae28d0e18e35e0e150fb00d4560cf0d0c48db0cff68d80ca67d530c52c6710c3a54940bda75390b9faaee0b5dff560b4e86960b37ca880aacf1fd0a8dbed60a885b390a8559900a6e173a0a448bfe0a43a2c80a35e04f09fcc31209c3bd87098bc15f098b722609892a5e097db02509380fd4091783d608c240fe08b20ca80891d3ec0863a529080ed28007c4f17b07b3f6a507a837ab
  | 7, 2 => 0x1ad056141acd78dd1abab8251aa030a61a8af6b41a66aec01a65eb411a5568401a4307a919edad7f19d9f44219d2b00a199cc2f119352012190ee44f19011df918ecd0c918c6294d182592c017f3691517c643f817bf34b417b4472e179f56e0178e88c9175808f016f9ee2416f60d7916e0664516d5794f16a9a7d6168e6279167f33641677a176166259e6166030cc1634d816161db57d1610978315e1007b15d18ca615c9631715b587c91581e15915670eae1566e6f2152fb4ee14e9bf2214a27132146ac20b14415da413f7d325137d159a1354f8ba134bd76913381194130cb9c813093ac912f79db512d65d8612a578e81293253a127d75521268faa0
  | 7, 3 => 0x22ee6797228d49a2227764612271615e22508b89224177ba2238671a223317b1220305322192358f21758c3321704206215c413a20e5525020d44a1520b904b820ae554020a9d5a320a5f1212086e9f020784d89207271d8205b4efb20525893202c095d2014f6c62007b270200418631fb8a6361fa43fc11ee5c8bd1e89ccb61e78be8a1e6747a31e5362b41e4bb9171e42d59d1e164d8a1df8bd821dd37b561d9922031d6f7c091d207d1e1d1043301cf51ab41cdae5cf1cd9d5571cbc460c1caf01861cadccc41c9097a41c8e841f1c71e4881c530fd81c463f541c1b4f211c0a2a701bf5e1041bd7173a1baa94c31b8fdf631b6db82a1ae869901ad32a77
  | 7, 4 => 0x2aeb6d2b2aafe87f2a9d14172a994cca2a8749b32a529f2e2a23f4e029ffda8d29e34875295b6156294bd3cc293cc1c1293a71f929118cb728fb3b4428e7344628e171ee28a985ec2899f5ac2891e9e228727a44285c4dd92856dfbd284b8a6b28370b722831dca628182ffd27fd4f1127dc8a7c27cfa7ba279a93582795f4ba278674e2277ca5ed276c2f192763609f2757fe6827531fb9274327e3273ffb7f26e0e4b826cf67d326bde4b6267a268c267858ab265d7657264017842616ccf425ba81a22571854f2557a55d254d36b02543d5b82501b9e924d2d63e24b64aa324b2ba8124115f1d23daaaca23a2aace237cdf752378220f2303c0fb22fb5a03
  | 7, 5 => 0x3449c64134169700341521d8340361eb33fc8fad3347d5dc33153461328181fc32607e9c325632be3233e70f32226dfb320592b63202a67731fa49f931d1f65631cb1f3231b117213144371030fe9cc530fdb59830e893b330cc821c30c1874830be6335305d900f30166e863001560e2ff316df2fce003c2fca71a22fc5c9d62f3605002f2ce4cc2f01fb1e2efc0c8a2ed47f692ea7b6542ea2529b2e2d98992e1b1a982df7d7e62dc3e1b02dc2dfc42dc2b55f2db7a5782d920e5c2d4b4a562d3c4e342d0125432ce16d0d2cc663a72ca043cc2c9b14692c8ed7c32c8b66352c6d3d172c5edd722bb7946e2ba14e5f2b92157d2b6264c42b57f9062b57d14a
  | 7, 6 => 0x3f521db63f341a963f0ca2f23f0028873ea0d5ee3e43a00d3e4151ca3e14c40d3e02b9c43dc8c2183db910c83daeaf7e3dab0aa53da1925e3d6d90453d459d153d0d0d823cef233b3cabcc2d3c763adf3c7613233c5a87423c58ab683c26095c3c0990d83bf15eaf3bdd40a63b801cbc3b5d85393b56b80b3ac82e5e3a45c5f43a3594ac3a1361173a04e49639b5888339a480be399419c33976a0a9390fc926388b48393887afd2386169bc380da3c337dbbf0e37c37a0f377554eb36ee023836c2c61036ae2358367e9fd2367e3a47365c1b033652973f364a8554363581d93506e00b34fe19b334d5864834c1eb7a34b1ebf2347febe2347c9b2f347ab70e
  | 7, 7 => 0x4b96cca04b6ff3774b526d134b4d97c54af7ca634adc668a4a8dc97d4a7565e54a4638e34a1e2fb04a1c65924982a83a493c112548eba98648a6f85548a074f048471d1647bfe51347aa70d0479248a74776b23b47690df2472c79c246f7d7e646f2ac1646ef871d46ec3db946a5bd274634331745f240664594ea5f458999a045553f88454b59c2453e4e0444f1f74244b8afa144b5fb63449cab7f447f0811446036eb4434ab2043c02be14357b9f7434e2aa4428bfec1427afdc5421dfd19421ddd7141fd432741e127b141dca50e41665d3f416478b34128b85840de23d140d7e2fa4062af3140615e6b405c40e340438986402ec0493ff50f153fc732ad
  | 7, 8 => 0x56e49f1156b3e7e056832d61564e7ebe55ea166655e5f96d55de241e55be021c5596417f55440f99551f462254ff352254c5c3a154b6764c548979ee5476faa35462dc16543f07e954323c2253fe502253da5f2753877f1852bede4352ab434552411d3d51f7152151c3b81451bceae651b27c0b51920652517d8ba05132601451313968510ba27b510786b551057281508cb81250705f9250703bbc504b4d284fee32ef4fd24aa64f9572af4f3dc68f4f2f8ef04edfaee24e4a033f4e350ad14deb8f024ddd2f934dcababa4daf738d4da15a284d974eeb4d51dbb64d005ddb4cdeec904cd1460b4cbf4ce24c940c4e4c84b7a04c83a5fa4c30b8a94c14f961
  | 7, 9 => 0x62ece910627b2c3c6279d8166261d50e6236c44d62369c91621c3cdc617e618d615fb1026105ed1760fd27c860ad96c660927ba8601628c4600c5bfc5feaad155fe8db155fc85b925fbf91bb5f7f5aa35ed32edf5ec6fa7f5ea479365e9bfcdb5e542e935e3f459e5e0501665ddd22a35d6865ba5d2a089a5d2251fb5d2039a05cecb17c5cdc6b8f5ca815a85ca274f65c911fb65c7a160f5c6f7e7f5c6f06355bc1c96e5ba8fc525b841a055b5bdba75b2f385c5ab5f5015aa9b1995a9eb6445a9addfb5a85d80d5a6ac51a5a659f515a25d2055a04736659dc7d0d59b96e7759b50b9859775ad458990b0c586e969a586b5a9a57fe302e577cac465738a9f5
  | 7, 10 => 0x7228215c721be5d972063d997199e6aa718f5416716ac3be70abd6ca708c04e070607915705eacfd7047e444703d20ac6fe36aab6fc74e8e6fb0790f6ee49ddb6e6c0d696e6463096e0704176dff6f096de910696da735336da50fba6cf2dada6cf2899a6ce927626c3955c36c30ddd46b5c883c6b47c2456b12ba756adc34cb6acca3e36a7750716a40920269d17f0b6989a0f66937a9b768fdd11e68e6710468e44eaa68cf74db681828b067af1d8a6789532e678286006770f1946769073666fc8cd3666162a166472dbc66028f3c65a3f96a6566451d64e7d4c564e4a61b64cfb0566454b17d6439c0ca6401096263f73ea16345a0bd6324fa4962fa3f29
  | 7, 11 => 0x7e1cc0b37e0913087dd44e6d7d7f39fa7d6d98b07d58310d7d3698b97d1f84c27d0d2faf7d0305217c2253c97c0960437b92d5907b7562417b6994847b4e4f277b4e07a07b3f20127b35e3317b1d5f0e7b0f8c157aa904247a9af9cf7a94adbc79a807f8799459167982b673796f777579473eb6792b006d7897571877919002775bb9297756b3d07713c9a176a42ad4769aab27765476527603029975fe789e75e9fdec75e5f45875b65fd375ae762f759330d2758401bd75517b827516bf6674c41937746f70fc744b2fc673ea894e73dba24373a42ebe73a42e16736600f473631c917352e4577332ee947321822a73196ec27318b35072d6cc9f722a6edb
  | 7, 12 => 0x8bd8affb8bd3b9018ba7fbe18b7973b78b48ecfb8aa4cf7d8a6c67b389fc154189d827e989c1a697899b0836898c180c8951777289187f71886c70748850a225884a06e7880affe887ef607b87afe7fa876543ae8750cffc86e9adc2868e9052868b433b86721e108618141a8602850185c6cf2f85ad787d8549889385325e868496e31e84948c63847892e484288f378422344c841b59318406884283e2b03383d8973a83bdb7d783b5fb2483b3d10983abaf3983134f6282f8a7a782af60f1829bc4ac81f99a1680d89b06809a2239804fcc11800163fe7fea82347f7740317f570ff07f16c98d7f0d5c5f7f0181c57efe8b0a7eeebb767ec36c387ebd748f
  | 7, 13 => 0x9dede79d9dbfc3e49d693aad9d2c109c9d1992669d1299bd9cf576d99ca0039b9bab27c59b8fb2109a9a9c9d9a5d01ff9a552cae9a53094c9a1ae87b99f0740999ed0e1c99d4205d99a96ef6999572f6998ff080995eda82993a630598aa0e7c98980c91979656a2975d650597033c9d96cc2a19965daa89963fd0fb95774b2a95738f3a95100f30950e478c9506cb2f94cd206b93da54a19388ad7f9282103691d10b0191945fd9913f8f6790faa97290f27a0090f0952e9098c1af90641fd39031877b8ff1716e8fe67b148fd09c778f9c8d7d8f4736618ed7b53c8e4e612b8e1d882c8e0bc07a8dc0fb368d817df48d38fc838d2c73ce8d1b7e4b8c466190
  | 7, 14 => 0xb430c5d5b40f1e9bb3f28450b3a34628b33107d2b252b8f1b1225d74b0b93c27b0b75cd8b0451b3baff6235baf9c5338af7c2f46af750a15af5c0aa0af104157ae42d19aae0157b3adeaa89dadc0bf04ad3c9579ad0c3dd7ac9d4b7eac65e7a8ac5930fdac52b293ac523555ac484c9dac2ccb35ac013418ab8d39dcab40e85faa36fc99aa1d5a1ca9e134e3a89574a1a711bd3ba6a14fc2a6971700a68e99e8a6292400a5ecd2b1a5dbc66ca53f16dda49337c9a46037bda3e9b62ea3d1e73ea3ba5e21a3120dc9a2d4b0bba2c6791ca257c8cfa1d88848a1d49452a1d039e3a16a781ba11191f4a0aa0458a01da0619f017de09ef5815a9ec525f09e216545
  | 7, 15 => 0xced66d1ace7c4248cde82ec6cd679067cd44df27cd2dcdf1cd224311ccbd058bccaba200cc88d239cc7f974fcc6544b9cc0d5595cc057ca9cb82671bca9d12e7c8c84686c8bc9a67c8b49109c871f6cbc7d6cdfec6f4f36dc639282cc631dc6cc627700cc490a242c3931b8dc24e5a2fc219e298c1ef4465c11c134cc0c99b53c0b3ed53c0b3447cc0ad224fc0116838bf96f89dbf7ad17dbe3befbebe1895fcbdd7fd38bdb64b1ebd816734bc2492bebbe8989fbbe8538dbb144307bace1b3bba7e2584b85cbcd7b8160f6db7d0aaf6b7a087e6b777c4cfb7103733b6d3c395b6abb9aeb6456f25b5c738d6b5a4d64fb59fa9bab530286ab5196c22b43b05b8
  | 7, 16 => 0xedaa811fec3446d8ebc4faa1eb477ce2eaf44f31eaf3ab7deab89a10ea86bbddea7dd9e1ea1af7f8e9cf2f0be989b9d4e8bdf12de603d098e5d3c32de4cb9d88e4802607e44924d3e3b08f7ce3a64fdee39a2deee3873068e36d6b55e32084a6e301bae3e2dbfd61e2bad37ce2989782e1e899f6dfdf8bdfdfdd4bbcdfa6d682debad3e1deaecad4de1a2cf5dc9f5b07dbb46fdbdb9571fcdb8b9fa6db89aee9db8828b0db6756b3db57c61adaeafa2fda222d67da208f12da17b84ad908d56ad8b3a6c1d84c0d0fd843fd29d7e5b337d7b888aed755e02bd74b9fccd64c5e49d63f6ad4d5fe0f03d4fca1f7d4e71ac7d4a27a0dd48e1c56d3a72901d0563805
  | 7, 17 => 0xffefecaffa0eb0fff986b781f78595cbf771dbe4f6a8dd66f6934b7bf4f981c9f4ba130ef1ee5b8bf12a388cf0c94cbfef9d6152ee9f484bedb1d2a7
  | 8, 0 => 0xd1f0d050ca67d530c96cc030c8c6ab90c773f860c5d09e50c51f0e90c0d30c80bfe0a830bec28f30b0609310ab35a530a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d609de22d109b19a350958a75709362f25090539cd08f35af2089092cb0833f0810816e3da07c4f17b078c2302077fc41e074f616d074f5184072f7f9a0703f3cf06eb5efe069910f8068a0226066678db0542e9eb053879fc05133d1404d9263804c0635404782a16039fa6b50335e21d030b9f2e02c61e3b02aad2c5029f3d0302259117020738450177affb01701e9d015fae67012c952501203cb5011ae94c00e40cbc00e34df100ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x1acd78dd1ac0a6871a8a871e1a69146e1a23b7671a017ca419d9378519adf71319532120194af0fa19056fde18f6971718d249fc17beeb92179e92531795e89716a9a7d6168f19c11674c53815ecdf7b15d5932115c9f8f4158378621566e6f2152eeb8e14e4c6381472a59a143b447a13e03d4013b9b2991398ef5013753dcd13741cbf136e7e03133beb4813172ba712afea60127e0843120d0f3e12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b1133706110fb98ac10cf47f7100673930fd78a7a0fc3b1df0f6354fd0f597a970f3fa5900f3ad1d20f0eb80d0ee442100edacd9f0ebf39420e0eabe20dd52f760dcb36fc0dadfa5a0d3268a6
  | 8, 2 => 0x2c6412602c54b4db2b61d0852b57d14a2adb030f2a92cbe42a709c152a23fcd82a134ad929cf964b29c1469029bd37e22993b03c298a64c929488055292cd5a028e43b1e28d33cda281f543527b71d74279ef9052795f4ba27700177263c19f42617efd52603f20d254a64ef252c39f925050bbd24ebbc0224bbdf5924582c842406283b23d4433c23c8f7f1237cdf752337f35b22643afd224177ba2192b39b21746136211ed87820e76f1520d53b2f20d44a15209f6777207f55312073dbac20413c611fbbfa2b1f598dcd1f233dd11f1de2f31eb998df1e5362b41d6cc1251d29cf891d12c60c1cf51ab41cca14431c4f9d401c429a3b1afe2ed51aea0a4d
  | 8, 3 => 0x3f236fb03f2081f13eaffdf93e70b6583d6e44253d4653de3d421e443cd658e83c82caf53c5a87423c1a0eb13bef7fd43b6409d33b20111c3ad1ad2e3ac240543ab9038339b588833958a0f3392c4c5d38e1339038b59803386f3fd637db8c59379bce5137839df336c21e2336b8da2f36703f89360b263135d682b235c8138a35758c3a353ad8eb351f28e73517af4534f2412834d58648340a2dc333c660013380ffa732f7a6263281b02f3242a89b321af59831cd2cc231b11721316d48f4315b8c383157935130f8a76830ef0df930be63352f407caf2f2a78582efa42272ee480802ed6cecf2ecb0af82eb4e17b2e4d59812dc2dfc42dbc729b2d012543
  | 8, 4 => 0x4fb656414f47666b4f3dc68f4f23b3f54ef8d9b44ee79c974eaf31d84ea4dd984ddd2f934d8b8bdc4d625a1e4d1f0d0a4c976bcf4c197ce34b8bd0864b7de2204b68370a4a3e12424a1c65924982a83a493fdda9490f85aa48c49ed04881287348729a87485d335648262bfc47aa8650479eb2bf4732c7a147311ff74729fcca4719203d46f7d7e6467d24f346710d20466ebc01465f8381462e36a1460f732745c7f056454ab35b451cc42c451c491b44bce07c4464ac9d43a7e3b54328eb0142f46acb4273a13c4210a9cf41dca50e41a5e610416b83fa41533fe14129e34b41082a1641063c8740c7e70740bb7374404f1c0b404bf199402ec0493f6bf118
  | 8, 5 => 0x648b31c76439c0ca642c250c63edca6b63e0daa363c0dad3637cf86f63794d0763457f7262ece91062e4a82461ea5a3f619d587e61705634615fcb71611f4c95610435b360e283726067bfc35ffebdc45fe8db155faa0f485f42f66a5f41db0e5f0070025ed814615ec4e5225e46c38d5e10b92b5dfdfb1f5d2251fb5d220a4f5cd9d4965ccd19515c5f392f5c4f4d0e5b79572b5b642e405b5f44915b104e755abc8ed05ab1743c5a85d80d5a659f515a3189ca5a07587a5a04d7e258d9d41758afec95586cdc5d57fe302e57897d185709eed657071c3855ca6f1f54faa4b6547a381d53e616ec53064a7252f4ce4052d9dbb352c7434051b693ab4fd86023
  | 8, 6 => 0x781b5a2d77e7dc9d775fe21d7718055977039448768084537656ba3b762e800a7610422375ae762f7546e97a75001a6b74b531aa749a9120748f851c744b2fc67433b9e773ff13d173f5bfea73ce2ab673c806ee739aba4d736600f472f0848b709007b3701cc08b6ffb47d66ffad12e6fc605806ecbe70b6e9f6f316e6463096ddf9bf86dc9ac696d7021b16ce1db266ccba2d86c6fb5386c3fb0cc6c2af9786c21c35c6bdfc9916b6945db6aad1ab569dfb63469a020e9698745fb696c7d4d68eb74dc687be4eb67c38335679d2e7c66a00faf66963696668492776673a3f3661c891c65a9e55465a3f96a658d4dec6589e6d0657e3cb1653f8376649c97a1
  | 8, 7 => 0x904481bd9016997d8f9c8d7d8f76f72b8ed83cbc8e51afca8dbb17a38d7050208cbc55858ca08ee28c9532ee8bf8ef468bd8affb8bd5dd3d8addefd28abc432d8a31c075897f98c8890870db888cc9de887fc3178836d176878f7c00873a781286ae66318552cf1784a4eb09848e733984515c628379858d8335bccb8315e72a82af41db82912c538245fc6c81c436db81a96b4a8108163e8059a252800163fe7f4e6f717f07cb617e29b6107e29734e7df89e587dbe67387d7af2fe7cd1c3137c5b23ec7c5139427be224367b6994847b560a617b4f81ea7b0689127ae5581c7a915ed17a72d59579eed83c79eac4a479e4cdcf7914b7d478668a14781bbe88
  | 8, 8 => 0xb359fd8cb2f317faafe6373aafb0ccd5ae42d19aadb40031ad59fbe6ad4d2290ac590283ac0707d9ac040c56abd6dc81ab8d39dcab8343f3aaf8f363aa83b7faa854886da7b45779a7325707a5efcd55a5bb94fba41dbc29a390573ea2dc573ea2856c09a2801d8da1f93924a1227608a11191f4a0cdf1f5a02f27bea01ea3699fdffdca9e57715f9e2ebeaa9d99e6009d5b548d9cc887c49b2729919af4a6149a24df759a1ae87b99e605dd9980045f99563c299953801d980b9786975d6505973ed5bb971b78fa971576b396bfd52d95beaa3695b644f0959819669575775e94ba15be93ef512a93ed392e92e0a5cc92b76c1d925f47ca90ca03d590bb5efa
  | 8, 9 => 0xe4fa4eb6e48b24f7e145aa89e04b7191dfdf8bdfdfdc66f4def13f23de2301cdde1a2cf5dd2676c2dcdb46dbdb9571fcdb1011a3d8bf007fd8a058a1d76b586dd7575791d6d9413cd64c5e49d513ef94d4f48d21d4e71ac7d33ae6d7d3261dd9d303e22ad2ef6187d2093797d134612bcfe6bf07cbc2a3a1cad798a1ca61dc07c95ae30ec88e04d1c8056c20c7d6cdfec5abd77cc57e8c6bc56e85b2c4fea445c4c3a943c401c7bcc35c2706c24a4dcbc2054b3fc05ae385c01f313fbe91cc00be46a967be137c31bcfc50b1bc61b383bb73ec4ebaf6b536ba7e2584ba6412eab91526ddb7f3667ab77b7096b777c4cfb7687b7fb6b87180b41962a2b36f1e86
  | 8, 10 => 0xfe2ccde8fe1aa226fc5f5fe7fbb7c077f6b1a46cf65a6128f5fca222f4062968f3efffe7f2301733f110d2ecf0c94cbfee9ef714ec489f2beb6e52dfea7dd9e1e9c11186e8b74285e7b46f4be7484ecae60659a2e5b3348a
  | 9, 0 => 0xf4ea3e47cbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb2f317faad4d2290ac905a35aa83b7faa31aba40a11191f49222e770904481bd63e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13d421e4436c21e2330be63352efa42272eaf12402a92cbe4227957f71acd78dd19d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000ff000000ff000000ccccccccccccccccccccccccccccccccaa00a000aa00a000aa00a000aa00a000fffff0f000000000fffff0f000000000ffff0000ffff0000ffff0000ffff0000cc00cc00cc00cc00cc00cc00cc00cc00aa00aa00aa00aa00aa00aa00aa00aa00fffff0f0fffff0f00000000000000000
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa0000000000ffffffff000000000000000000000000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffffffffffffff0000000000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0cc00c000cc00c000cc00c000cc00c000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00000000
  | 0, 2 => 0xff00ff00ff00ff00ff00ff000000000055ff55ff55ff55ff55ff55ff55ff55ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00ff00ff00ff00ff00ff00ff00ff00fffffff0f0fffff0f0fffff0f0fffff0f0ffffffff00000000ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc00cc00cc00cc00cc00cc0000000000
  | 0, 3 => 0xee00ee00ee00ee00ee00ee00ee00ee00ffff0000ffff0000ffaa0000ffaa0000ffffffffffffffffffffffff0000000055555555555555555555555555555555ffffffffff00ff000000000000000000ee00aa00ee00aa00ee00aa00ee00aa0088888888888888888888888888888888ffff0000ffff0000ffff000000000000
  | 0, 4 => 0xccccccccccccc0c0ccccccccccccc0c000000000ffffffff00000000ffffffffcccccccccccccccccccccccc00000000ff00ff00ff00ff000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00cccccccccccccccccc00cc00cc00cc000000ffff0000ffff0000ffff0000ffffcc33cc33cc33cc33cc33cc33cc33cc33
  | 0, 5 => 0xffffffff00000000cccccccc00000000aaaa8888aaaa8888aaaa8888aaaa888833333333cccccccc33333333ccccccccfffff0f0ccccc0c0ccccc0c0ccccc0c0ffff0000ff000000ff000000ff000000f0f0f0f0f000f000f0f0f0f0f000f000aaaaaaaaaa00aa00aaaaaaaaaa00aa00aa008800aa008800aa008800aa008800
  | 0, 6 => 0xaaaaaaaaaa00aa00aaaaaaaa00000000aa88aa88aa00aa00aa88aa88aa00aa00ffffffffffffffffffff0000ffff0000ffff0000ffff000000000000000000000000000000000000ffffffffffffffffcc88cc88cc88cc88cc88cc88cc88cc88ffffcc00ffffcc00ffffcc00ffffcc00cc000000cc000000cc000000cc000000
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000ffffffffaa00aa00ffffffffaa00aa00aaaaaaaa00000000aaaaaaaa0000000033ff33ff33ff33ff33ff33ff33ff33fffafaf0f0fafaf0f0fafaf0f0fafaf0f0fffff0f0fffff0f0fffff0f000000000ff00ff00ff00f000ff00ff00ff00f000ffaa0000ffaa0000ffaa0000ffaa0000
  | 0, 8 => 0xff00aa00aa00aa00ff00aa00aa00aa00cc00880088008800cc00880088008800ff00ff0000ff00ffff00ff0000ff00ff33333333333333333333333333333333aaaaaaaaaa00aa00aa00aa00aa00aa0033773377337733773377337733773377aa888888aa888888aa888888aa888888cc00cc00cccccccccc00cc00cccccccc
  | 0, 9 => 0xffff0000aaaa0000ffff0000aaaa0000ffffffffaaaaaaaa0000000000000000ff00cc00ff00cc00ff00cc00ff00cc00ffff0000ffff0000cccc0000cccc000000000000fffffffffffffffffffffffffffffff000000000fffffff000000000ff00f000ff00f000ff00f000ff00f000ffff0000ffff0000ff000000ff000000
  | 0, 10 => 0x55aa55aa55aa55aa55aa55aa55aa55aaeeee0000eeee0000eeee0000eeee0000cccccccccc00cc00cc00cc00cc00cc00faf0f0f0faf0f0f0faf0f0f0faf0f0f0fffffcfc00000000fffffcfc00000000ff00ff00ff00cc00cc00cc00cc00cc00ff008800ff008800ff008800ff008800ff00aa00ff00aa00ff00aa00ff00aa00
  | 0, 11 => 0xff00ff00ff00ff00cc00cc00cc00cc00cccccccccccccccc0000000000000000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ee00ee00aa00aa00ee00ee00aa00aa000000f0f00000f0f00000f0f00000f0f0ff00cc00ff00cc00cc00cc00cc00cc00ffff0000ff000000ffff0000ff000000cccccc00cccccc00cc00cc00cc00cc00
  | 0, 12 => 0xfffff0f0fffff0f0aaaaa0a0aaaaa0a0aaaaaaaaaaaaaaaa0000000000000000aa88aa00aa88aa00aa88aa00aa88aa0000ff55ff55ff55ff00ff55ff55ff55ffff00ff00aa00aa00ff00ff00aa00aa00cccc8888cccc8888cccc8888cccc8888aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffff00000000cc00cc0000000000
  | 0, 13 => 0xffffffffaa00aa00aa00aa00aa00aa0000ff0fff00ff0fff00ff0fff00ff0fffffff0000ffff00000000ffff0000fffff000f000f000f000f000f000f000f000aaa0aaa0aa00aa00aaa0aaa0aa00aa00ffff0000ffff0000cc000000cc000000ffffffff00000000ffaaffaa00000000ff00ff00aa00aa00aa00aa00aa00aa00
  | 0, 14 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000cccccccc88888888cccccccc88888888fffff0f0ff00f000fffff0f0ff00f000cc00cc00c000c000cc00cc00c000c000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0fffff0f0ff00f000ff00f000ff00f000fffffafa00000000fffffafa00000000cc88cc8888888888cc88cc8888888888
  | 0, 15 => 0xffff0f0fffff0f0fffff0f0fffff0f0f00ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffffff0f0fff0f0f0fffff0f0fff0f0f0aa88aa88aa88aa88aa88aa88aa88aa88faf0faf0faf0faf0faf0faf0faf0faf0a000a000a000a000a000a000a000a000aaaa8888aaaa88888888888888888888
  | 1, 0 => 0xaa00aa00aa00aa00aaaaaaaaaaaaaaaa00000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00faaaaaaaaaa88aa88aaaaaaaaaa88aa880000ffff00ffffff0000ffff00fffffff0f0f0f0f0f0f0f0a000a000a000a000ff00ff0000000000ff00ff0000000000aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0
  | 1, 1 => 0xffffffffaa00aa000000000000000000f0f0f0f0f000f000f000f000f000f00000000000ffffffff00ff00ffffffffff5555555555ff55ff5555555555ff55ffaa00aa00aa00aa00880088008800880055555f5f55555f5f55555f5f55555f5faaaaaaaa55555555aaaaaaaa55555555fffff0f0aaaaa0a0fffff0f0aaaaa0a0
  | 1, 2 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0cccc3333cccc3333cccc3333cccc3333cccccccccc00cc00cccccccccc00cc00ffffffffffffffffaa00aa00aa00aa00aa00aa00aa00aa000000000000000000f0f00000f0f00000f0f00000f0f0000088008800880088008800880088008800fffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 1, 3 => 0xf0f00000f0fffffffffffffffff00000f0fffffffff00000f0fffffffffaaaaaaaaaaaaaaaa5555555555555555f0f0f0f0a000a000f0f0f0f0a000a000ffffffffcccccccc000000000000000011ff11ff11ff11ff11ff11ff11ff11ffaa80aa80aa80aa80aa80aa80aa80aa80ffffffffcccccccccccccccccccccccc
  | 1, 4 => 0x77777777777777777777777777777777ffffffffffffffffcc00cc00cc00cc00cc00cc00cc00cc000000000000000000fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f00000000033333f3f33333f3f33333f3f33333f3f00000f0f00000f0f00000f0f00000f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 1, 5 => 0xf0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0ffffccccffffcccc0000000000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0aa00aa00aa00aa00ff00aa00ff00aa0000ff00ff00ff00ff00ff00ffffffffff55555555aaaaaaaa55555555aaaaaaaaffff0000ffff0000ff00000000000000
  | 1, 6 => 0xffffffffff00ff00ffffffff00000000ffff0000aa000000ffff0000aa000000ffffcc00ffffcc00cc00cc00cc00cc0099999999999999999999999999999999ffffffff00000000fffff0f00000000066666666666666666666666666666666ff00ff00ff00ff00cc00cc000000000000ff00ffffffffff00ff00ffffffffff
  | 1, 7 => 0xffffffff00000f0fffffffff00000f0fffffffffaaaaaaaaaaaaaaaaaaaaaaaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffffff00ff00ff00ff0000000000ff0000ffff0000ffff0000ffff0000ffffffffff0000000000000000ffffffffcc88cc88cc00cc00cc88cc88cc00cc00fff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 1, 8 => 0xffffffffffffffffff00ff00ff00ff00aaaaa000aaaaa000aaaaa000aaaaa000ff00ff00ff00ff00ff00f000ff00f000fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000aaaaaaaaaaaa8888aaaaaaaaaaaa8888fffff0f0fffff0f0fffff000fffff000fffffff0fffffff00000000000000000
  | 1, 9 => 0xcccccccccccc8888cccccccccccc8888cc88cc00cc88cc00cc88cc00cc88cc00cccccccccccccccccccccc00cccccc00cc44cc44cc44cc44cc44cc44cc44cc440000000055555555ffffffffffffffffffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffff00ff00ff00ff00ff00ff00
  | 1, 10 => 0xaaaaaa00aa00aa00aaaaaa00aa00aa00aaaaaaaaaaaaaaaa8888888888888888aaaa8800aaaa8800aaaa8800aaaa8800aa000000aa000000aa000000aa000000000f0f0f000f0f0f000f0f0f000f0f0ff0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c00f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affffffffff00ff00ffffffffff00ff00
  | 1, 11 => 0xfff0fff0fff0fff0fff0fff0fff0fff0ccffccffccffccffccffccffccffccffdddddddddddddddddddddddddddddddd44444444444444444444444444444444fffff0f0fffff0f0f0f0f0f0f0f0f0f0ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8cccccc00cccccc00cccccc00cccccc00333333333333333333ff33ff33ff33ff
  | 1, 12 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffaaaaaaaaffffffff00000000ffffaaaaffffaaaaffffaaaaffffaaaaaaaa0000aaaa0000aaaa0000aaaa0000ccccccccc0c0c0c0ccccccccc0c0c0c0ffffffffffffffffaaaaaaaaaaaaaaaacccc0000cccc0000cccc0000cccc0000ffffffffffffcccccccccccccccccccc
  | 1, 13 => 0x55505550555055505550555055505550ccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffff55005500550055005500550055005500ccccccccccccccccccccc0c0ccccc0c0aaffaaffaaffaaffaaffaaffaaffaaffffffccccffffccccccccccccccccccccffffccccffffccccffffccccffffcccc
  | 1, 14 => 0xffff8888ffff8888ffff8888ffff8888fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0333333333333333333333333fffffffff0f0f0f0c000c000f0f0f0f0c000c000ff00ff00cc00cc00ff00ff00cc00cc00ffffaaaaaaaaaaaaffffaaaaaaaaaaaacc888888cc888888cc888888cc888888
  | 1, 15 => 0xf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffffff00000000aaaaaaaa00000000ffaaffaaffaaffaaff00ff00ff00ff00cc00cc00ff00ff00cc00cc00ff00ff0000000000aaaaaaaaaaaaaaaaaaaaaaaaff00ff00ff000000ff00ff00ff000000
  | 2, 0 => 0xff00ff0fff00ff0fff00ff0fff00ff0fccc0cc00ccc0cc00ccc0cc00ccc0cc00ffffffffffffffffccccccccccccccccaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeffffffffffffffffa0a0a0a0a0a0a0a00f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffffffffffff00000f0f00000f0ff0f0f0f0f0f0f0f0f000f000f000f000
  | 2, 1 => 0xaaffaaffaaffaaffaaaaaaaaaaaaaaaaffcc0000ffcc0000ffcc0000ffcc0000cccc888888888888cccc888888888888aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fffffffffffff0f00000000000000000fffff0f0ffff0000fffff0f0ffff0000ffff000000000000ffff000000000000ffffff00ffffff00ffffff00ffffff00
  | 2, 2 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffffff00000000ffffff0000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0aaaaaaaaaaaaaaaa8888888800000000ffccffccffccffccffccffccffccffccffff0000ffff00ffffff0000ffff00fffffff0f0ffffa0a0fffff0f0ffffa0a0ffffffffaaaaaaaaffffffffaaaaaaaa
  | 2, 3 => 0xffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000555555555555555555ff55ff55ff55ff0000ff000000ff000000ff000000ff00ff00ff00ff00ff00ff00cc00ff00cc00000000000000000000ff00ff00ff00ffff00ff00f000f000ff00ff00f000f000aa00aa00aaaaaaaaaa00aa00aaaaaaaa
  | 2, 4 => 0x55554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0fffffafafffffafa0000000000000000ccccccccc000c000ccccccccc000c0000505050505050505050505050505050500000000ffffffff00000000ccccccccc0c0c0c0c0c0c0c0cccccccccccccccc
  | 2, 5 => 0xaa00aa00aa00aa00ff00ff00ff00ff00cfcfcfcfcfcfcfcfcccccccccccccccc00000000ff00ff0000000000ff00ff000000ffff0000ff000000ffff0000ff00ffaaffaaff00ff00ffaaffaaff00ff00ff00ff00ffffffffff00ff00ffffffff55555050555550505555505055555050aaaaaaaaaaaaaaaaaa00aa0000000000
  | 2, 6 => 0x55550000555500005555000055550000ffffffffffff0000ffffffffffff0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaccccccccddddddddccccccccdddddddd33333030333330303333303033333030ffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 2, 7 => 0x1111111111111111111111111111111105050f0f05050f0f05050f0f05050f0ffcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0ff33ff33ff33ff33ff33ff33ff33ff33ccccccccccccccccccc0ccc0ccc0ccc0ffffaa00ffffaa00ffffaa00ffffaa00fe00fe00fe00fe00fe00fe00fe00fe00ffff5555ffff5555ffff5555ffff5555
  | 2, 8 => 0xeecceecceecceecceecceecceecceeccccccccccccccccccccccccccc0c0c0c0f0f0f0f0f0f0f0f0c000c000c000c00000aa00aa00aa00aa00aa00aa00aa00aaccccccccc0c0c0c0cccccccc00000000cccccccccccccccccc00cc0000000000fffffffffafafafa0000000000000000ccccccc0ccccccc0ccccccc0ccccccc0
  | 2, 9 => 0x55555555550055005555555555005500aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffffffff3333333333333333333333330000555500005555000055550000555533003300330033003300330033003300ffffffff88888888ffffffff88888888f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030
  | 2, 10 => 0xff00ff55ff55ff00ff00ff55ff55ffff00fa00ff00fa00ff00fa00ff00fa00aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0ffffffffffffffffcccccccc00000000ffffffffffff0000ffff0000ffff000055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa
  | 2, 11 => 0x555555555555555500000000000000000000000000000000fffff0f0fffff0f0cccccccc88008800cccccccc88008800aa00aa00aa00aa00a000a000a000a000ffffffffcc00cc00ffffffffcc00cc00aa22aa22aa22aa22aa22aa22aa22aa22cc00cc0000000000cc00cc000000000000ff00f000ff00f000ff00f000ff00f0
  | 2, 12 => 0xffccffccffccffcc0000000000000000aa00aa0000000000aa00aa0000000000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaa88aaaaaa88aaaaaa88aaaaaa88aaaaaaaaaaaaaaaaaaffaaffaaffaaffffccffccccccccccccccccccccccccccffffffffffffffff5555555555555555
  | 2, 13 => 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0ccffccffccffccffcccccccccccccccc0000000055555555555555555555555500000000ff00ff00ff00ff00ff00ff0000000000000000005555555555555555ffffffffffaaffaa0000000000000000fffffcfcfffffcfc0000000000000000cccccfcfcccccfcfcccccfcfcccccfcf
  | 2, 14 => 0xf0f0f0f0f0f00000f0f0f0f0f0fffffffffff000000ffffffffff000000fffffcfcfffffcfcfffffcfcfffffcfccccccccccccccccccccccccc888888883333333333333333ffffffffffffffffffaaff00ffaaff00ffaaff00ffaaff000000000000ff00ffffffffffffffffff0000000000ff00ff00ff00ff00ff00ff
  | 2, 15 => 0xffffffff55555555ffffffff5555555555555555000000005555555500000000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc00fc00fc00fc00fc00fc00fc00fc00cc008800cc008800cc008800cc008800ccffccffccccccccccffccffcccccccc5555777755557777555577775555777733333300333333003333330033333300
  | 3, 0 => 0xffaaffaaff00ff00ff00ff00ff00ff00fafafafafafafafafafafafafafafafaffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffccccccffccccccffccccccffccccccff00ff00ff00ff00ee00ee00ee00ee00fffff0f0fffff0f0fffff0f0ffff0000ff000000ff000000000000000000000000000000000000003333333333333333
  | 3, 1 => 0xff11ff11ff11ff11ff11ff11ff11ff11fafafafafafafafa0000000000000000cccccccccccccc00cccccccccccccc0055555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaa5577557755775577557755775577557755555555555555555f5f5f5f5f5f5f5fffffffffeeeeeeee0000000000000000
  | 3, 2 => 0xff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000fffffffffffff000fffff000fffff000fffff000bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaff33ff33ff00ff00ff33ff33ff00ff00ff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccfff0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3
  | 3, 3 => 0xffffffffffccffccffffffffffccffccccfcccfcccfcccfcccfcccfcccfcccfc8888888888888888cccccccccccccccc0f0f0f0f0f0f0f0f0f000f000f000f0000ff00aa00ff00aa00ff00aa00ff00aa00ff00ff00ff00ff0000000000000000ccccccffccccccffccccccffccccccffeeeeeeeeeeeeeeeecccccccccccccccc
  | 3, 4 => 0x3333000033333333333333333333ff00ee00ff00ee00ff00ee00ff00ee00ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ffffffffffffffffff0000000000ff00ffffff00f0ffff00f0ffff00f0ffff00f0ffffffff00000000ffffaaaa00000000fffffff0fffffff0fffffff0fffffff0
  | 3, 5 => 0xffff0000aaaa0000ffff0000aaaaffffffff00ff00ff00ff00ff00ff00ffcccccccccccccccccccccccccc00cc00ccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0fffff0f0ccccc0c0fffff0f0ccccc0c0ff00ff00ff00ff00ff33ff33ff33ff33ffffffffffffffffff00ff0000000000aaaa8080aaaa8080aaaa8080aaaa8080
  | 3, 6 => 0xeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaffffffffffffaaaa000000000000000033223322332233223322332233223322a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaccccc8c8ccccc8c8ccccc8c8ccccc8c800cc00cc00cc00cc00cc00cc00cc00cccccccc00cc00cc00cccccc00cc00cc00
  | 3, 7 => 0xf0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff333300ff00ff00aa00aa00ff00ff00aa00aaeeeecccceeeecccceeeecccceeeeccccaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000f0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3aaafaaafaaafaaafaaafaaafaaafaaaf
  | 3, 8 => 0xaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaafffffffffff0fff00000000000000000ffffffffffffffff00ff00ff00ff00fffafafafafafafafaf0f0f0f0f0f0f0f0ff88ff88ff88ff88ff88ff88ff88ff88ff00c000ff00c000ff00c000ff00c000ffff0000ffff0000ffff0000ffffffff
  | 3, 9 => 0xfffff0f0fffff0f0ffffa0a0ffffa0a0333333337777777733333333777777770f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c555555ff555555ff555555ff555555ff00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa000000000ffffffff00000000ff00ff00
  | 3, 10 => 0xccccddddccccddddccccddddccccddddfffff0f0fffff0f0ccccc0c0ccccc0c0ffffccccffffccccffff0000ffff0000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ccccccccc8c8c8c8ccccccccc8c8c8c8cccccccccfcfcfcfcccccccccfcfcfcf
  | 3, 11 => 0x88888888aaaaaaaa88888888aaaaaaaaff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00aa88aa88aa88aa888888888888888888cccccccccc88cc88cccccccccc88cc88fff0fff0fff0fff0ff00ff00ff00ff00fffffffffffff0f0fffffffffffff0f055555555555555555050505050505050
  | 3, 12 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000cc88cc88cc88cc88cc00cc00cc00cc00ffccffccffccffccccccccccccccccccffff3333ffff33333333333333333333000f000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00ffffffffcc00cc00cc00cc00cccccccccccccccc
  | 3, 13 => 0x5555555555555555ffffffffffffffffaaaaaaaaaaaaaaaa8080808080808080ffffffffffffffff0000000055555555ff00ff00ff00ff00ff00ff00ff000000ffffffffffffffffaaaaaaaa00000000f0fff0f0f0fff0f0f0fff0f0f0fff0f0ffffff00ffffff00ff00ff00ff00ff00aabbaabbaabbaabbaabbaabbaabbaabb
  | 3, 14 => 0xff00ff00ff00ff00ff00ff00f000f00000ff33ff00ff33ff00ff33ff00ff33ffaaa0aaa0aaa0aaa0aa00aa00aa00aa000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff0000000000000000000000000000ffff0000ffff00ee00ee00ee00ee00ee00ee00ee00ee555f555f555f555f555f555f555f555f
  | 3, 15 => 0xff00ff0000000000ff00ff0000000000000000cccccccc00000000ccccccccbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbffaaaaaaffaaaaaaffaaaaaaffaaaaaa00003333000033330000333300003333ccccccccffffffffccccccccfffffffffffffffffffffffffffff0f0fffff0f0fafafafaaaaaaaaafafafafaaaaaaaaa
  | 4, 0 => 0xcccccccccccccccc0000aaaa0000aaaa0000aaaa0000aaaa88888888888888880000000000000000fffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafcccfcccfcccfcccfcccfcccfcccfccceeeeeeee00000000eeeeeeee00000000
  | 4, 1 => 0xffaaffaaffaaffaa000000000000000000000000555555550000000055555555ffffffffffff00000000000000000000ffffffccffffffccffffffccffffffccffffffffffffffff3333333333333333fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ccccccccccccccccffffffffffffffffffffffffeeeeeeeeffffffffeeeeeeee
  | 4, 2 => 0xffffffffffffffffc0c0c0c0c0c0c0c00000000000000000ffffffff00000000aaaaaaaa88888888aaaaaaaa88888888ffff3333ffff3333ffff3333ffff3333333333330000000033333333000000000f0f0f0f000000000f0f0f0f00000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffccffccff00ff00ffccffccff00ff00
  | 4, 3 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affffffffccccccccffffffff00000000f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffff0000ffff0000ffffffffffffffffffffffffffffffffffffaaaaffffaaaaffffffffffff0000ffffffff00000000ffffccccccccccccffffcccccccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
  | 4, 4 => 0xcccccccccccccccccccc0000cccc00000f000f000f000f000f000f000f000f00ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeeff00ff00ff00ff00aa00aa00aa00aa00fff0fff0f0f0f0f0fff0fff0f0f0f0f0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80000000000000000ffff0000ffff0000
  | 4, 5 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffaaaaffffaaaa000000000000000022222222222222222222222222222222fffffffffff0fff0fffffffffff0fff033330000333300003333000033330000
  | 4, 6 => 0xfcfcfcfcccccccccfcfcfcfcccccccccffffffffffffaaaaffffffffffffaaaa00ff00ff00ff00fffffffffffffffffffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 4, 7 => 0xc000c000c000c000c000c000c000c000fafafafa00000000fafafafa00000000fcfcccccfcfcccccfcfcccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaa0f0f0f0f0f0f0f0f0000000000000000aaaaaaaa000000000000000000000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffff00000000f0f0f0f000000000
  | 4, 8 => 0xfffffffffafafafafffffffffafafafaffffff00ffffff0000000000000000003333333333333333000000000000000033333333ffffffff33333333ffffffff0f0f00000f0f00000f0f00000f0f0000ffffffffffffffffcccc0000cccc0000fff0fff000000000fff0fff000000000ff55ff55ff55ff55ff55ff55ff55ff55
  | 4, 9 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0fffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00fffcfcfcfc00000000fcfcfcfc00000000ffffffffffffffffffffffffaaaaaaaaffccffccffccffccff00ff00ff00ff00fffffffffffffffff0f00000f0f00000ffffffffffaaffaaffffffffffaaffaa
  | 4, 10 => 0xffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeff00ff00ff00ff00ff000000ff000000ffccff00ffccff00ffccff00ffccff00fa00fa00fa00fa00fa00fa00fa00fa00ffffaaaaffffaaaaffff0000ffff0000ffffffff00000000ffffffffffffffffffffffffffffff00ffffffffffffff00
  | 4, 11 => 0xfff0ff00fff0ff00fff0ff00fff0ff00ff00ff00000000000000000000000000ffffffffcccc0000ffffffffcccc000050505050505050505050505050505050ffaaffaaffaaffaaaaaaaaaaaaaaaaaafffffffffffffffff0f0f0f000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc110400f03940400c0a0040c5020070340100140800c0a004005010030280503140401c06004005020070080b00140801c0a024005020070180500140400c02004005
  | 6, 0, 0 => 0xc02004150980c606023044250240e600c12044060702460200308c0d00400602011088010840c602003044200240c60200307c190540c60201e044060040c607403044020040e602003044020701b6020030441a0640c606017044060240e602003008160540c602003044100040c601003034090500c604c03048060040c6
  | 6, 0, 1 => 0x4c0401c020240c602035044020043460cc0800c110c801604402004210980c602031044300040c60200308c0d02400600c230442f0b80c600c23044090b40c60201107c190840c602011008160840c60200308c2c0240c60202b044060040c6020030a8020a40c601007044060040c602003044020a00c60100308c270240c6
  | 6, 0, 2 => 0x2003044011080c600c110043c0980c60cc0804c0700809602003008290540c602003044021040c602003044400040c600c170fc060240e60f803044020f40c604c030480602424602003044160f00c6020030ec020040c60e80308c060240e6010030e4060240c6020130e0060040c602003044020dc0c602003044020d80c6
  | 6, 0, 3 => 0xcc030481101801602003044220580c613c23044060f44e6010031240d0240c60204d0444c0240c612c0305c1101809612803124060240c602013120060040c6010030180b0500c60200311c111180c60100308c0b1100c600c45044060240c600c12044091102460cc0400c2303409600c120440610c0c600c17044060700e6
  | 6, 0, 4 => 0x201308c560640c6020030445510c0c600c1107c190980c6020030440a0040c602003150020040c600c11008160980c60200308c0602c00614c0308c0d0240c602003044520240c602048044011100c600c11088010980c602013144060240c600c17044250240e602003140110184e60100308c0607000604c0305c060240e6
  | 6, 0, 5 => 0x200308c0619c66602003044021940c602003044061900c60200318c111880c60200308c0618400600c11008600040c600c110bc5f0245e60200308c061740c6020030a8020040c6020030445c0640c6020030080116c0c6020030445a0700c6020590a8020240c60201300c020140c602003044580040c6020030440615c0c6
  | 6, 0, 6 => 0x10031240602c0c602003018091b800602003008010540c600c11008290980c6010030180905000602023044060246d6010071b0060240c602059008090540c602003044021ac0c6020110186a0040c600c69044060040c602003044021a00c600c12044220040c60cc0400c230180b602003044220a40c60200312406070006
  | 6, 0, 7 => 0xcc0804c030080160207500c020240c602003044740040c613c231cc060f40c6020031c8060240c61c40308c0602c0c6020031240a02400602003044700040c602011008010840c60201301c011100c602003044021bc0c600c11008600242460201301c060140c60cc0812011018016020031240601400604c0400c020040c6
  | 6, 0, 8 => 0x200308c062000060207f00c020040c6020031f811018096020030c8010540c600c231f4060240c60207c164020240c60201300c021ec0c6020031e8021e40c602003044010f00c6020030445a1e00c602059044090f00c601049018090840c600c120442202424600c23044251dc0e6020031240911000600c23044760f44e6
  | 6, 0, 9 => 0xcc0804c0701801602003044220040c60cc0800c11168096010031240602400602011130020040c602003044022100c602048044220040c60100308c0d02c0c6020110c8010840c6020110080920c0c604c0401c060040c602003044020040060201301c0202c0c601003124020240c602003008012080c6164810a8060240c6
  | 6, 0, 10 => 0xcc0800c4704406602007044060040060104901c060240c60201301c090f00c600c81044061bc0c6020030a8020241b60100308c062280c600c12018010540c600c23044062240c600c11008010980c601023034090840c62200308c060f40c60cc0800c11008876020030441f0640c62180308c1101809602003214060240c6
  | 6, 0, 11 => 0x209000c020040c602003044020248f600c12018090542460100308c060140c600c12044020040c602003044020044e60100308c0d02400602003044320580c60202b238060240c600c11018012340c602003044022300c60cc0800c110087b61d403204060240c604811018010840c60202b0440610c0c6020030440222c0c6
  | 6, 0, 12 => 0x2003044090f01b602003044022640c600c17044980240e600c11018092342460200318c0625c0c602023044960240c60102301c0d0240c600c81044950241b6010230180b0840c60200304402250936020030440a0140c60200308c0b11000604811018090842460100308c0a0240c601049248060240c6020030441f2440c6
  | 6, 0, 13 => 0x2023280060240c627c0400c2301809600c49018092780c60200308c110189d602003044220241b602059044020040c602013008010840c600c110186002424602003270020040c605c11018090840e6020030445f0249b600c810a8060241b602003044192680c600c17018090540e6020230444c0b80c600c1204402024246
  | 6, 0, 14 => 0x20a8044060040c6020030441f29c0c60100308c0202400602003044a6004a562900328c020040c60100308c092880c601003124060240c60102301c0602c0c602007008092840c602003168090540c6010230180908400601003124060040c60201300c010f00c602003044020040c6020031cc020040c600c17044020240e6
  | 6, 0, 15 => 0xc230442f024ad60201301c020240c60100308c0d0040c6020032b0020040c60cc0800cab0440660201301c020040c6010232480602c0c60201300c1f0640c600c23034092780c602003044320040c600c11018092a80e612011018010980c60201300c220040c600c81044020241b600c23044062a40c600c170440603c0e6
  | 6, 1, 0 => 0x2cc0308c0602400601023248060240060201300c0a0140c60200308c112c80c602018044020040c600c12044060040c602013248020040c600c11018b10240e627c0800c2303409600c11018092c01b604848044060040c60200311c110080c60102301c0602400600c232b02f0240c60200308c062bc4e60100308c062b80c6
  | 6, 1, 1 => 0x20020042116c0c600c17044060240e602003044b90040c6020032e0020040c62dc03044020240e6020030441003c0c6020030fc020040c602003044550040c6020b6044020040c600c12044060242460cc030440200426602003044b50040c602003008012840c604848044060242460200308c112d00c600c4901809098006
  | 6, 1, 2 => 0x60230fc060240e600c12044060241b6020030445a0240c600cbc044060240e6020bb044060240c602002004150840c60100308c0602400600c2304406024ba60201300c020040c6
  | 7, 0, 0 => 0xc230440618009031c0800cc7044020040c70200308c11018c6031c0804c03314060240c70201300c0602414031c0800c2331009110c370200308c11018c2031c083040308c060240c70741808c1101809039c330200308c06024a170201308c0703409031c0804c0308c06024c072fc0308c06024a1031c0800c230081c0540c70200308c11018be199c0800c112f4060040c7
  | 7, 0, 1 => 0x200308c6202415031c0800c23044cf0240c70200331c0602415091c0800c23044ce0240c70100308c110181c031c0800c23044cd0240c70200308c113301c031ccb0200308c1101809702003044060249a031c0800c11094090500c7020030440111014031c0832811018093240c704c0308c0d02426031c0800c23044980040c7020033201101809031c0308c110bc091100c7
  | 7, 0, 2 => 0x20030440616809031c03044060bc090500c70200308c11024d8031c0800c230440635c0c70205908c0602415031c0800c23044023580c702003310060241430dc0800c23044023540c70200308c110186b031c0800c11008013500c70200308c06024d3031c080c407044060240c70cc0800c23018d2025c0800c23018093440c73400800c2a00809031c0800c23044061a00c7
  | 7, 0, 3 => 0x203108c1138409031c0800c230fc061dc0c70200308c110180b031c0800c11024440500c70200308c1126009031c0800c23018010540c700c23044060a426031c0800c23044e00240c70200337c6c02444031c03044de024140980c7020230440207021031c0800c23044dd3700c70200308cdb01809001c0800c23044da0240c70200308cd902415031c1300c23018092780c7
  | 7, 0, 4 => 0x200308c113a401031c0800c11008093500c70200308c112f419031c000200308c0d024006020e800c1100801031c130100308c060040c700c23044e706426031ce600c23044060f40c7020e514011018e4031c0808c11188090840c7020c70440602421091c0800c49018092840c72900308ca338c09031c0800c23044063886670cc0800c230fc06025c0804c0308c0202c0c7
  | 7, 0, 5 => 0x20230440600421031c0800cc8044060242470200308c110186f031c0800c23044063bc0c700c23044ee02426031c0800c020241503024702023044d902421031c0800c23044ed0240c7020030440200416031c0800c11018013b00c70201300c233ac09031c0800c11008010303470cc0800c2304406071c0800c11018ea0040c70200308c111d81c031c0808c09110150840c7
  | 7, 0, 6 => 0x201308c9203409031c0301c11008090980c73400800c0202415031c0800c11008090580c70200308c110703c031c33020032e023018097020033c81101801031c0800c23044061840c70201300c230180b001c130100308c060240c70cc083c40308c11019c330200308c06024977020060241505021031c0800c11088090040c700c230440602426139c0800c23044f00240c7
  | 7, 0, 7 => 0x201308c0202421031c0808cf63d4090840c702003124110181c031ce800c230442f0240c70200308c11024f4031c0808c73018090840c70202304406130d6031c0800cc7044020242470200308cdb01880031c330201300c23018017020030441f02419031c081d40308c060240c702011008090840c091c1d00c230fc060240e70200308cf300809031c081fc23018092840c7
  | 7, 0, 8 => 0x200305c1101877031c0800cff018093f80c700c2336c0602426031c0800c233f4f50240c70740308c110181c039c0800c23044063f06670205908c1100809031c0800cc7044060580c7020033ec1101801031c03044063e8090980c70200308c11018f9031c0800cf8044020240c72400308c0602426031c0804cf708c060240c70cc0813c2304406025c330200304406008017
  | 7, 0, 9 => 0x201300c231d809031c0800c230440640c6670201300c2301877031c0308c06070150980c70200308c7a01879031c0800c0617cd20240c7340080440202421031c0800c23018094080c70201300c2301809405c0808d00018090840c70cc0808c060242116dc0800c1117c090640c7020231201100809031c0800c23044020040c70100308c1102444031c330200305c11018097
  | 7, 0, 10 => 0x201300c4901801031c0800c1107c060700c702003124a301809031c0800d07044060240c70200308c1141809031c0800c23045053585e702003044060087b031c330200308c110940970cc0800c2304401111c0800c23044251dc0c700cc70440600426031c0800cb8124060240c70200308c1101904031c0800c02024150500c70cc0804c0308c06025c0804c0308c061ec0c7
  | 7, 0, 11 => 0x20f100c230450d031c0800c23044020240c700c230440635826031c0800c230190c0540c70200308c110180942dc0800c11018a60040c70200308c7300809031c081fc0308c060040c702003044090f00c091cd000c81044950240c70201308c0602421001c0800c23018f50240074290908c1101809031c0839423018e40540c7010030440602414031c0842007018090540c7
  | 7, 0, 12 => 0x203508c110181c0d1c0800c23044771100c7020110080905021031c0844823044060240c712c1d00c2304406025c084440308c060240c74404f08c110183d031c2304406070210980c70100308c4901809031ca408ca3018090840c7020031340602415031c0800c110190f0500c70201300c230243c031c33020030440600414702003044060246e031c0800d0e044020240c7
  | 7, 0, 13 => 0x4400800c5004406031c0804c0308c060b80c70201300c4901809031c0800c23044220700c7020031241101805031c0800c23045150040c70740305c1101809039c0800c23044064500c704c0308c0602c26031ca402003044020040c70200308cfd03409031c0800c110185f0700c70cc0800c2304409111c0800c23044060040070200308c111ec44031c0800d13008090540c7
  | 7, 0, 14 => 0x740308c1109409039c0800c111d8090500c7020030440200421031c0800d1b044060240c702003044060051a031d1004c0308c060f40c7020230440643021031c0800d19044060040c70200308c1101918031c330200337c6c0180970204f08c1101917031d1600c23044060240c70741300c2301809039c0804cca018090500c70200308c0d024a1031c0800c23400020240c7
  | 7, 0, 15 => 0x47c0308d1e02415031c0800c23044064740c7021130440202421031c0800c23044950241b7020e808c1138401031c0800c2304406024007020230440613001031c0800c11008090a40c70201308c060251c031c0813411018090840c70200308c3b0181c031c0800c23044bd2440c70201300c23024a2031c0800c23044062100c70cc0800c1101809051c0800c110187b0500c7
  | 7, 1, 0 => 0x2003044090f014031c000200308c0602c0060200331c1101829031c0800c23019174880c7020030451e00801031c0804c0307c060240c70200308c1129809295ca400c2328c020240c70200308c110b844031c0308c11018094840c70cc0808c0602415085c0800c11008010980c70200308c1145409031c330200308c114800970200308c113781c031c0800c230180d024007
  | 7, 1, 1 => 0x201300c23018ea031c0842007044020240c702003044023d401031c0308c11188090980c702023044060252c031c0800d2b044060040c700cc70440602426091c0800d2a044060040c70201300c2301929031c0800c23044064a00c74400308c110f444031c0800c230440649c0c7340032042a01809031d260200308d250180970201300c2301809491c0800c23045230240c7
  | 7, 1, 2 => 0x201300d3101801031d1f08c11478090840c70200308c110341c031c0800c110182e0500c70200308c064c015031c0800c23045050045e704c230180908426031c0800d2f044060240c70200308c110180f031c0800c230452e0240c700cc70481101801031d1f020030445f0240c702003044020252d031c0804c0308c063b00c70200308c110c801031c0800c23044060580c7
  | 7, 1, 3 => 0x100308c060240c30dc0800c11018a602424744003044060f414031c0800c23045330240c70201300c2308809031c0800c4d044020240c70200308c1102532031c0308c11364090980c7074030440602414039c0800c2304505024ad70201300c0617c09031c5908c11018090980c702003044220240c091c0808cac018090840c70cc0800c230440621dc0308c09110150980c7
  | 7, 1, 4 => 0x200308c114ec09031c0800c23044320240c70200308cc401809001c0301809054140980c7020030440200479031c330200308c020241570200308cac41409031c084e803044020040c70200318c110181c031c0800d39044060240c70213808c1101937031c0800d13044090f00c74d90908c1101801031d350200308c1101934708c480440602426031c0308c11018010980c7
  | 7, 1, 5 => 0x203508c11024440d1c0800d31044011100c7020c80ac1101809031c0800c230a8060241b70cc0400c2304406025c0800c2328c0d0240c708c110244408426031c0808c11019300840c70200308c113b044031c0800c23044194fc0c70200308c060253e031c0800c23045050245e70200308c1101880031c0800c234f4020240c700c110182f17c09031c0800d3c044060040c7
  | 7, 1, 6 => 0x200308c114550c031c0800c11018ea0500c702003320110180906dc0800c81044020040c70200308c1150c09031c0308cf63d4090980c70200308c1150809031c0800c110180946824700c230440602426031c0800c23044060254170200308c1150009031c0804c2301c020240c700c230442f3d409031c0800c23044950700c700c11008090980c091c0800c07018010540c7
  | 7, 1, 7 => 0x200308c0952c15031d4a00c230451e0240c70200308d4902548031c0800c11378010500c70200308c3b02444031c0800c1151c020040c70203504406024140d1c1101809050210980c70200308c1151809031c3302023044020242170205908c1101829031c0800c23009450240c7020030440202544031c0800c230440622c0c702003044063b014031c0800c232b0020240c7
  | 7, 1, 8 => 0x201808c0602415031c0800c23044065440c70cc0800c23044061edc0400c49044060240c70200308c1101950031c330200308c110187770200308c110194f031c080d403044020040c70200308c110094e031c0800c23044095340c70201300c2303409031cd000c11008090980c7020030442202414031c0808c11018e45300c70204f18c1101809031c0308d00018090980c7
  | 7, 1, 9 => 0x201300c2307044031c0800c23044065540c7020230440952c21031c0800c23044060a40c70200308d5402444031d1000c23044063f00c700c230440654c09039c0800c50044060700c704c0308c0602426001c0800c23018be2bc0c700cc70481101809091c0002003008010540c6020030ec0602414031c0804d5208c060240c70201308c0701809001c0800c23044024c00c7
  | 7, 1, 10 => 0x200308c110195a031c0800c11009590040c7020030440602558031c2304848044060240c700c230481101801031c0800c23044e70640c70200308c2a0181c031c0800c23018090541b70201300c2325409031c0800c110180955c0c7020035581101809031c330200308c110243c70200308c060705b031c0800c23044e30700c70200308c1101801139c0800c23044060048f7
  | 7, 1, 11 => 0x200308c1157401031c0800c23044065700c700c230440643026031c0800c11034090500c702003320110181c031c3302003124110180970200301c1100801031c0804c030181c0500c71c40308c1101809031c0002011008010840c63400800c1100829031c0800cdf044020040c714c0308c1101809031ce508c11018e40980c7420070440602426031d5b00c230451e0240c7
  | 7, 1, 12 => 0x340032041100809031c0800c2336c060040c702023044060242106dc0308c12044060240c70213a01c1101801031c0800c2328ce30240c700d130440202426031c0804d5e00c230180970204f08c1101819031c334400308c110183d70209000c2301801031c083a0030445f0240c700c4d0440602426031c0800c23044060244e70201308c9200809031c0800c231cc060244e7
  | 7, 1, 13 => 0x594230440602564031c0804c03140060240c70201808c1100809031c33020030441f0180970200308c1157409031c0831c48044060040c70200308c1101963031c0800c2304406250937020030441c11014031c0800c23044980700c70200308c1109c09031c0800c11018012c00c70200308c1101962031c3300c23018090542670200308c1158409031c0800c23044065815f7
  | 7, 1, 14 => 0xcc230440602421099c330200308c11018ec70201300c23018095a5c0804c0308ce30240c70cc0800c23044063a9c0804c23248060240070200308c115a009031c0800c11008090040c70000800c110043c03180320411018010980c702003044020240c59dc0800c11008015980c7020030449502414031c1308c07018090980c702003044020040c039c0808c06024212840c7
  | 7, 1, 15 => 0x20031401102444031c0800d07018092840c7020030456e02414031c0800c23044065b40c700c230440653826031c0804c03320060240c70200308ca30180b031c0804c07044020240c70200308c1101899031c0800d6c044060240c70200331c1101801031c0800c230181c0540c70cc0800c110185f025c0800c23044065ac6670200308c11018095a9c0800c23018e225c667
  | 7, 2, 0 => 0x20030e41101809031c0800c23044063580c70200308c11018d5031c083c40308c060540c70cc0800c230ec06025c0800c11018095c00c70216f08c11018e4031c0400c230440d0240c700c23044064c026031c0800c231b00602400700c230481101809091c0800c23044e90700c70200308cfd00809031c0808c3f018090840c71280308c1101809031c130100308c060700c7
  | 7, 2, 1 => 0x201300c23018e2199c0800c23008d20240c70cc0308c1100809099c083dc23044063900c75cc0800c2304505025c0800c07044060580c70201300c2326009031c0800c23044b50240c7020035c81101801031d710200308c110180970200318c110183d031c0808c110181c0840c70cc0800c23044de025c0800c230a8091100c70200308c02024a1031c0800c11248020040c7
  | 7, 2, 2 => 0x200308c1102578031c0800c23044e72440c700c070440600426031c0800c17018090540c70cc0804c0308c06071c0800c23044550240c7020030a80602414031c0800c23018095dc0c75d80800c1100809031c085d40308c0d0240c702003018090505b031c0800c1138c090500c70200308c115d009031c0813c23018090540c7020030180200415031c0800c230451e0b80c7
  | 7, 2, 3 => 0x200308c115ec09031c0800c23094090540c7020033e01101801031c0842003044020040c70000800c110880103181308c92018090980c702003044020240e091c0800c23018092840070200308c115e809031c0800c230fc020240c70200308c1118801031c0831c48044060242470cc0800c230440d025c0308c112602f0240c70200308c1101979031cd000c11018092c00c7
  | 7, 2, 4 => 0x20030449802414031c0800c23044620240c7020030446c00801031c0800cc7044060242470cc0800c230441c111c0308c060bc090540c70000800c1107c1903180805c11018090840c75fc0308c110197e031c0800c235f4f50240c70cc0800c6304406025c0800c63044760240c7020035f01101801031c0800c23044020700c70200308c1138844199c0804406008010840c7
  | 7, 2, 5 => 0x207f00c230181c031c0800cb808c020240c7020030458301809031c086080308c060240c702003044020240c605c0000c11008010980c6020031241103409031c0808c11094090840c70200308c1102580179c0800c230080925c0c70201300c490181c031c0800c11018e2050667060230440602426031c0800c11414020040c7020034f0110254b031c0800cc80440610c0c7
  | 7, 2, 6 => 0x20030180905414031c0800d87044060240c708c110182f02421031c0800c236180602c0c70201300c2300801031c0800c23044b90240c70200308cf63d401031c130100308c091100c7020036141101801031c0800c1117cf50240c70cc0800c110181c051c0808c06130d20240c70200400c4901809031c0800d84044020240c70200308c1136409031c0308c17044060240e7
  | 7, 2, 7 => 0x2003044020240c091c1301003018090500c70200305c1100809031d1000c63044060f40c7020231210001809031c0800c23400060040c72400308ca301809031c0800c23044066280c70201300d0701809031cd000c81044060a40c70200308c1101989031c0800c23045150700c700c23044060242606dc0800c23044060258870200308c11378ea031c0800cc8238060240c7
  | 7, 2, 8 => 0xc23018d202426031c330201300c230244470201300c2301801001c0800c23044066300c7020110180905021031c0800c230198b0540c7020e808c113841c031c0837c6c018090840c702023044061301c031c0804c03018091b80c70201300c2300809031c0800c23414d20245e70201300c230180942dc0808c020242116c0c70202301c06024a1031c0800c113a4090500c7
  | 7, 2, 9 => 0xcc0800cc804406025c0800c11019040500c70cc0804c0301809051c0842007044d90240c70200308c110182906dc0800c23640060240c7020030440200414031c0400c230440602c0c70200363c1101809031c0800c23019170318e70200308cc40080930dc0804c03124060140c70cc0800c230180916dc330200308c1138c0970200308c1163409031c0839423044623900c7
  | 7, 2, 10 => 0x200308c1166409031c0800c11008090500c700c120440602401031c0800c4d044060040c70100308c0602415031c0800c23045980640c70200337c6c00809031c0800d97044060240c700c230440602596039c0804c0308d150240c70219501c1101809031c0800c23044066500c70200364c1101809031c0800d92044060240c70200308c1164409031c0800c11008010305e7
  | 7, 2, 11 => 0x20030440600816031cf100c23044060980c70201300c230341c031c0308c06024970980c70200308c1116809031c0808c02024150840c70cc0800c230440602dc3302003044091101470cc0800c2304498025c0800c59044020240c70cc0800c2301801055c0800c23018096700c70200305c110180f031c0800c110180966c0c702003044020240c669c0800d13044020040c7
  | 7, 2, 12 => 0x4c0308c0600426031c0800c11018092a80c70200344c1100809031c080100308c0d0240c7074033201101809039c0408c11018090840c7021a000c4901809031c0800c4d044060240c700c230442f0240c179c081fc03018090500c767c0800c1100809031c0800c11678090500c702003044a300801031c0808c92018092840c70200308c1167409031c3e02003044020040c7
  | 7, 2, 13 => 0x200308c113654e031c0808c11130091100c7020030451502414031c0808c110086a0240c702003044de07014031c0800cdf1b1150240c70cc0808c1101801085c4f08c11018090980c700c110180200426031c0868811018090500c76840308c1101809031c330200308c060241570200308c061ec15031c0800c231d8090540c708c110182f13009031d1f00c230451e0040c7
  | 7, 2, 14 => 0x20e8044e102414031c0808c111d8090840c7020110184c02414031c0804c03018ea0500c700c230440111026031c0800c235a0092840c7020231201101930031c0800c230243c0540c7020036941101809031c0800c23690060240c70201300c2350009031c1d00c23044980240e70201300c1100801031c0320411018090382470cc0800c2304406185c0800c2304406025a37
  | 7, 2, 15 => 0x20036a81101809031c0308cc401809098c37020030481101801031c0308da9044060240e70200308c1139ca7031c0800c49018090540c70200308c11019a8031d100200308c111880c70cc0800c23044062f9c0800d3c044011100c7020032e02301955031c0800c230440969c0c7020036981101809031c0308c114142f0245e70cc0808c1101809085c0808c110187b0840c7
  | 7, 3, 0 => 0x200308c116c009031c0808c11018096bc0c70200301c110081c031c0800c11018096b80c702023044090f021031c0800c23044064c00c704c0400c4901809031d1000c230183d0540c70200331c110180906dc0800c23045ad0240c700c23048110181c031c0800c23045ac0240c7021ab00c2301809031c0304406004140980c70cc0800c2304402005c1d00c23018090540e7
  | 7, 3, 1 => 0x200308c11025b4031c0800c2336c060700c7074230440602421039c0800c11008010700c70200308c11019b3031c0800c23018d23580c70200307c0602415031c0800c23044021dc0c70100308c1101809001c0800c23400064c00c70200308c116c809031c0800c11378096c40c7020030441a01809031c0812411018090840c70209000c230181c031c0800c23619171100c7
  | 7, 3, 2 => 0x200308c11019b8031c0800d86044020040c70203508c06024150d1c330201300c4901809702003044062c409031c0800c23044066dc0c702003044066d814031c0800d86019170500c70200308c063a815031c0800c230440152c0c70201300c0602558031c0800c11019590040c70201300c2339c19031c0800c2304406025b570201300d5601809031d1008c110183d0840c7
  | 7, 3, 3 => 0x200308c110254b031c0800c49044020240c70200304406025bd031c0800c23045bc0640c704c0308c1201809031c0812011018090040c70200308c11019bb031c0304811018090302470cc086e80308c06025c080441f018090840c70201300c2301809139c0800c23088090540c70200308db901809031c330207f00c230180970201300c0d02414031c0800c0617c090540c7
  | 7, 3, 4 => 0x200308cfd01801031c0800c1139c190500c70200308c1102444139c080100308c0602c0c70000800c110080103180808c11088090840c70200308c110340b031c0800c23044060041b7020030481101809091c080440617c090840c702003044090f14b031c0002059044020240c60740308c1100809039c0804c0308c270240c7020030441f00801031c0808c11018ea0840c7
  | 7, 3, 5 => 0xc120440602414031c0800dc2044020240c70203108c110c009031c0800c23044023a80c7020037041101809031c0800c23034090540c70201300cc701801031c0800c1107c020240c7021c008c1101809031c0308c12044091100c70102301c1101809031c0308ca3018096fc0c70cc0800c2304406059c086f823044060240c70201300c235a009031c0804c03008090040c7
  | 7, 3, 6 => 0x200304402024c9031c0800cc7044011100c70200308c1101809715c0808c11034090840c70205908c110181c031c0824003018090500c70200308c1c11015031c0804c230181c0840c70200304406005c4031c0800cc7044060702470200308c06024a1031c0800c2370c0645c0c7020030445f00809031c330200308c110c80970000400c490180903183e00c81044060040c7
  | 7, 3, 7 => 0x200304402025cb031c0800dca044060240c70200308c11019c9031c0800c23044400240c7020030181c05414031c0308c11094090300e70200308c0625c0c199c0308c11018097200c702023120110181c031c0308c110182f3580c700c230440671dc6031c0305c11018090300e70cd364242304406025c0800c23044d90700c70cc0308c1101809099c0308c111d8090980c7
  | 7, 3, 8 => 0x204f08c1101801031c330200308c11018297020110181c05021031c3302003044de0241470200308c11025ce031c0308c110182e0980c70200308c06025cd031c0002003044320040c60201300c230081c031c0800c23044060700c70200308c730181c031c0800c110081c0302472dc0800c1100809031c0808c11070440840c70200308c11019cc031c0800c23044062280c7
  | 7, 3, 9 => 0x804c070080903180800cc704409110247020033200602415031c0800d31044320040c7020035f41100801031c0400c23018090300070200308ce302415031c0804c0308cd90240c70200318c1100809031c0800c23045d00240c70201300c4903409031c0804c07018090040c7020033201126009031c0800c23044a60245e7021cf00c2301809031c0804c0331c06024247
  | 7, 3, 10 => 0x200308c1109409031c0800c110185f22c0c70200308c0675809031c0842007044060700c70200308c1101805031c0804dd508c060240c70200704406025d4031c0308c110180974dd270201300c020240c091c034c411018010980c702023044e302421031c0800c11170060240c700c23044060bc01031c0800c23045d10240c70200305c1101809031c0308c11018ec0980c7
  | 7, 3, 11 => 0x7640400c2301809031c0800c1139c1f0640c756c0800c1100801031c0800c11378ea0500c70200308c7302444031c130100308c0602c0c700c230ec0602426031c0800c11364090500c702003044e916809031c0800c230180945c007020590440602414031c0832011018090840c70200308c11019d8031c0800c23260090540c70200308c1175c09031c0804c06024140840c7
  | 7, 3, 12 => 0x20230180905421031c0800cc8044020240c70200308cac0181c031c0804c03008090500c70200308c11019dc031c0800c11018090500c7020031cc0602414031c0800c23044982f80c700003048110180103180804c2301c060700c70200308c1176c09031c0800c11018097119a702003044020247b031c0808c11260090840c70200308c020245b031c0800dda044060040c7
  | 7, 3, 13 => 0x200308c1115819031c330200308c1178009700c230440677c26031c0400c23044060040c700c6908c1101809031c0308c11254090980c70200308c110080b031c0804c071b0060240c70200308c0200415031c0800c23044061e00c72900308ca302444031c0800c51044060240c70200308c1165044031c0308c11018092780c70200364c1102444031dde0200377411018097
  | 7, 3, 14 => 0x201808c3f01809031c0314011018090980c70200308c1179409031c0800c23044950a40c70cc0800c2304406005c0000c12044060242460201308c920181c031c0400c230180d0240c70200308c1100861031c0800c11790020240c7020230440200421031cb700c81044060240c70200308c11025e3031c0800c6c018097880c70200308c113ac09031c0800de1044060240c7
  | 7, 3, 15 => 0x20030440239001031c0800cac018090500c70207f08c0602421031c330200308cf63d409704c0400c2301809001c0800c2379c060240c70201300c236c809031c0800c23044010f00c70201301c0602414031c0800c23044067980c7020131240602421031c0800c2304406025017020133282301809031c0308c2a018090980c70201808c110181c031c0800c232b0091100c7
  | 7, 4, 0 => 0x201808c1109409031c0800c11008010540c70201300c230340b031c0800c23044060644e7020037a80602414031c0000c17044060240e60cc0308c110181c099c1d00c23044060240e70740800c1100801031c0806017044060240c70200308c2a01829031c0800c49044060240c700c230440638826199c0800c230181c2840c7020037a41101801031c0800c23044067a00c7
  | 7, 4, 1 => 0x7bc0800c2304406389c0800c11008010640c70200308c11018ea031c0804c92018090500c70200308c1108801031c0800c1107c060240c70cc0800c2304406431c0800c23044067b80c70200308c3f0181c031c0800c2304406025ed7020037b01101809031c0800c23044067ac66702003018ea05414031c33020e508c11018e470203508c11018010d1c000201300c020040c6
  | 7, 4, 2 => 0x2003134110182e031c0800c4d044060a00c70203a00c2301809031c0800d2b044020240c70000400c230180900183304c0308c060242670200304406025f1031c0800cb808c060700c70201308c0d02421031dde0cc0800c110080970200337c4901809031c0800c23044067c00c7020180440602414031c0800c110185f0240c702011018ea05021031c0800c230441f0640c7
  | 7, 4, 3 => 0x200304406025f6031c0800c23044067d40c70000800c111680903180808c11018097d00c70200301809050a1031c0800cb81b0060240c70200304406025f3031c0808c1139c190840c70201300c230181c031c0804c4901c060240c702003044e700801031c0808c060702116c0c70200305c110181c031c0800c170fc060240c70202304406025f20d1c0800c2339c190540c7
  | 7, 4, 4 => 0x8018090502116c0c7020131249201809031c0800cb8018090500c70200308c11018e2139c085780308c110180970201300c2301805031c0800c11008012440c70201300c1701809031c0304402024264b40c7020030fc0602414031d1f02003044020040c70200308c1107044031c0800c4d0451e0240c7020037dc1101809031c3300c1101809050267
  | 8, 0, 0 => 0x800c23044090644403200047c0800c23044060700c80000800c2304547018010320000200308c117e8060240c80000800cc704406024010320000000800cc8044060240c7000087e41300c23018090320000200308df8044060240c80000800c2304406025d303200000c2304406008090980c8000000201300c0602414031c000200308c11018095100c80000800c2301809070150320000213a00c23044060240c80000800d0908c110181c0320000200304406024150500c8
  | 8, 0, 1 => 0x20030440911014031c000000800c23044980240c7000000200308c0600415031c0002023044060241c0840c80000800c1101809064140320000200308c11018090386680000800c2320411018090320000200308c11018093580c8000080d40308c11018010320000200308c110180d0240c80000800c2361806024150320000201300c23044020240c8000d000c2304406024260320000200308c11018090304e80000800dfc08c11018090320000200308c11018097ec0c8
  | 8, 0, 2 => 0x800c23046020180903200000c2304406024140980c80000800c2380411018090320000200308c11800060240c80000800c2331011018010320000200308c11018097fc0c80000800c230481101809032000020e500c23044060700c80000800c2304406025fe032000020034f023044091100c80000804c0308c060240b0320000000800c23044063886670000800c2304547018090320000201300c2339c060240c80000800c23044067f4090320000000800c230440602c0c7
  | 8, 0, 3 => 0x800c2301c11018010320000000808c11018010840c7000d00200308c11018290320000200337c23044060040c8000330200308c11018093920000200381023044060240c8000000200308c0602415031c000200308c11018950240c80000308c11018090980c17a0000201300c23044060240080000808c1101809086030320004400308c11018090980c80000808d8604406024210320000203500c23044060240c8000000cc0800c2304406071c000200308c110181c1100c8
  | 8, 0, 4 => 0x344c2304406024260320008200800c23044060240c80000800c23044063881c0320000000800c23044e90240c70000800c23044020241c0320000200308c1101a070240c8000000200308c1101861031c000202304406024218180c80000004c0400c2301809031c0047c0804c0308c060240c80000800c2331011018090320000200308c11018010306680000800c23044060240c8160000200308c1139c091100c80000800c230440654c090320000200308c116f0060240c8
  | 8, 0, 5 => 0x330200308c11018e10260000200308c063880925c0c80000800c236181100809032000020034c423018090540c80000800d0908c11024440320000200331c23044060700c800000020230440602421031c000220c00c23044060240c80000800c230440982c440320000200337c23044060240c80000800c1139c06024140320000200308e0a044060240c8002090200308c11018090320000200308c11019590240c8000d000c2320411018090320000200308c11018097c80c8
  | 8, 0, 6 => 0xcc0804c0308c06025c000200342411018090500c80000804c0308c06024440320000cc0800c23044060241580000800c2304406024010320000200308c11018090316780000800c2304406005660320000000800c23044020040c70000804ce500c23018090320000200308c11018096fc0c80000800c23044060040c03a00000c23044a3018090980c8000330740800c23044060260000200308c11018095ac0c80001d0200308c11018770320000200308c1101809030668
  | 8, 0, 7 => 0x200308c1100809031c000200384023044060240c80000800c23044060240c83e00004c0308c11018090980c8001100200308c110180913a0000200308c11018e445c0c80000800c23044060240c03a0000200308c11018098380c80000804c2301c11018090320000200308cff044060240c80011f0200304406024140320000200308c11414063580c8000084c4230440602421032000020230440602421030c380000800c23044060240c8360000200308c11018e30240c8
  | 8, 0, 8 => 0x800cdf08c110190c032000000081fc0308c060240c7000083940304406024140320000200308ddd044060240c80000800c2304406026120320000201300cc708c060240c8000000201300c4901809031c000200331c11018090302480000800c2304406025e20320000200308c11248060040c8000000cc0800c2304409111c000200308c110181c0315f8000330200308c11018090660000200308e11044060240c8000083a00308c110181c0320000200308c11018095980c8
  | 8, 0, 9 => 0x800c23018090f4150320000210800c23044d90240c80000800c2304406025c40320000000800c23045150240c7000088500308c11024440320003400800cc7044060240c8000000200308c1101809001c00020034c423044020240c80000800c23044060243430e0005d80800c23044060240c80000800c2304406026130320004980800c23044060240c8000000cc0800c1101809051c000200304406024440500c80000800c23044020240c30e0000200308c11260060240c8
  | 8, 0, 10 => 0x800cc704406024140320000200308c113a4060240c8000083942304406024e4032000000083a023044e10240c700000020230440613009031c000000800c23044060580c7000330200308c1139c060260000219500c23044060240c80000800c230440685c090320000cc088580308c110180980000308c1101809070260320000210800c23044060040c80000800cc708c11024440320000200308c11018098540c80000800c23044060240e0920004d80800c23018090540c8
  | 8, 0, 11 => 0x800c23044060040c0920000cc0800d0908c110180980021c0cc0800c23044060260000000308c11018010980c70000886c0308c11018090320000210800c23044060240c80000308c1101809099c60320008680800c23044060240c8001360202304406024210320000221900c23044060240c80000808c11018090f4210320000200308c11860060240c80000800c2304505018010320000200308c11018094300c80000800c230446c0180103200000c2361811018090980c8
  | 8, 0, 12 => 0xd00200308c11018010320000200308c17044060240c8000004d90908c1101809031c008780800c23044060240c80000000c230440602426031c003400816423044060240c80000800c230451e024190320000200308c11414060240c8000a40200308c110181c0320000200308c11018020040c80003347c0800c23044060260000201300c23018090300080000800c2304406070dc0320000000800c23045050245e70000800c23874110181c0320000000800c23044320240c7
  | 8, 0, 13 => 0x800c23044060254e0320000200308c11018098840c800033020e500c23044060260000200308c110181c0980c8000a40200308ca3018090320000000804c0308c0d0240c7001350cc0800c2304406026000020034c423044320240c8000330200388023044060260000000800c236180645c0c70000800c23044020243d0320000200308d7d044020240c80000800c2304406070210320000200308c110180987c0c80000002003044063a814031c000200320411018090040c8
  | 8, 0, 14 => 0x800c23044060240c2b60000000800c23044060a40c70000800c2304406026230320000200388823044060240c80000800c23044063d41c0320000cc0800c23018090540c8001100200308c11018010320000200308c11018010500c80000800c2304406024a103200000d3108c11018090980c8000d00200308c11018090320000200308c110191e0700c80000308c11018090980c30e0000cc0800c23045250180980000800c233f4110180903200002003044e707c060240c8
  | 8, 0, 15 => 0x15b0200308c11008090320000200308c11018090305e80000800c0704406024010320000cc0808c11018090840c8001100200308c73018090320000200308c1101a270240c80000800c2304406024140320000200308cf6044020240c80000800cdf08c6c018090320000000800c23044e70640c70000800c2304406026260320000cc0800c2304406388098000088940308c11018090320002900804c0308c060240c80000800c2304406390190320000200389023044060240c8
  | 8, 1, 0 => 0x804c0308c06478090320000200308c81044060700c80019f0200308c11018090320000000308c12044060240c70011f0200308c11478090320002900800c23044091100c80000804c0308c06024260320000200308c11018096580c80003e0200308c11018010320000200308c11018098a80c80000800c2304406025600320008a40800c23044060240c80000808c110180945c210320000200308c11024448a00c8000000200308c1101809139c000200376823044060240c8
  | 8, 1, 1 => 0x800c2301809056300320000000800c11008090040c7000087540308c11018090320000200308c11018320240c80003e0200308c11018090320000200308c1101a2f0240c80000800cb808c11018090320000200308e2e044060240c8000000209000c2301809031c002900800c11018090500c80000804c0308c063d4090320000200308e2d044060240c80000800c23044060262c0320000200308c11018090322b8000000200301c1100809031c000200344c23044060240c8
  | 8, 1, 2 => 0x800c23044f502444032000020038c423044060240c8000000200331c1101801031c000000800c230181c0540c70000800c230451e024440320000200308c110080945c0c80013600c2304406024260320000200304406024140840c80000308c11018090f4260320007780800c23044060240c8000330200308c11018090d20000203500c23044060700c80000800c2304409110260320000200308c11414060245e8000330200308c11008090320000cc083a00308c11018098
  | 8, 1, 3 => 0x800c2301c110181c03200002003044063d4090500c800000020230440607021031c000200337c23044060700c8002330200308c1101809032000020e800c23044060b80c80000804c0308c81018090320000200308c11018094880c8000000200308c11018d6031c000201300c23044060240c80000800c81044060240c0920000200304406478090500c80000808c11018090845b0320000200308e32044060240c80000800c2301809390150320000200304406024140980c8
  | 8, 1, 4 => 0x1d0202304406024210320000200308c11018090700c8000000200308c110081c031c000200301c111b0060240c80000800c23044060700c03a0000200308c117f4091100c80000800c23044e7018190320000200308c81044091100c80000800c110180905144032000020130d40308c060240c80000800c23044060041c0320000740800c23018090540c80000800c11378060241403200000c233d811018090980c80000800c236a411018090320008d00800c23044060240c8
  | 8, 1, 5 => 0x800c2304406026030320000200304406024147fc0c8000000205908c1101809031c000200308d86044060240c8000000201308c0602421031c000200308c06024190540c80000804c0337c23018090320000cca40200308c110180980000808c1101809054210320000200308c49044060240c8000000200308c1118809031c000000800cc704406024247000080d40308c11024440320000200308c11008093900c8000083a00308c11478090320000200320411018090500c8
  | 8, 1, 6 => 0x800c23044e1008090320000200308c11018098180c80000800c11018020240103200012c0800c23044060240c800000020030180905414031c000200308c11248060700c80000800c238dc11018090320000201300c23018090040c80000308c110180945c26032000020037a423044060240c8002360200308c11018090320000cc0800c2304406024218000080d40304406024140320008d40800c23044060240c8000000200308c1136409031c000cc0308c11018090980c8
  | 8, 1, 7 => 0x84280308c11018090320000000804c0308c020240c70000800c23044060040c30e0000200370823044060240c8000000200308c1101809031c00020e500c50044060240c80000800c2304402024150320000000800c231cc060240c70000804c0308c060240c03a0000000800c1100809030247000330200308c110191e0260005cc0800c23044060240c80000800c2304638018090320000740800c23044020240c80000800c230441f018090320000202304406024190840c8
  | 8, 1, 8 => 0x200308c11018090640c03a4000200308c11018090323a8000084200308c110181c0320000000800c23400060240c70000800c2304406025d40320003400800c23044060241b80000800c2339c06024150320000200308c11018098e40c80000800c0704406024140320000200308c110185f0240c800000020110180905021031c000200308c11024011100c80000800cdf0440602414032000020ca00c23044060240c80000800d3108c11018010320000200308c11414090640c8
  | 8, 1, 9 => 0x11f0200308c0602415032000000a400c2328c060240c70000800c11018090500c03a000020033fc11018090500c80000800c2304406025cb0320000200308e3d044060240c80000808c1139c06024210320000200308c11414060700c80000800e3c08c11018090320000200308c111b0060700c80000800d0908c06024150320000217500c23044060240c80000800c2304402024190320000202304406024214700c80000800c23018090540c8ee0000200304406024010500c8
  | 8, 1, 10 => 0x83940308c06024150320000210804c0308c060240c80000800c2304406188090320000200308c110183d0306680000800c23018090564303200047c0808c11018090840c800000020031341101809031c000200308c1101a420240c8000000210801c1101809031c000200308c11018010309380000800e4108c11018090320000200390023044060240c80000800c23044028fc090320000200308e3e044060240c8000330200308c81044060260000000800c11008090500c7
  | 8, 1, 11 => 0x804c0308c6c018090320000200308c11478f50240c80000800c11018097101403200047c0800c23045050240c8002470200308c11018090320004d80800c23044060040c80000800c23044060240c91a0000200308c110183d0040c80000800c112480602414032000000330200308c060241570000800c23044060240c9160000200308c1139c020240c80000800c2304406026440320000203100c23044020240c8000084e00308c11018090320000000800d13044020240c7
  | 8, 1, 12 => 0x11f0200308c11008090320000200308c110181c0305e8000330200308c07044060260000003302023044060242170000800c235f411018090320000cc0800cdf08c11018098001100200308c110181c0320000000800c232b0060240c7002090cc0800c23044060260000200308c110181c0500c8000083942304406024210320009200800c23044060240c80000800d0908c11008090320000000804c2301c060240c70000804c0308d05018090320000cc0800c2331011018098
  | 8, 1, 13 => 0x83940308c11008090320000200304505018090500c80000800c111b006024140320000200308c11008092440c80000800c2314011018090320000201300c23018092840c80000800d1308c110181c0320000000800c23044064c00c7000034a82304406024260320005280800c23044060240c8000084200304406024140320000200308c11924060240c80000800c23044065801c0320000200331c23018090540c80000800c233d8063d4090320000cc0800c2304406024668
  | 8, 1, 14 => 0x1260cc0800c23044060260000200308c11008e20240c8000000201308c9201809031c000201300c23018090305e8000330200308ddd0440602600056c0800c23044060240c80024b0200308c11018090320000200332023044060240c80000804c0308c06024140320005fc0800c23044060240c80000800e4a08c11018090320000200308c1128c060700c80000800c230440602477032000020c708c11018090840c8000330200308c110180903a0004400813c23044060240c8
  | 8, 1, 15 => 0x330200308c11018090320000200308c11018099340c8000000000800c1100801031800020e800c23045050240c80000800c23044091100c17a0000000806023044060240c70000800d1304406008090320000200308e4c044060240c80000800c2304406005170320000200400c23044060240c80000804c0344c23018090320002900800c23044e30240c8000000200308c110254b031c000cc0800c2304492018098000330200308c11018010320000201300c23044060700c8
  | 8, 2, 0 => 0x2510cc0800c23044060260009400800c23044060240c80000800c23044a3024440320000200344c11018090500c80000800c2304406024ec0320000200308c1100809030348000000200308cfd01809031c000200308c11018ea0240c8000083a00308c11008090320000cc084200308c110180980011f00c2304406478090320000200344c23044091100c80000800c11018090500c17a0000224f00c23044060240c80000804c0308ca3018090320009380800c23044060240c8
  | 8, 2, 1 => 0xa40202304406024210320000000800c230fc060240c7001100200308c110183d0320000cc0800c23044060080980000800c2301809054210320000225200c23044060240c8000330200308c110180909200002003044a3018090500c8000a40200308c06024150320000003300c23044060242670000308c1101809110260320000200308d86044060700c80000800c23044060240c74a0000740308c11018090300e8000330200308c111b0060260000000800c23018092840c7
  | 8, 2, 2 => 0x330200308c11018094d20000202304406478090840c8000334400800c23044060260000000800cb808c060240c70000804c0308d86018090320000201300c23124060240c80000800c235241101809032000021a000c23044060240c8000080d423044060240c0d20000200308c11008090f00c80000800c230191e024150320000201300c11018090500c8000000200308c110181c031c000200395023044060240c80000800c2394c11018090320000ccd00200308c11018098
  | 8, 2, 3 => 0x800c2395411018090320000200308c11018090640c80000800d8604406024140320000200308c11018094fc0c8000000200308c1109409031c000200308c81018090540c80000800c23045053d4090320000000804c0308c060240c70000002023018090845b031c000200308d86044091100c8000083dc0308c11018090320000200308c11008090840c8000000200305c1101809031c000200308d19044060240c80000800c114140617c090320000740800c23044060240c8
  | 8, 2, 4 => 0x800c2301809004150320000200308c1139c060240c80000800c23044980240c03a0000200304406024143240c80000800c23044060251c0320000200308c07018090540c800000020230180905421031c000200337c23018090540c800008328030440602414032000021f900c23044060240c80000800c23044063a8140320000000800c11018090500c70000800cc8044060240c03a0000000800cdf1b0060240c7000085d41300c23018090320000202320411018090840c8
  | 8, 2, 5 => 0x800c23046580180903200000c23044063d4090980c80000808c11018090840c03a000000330200308c110180170000800c2331011008090320003400800c23044950240c80011f0200308c11018090320000200308c1102444032458002570200308c11018090320000202304406024010840c8000089580308c11018090320000200308c06024150300e80021c0200308c11018090320000200308dc3044060240c80000837c2304406024210320000201300c49044060240c8
  | 8, 2, 6 => 0x3500c2304406024260320000200308c110181c9680c8000000740308c1101809039c000201300c230440d0240c80001d0201808c11018090320000000800c49044060240c70000800c2304406004d40320000200308c1101a590240c8000084200308c06024150320000200308c110181c3b00c8000d00200308c2a018090320000215200c23044060240c80000800cc708c1101801032000020e500c23044060240c80000800c2304406024910320000200308c1100809030668
  | 8, 2, 7 => 0x1d0200308c3f018090320000200308c06024158980c80000800c2304406025030320000200308c11018e40700c800000020030440617c09031c000200308c11018090325c80000800c2304406024160320000200308c11018093f00c8000000200308c11018ea031c000202304505018090840c80000808c111b006024210320000000800c1107c060240c70025b0200308c11018090320000210808c11018090840c80000800c1101809050fe0320000200308d05018090540c8
  | 8, 2, 8 => 0x804c0308c06024150320000200308c110180929c0c80001d0201300c23018090320000740800c17044060240c80000800c2304406024290320000000800c230441c1100c70000800e5d08c1101809032000021a004c0308c060240c80000808c1101809050210320000000804c0308c060700c70000800c2304406070150320000200308c11008090302480001d0200308c110181c0320000200308c11018e10700c8000082400308c11018090320000200308c06024150500c8
  | 8, 2, 9 => 0x200308c060245b031c000740800c11018090500c80000804c0308c06024190320000201308c11018090840c80000800c1101809390140320000210808c07044060240c8
  | 9, 0, 0 => 0x308c11018090980c70200308c11414060240c80200308c111b0060240c80210800c23044060240c80200308c11248060240c80000800c23044020240c70200308c11018090300e80200308c11018090040c80200308c11018090306680200308c07044060240c80000808c11018090840c70200337c23044060240c80200308cc4044060240c80000800c23018090540c70203500c23044060240c80200308c81044060240c8
  | 9, 0, 1 => 0x804c0308c060240c70200308c11018090540c80740800c23044060240c80200308c11018093900c80000800c23044060700c70200308c110180945c0c80cc0800c23044060240c80000800c23044060240c70200308d86044060240c80200308c11018090700c80201300c23044060240c80200308c1128c060240c80200344c23044060240c80200308c11018090305e80200308c11018090500c83400800c23044060240c8
  | 9, 0, 2 => 0x200308c11018090840c8020e500c23044060240c847c0800c23044060240c80200342423044060240c80200308c1139c060240c80000800c11018090500c70200308c11018090640c8
  | 10, 0, 0 => 0x800c23044060240c7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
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
  | 0, 0 => 0xff0000003fc000000ff3c3c3338e30dc00f3ce3f3bb000000000380330000600ddc000000000000ffffffc7c000000fffff0003ffffc000ff3c003300030c000000e383bbcc00000003b83300006c0ddc0003ffffff1f00000000000
  | 0, 1 => 0xcc00000003b83300006c0003fffc00000000000000000000000cce38c07003cf381ceefffffffffffff00000000000000000db6386b332c861addc00033000300000000e003bbcccc00db63beb332c86daddffffc00000000ffffffffc00
  | 0, 2 => 0xff00ff000ff83fc003fe0000cffffffff11f33fffe4fc88ffff0f03f03803c0fc0e00f003fc03ffc01f00fff007c000000ffffffc7fffffff1fffffffc00000000ff000ff80000000f0fc0fc7fc3f03f1ff0fc003300030c000000e38000
  | 0, 3 => 0xfc00cc000fb8330003ee0ffc0003ffffc000ffcb20003fcfffffffffffffffffffff000cccffc9271053334de49488ffffff000ff8000000000003300330000ee0cc0001b03ffc0c000c300360030c00d8ccc0003ffffc000fffff000000
  | 0, 4 => 0xf0f0cce38c07003cf38fceec0003ffffffff000000003fff0f0cce38c37003cf38fc003fc03fc003fe000000000000ff00ff000ff83fc003fe0fffc3c3338e30dc00000e383bbffff00000fffc00003fff00fc03f3071f0c3000c3e38fbb
  | 0, 5 => 0xffff00000000003cf38fc0030300036d80d8cccb20363770f0fcce38c373fc30c703eec0003338e301c00f3ce073bb0000ff0000003fc000000ff00003c0003f00f0fc0fc7fc3cccc000003b83332c86daddf0000000000c0cc000030377
  | 0, 6 => 0xcccc000003b83332c86da003330000000ee0ccc301b6377fffffffffffffffffc000ff00003ffffc000000000000000000000000003fffffffffffc303330c30d800c30e3e3bbf000fffffc303fffff8e0ffc000330000000000000003b8
  | 0, 7 => 0xf0fc0fc7fc3f03f1f003fffc00000ee0fffffffff77cccc000000003332c86da0003ffccfffcf3ffffff1c7c440000f0ff6fc7ff3fcbf1ffdc0003ffffff1fffffffc7c00ff00ff000fc03fc003fe0ffc0003ff6d8000ffcb20003fc
  | 0, 8 => 0xcc00000003b83fc0006c0ddf0000000000c000000030333ff0000fff007ffc003fe00003c3ccc71cf23ff0c31c0c44cccc000003b83300006c0ddc3cfcccf3cf27ff3cf1c1c44c0c000c300363330c00d8ddfc003338e30dc00000e383bb
  | 0, 9 => 0xdb60003ffffc000dd3fffc036d8efa00000000000f000ff000c303fc0038e0ffc0003ffffc00000f3c0003b80000fffffffffffffffffffffc0000000000ffffffffc000000ff000fc03fc003f00ffc0003ffffc000ff0000003fc
  | 0, 10 => 0x33ccffdb6c468cf2cb93a220000333ef8000ccfbe0003fcf0f0cc000c300000038e0eec0003c3f03f1ffcfc0fc7ff7f0f0000000003ffffffff003fc03fc0030c000000e383bbc000ff0000303fc0000c0fff3003fc000ee0ff0001b03ff
  | 0, 11 => 0xff00ff000ff80000038e0eefc3c3338e30dc0000000000033330fd89386b0f23463ad2ff00000000ee0cc000fb8377000000000fc7c00003f1f00fc003fc0030c000000e383bb0000ff0000003ffffc000ff3c003338e30c000000e383bb
  | 0, 12 => 0xffffffc7f332c861addf3330036d8efa00000000000cc0000c303b83330c06c0ddccffffffff11f00fffe4fc88ff00000003b83fc003fe0ddf0303338e00d800f3c0363bbcccc00db63beb0320061ad0ffffc0000000000000e38000
  | 0, 13 => 0xffff000003b83300006c0ddffffc03ffc0ff00fff03fc000000fffff000000003fff00c0003c0003f00f0000fc03c3cc00000003b83332006daddc0003ffffc000000000003b8ffff000000003ff2cbffa003fc0000000ee0cc0001b0377
  | 0, 14 => 0xcccc00db63beb332c86da003c3c0030c00d800f3ce3f3330000ff000fc03ffffff1ffffc0030000300000000e38383000000d80386bc3f03f1fd0c0003fc003f00ff000fc03ffcccc000000003ffffffdf003c300030c00d800c30e3e333
  | 0, 15 => 0xfffffffff0383ffffc0e0ff003fc03ffc01fff000ff83ff00000f03f0383c3f03f1f0f00003fff03f1fffffffc7fffccc000c303be3330c06d8ddf3003c3f03ffffcfc0ff7ff7000000000380300000600d0f0300036d80d800c30036333
  | 1, 0 => 0xcc00000003b83332c86daddc0003ffffffffffffffffc0000fff003ffc03c00fff00f0f3330030c0ef8cccb21b6b77ffff00ffffffc00003fff00c0003c3f03f1fc0000180343ff00000000003fc003fe00000000036d8e1ac0c80186b43
  | 1, 1 => 0xffff000003b80000000000000003c0003f00f0000fc03c30000ffffffffc03ffc01fffccccffffff11f3334de49488cc00000003b80000000c0ccffffffc9271e53334de79488ccccff249c417332c86da2200000036d8e1affffffc7f77
  | 1, 2 => 0xf0fc0fc7f0320061ad0c3c3f338e0f2300f3c1c0fb8f0f0cc000c30003cf38fceefffffffffffffcc0001b0377cc00000003b80000000000000003c3f00000f0fc00003c0c000000000300000000c0ccc0003c3f03f1fffffffc7fc3
  | 1, 3 => 0xffff000000383fffffffffffffffffffffff000000383ffcccc00db63be8ccd37925220000000000e00f0fc0fc7f43ffffcce38c370000000000000ffccfffc11f33fff047c00cc0000c003be3330006d8ddfffff338e30dc00f3ce3f3bb
  | 1, 4 => 0x3f3fff3cffc9ffcf3ff27333ffffffffffff00000e383bbf000cc000c30000000000003ffffc3f03f1ffffffffffc30000000000003c3f03f1f003fffccc71cfe3ff0c31f8c44ffff000000380000000e0003ffffc3f000e0f0fc00383c0
  | 1, 5 => 0xd80386b0320061ad0f3330036d8e1acccb21b6b77f0f0fffffc3700000000000000030380301cf0fc0fc7f83cc00000003b83fc0006c0ffc03fc03ffc01f00fff007fff333300db63be8ccd37925ddc0003ffffc000ff000000000
  | 1, 6 => 0xffffff000ff83ffffffff000000000000000fffff000374f000fffffc300000038e0eef0f0ccf1c41d933c71076733ffff000000003ffffff1f000f0f330e3be26cc38ef898ccff00ff000ff80000038e000003ffffffffff00fff007fff
  | 1, 7 => 0xffff000000383ffffffff003fffc036d8efacccb21b6b77fcccccdb6fbeb332cbefaffffffffc003fe0ff000ff800000ffff000007ffc00001fff3fffc00000000000000003fff0c0cc000c300030c38f8eec0003fff03f1ffffc0fc7fff
  | 1, 8 => 0xffffffffffffffc003fe0ffc0000036d8e00cccb2180377ff00ff000ff83fc003f00ffffffffffffffff0fc0fc7fc30000f0fc0fc7c000000000033330036d80d8cccb21b6b770000ffffffc7fffffff00ffffc03ffffffff00000000000
  | 1, 9 => 0xf0f0cce38036003cf38fceefc003330c30c000c30e383bbf0f0cce38c37003cf38e0eefc0c3308230c40030ce393bb0000ff249c417ffffffffffc03ffffffc01ffffff007ffc000000fff000003ffc000003fffffc003fe0ff000ff83ff
  | 1, 10 => 0xcc00000003b83332c86c0ddf3330036d8efa00c30036333c00000db60303332c80c0ddc000000000000cc000000374ffff0003f0380000fc0e00000003c3f03f1f00f00e07383ffff0f03f0380300c80c00d3fffffc003fe0fffffffffff
  | 1, 11 => 0xff00fffc0fffffff03ffffffc3ff33fff0df00fffe3ffbbf3f3ffe79c774cfdf79fdeecc0c3308230040030ce090880000ffffffc7fc3f03f1ff0fc303338c30dc00f30e3f3bbf000cce38c30003cf38e0eec3c3ccc71cf23fffff1c7c44
  | 1, 12 => 0xfcfcccfbefbfb33efbefeffffffc036d8efaffffffffc00ccccfffff3bebffffc6daffc0000036d8000cccb2000374f0f0c0e00c07003cf38fce0fffffffffffffcccb21b6b770000cce38000003cf0000ee3fffffffff0dc00f3ce3f3bb
  | 1, 13 => 0x3300ff240c414ccd03925223c3c3fffff0dc00f3ce3f3fff0f0cce38c37003cf38fcffccc03fc00310033000e48088f0f0cce38c37003cf381ceef33fc03ffceffccfff1b7f77f0f0fffffc37003cf38fceefc3c3fffff0dcfffffe3f3ff
  | 1, 14 => 0xc0c0fffff0363ffffc0d8fffc3c3f3fe3fdff0ffcfffffb0000c0e00c07003c0381ce0c3c3ccc71cf23ff0c31c0fff0000c0000c003c3f03f1fe0ffc03300030c0ff000ff83bbcccc00db63bebffffc6daddf0303330c00d800c300363bb
  | 1, 15 => 0xfff0ffffc7fc3ffff1ff0c000003f0001f00fc0007c000000fcff8fc7fc3ff3f1ffeffffc00000000cccb21b6800ffccffdb6ffebfc003fe0fffc003fc003fe000000e383ff000000db63beb332c86daddffc03fc000000ff000ff83fc
  | 2, 0 => 0xffffff000ff83fc003fe0fffc003338030c000f00e383bbffffffffffffc03cf38fceef33f003ef8efeccfbe1b7b77fffffffffffff0320061ad0ffffc3c0fc0e00f03f038000ffffffffffffc000000e00000003c3f03f1ff0000fc03c3
  | 2, 1 => 0xccff00fff3bff332c86daddc0003ff8e0000fff3c0003fcc0c000c30036003cf00d8ccf300003600efaccc801b6b77ffffffffffc7c000000000000003ffffc000ffffffc7ffc0000000000003ffffc000003fc03ffffffe0fffffff83ff
  | 2, 2 => 0xd80386b0320061ad0ffffc00000000fffffff8000f000cce00c37003c038fceef3330036d8efa00c30036000fff0ffe38fff3ffcf3ffcffc0003ffffc01ffffff0003fc0000fffff386bffffff1fffffffc036d8efafffffffff77
  | 2, 3 => 0xffffcce38c373ffffffffeefc3c00000000000f3ce3f0003333ff249c414cffff93f223fc0000003fe000000ff8003ff00ff000ff83fc0038e0ffc00000000000000fff007c00ff00f0000fc03fc003fe0f0f3000036d8efacc0001b0377
  | 2, 4 => 0x3030ff249c010ccd378242200003c3f03f1ffffffffffff0000000000003c3f03f1ff0f3333ffffffff00000000000f0f0c0000c00003cf38fce0ccccc3c0240000300d0080080000ffffffffc00000000eec00030380301c00f3ce3f3bb
  | 2, 5 => 0xcc00000003b83fc003fe0fffffff3f8ff0fc00f3ce3f3bb0000ff000ff8000000000ffffffc00003fe000000fffc03ffccff000ff83ff2cbffaffffc03ffffffffff000ff83ff0000ff249c414ccd379052233330036d8efacc0001b0000
  | 2, 6 => 0xff2490000ccd34000223ffffffffc000ffffffffffccccc00db63bebffffffffffc000000000000cccb21b6b77f0f0ffe79c77403cf38fceec0000cc71cf03ff0c31c0c44ffccffdb6ffebff2cbffafff3330036d8efacc0001b0377
  | 2, 7 => 0x303330410404cc104101003fffc3c0240e00300d0380080000fcfc0fc7fc3f03f1ffeffc3ffc71ffe3ff0c3ff8ffff0f0cce38c37003c038fceef3003ffffcee0fffff1b03fffc00fc000ff83f0003fe0ffccccffffff105fffffe497fc
  | 2, 8 => 0xfcf0cce38fbf333cf3efcfffc3c3338e30dc00f3ce3f3830000f0fc0fc7c00003800e0c0330036d801a00cb2006800f0f0c0e00c07003cf38fc003c3c3338e30dc00000e38000fffff0ff6fffc00000000003c003338e30dc00f3ce3f3bb
  | 2, 9 => 0x3333ff000c400ccd379252233000036d8ee0cccb21b0377ffff331c73c8ffc30c703110cccc0000310500000e494000f00330003c83fc000700113fffc030c00d8fffffffff330f0ff3fc7fcfffff0ff1ff1c0000c0700f03f00c01c0c40
  | 2, 10 => 0xfffffffc47c03ffc01f2233003fc003fe0ff000ff03ff000000d80386b3320061addc0003cff1ff1ffffc3fc7fc7ffffffffffffc03cf38fc003ffffffffc000fffff0003fc3333ff249c414cc00392022333fc036d8efaccfff1b7f77
  | 2, 11 => 0x3333ff249c41400000000000000000000000ffffffc7ffff0f000000030003cf38fcccf300000000ee0c0000180343ffffcc000c303ffffffffeef303000618ee2cc0821b0b77f000000000000000038e0000000003ffc01f00fff007c00
  | 2, 12 => 0xfff0ffe38fff000000000003300000000000cc0001b00000000fffffffffffffc000ffc0003ffffc000000000003fcccc000db63be3332c86d8ddf3330036d8efaccfff1b7f77fff0cce38c37003cf38fceefffffffffffff3334de49488
  | 2, 13 => 0xfffff386bffffc61afffc3ff33fff0df00f3ce3f3bb0000ff249c414ccd379252200003fc003fe0ff000ff83ff0000000000000ccd37925223ffffff6dbffa00000000000f0f0fffffff7c00000000003ffff338e30fc00f3ce3f3bb
  | 2, 14 => 0xffff0f03f0380000000e00f3fffffc000000ffffffffffcf0f0fffffff7ffffffffffffc3c3338e30dc00f3ce3f3330f0f331c73c8fffffffffffffc03ff6dbfe0ffcb2ff83ff000000fff007fffffffffffc000003ffc01f00fff007c00
  | 2, 15 => 0xffffff249c417ffffffff220cccc000000003334de49400f000fcfc0ff7fc3f03ffffefc003f0003fc0f0000ff83fbc000cc0000300000000c0eefc3ff338e30dc00fffe3ffbb3f3fff249fc9cccd37f272203c00cc71cf20ff0c31c0044
  | 3, 0 => 0xffccff000ff83fc003fe0fff3333c3fdbffffcff2ff7ff7ff00ffd80ffebff203ffafffc3c3ff8e30dcfff3ce3f3ffff00ff000ff8330003ee0ffc0003ffffff1fffffffc7ffc0000ff000000000000000000000000000000ff0c31c0c44
  | 3, 1 => 0xff03ff041ff87fc107fe1fff3333c3fdbfff00000000000f0f0cce38c30003cf38fceeccccffc9271050030ce09088ffff00db63beb3f2fc6faddcccfffcf3f107333cfe49c883333ff249c414fcdff9e52f3ffff33efbefe00000000000
  | 3, 2 => 0xff00ff000ff83fc0006c0ffc000000000000000000003ff0000ffffffc03ffffff00fff3f3c036d8efaffcf31f6f77ff0fff000ff83fc30ffe3ffffccffc003fe5ff000ff97fff0f0cce38c37003fff8ffeec0003cff1ff3ff0fc0fc7fc7
  | 3, 3 => 0xffffffe38fff3fffffffffffc3c333fe30df00ffce3ffbbc0c000c30036003cf38fceeffffc3c0fc0e00f00003803c00cc00fff006803ffc01a00003fc03ffc01f00000000000f0ffcce38c37c03cf38ffeeff3f333efbefe00f3ce3f3bb
  | 3, 4 => 0xf0f000003c8ffc30c703113f003fc003ee0ff000fb83ffff00ff000ff83c0003fe0fec0003c3ffff1ff0fc0fc7fc3ffffffffffffc000000000000003ffffc01ffffff007ffcffff000000003ffffc6da003fc03fffffffffffffffffff
  | 3, 5 => 0xffff000003be800003fff00ffffc03ffc01f00fff007c00f0f0cce38c37003cf38fceefc0030380301c00f00e3f3830000cce38c073ffffff1feeffc03fc003fe0ff0c3ff8fffffffffffffffffc003fe00000000036d8018cccb2006377
  | 3, 6 => 0xfcfc00db63beb332c86daddf333003ffcefaccfff1b6b77fffffffff3be8000000000003c30cc618f22ff0821c0844000000db63beb0320061addf0303338e30dc00f3ce373bb00f000e38007003cf001c003c003300030c000f3ce383bb
  | 3, 7 => 0xf03f0380000000000f00003ffffc000fffff1c0ffc00ff00db6006803ffc01f003c3c333efb0dcccfbee3f3ffcccc00db63beb332c86dadd00003c3f03f1fffffffc7fff0000f0fc0fc7ffff0ff1ff1f33fc036fcefacccbf1b6b77
  | 3, 8 => 0xccccfffffffff332c86daffc0000036d8efa00000000377fffffffc0fffc00000000003ffffffffffff00fff007c00ccccf0ff6ffffc3f03f1ff0fff03ff0c3ff8ffc30ffe3ff0000ff000c003fc003800ffc0003ffffc000fffff0003ff
  | 3, 9 => 0xffffffc7fffffc61affc3c3ffcf3ff27ff0c31c0cccffff0f03f0380000f00e00e0cffffc92711f3334de4fc88000f001c7000c0030c003003fc03fc003fe0ff000ff83bbcccc00db63beb332006daddc0003ffffffff000000003ff
  | 3, 10 => 0xf3f3cce38c77403cf39fdeec0003ffffff1f00f3ce073bbf0f0fffffc373ffffc000ff003fc0000001f00000007c00ffffffffffffc00000000ffc0003ffffffff00000000000f0f0c0e30c37003cf38fcecfc3c33f8ff0fc00f3ce3f3bf
  | 3, 11 => 0xc0c000db63be8030c00d8ddffc03fc003fe0fffffffffff0000000000003fc003fe0fff3300030c0ef800c30036333f0f0ccc30c36003cf38fceeffc03fff03fffff000ff83ffffffffffffc7fffffffffffccccffc92710530340e41480
  | 3, 12 => 0xf0fc0fc7fc3f03f1fffccccffc9271053334de49400f0c0ccc30c360000038e0eefffc3ff8e3ffc00f3ce3f3bb0f0ffffff3c8ffc30c70311003fc000fc0000003f000000ff00ff000ff83fc003fe0fffc003300030c000f3ce3f3bb
  | 3, 13 => 0x3333ff249c417fffffffffff3330036d8efa00c00006303ffffffffffffc00000000223fc03fc003fe0ff000ff83fcfffffffffffff332c86da0000003c3ffff1ff0ffffc7fc3ff00fffffff83fc003fe0fff333c037dcefbcccf31b6f77
  | 3, 14 => 0xff00ff000ff83fc003fe0f0c3ffc03ffcf3f00fff1c7c00cc0000d803beb300006c0ddffffc00003fff00000fffc0000ff00fff007c03ffc01f00000000000000000000fffc0300fc00fbe007803ef801e000cffffc9ff1053337fe49488
  | 3, 15 => 0xff00000000003ffc01f0000003338e30dc000000003bbcfcf33df73fefff3cc7dbddf3333ff6d8efaffcb21b6bff0f0f000003c8c00000703003c3c3ffffffff00f3ce3f3fffffffffffffffffffff1ffff3330036d8efafcff2ff7f77
  | 4, 0 => 0x3cf38fceef333000000efa000001b6803c0c000c30036000000000003ffc3fffe3fffffffcffffffffff00000000000003fff003f3f0036d8efaccfbefbfb77f0f0fce38ff73c3cf3ffcfeff3f000000000ccfbefbf800
  | 4, 1 => 0xffccffdb6ffe8000000000000003fc92710500000000088fffffffff000000000000003ffc3fffffffcffffffff3ffffffffffffffffc30c703113c3c3f3fe3fdff0fc0fc7fc3f0f0cce38c373fffffffffffffff33efbefefffffffffff
  | 4, 2 => 0xffffffffffffc03c0381ce0c000000000000ffffffffc00cccc00c300363332c86daccc3c3fffffcf23fffff1c0ffc0f0f000000003fc30c703003fffc000000000f03f038000c0c0f0ff0ff7fc3fc3fdffcfffc3fc003fe0fff3cfff3ff
  | 4, 3 => 0xcccc000360380300c80c00d3ffff338e30dcffffffffc003333fffc9fc7fcff37f3ff2c0003ffffc000ffffffffffffffffffffffffffffc6dafffffffffffc000ffffffffc00f0f0cce38c373fffff8fceef333303edbefeccfb2fb7bf7
  | 4, 4 => 0xf0f0cce38c37003cf0000ee3fc003c0000e00f00003803cff00fffff0003ffffffe0ff3fff3ffefbffefffbefffbffff00ff000ff83300006c0ddffc03c3f03f1ffffc0ffffc3c0c000db03b6b032c06dadcc000000000000fffff0003fc
  | 4, 5 => 0xfcfcccfbefbfb332c86daddffffffffffffffcff2ff7ff7fffff0fc0fc7fc3f03f1ff0f3330036d8efacccb2000374ccccfffff3be800000000000303000618e22cc082180844fffffffc0ffffffffffffffc0000cc71c000ff0c3000044
  | 4, 6 => 0xf0f0cce38c373c3ff3fffeefffffffffcefafffffffffff00ff00fff007fffffffffffffffffffffffffffffffffc3fffffffffffffffffffffffff3f3f3ffbffffcffeffffffff00ffe00fff3ffc03ffcfffc3c0300e00c00003c038038
  | 4, 7 => 0xc0000c00000003800e0f333000000000fcff2ff7c00f0f0fcff8c373c3ff38fcfefff30036d8efaffcb2ffeb77ffff0f03f03800000000000333300000000000000000000cccc00d80386b332c86dad0ffffc00000000f0fc0fc7c00
  | 4, 8 => 0xfffff0ff6fffffffffffffdffc03ffffffe0000000000000f0f331c73c8c000000000003c3fffffffffff0c31c0fff00000f03f00003c0fc0000f3ffffffffffff00f3c0003b8ff00000000003fff03fff003fccffc927fe5ff34dff97ff
  | 4, 9 => 0xfffffc073fffff81cfffffffc0003f00fffffffffc3000000fff007c00000000003c3c000000000f0ffcfffc00fffffffffffffffffffffddfffc3ff8e3ffcff000ff83fffffffffffffffc3f00000f03ffffff6dbffafffffffffff
  | 4, 10 => 0xfffffffffffffffffffffff3f3f3fffffefeffffffbfbffff00ff000ff83fc000000ff3fc03ff8e3fe0fff3cff83ffcc00f0000ff83f0003fc0fdf3333ffffcefafffff0003fcffff000000003fffffffffffffffffffffe0fffffffffff
  | 4, 11 => 0xff00fffc0ff83fff03fe0ffffc000000000000000000000ffffcce380003ffffffffee00003c090310530340e41480ffccffdb6ffeb332c86daddffffffffffffff0fc0fc7c00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa00ff4921283fd4510a0ff3c3c3338e32dc55f3cebf3bbcc00554927ba331040ec8ddffffeaadb6917ffffffffd99aaaafffff1283ffffd0a0ff3c003310432c855514eba3bbcc00554927ba331040ec8ddfffffffffffffaaaeb945e66
  | 0, 1 => 0xcc00554927ba331040ec8ddffffeaadb6917aaaeb945c00f0f0cce38cb7157cf3afceefffffffffffffaaaeb945e66cccc55db67beb332c8edaddfc003310432c855514eba3bbcccc55db67beb332c8edaddffffeaadb6917ffffffffd99
  | 0, 2 => 0xff00ff492ffa3fd453fe8ffccffeaadb611733befc4dc88aaaa0f03f02803c0fc0a00f003fc02db401700aeb005c00fffffffffffffffffffffffffffeaadb6917ffffffffd995555f0fc0fd7fc3f03f5ff0fc003310432c855514eba3bb
  | 0, 3 => 0xfc00dd492fba375453ee8ffeaaabffffc4a0fffff4283fcfffffffffffffffffffffffccccea89261053334dc49488ffffffffffffeaabae51799bb00375249ee8dd5147ba3ffc0c044c304b61130c0ad8cceaaabffffc4a0fffff4283fc
  | 0, 4 => 0xf0f0cce38cb7157cf3afceec0001552496e800000000266f0f0cce38cb7157cf3afceeffc03fd24bfe8aa000940266ff00ff492ffa3fd453fe8fffc3c3338e32dc55f3cebf3bb555500000ed7c00002f5f00fc03f315572cb555d7ebafbb
  | 0, 5 => 0xffffaab6da45fffffffff6672321576d96f8cccb22b63770f0f665556f2ea830c50388bffffbbdf7bdffffffffffbbaaaafffff1283ffffd0a0ff15557c3f03f5ff0fc0fd7fc3cccc55db67beb332c8edaddf2001552496e8cc4102b2377
  | 0, 6 => 0xcccc55db67beb332c8edaddf3301572c9ef8ccc303b6377ffffffffffffffffff5b7ffaaaabffffc4a0aaaeb000264000000000000155451ae8667c303330c32d855d34ebe3bbfaaafffffdba3fffffae8ffe800331040080555144283b8
  | 0, 7 => 0x5555f0fc0fd7fc3f03f5ff0ffffffffffffffffffffffffcccc00924204b332c8eda4443ffccefbcd37aaaeb145c44ddddf5ff6fffff3fcbfdffdffffffffffffffffffffffffff00ff492ffa3fd453fe8ffeaa23ff6d84a0ffdb64283fc
  | 0, 8 => 0xee00ff4927ba3fd451ee8fff8003310412c8555146ba3bbff00aa000a403fd453fe86643c3ccc71cd23aa0c3140c44cccc55db67beb332c8edaddc3cfcccf3cd27aa2cb141c44c8c055cb25be3330c0ad8ddfc003310432c855514eba3bb
  | 0, 9 => 0xaaaafffff1283ffffd0a0ff3ffffffffffffaaaeb945e66fa00ff492dba3fd453ae8ffeaaabffffc4a0fffff4283fc0000554925ba155451ae8ffffffeaadb6917ffffffffd99ff00ff492ffa3fd453fe8ffeaaabffffc4a0fffff4283fc
  | 0, 10 => 0x33ccaa9248448ce69b132222a2a377ef84a0ddfbe4283fcf0f0cce38cb7157cf3afceef7557d7f4bffffcfd0ff7ff7ffffaab6da45fffffffff667fc03fd24bfe8ff514ffa3ffea00ff4925ba3fd451ae8fffb803fd249ee8ff5147ba3ff
  | 0, 11 => 0xff00ff492ffa3fd453fe8fffc3c3338e32dc00a2880522266665ad89796b0f234e7ad2ff0037524bee8dd514fba3ff555500000ed7c00002f5f00fe803fd24b6e8ff514eba3ffaaaafffff1283ffffd0a0ff3c283338e32c855f3ceba3bb
  | 0, 12 => 0xfffffffffffffbbbeefdfddf3331576d9efa888a2104a66cc8055cb27ba3330c0ec8ddc47fc02db611700aeb845c00ff00ff492ffa3fd453fe8fff8383338e12d855f3c6be3bbcccc55db67beb23288e5ad9ffffeaadb6917ffffffffd99
  | 0, 13 => 0xfffffffffffffbbbeefdfddc03fc02db401700aeb005c00aaaafffff1282aabaca489955403c1203f48f0500fd23c3cc4455d927beb33240edaddeaaabffffc4a0fffff4283fcffffaab6da45fffffffff667fc03fd24bfe8ee410bf2377
  | 0, 14 => 0xcccc55db67beb332c8edaddfc3c3338e32dc55f3cebf3bbffffffffffffffffffffffffc0032100324855514eba39b5555f0fc0fd7fc3f03f5ff0ffffffffffffffffffffffffffffaab6da45fffffffff667c303330c32d855d34ebe3bb
  | 0, 15 => 0xaaaafffff1283ffffd0a0ff003fc02db401755fff6bfd995555a5b52a6dfc3f03f5f697fffffffffffffffffffffffccc055cb27be3330c0ed8ddf7557d7f4bffffcfd0ff7ff7440050480792301000e48d0f2321576d96f8cccb22b6377
  | 1, 0 => 0xcc00554927ba331040ec8ddc0001552496e8555146ba3ff55aaf04adfd23c14aff48f0f3331576d9efacccb23b6b77555500000ed7c00002f5f00d5557c3f03f5fe0ec0bd7f43ff00aa000a403fd453fe86673331576d9efac8ca2396b67
  | 1, 1 => 0xffffffffffffeaabae5179995557c3f03f5ff0fc0fd7fc30000554925ba000000000998cccea89261053334dc49488cc00554927ba331040ec8ddccccea89261053334dc49488cccc00924204b332c8eda447fffffffffffffffffffffff
  | 1, 2 => 0x5555f0fc0fd7f83b02f5fd0e9697338e098355f3c568fb8f0f0cce38cb7157cf3afceefffffffffffffeeefbbf7f77cc00554927ba2200004009980003c3f00400f0fc04003c0c000444104b2111040ac8ccfffffebfb7f5ffffffffffdb
  | 1, 3 => 0x155451ae86640001552496e800000000266cccc55db67bea66699432bb95557c3f03f5ff0fc0fd7fc3ffffeef7def7eaabae5178880ffc8adb411722aeb045c00cc4055c927be333040ed8ddfffffbbdf7bdffffffffffbb
  | 1, 4 => 0x3f3fbb3cfb49eecf3f527333ffffffffffffffffffffffff000cc410cb200000200088bffffebfb7f5ffffffffffdb5555a0b40a45fc3f03f5f6043c3ccc71cd23aa0c3140c440000000000000000000000000003c3f00400f0fc04003c0
  | 1, 5 => 0x5555f0fc0fd7f83b02f5fd0f3331576d9efacccb23b6b77fafafffffdbf2aabae014999555783d03b5ff0fc0fd7f83cc00554927ba375451ee8ffc03fc02db401700aeb005c003333ff6dbdfb4ccd37125bbaaaabffffc4a0fffff4283fc
  | 1, 6 => 0xfffffffffffffffffffffffeaaabffffc4a0fffff4283fcfaaafffffdba3fffffae8fff0f0d9b1c53d966c712f6733ffffaab6da45fffffffff664f0f264e3ac269938ed098ccff00ff492ffa3fd453fe8ffc03fd57ffd6ff00aeb005e66
  | 1, 7 => 0xffffaab6da45fffffffff667ffffffffffffeeefbbf7f77fcccdddb6fbeb776dbefaffffffffffffffffffffffffffaa55ff49212dffd4510b7ff3fffeaadb6917aaaeb945c00f0c0ccc30cb61574d3af8eeffd57fff4bffffffd4ffffff
  | 1, 8 => 0xffffffffffffffffffffffff3221576d9ee8cccb23b2377ff00ff492ffa3fd453fe8ffffffffffffffffafebfd7fe75555f0fc0fd7e82b0251790b3331576d9efacccb23b6b77ffffffffffffffffffffffffffffffffffffaaaeb945e66
  | 1, 9 => 0xf0f0cce38cb7157cf3afceefc203330c32c855d34eba3bbf0f0cce38cb7157cf3afceefc0c3318632cc5571cebb3bb000000000000155451ae8666abffffffc4b7fffff42dffc00aa00b6d000002bac000003fffffffffffffffffffffff
  | 1, 10 => 0xcc8855db67ba3332c8ec8ddf3331576d9efacccb23b6b77c88855db65ba3332c8ac8dde2001552484a0cc41002037400aa0002d0000000ac0000015557c3f03f5ff0fc0fd7fc3aaaa0f03f0280380ec0800d3fffffffffffffffffffffff
  | 1, 11 => 0xff55fffd2fffffff53ffffffc3ff33df72df55fffebffbbf3f3eee79cf75dfdf7bfdeecc0c2208220041130cc09088fffffffffffffebfaff5ff9fc343338c32dc55f34ebf3bbf0a0cce38cb2157cf3ae8eec3c3ccc71cd23aa0c3140c44
  | 1, 12 => 0xfcfcddfbefbfb77efbefeffffffffffffffffffffffffffeeeefffff7bebffffdefaffe2221576d84a0cccb2020374f0f0c8e28c97157cf3afce6fffffffffffffeeefbbf7f77a0a0cce38020157cf10a0ee3fffffffffffffffffffffff
  | 1, 13 => 0x3311aa2408414ccd13125223c3c377aeb6fc55f3cebf3fff0f0cce38cb7157cf3afceeccc02a800210033104c48088f0f0cce38cb7157cf3afceef33fd57ffdeffccefb3b7f77fafafffffdbf3fffffafcfffebebfffff6fcfffffebf3ff
  | 1, 14 => 0xeaeafffff5be3ffffdaf8fffd7d7f3fe3fdff5ffcfffffb5050c0e00c97143c03a5ce0c3c3ccc71cd23aa0c3140c445555e0f40ed7fc3f03f5fe0ffc03b9043bc8ff514ffa3bbeeeefffff7bebffffdefafff8303330c12d855d346be3bb
  | 1, 15 => 0x55fff0fedfd7fc3faff5ff0c015402d0001700ac0005c00f5f5fcff8ff7fd7ff3ffffeffffeaadb6917eeefbbf7d11ffccffdb6ffebff6dbffafffc0037524b6e855514eba3ff0000554925ba111040ac8ddffc03fd24ada0ff514ffa3fd
  | 2, 0 => 0xff00ff492ffa3fd453fe8fffc003338432c855f14eba3bbffffffffffffffffffffffff33f157ef9efecceba3b7b77fffffffffffffabbaef5fd9eaaa83c0fc0a00f03f02803cffffffffffffeaabae5179995557c3f03f5ff0fc0fd7fc3
  | 2, 1 => 0xccff55fff7bff33becedfddeaa83ffae84a0fff3c4283fce0e0cce384b6157cf1af8eef311157649efaccc903b6b77ffffffffffffeaabae51799bffffffffedb7ffffffffffdaaaaaab6d0003ffffd0a0663feabffffffe8fffffffa3ff
  | 2, 2 => 0x444450d80796b03200e5ad0ffffeaadb6917ffffffffd99f050cce10cb7157c53afceef3331576d9efacccb23b6b77fff0ffebafff3ffcf3ffcffeaaabffffc4a0fffff4283fcfffffffffffffffffffffffffffffffffffffffffffffff
  | 2, 3 => 0xffffeef7def7fffffffffeefc3c2228a201455f3cebf1993333aa2498414ccd37125221540000003b4800000bd2003ff00ff492ffa3fd453fe8ffc00000000000000000000000ff00fa480fd23fd453fe8f6f300155249ee8cc4103b2377
  | 2, 4 => 0x3232aa2498010ccd370242215557c3f03f5ff5fd4ffffdb000000000000141401a48607ffffffffffffaaaeb945e66f0f0c8e28c97157cf3afce6c8888280240000300d0080080000554925ba00000000099941430380325c55f14ebf39b
  | 2, 5 => 0xcc00554927ba375451ee8fffebeb3f8ff2fc5ff3febf3bf0000554925ba000000000999555400003b5f00000bd7c03ffccffdb6ffebff6dbffaffffc03fd24bfe8ff514ffa3ff3333aa2498414ccd371252233331576d9efacccb23b6b77
  | 2, 6 => 0x2222aa2490000ccd35020223ffffffffedb7ffffffffffdcccc55db67beb776d9efaffc000000000000444102b2111f0f0cce38cb7157cf3afceec3c3ccc71cd23aa0c3140c44ffccffdb6ffebff6dbffafff3331576d9efacccb23b6b77
  | 2, 7 => 0x303220410404881041010008888280240000300d008008f555fcfd0ff7fd7f53ffffeffc3ffd75ffebff5d7ffaffff0f0cce38cb7157cf3afceefbaabffffdee8fffff7ba3fffd00fd492ffa3f5453fe8ffeeeefffffe5a5fffffc697fc
  | 2, 8 => 0xfcf0ddebafbf377cf3efcfffc3c3338e32dc55f3cebf3bb5555f0fc0fd7fc3f03f5ff0c033002490012008a2004800f0f0c8e28c97157cf3afce6fc3c3338e32dc55f3cebf3bbffffffffffffeaabae51799bc3c3338e32dc55f3cebf3bb
  | 2, 9 => 0x3333aa2498414ccd371252233221576d9ee8cccb23b2377ffffbbbefb4deaabae517110444400002105000008414000f00330823482a8000500113ffffbbdf7bdffffffffffbb5f5ff3fc7fdffebf0ff5ff1c1414c0700d03a00c0140c40
  | 2, 10 => 0xff00b6d005c02bac017003fc03fd24bfe8ff514ffa3ffcc4455d927beb33240edaddd7d7fcff1ff7ffafc3fd7fc7ffffffffffffffffffffffffffffffffedb7fffffd6dffc3333aa2498414ccd3712522333fd57ffdeffccefb3b7f77
  | 2, 11 => 0x3333aa249841488926105000000000000000555146ba199f0f0cce38cb7157cf3afceef300155249ee8c8400392367ffffeef7def7fffffffffeef303155659eeacc4923b2b77f00088000800155453ae866403fc02db401700aeb005c00
  | 2, 12 => 0xfff0ffebafff2aa8a251499b300000000800cc4103b2111aaaafffff5ba3ffffd0a0ff80001552484a000000000264ccc855db67be3332c8ed8ddf3331576d9efacccb23b6b77fff0eee38ef73ffcf3ffceefffffffffffffbbbefd4deee
  | 2, 13 => 0xeeeefffff7bebffffdefafffc3ff33df72df55fffebffbb0000000000000444110202200001552496e8555146ba3ff000000000000044411020223ffffffffffffaaaeb945e66ffffffffffffeaabae51799bc3c3338e32dc55f3cebf3bb
  | 2, 14 => 0x5012028000000000093ffffffffedb7ffffffffffdffffffffffffffffffffffffc3c3338e32dc55f3cebf3bb0f0f331c7348ffd75dfeb777fe23ff6dbfe8ffdb6ffa3ff000000000000155451ae866400000000000000000000000
  | 2, 15 => 0xffffaab6da45fffffffff664cccea89261053334dc49488f555fcfd0ff7fd7f53ffffefd403f1243fc8f5514ffa3fbe000cc4104b2155451ae8eefc3ff33df72df55fffebffbb3737aa249a41cccd375272203c28cc71cd20aa0c3140044
  | 3, 0 => 0xffccffdb6ffebff6dbffafff7777d7fdbffffcff2ff7ff7ff44ffd92ffebff653ffafffebc3ffaeb6fcfff3cebf3ffff00ff492ffa3fd453fe8ffffffffffffffffffffffffffaa00ff4921282a800000099000000000000000000000000
  | 3, 1 => 0xff03ff4d3ffa7fd557fe9fff7777d7fdbfffa8ae2945e66f0f0cce38cb7157cf3afceeccccea89261053334dc49488eeee5fdbf7beb3f2fcefadfcccfea8d36107333cfc49c883333aa2498414dcd771a5263ffffffffffffaaaeb945e66
  | 3, 2 => 0xff00ff492ffa3fd453fe8ffc00000000000000000000000ffaafffffffa3ffffffe8fff3f3ddf7ddffbeecf33f6f77ff0fff5d7ffaffd75ffebffffc47fd24bfedff514ffb7fff0f0cce38cb7157cf3afceed5557c7f0bf7ff0fc0fd7fc7
  | 3, 3 => 0xffffffffffffffffffffffffc3d733de32df55ffcebffbbc0c044c304b61574d1af8eeeaaa83c0fc0a00f03f02803c00ee00b6d004802bac01200003fc02db401700aeb005c00f0f5cce38cb7d57cf3affeeff3f377efbefeddfbefbfbff
  | 3, 4 => 0x50500000240c00000503003f803fd24bee8ff514fba3ffff00ff492ffa3fd453fe8ffd5557c3f03f5ff0fc0fd7fc3ffffffffffffeaabae51799aabffffffc4b7fffff42dffcffffaab6da45fffffffff667fffffffffffffffffffffff
  | 3, 5 => 0x555500000ed7c00002f5f00ffffeaadb6917aaaeb945c00f0f0cce38cb7157cf3afceefc1432380325c55f14ebf39bffffeef7def7fffffffffeeffc03fd24bfe8ff514ffa3ffffffffffffffffffffffffff2321576d96f8cccb22b6377
  | 3, 6 => 0xfcfcddfbefbfb33aeaededdf33b957ffdefaccefb3b6b77ffffffffffffeaabae5179983c30cc618d22aa082140844444455d927beb03200e5ad9fc3c3338e32dc55f3cebf3bb00f000a280050028a0014003c283338e32c855f3ceba3bb
  | 3, 7 => 0x5012028000000000092aaabffffc4a0fffff4283fc00ff00b6d005c02bac017003e3e377efb6fcddfbeebf3ffcccc55db67beb332c8edaddd5557c3f03f5ff5fd4ffffdb5555f0fc0fd7fc3f03f5ff0f33b9576fdefacccbb3b6b77
  | 3, 8 => 0xcccc55db67beb332c8edaddc0001552496e800000000266ffffffffffffeaabae51799bffffffffffffaaaeb945e66ddddf5ff6ffffe3f8bf5ff9fff03ff2cbff8ffd34ffe3fffa00ff492dba3fd453ae8ffeaaabffffc4a0fffff4283fc
  | 3, 9 => 0xfffffffffffffffffffffffc3c3ccc71cd23aa0c3140c44aaaa0f03f02803c0fc0a00f0cddea89261173334dc4dc88000f00145000c0030c003003fc03fd24bfe8ff514ffa3ffcccc55db67beb332c8edaddc0001552496e800000000266
  | 3, 10 => 0xf1f1cce38cf7557cf3bfdeefffffffffffffffffffffffffafafffffdbf3fffff0b4ff801540000001700000005c00ffffffffffffeaabae5179980001552496e800000000266f0f0cce38cb7157cf3afceefc3c3378eb2fc55f3cebf3bf
  | 3, 11 => 0xc0c055cb25be1130c0ad8ddffc03fd24bfe8ff514ffa3ff000000000000155451ae86673301572c9ef8ccc303b6377f0f0cce38cb7157cf3afceeffd57fff4bffffffd4fffffffffffffffffffffffffffffccccea892610532349c41480
  | 3, 12 => 0x5555f0fc0fd7fc3f03f5ff0ccccea89261053334dc49488f0c0ccc30cb61574d3af8eefffc3ffaebffcfff3cfff3ffafaffffff368eaabac50399002a8000b40000002b000000ff00ff492ffa3fd453fe8fffc003310432c855514eba3bb
  | 3, 13 => 0x3333aa2498415ddd77bed6673331576d9efac8ca2396b67ffffffffffffeaabae51799bfc03fd24bfe8ff514ffa3fffffffffffffffbbbeefdfddd57ffc3fb7f5ff0febfd7fc3ffaafffffffa3ffffffe8fff333d577ddefbcccf33b6f77
  | 3, 14 => 0xff00ff492ffa3fd453fe8ffc17fc02db491700aeb145c00cc4455d927beb33240edaddd555400003b5f00000bd7c0300ff00b6d005c02bac0170000000000000000000029200100fc00b2c005802aa8016000ceeea89b61053336fc49488
  | 3, 15 => 0xff00b6d005c02bac0170000001110412c800000000222cfcf77df77fefbb3ccfdbddfbb33ff6d9efaffdb67bebff050500000240c00000503003c3c377aeb6fc55f3cebf3ffffffffffffffffffffffffff7777d7fdbffffcff2ff7ff7
  | 4, 0 => 0x155451ae8665111000001a5a00000396803c0c044c304b600208001088bffd7fffebfffffffcffffff555500000a45c00002f5f007f3f377efbefeddfbefbfbfff5f0fceb8ff73d7cf3ffcfeff3f222cb2816ddfbefbf999
  | 4, 1 => 0xffccffdb6ffeaaa28a51299800000000000000000000000fffffffffb6deaabae517993ffebfffffffcffffffff3ffffffffffffffeaabae51799bd7d7f3fe3fdff0fe8fd7fe3f0f0cce38cb7157cf3afceeffffffffffffffffffffffff
  | 4, 2 => 0xfffffffffffffebfaff5ff9c000000000000555146ba199cccc44d346b6b332c8edaccebebfffffcda3fffff568ffc0f0f22145240ea830c503002aaa8280b40000f03f028018d5d5f4ff0ff7fd3fc3fdffcfffc3ffaebffcfff3cfff3ff
  | 4, 3 => 0x8888050360280300c80800d3ffffbbdf7bdffffffffffbb7777fafc9fd7fcff37f7ff2eaaabffffc4a0fffff6ba3fdffffffffffffffffffffffffffffffffedb7ffffffffffdfafaeef7dcb73fffffafceef737357edbefedcfb2fb7bf7
  | 4, 4 => 0xf0f0cce38cb7157cf30b4eeaa8003c0480a00f01402803cffaafffffb683ffffffe8ff7fff3ffefbffefffbefffbffff00ff492ffa3b9042fc8ddffd57ebf03f5ffffd4ffffdbc4c454db07b6b132c0edadcc00000000000055514428198
  | 4, 5 => 0xfcfcddfbefbfb33aeaededdffffffffffffffeffbff7ff7fffffafedfd7febfaff5ff0f3331576d9efacccb2124b76eeeefffff7beaaabac412998303044618c2288082100844fffffffffffffffffffffffc2828cc71c420aa0c3000044
  | 4, 6 => 0xf5f5ecf78ef7fd7ff3fffeeffffffffffffffffffffffff00ff00b6d005d57ffdaff667ffffffffffffffffffffffffffffffffffffffffffffffff7f7f7ffbffffdffeffffffff50ffe92fff3ffc53ffcffe8280300e00800503c028038
  | 4, 7 => 0x5000c0400c92141403a48e0f777682d92917fcff2ff7d91f0f0fcff8db73d7ff3afcfefff33ff6dbffaffdb6ffebffaaaa0f03f0280280ac000093333002490812888a2104800cccc50da4796b332c8edad4ffffeaadb6917fafebfd7d81
  | 4, 8 => 0xfffffffffffffffffffffffffeabffffffe8aaaeb9402660f0f331c7348ea830c5031103c3ddd75dfebaa0c3140e66aaaa0f03f02803c0fc0a00f3fffffffffffffffffd6dffeff55aab40a45ffff53fff667fccffdb6ffedff75dffb7ff
  | 4, 9 => 0xfafafffffdbf3fffffafcfffffffebfb7f5ffffffffffdb000000000000000000000003d7d6a2da2917f5ffcfffd99ffffffffffffffffffffffffffc3ffaebffcfff3cfff3fffffffffffffffebfaf517f9bfffffffffffffffffffffff
  | 4, 10 => 0xfffffffffffffffffffffffffbfbfffffefeffffffbfbffff00ff492ffa3fd4535a0ffbfe83ffaebfe8fff3cffa3ffdd00f5492ffa3f1443fc8fdfbbbbffffdefafffff52cbfeffffaab6da45fffffffff667fffffffffffffffffffffff
  | 4, 11 => 0xff00fffd2ffa3fff53fe8ffffc02a8002900aa000940000ffffeef7da65fffffffffee444468090210530340c41480ffccffdb6ffebbb2cafdaddffffffffffffffafebfd7fe7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 94 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 94 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 606 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 606 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 606 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 606 then wireAt i else 0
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
  | 6 => 13
  | 7 => 135
  | 8 => 105
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x99f12f3c964888f78d817df467579e70539d8d6e48f38625444daf1b42b1ca5f3edc0f4b3531428e0d83c58d0752ae6706bbeed1
  | 7, 0 => 0x596e5c3758cf9cea541c01f0536a91e2529265b7503ffe964e04f61549dd75b7485aadf047f4ffc145c7f05643c44e0143a7e3b5406ff8b63d6446dd37ffac033580e82b3575812332f7a62630f8a76830f6cd0c30bb44652e44bd4a2ae907422a5c92ff29689b0728ea922227b71d74279ef90526897c5b26668a4323981680231151c2227b48a9208cecac1fbbfa2b1f60509a1f545e271f3d62c71ec9a6f71ebb6f2219f6988819a37236195e111b1931313f1815c0da16c6989e165ad6cc12dfbd1b12244500120d0f3e118f859a0f6354fd0d69f8b30cd142340c51f0e90975d7d204fa501804597f0c038ed97901e7b0e201c1d4af019b0ddb0035752d
  | 7, 1 => 0xd39c51fed321735fd1b788efcf1008b0cd88a925c952a32ec25b691bb9fc4fa0b6b87180b29efa65af03fbbaad4d2290ac942925ac590283a8fbfb26a5efcd55a5cb811ca4d55030a454e127a20951b79e57715f9bc412cd97457b0a95981966937bc7e4928f37499172b7248f58542e8e51afca8d44168d8d142ba2890870db88b7e00c85fcbcd385b6d66783bda7097e36f1407bfd909a7ae5581c7914b7d478273e6272562a0c71236561710b40f2709007b36dc9ac696bdbbe3f6bc734426ba53ddb6b7f01cc6a5d6d8d6810395f679d2e7c642b931f63e0daa363794d075d81b6995c5f392f5b79572b5b72c7095ac05dc059df749a59a76ea15973576b
  | 7, 2 => 0xfe2ccde8f3f424f1f10f8f43eefdf988e2e25028e102f5a9d7bdf7b7
  | 8, 0 => 0x6ba28d8668cac957686b79bd64fe0ced6123ef475bf1e6dd5b03cc9f56f6dacc56cab362549491a253af9a6d536d36bc5146eedb475dbbe8455186bb45189047426ce24241bedf3840fbaa513ff68f7c3f3c68383eeef4383e95daab3e5686343d5b38783b7a38d33a93fdb6378e462f3674907331e4c1ee2eaf12402b6edaf1299e18fb2946da2728c93b4a237eb47f22a83ace227957f71f54e0291dedaf2f1b5837d81b23c16819cec221191da051165c071913d5d67112859ef01203cd3d0fccaf800ebc67fb0e0815b50d82bce40c6477820a944c7d0a7c280e09d68ccf07db97c805dedabf0455b2390449746d03b7b65302364b0c01dbcf0800e490f2
  | 8, 1 => 0xf4ea3e47ec87022dd7202886d5785759d0a58c92ccaea0ebcb56f0a8caea6e3dc3c94e1ec2f82f95c0b1d38bbffa6377bc493651bbec2fc5b873dd03b5416367aec60e88acd12ef0ac905a35aa8f5ebaa9167427a4df4548a31aba409e6b373499a889eb92e93b1e9222e7708f36318c8ebfc4d98a80765f85096e757b71e4607a73dcc578684b4e757c98e971ed8a39712eded3712464306fdeeb236c7230226be59fe4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc10000001401000000004100c0100c41004c100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x125964a288
  | 7, 0 => 0x9365b4936d249a49b6db2964
  | 7, 1 => 0x9249249243345b4cb49a49a4
  | 7, 2 => 0xc4fdb4d249b6d24db6d263a4
  | 7, 3 => 0x936db4d34324936d349a490e
  | 7, 4 => 0x1a4db4
  | 8, 0 => 0x9a4da6da4d26d36926da6d26
  | 8, 1 => 0x936d269249b49369b4db4d34
  | 8, 2 => 0x9369a4da4936da49a69b49a4
  | 8, 3 => 0x49b4d36
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
private theorem z6_288 : ∀ i, 288 ≤ i → i < 297 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 288 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 297 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288)))))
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
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1103 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 1088 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1103 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528)))))) (range_split (range_split (range_split (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656))) (range_split (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))))) (range_split (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)) (range_split (range_split z7_880 z7_896) (range_split z7_912 (range_split z7_928 z7_944)))) (range_split (range_split (range_split z7_960 z7_976) (range_split z7_992 z7_1008)) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088)))))))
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
private theorem z8_656 : ∀ i, 656 ≤ i → i < 662 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 656 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 662 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320))))) (range_split (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400))) (range_split (range_split z8_416 z8_432) (range_split z8_448 (range_split z8_464 z8_480)))) (range_split (range_split (range_split z8_496 z8_512) (range_split z8_528 (range_split z8_544 z8_560))) (range_split (range_split z8_576 (range_split z8_592 z8_608)) (range_split z8_624 (range_split z8_640 z8_656))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 39 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 39 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282061469756864607327205645321502720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110843__k11_aux

theorem PEqualNP.Outside.V_meta_110843__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061469756864607327205645321502720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061469756864607327205645321502720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110843__k11_aux.upper, PEqualNP.Outside.V_meta_110843__k11_aux.lower⟩
