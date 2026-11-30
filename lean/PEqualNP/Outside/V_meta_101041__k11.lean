import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101041__k11_aux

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

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfff0f0f0ffa00000a000000000000000fff0f0f0ffa00000a000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffcfcfcffa00000a000000000000000fffcfcfcffa00000a000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_125
def pairsG : List (Nat × Nat) := [(21, 85), (24, 88), (25, 89), (28, 92), (29, 61), (29, 93), (36, 100), (37, 101), (44, 108), (45, 61), (45, 109), (52, 116), (53, 61), (53, 117), (56, 120), (57, 61), (57, 121), (60, 61), (60, 124), (68, 100), (69, 85), (69, 101), (72, 88), (73, 89), (76, 92), (76, 108), (77, 93), (77, 109), (80, 88), (81, 85), (81, 89), (84, 85), (84, 92), (84, 116), (96, 100), (97, 101), (104, 108), (104, 120), (105, 109), (105, 121), (112, 116), (112, 120), (113, 117), (113, 121)]
def r1sG : List Nat := [21, 24, 25, 28, 29, 29, 36, 37, 44, 45, 45, 52, 53, 53, 56, 57, 57, 60, 60, 68, 69, 69, 72, 73, 76, 76, 77, 77, 80, 81, 81, 84, 84, 84, 96, 97, 104, 104, 105, 105, 112, 112, 113, 113]
def r2sG : List Nat := [85, 88, 89, 92, 61, 93, 100, 101, 108, 61, 109, 116, 61, 117, 120, 61, 121, 61, 124, 100, 85, 101, 88, 89, 92, 108, 93, 109, 88, 85, 89, 85, 92, 116, 100, 101, 108, 120, 109, 121, 116, 120, 117, 121]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [124370261206104]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc0007ffc0f03f007f83f0f00fc7c73e0038f3e3ff9cc86cb1b6b5ffffff80000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe0a2fffd0fa3f5d7fa3faf15fc7d73e55faf3ebff9cc8ecb3b6b5ffffffd6def
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(21, 85), (23, 87), (24, 88), (25, 89), (26, 90), (27, 91), (28, 92), (29, 61), (29, 93), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (42, 106), (43, 107), (44, 108), (45, 61), (45, 109), (46, 110), (47, 63), (47, 111), (50, 114), (51, 115), (52, 116), (53, 61), (53, 117), (54, 118), (55, 63), (55, 119), (56, 120), (57, 61), (57, 121), (58, 122), (59, 63), (59, 123), (60, 61), (60, 124), (62, 63), (62, 126), (66, 98), (67, 99), (68, 100), (69, 85), (69, 101), (70, 102), (71, 87), (71, 103), (72, 88), (73, 89), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 88), (81, 85), (81, 89), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 92), (84, 116), (86, 87), (86, 94), (86, 118), (96, 98), (96, 100), (97, 99), (97, 101), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121), (112, 114), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121)]
def r1sG : List Nat := [21, 23, 24, 25, 26, 27, 28, 29, 29, 30, 31, 31, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 45, 46, 47, 47, 50, 51, 52, 53, 53, 54, 55, 55, 56, 57, 57, 58, 59, 59, 60, 60, 62, 62, 66, 67, 68, 69, 69, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 81, 82, 82, 83, 83, 83, 84, 84, 84, 86, 86, 86, 96, 96, 97, 97, 104, 104, 104, 105, 105, 105, 112, 112, 112, 113, 113, 113]
def r2sG : List Nat := [85, 87, 88, 89, 90, 91, 92, 61, 93, 94, 63, 95, 98, 99, 100, 101, 102, 103, 106, 107, 108, 61, 109, 110, 63, 111, 114, 115, 116, 61, 117, 118, 63, 119, 120, 61, 121, 122, 63, 123, 61, 124, 63, 126, 98, 99, 100, 85, 101, 102, 87, 103, 88, 89, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 88, 85, 89, 90, 114, 87, 91, 115, 85, 92, 116, 87, 94, 118, 98, 100, 99, 101, 106, 108, 120, 107, 109, 121, 114, 116, 120, 115, 117, 121]
def mpG : Nat := 0xffffffffffffffffffffffff
def pool6G : List Nat := [91393535858009, 87063806170468, 68407392557117, 115642988454500, 84787742075480, 94692188182613, 60607682467901, 115780831634020, 49603908624957, 124370261206104, 87098400793685, 68304313344573, 65109311641661, 83821374432088, 114685615756644, 124577294604373, 65108807342141]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 22
  | 5 => 237
  | 6 => 1120
  | 7 => 3035
  | 8 => 1461
  | 9 => 63
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf7256208f6c36a30e8ba58cadafd3208d6181a04d2e3f324d0fd60e6c73fc661c257adfaba33fe47b8aa78d7a25955d19c588de895164cbd683db1a467983b9b58c2ab7e45bf1ebd3f170762229b988d0d7c7c5705b5132e
  | 5, 0 => 0x4aeeaf7748c9837547ba88974698c843460181fa4466347e40e46fda40739c0e3eae4bbb3e4ee2233c96f7343a45889c39ad1e4a393e7cc43553c8f134b476f83407521f3403e6eb333b723531ac6137309de7bf2d87b13b2d810e4a2d7023a02b2dd73a2aedd76f2a30043729cd4d6a291d231328d815c727961119273a3ae8241a355c2410423723eaf6fe2378e1aa2368171e2324bacd2222e75d219affcc1ddd7adc1d721e011be7b1631b7e63ce1a538e8415b71cba1546dce412f0c4cf112f235b0f687dcb0e2e11fb0da27c040d0e76810ccda06608b7480807c6e39c07c37ce7072157c40667c54805611e0a04ef2889048786b4029fc1db01b7eab6
  | 5, 1 => 0x97539a2297058f76955fb51395485caa930552ed902f59ac8fac63a58e65c9128e5c4e5b8d0826738ce6b7558c9020588815e5bf86e73c2786e1c5ae85f2edaa85434b6384f75b1083802c9c7f35bcf17e8102287e19c26d7e0e2c197b8911457ab3a4877a8ba8a17a04f14a79d5fd94783fbb3075e40d9c7463523a7436c278742fc46e73ed12ae73abff1c7120022d6ea6e4de6b7558306b168ec46837c67367f30747638122a7612e8725604701585e99000d5d90ee3d5d83b9555bfa8d355b5a67135af10b3c5a86cc0f595af8a7565b521955c1284954b63415549ce18d542547c953b3d8515253626351730f314f6550584f1910ee4e5fdaac4d2ef610
  | 5, 2 => 0xd1391cd1d0431e3dcfe1f77ecf7535d1cddeff5ecd54da9bcd1e7ba4cc6e256ecbb0fcb9cb2c8bd5ca9a9ab5c9c7314fc8ac8263c742994fc7156f69c557127bc373117fc29702a5c135e126c11d6df0bfb7d75fbe6df3a5be616df3bdbe5e5cbbafe7a9babcb180ba95b430ba0b91d8b7edbdf8b6c76155b6bb8757b665697db64646b3b5efb182b5c875c5b47330a3b3ed9cd5b3c0201bb13f09c3b0c62e61afe41f51adf101c3adb081acac5a9774aaa5dee3aa7e2eb0a9f23c45a9a93df2a8a5243ea89e2893a2bd1cfb9fe310b49fd2178b9ea091d09d81cbbc9c588de89b8d4c8b9b08e67d9a9f31559a9d4eda995ba75f9955aa0a994759f1990db88f
  | 5, 3 => 0xff8b6d84ff1d9c2eff064f42fed4aa44fb5df401fa5507cef8bc6256f505ef34f4ef6d19f4866cc0f3af5598f22d5adcf21bbbf9f21104e2f201cb45ee66ef23ed2deeedecdcb1e2ebed41ebebaf54e2eaff3b94e9d770e1e9c8d8d1e8ea52efe7b82243e61a2390e6189babe48d8918e41029cde39aa13ce38ba52fe2e5fcb0e23d97dae22f83b1e183a406e1224bd8e01003d3dde2c301dd144717dcd89d34dc9e5cbedb926d85d71716c8d70a5e3ad32d9977
  | 6, 0 => 0x11bdec38117b6eb211531b28112f235b10b627221063bff31039f8ae0fffb47b0fb876110f71ca780f70282d0f24bc180f16fb550ef422fe0ee591ed0ed6b3d00ec867210eaea8c20e01d9f90dfdc9e40de530000db69c820db140450cd0f55d0c3da3980ae232d90adb4aee0a3cfd460a2f024c0a2e653609f0bd8e09d210e409a901a90940e5fd093d1f6109246bec086b82c208629edd07c37ce707b501de077ea35707332c6606589d08064c99bf0630441c0621d994057c543a04cfa0df04b83f8c047c4d10044564a4040833cb03eb20ac03751e65033b97f301c6b55201bd4cc801b1e65200e4fc8200c36fed007dfdfc006ebdb0003fdc5800159b5b
  | 6, 1 => 0x1ec8d1b81e8736cc1e5d961c1e3aff5a1df1f8971dde13a81d83e6d81d1fb3581d17d85e1d09404e1cec5beb1c7b67a51c347afb1babb2231b8501c41b68abca1b4fce381b2b859f1b1d24b11afc66601aaedae41a930a891a6d718f1a3c22a31a28cb5c1a17f57219e631db192774d718fcf7f4189bc43e180834e917f6bf5a17af8c681793b26e178649ed1750914a16cc0cac16564365163458ca1610cde215fd516615ed0ada15e91daf15bfe08c15a2072c156327961512df4a14f3cf6d14899040145b1d1b143ee0da13cf386b13aedf90138e62501355d79e133958aa1338524512f62ab612ef380112e2f5ad125efd8a1241f9d711d1211a11cc76e7
  | 6, 2 => 0x313071493101187d30d6b87e30c2017a30330ca930185c462fbf6c302efd47f72e5e8b3b2e48e42b2e32fa432df728ae2defd6df2d7402e62d332ccb2cf5604d2cddbd622c0753bf2bfc5bde2bf768c32be842d32bd92e582b4438632b17577d2adaf7462a9f0b382a1920f82a164d3b29e57cb729cc5cf229b2d2a029596b9f29211ad028754316286c22e227f239f4276d3fc9275e69d926abcacb2622652625c98aab2535883f24f37fcf24e23be424cb1ca1245b8d5123be95e823b219a8232f8d6f2276ab23227341822214093e21fe232b214865b4213364c4211df6542114506e20db9e5e2093f0112083e2eb202af72b1f8e1c2a1f7c74561f54c423
  | 6, 3 => 0x3ea217f73e9e83cc3e4643853e2301753dbbc1ba3d9f75013d6ee4b23c7165e53c051f913ba57d6c3b96a0e83b2b10923adb77053ab91ae93a803a563a55a3d43a2da7ee3a0ed9d139e6a26439a6f0973978897e38da1f5338c024b3386e5ce6383c463d37e1ea7f376bae2b37135786370e00ce3701c37136fa22ec36de764c366a55b73651b677364602ee360589b43603aac235aef10535860ce93578ff7f3574e51a34b668b8348e6cd23482eb1a3448732533f31a5533d8c1c533d1c3bb337c427633380366332f8cdf33148fc632836c8132554d223244a273322e2de23224f0e9320eeef031e6dc2431bcaba631ac613731924e9d315a34fc31551e0a
  | 6, 4 => 0x4a585c5a4a321ddd4a219f004a11cd2849f20a0d49d0324149af27d64971b62b49518e46494bada34942f63648d6abc848688d434859225447b7e50c478f81a2473dd5be473521c4470bc791470aeaa446fb478946dd11df46d9b8fa46b3f2484629126045e6227645a37e3b4594ecf74555d27d4546ebfe44e54ab044d60ab644aac82d44995a5d44983dec447fc1c1442b01ba4405f07743fb3d2343c81949438a47324357b91e43222be9431e307c4313cafb4305c294421f99d84218a9f0420df0fc4206dfe741f8eb4d41dc3946413383bf406b1781404eddfe403e157a401cff2e400e07e33ff9b2323fd201ff3f639f5e3f5d9a9a3f0ec3a23ed7bc3e
  | 6, 5 => 0x5831cab358318af157fc406457cb23e2575a9cd9575830ea56c7ca8856a350055665224a5661701c565b52195613e26c55ce26b8559010bc5548e9ca551a56545501b46054ea5bf754da2ae4549070f354457e5753dcb2b353b5414253b484b4539c210b5365101b5341ad4c532311425313f31d53107cc052d2be7d52a7523a5248294d522f30925169f6445152f41c50e0730c50bbea5c5099a16e5054b51f50464a654fd158f94f7313a14f3186514e9994204e6cd2734e51ef034e4e64394e41ef6b4e0ada9b4e07c85f4ded3da04d93f6014cd088924cc88b5f4cbfbe064c9900c04c658a514c2b2ba94b6013fd4b1c49144ac5dae74aa8c15b4a722e71
  | 6, 6 => 0x67d056d067bdba4167bcc6b6677234e066fd0de166a3c18266473e5065dbb60565bb3fd06559c1f7652d77e264c3ecc264c1cc5164a8a3146480f2e163b5e1dd639c27d363969ea76365b31e635dd4a2633d849662c83cfa62b1c1a562b0377162a19f61629623ac628b6c5f6125f8e960c818b860c3d75e60c31eb85fedc25e5f3795095f2baaa85ebfd3ea5eab06295e8355f65e0cd01e5d90d3905d7523ba5d3febd55cfc83995ce8f05d5ce1703d5cd8c3a45ca7a34a5c93191d5c8eb7b65c646bbf5bfa8d355b5add875b14b1625b04081f5aaae5ca5a49fb245a3f4e275960bc74594311d45913715b591270ca58e9593e58afb7dc586bab725858adb8
  | 6, 7 => 0x78e1058f78bcf740789afcba7870b7d678643224780c2e56778fbd457755801476869cf875aca6ea7591b0cf756cf263756a75127502bbfe74440ed7742dc269740f803d7403f89273ab3fb773832c3373621f6872ce7ef5729f986d72982f1b7166dc4171478a2670682dae70614fc670490ae4702060ca701251d17009635a6fd75eb16fcb39f66f861e9e6f479da96ec26fcb6dbe00926dbddb666daf68826d9301106d7e0e756d5280f96d2addd56c8893e66c47bdcb6c3342626bfc96c16bb8cedc6b8032a56b41cdf46a7c5df86a72907d6a3c16c269efa3fe69ea25df69cb42f669943b92695f5d54694b3d3f685094c26805f2a367f6b97e67d206f1
  | 6, 8 => 0x8670e99f866ba4368666e3e186556cb28618fa66861272fa85e73d1185e0620785d7eceb85a666f68551cad1849d5ee684880ae58476280e83ef1c3a83de72f7839452c183802c9c83772c8d8350f3158350a9fd831510cc817466718141153a81342697812efffb8118339a808fc40d80648c077f88ca3e7f59d6ac7f54d1e87f240cca7f18cf317f075b797efe8c727ee248637e4856067e39b0677e2354a27e0ddafd7dfca2587df488757dae0c067d92665d7d814b4e7d0bf5927c1ea29d7bee9f077bea158a7bddb0237bab094b7b811dd87ad194967ab3a4877a37b37d79e308f879c441be79b6150579a4ba62799b9cfb795e1c27795c39c1791602f9
  | 6, 9 => 0x9599685f959531b6954b392694ccff18946e35ac944304c694238c6493c7f68993777d809347b9af93440e63933d80e2932c551492cf98c4928130a59279a11b920871e192079ca791d9678a91cd7d9791ba4aff91b8ce5e91a5cd64918f6d5b918796dd90f5063290b430178fe51d8a8fb3ba7e8f7e3d1c8f23214f8e7261318df7492f8da5f9878d1b1b2e8d01cea08cf978fa8cf253878cdb9e198c88c9908c87326d8c45c4dd8c1024bb8bd53def8bd44f068b72df238b0b748a8ace8b228aaa41b28a862e0d8a4c6cae8a45675a8a3c9a0289da3dd0893208f0890e09fe8900f58288e4c34188d9454f884d52e4873d41e786e4989c86db603d86a28d26
  | 6, 10 => 0xa125a353a1009fe5a0e07800a0d1dff0a0beb7f0a0a58f69a06fdccc9ff08aee9fd1ce299fb203209fae07b39f8c37f59f7451c59f6ed5ea9f1e6b5c9e3fab879e3a1e359e12edfe9de2eed99dcb8e179daeab3a9d8e69609d876b569d809c609d6369a49d068f289cf2fbec9cf014799cbc84929cb0256b9c7499f69c405c0b9c1114999bfd815d9be9def69bda2ff19bd9d0d69bcc4e0f9bbd49899bbb6b469b8668379b346cd29b3463ee9b2510099b1930ec9b0f0dd49aeebc7a9aa0f1cd9a94ac4e9a8f041a99f20ff799dfc3479960401a99444adf9939a0399834bf7097fe8bc69794a6959756a49e970a8c3d96f97cd096ce5c5696b9161596ac5d87
  | 6, 11 => 0xb094275dafe3d3b6aef6d2c9aebf6d90aeab9b8eae9af24bae976a54ae853c4cae83b3bdae08ee70adff340cadfa19eaadf4fb33adf40c04ad51358dad027e6cacd7d384ac7eb12fac7045e8ac5a9774ac048f76aaa13ae1aa2a5e64a979702ea96ad81ea90ad264a907e011a8dfd3f6a8da7c5ea82978a1a801e633a800c50da7d8a910a7c5f0dba7a07468a7716955a765d301a7659d22a730b31ea70b4a7ea6dae61fa66eb665a66077cba5f0061ca5890ca7a4e0b82da4736f98a437fc4ba4282f4ca3dcbf9ca3b2291aa35c9832a3307d7aa32da47ca2bbe303a256ffa8a237b807a1f67768a1e97f2ca1d182fea1bae674a1aab4aca1976218a169a27d
  | 6, 12 => 0xc07d86e5c07919eec069f3a9c001035dbf5f408abf446e33bf2d6cd1bf1ec750bf191d62bf089801bef1ecbabedfac06bed9ea00bebf9b7bbea661edbea56f10be7b06cfbe67bfb3be4a0bf7be2be916bc5cf9d5bbdce0babb8cca91bb261341bafff34ebabd3c41baa7e86fba80383cba1a5619ba0b91d8b9bb02adb9870094b96108cfb9040a8db88e0b97b8369657b7bd6ffab7a46cafb6db1f9ab6b06e5ab673216bb65fcd5bb5e7c740b58daf8fb56fbdc4b4a7ee81b4286c0db40546a1b37d4853b36cc8c7b35154e5b2e9cdd0b2b15729b28f1c64b2888d17b21a17efb1c02771b1bdbb46b1b3042fb1a3ca92b16e40ecb16d8ca7b1668731b0d08374
  | 6, 13 => 0xcd573eccccfc3ef9ccf2d160ccc205c2ccb075cecc6f9fb3cc2fac2ecc18e449cc01d1bdcb8fef48cb78c11acb60ca63cb31e78ccab14746caa79c40ca48588aca2309f3c9b6e972c9ac4ac8c99c169ac957ba3ac9439cb4c93ab79cc929be73c8f85cdfc8a152bec8594755c7f838b8c7efc784c7657c34c7113ab2c6d972a4c6d68763c669a4cbc66764e2c619022fc61338e2c5cf0c20c5ca7f51c5a0c2b1c57362dbc554031ac4eb3addc47136a8c4608d65c4590881c4298601c4177da0c405e489c3d6a785c3868d02c31dc0d4c2ba0c39c2b34e47c2ad50f2c29f00d9c28751b6c241c128c18e893ec159ea03c139ab93c1241bf5c11ed75ac10f0bb2
  | 6, 14 => 0xe04d03bfe0132e3fdf9ded9bdf5801addf4548b4df411d88ddea701fdde4566cddd30140ddb508f8ddb2ce2adda15cb4dd7f7a29dd2fc0e3dd277efedbc3266bdbb9dc2ddb233c7bdb20631bda85bc57da2dc1ecd9f58dd1d8c4fe0cd8a22c28d887cbf1d880e2bbd857b81ad7c5639fd771c69dd748a8abd71716c8d7082894d6750230d6588ef4d5b23e5cd5591c07d553583bd51d96cbd4e9be3fd4e8dc31d4155d6dd37b79b5d32ee758d314e09fd292c41cd29269f3d280c9e5d1ff69bcd1fccb26d1f5cf7bd1eaca83d177eee4d15c95a3d12d4ba0d0f7be00d0d122a8d082643acfe1f77ecf90e09fceec11a6cedfc0f7ce63777fce2b2e36cdd01148
  | 6, 15 => 0xeafa1b21ead0ebb7eacfd687ea7514d8ea4c6719ea088ad5ea05c80ee9e9768ae9dc5c54e9d20384e9a350a4e96f4cb7e958f037e951df5be9291e00e907aba0e8dffbfae8c3a821e8bf2260e839ab62e8090e31e7ac0757e78a756ce759b557e74e6a40e74e1c97e704dad0e6c9c847e64e1874e5fc48f8e5a6f9b2e56467c3e54b48e5e53f8c21e53cb790e5309b6be53029dde50dd7abe508611de5078e91e4d63e11e4c261bfe490b85ae432c868e3f5c9a6e3bc34a9e3b24184e36427a9e36338c0e34217c4e315fd22e3157cc8e2f4c0f1e2e29d53e2dad9f8e2c6ba1ae2bef10be297818ee27f8fbee24d7cd6e1c4e6aae13cff19e0a3b692e073acfb
  | 6, 16 => 0xf7644e26f74b0d6af70c97cbf6ec11f5f6e436ddf6ac8183f699bb65f68be660f665b9eef66211acf646d690f63bbe54f5d78a13f51029c8f4eca2ebf4ca136af490ecd5f48432bdf468ca1cf4345e55f40cae22f40c5264f4052214f3beed2ff3a9516cf39ffe53f38c6b17f31ed837f2324c87f204294bf1ead789f1b23d04f18a020df169569ff14e6084f136f175f122a658f09a4037f09832cbf0899abbf086fea5f07f4ccbf03fe70cefb0f23bef568d22ef3b1d47eeb73b29eea976f8ee0a1650ee06ab1cedd4d8b0edc9197eedb356f9ed68810aed4aa964ed29b088ecdcb1e2ecd3b1d3eccab867eca7cf44ec217c6aebdbbff1eb6af2aaeb61f59a
  | 6, 17 => 0xffaf6a61ffae8cebfed3f6a6fe9a3438fe68f8affd6cc97dfc8ff7dbfc85405ffc74ac1afc38f681fbef4b77fbcb6f79fb9eb0c7fb850963fb2a02ddfb0252aafaad68ecfa9a7e07fa830bc2fa70ba9bfa37007bfa228357f983d626f9716cfbf9399e66f91ff6d3f8d4f5f6f8ccdcb9f8c63af7f84793ccf80f526bf7ba2bcf
  | 7, 0 => 0x5f3e1be05d95f5205b0d54a058821c3056a17320562d82e053fd1390538722e052b320004de04dd04c8ed3704c274a204bc7839049def2604780a03045ad59204597f0c0453a716044817e304359a740414915903d1490503b6601303ac647f03ab2eb503a207df037872b203747a5c03652a72034829b80346024902ff5ee202f837d302d6b59702c3a51a02af43b6025be685023627df021ca4f4021931bd0218019b020acf800209e45302040bc401db182601d9bbc601c0a2e701baa93d0139acb0012c01f601261974010f314d010daddf010731c500fe0bba00f0ae5d00e3454100ddacaa00bd3370008cadbf0078e0bf006ebdb0002bd69100026d3f
  | 7, 1 => 0xa5779500a43a2c80a40403c0a3ba75e0a3b04730a35e04f0a16031a0a15f3e70a03363809f56c9e09e8b8d709d41d2a09a901a90998f67109928d3a098f4acd098c97f2097dd11a0975d7d209717e680941860209380fd4091783d6090bc32608ff05a508f2a5d908c240fe08b86191089a90f10891d3ec0858b50d0854b334084fcf62080ed280080d9ecc080a8c900802870e07f001d107c502a807c4f17b07b3f6a5077c039807778738076ca8b507689f950752c675074f5184073ebfe6073180ef072f7f9a072b8fbc070cafe0070a751206eb86ba06e6a5af06d7211106cb4f90067f112c06702c4b065e6867061fa530060b2094060a6a3f05f79f46
  | 7, 2 => 0x105de9a9101723260fffb47b0ffd77280fe849b20fd0eae90fa5401f0fa26a3a0f53efe00f4dab8f0f3ad1d20f352e630f3385cf0eda3acc0ebc0eab0e945e780e657e930e41ea2f0e3b936d0e204cb00e18e35e0e150fb00df063860d9ee53c0d69f8b30d4d708e0d3721ed0d3044cc0d1898a10d16d6460d16b74e0cfc52f40cd5dd230cd582ae0cd464e30ca89fc80c7edbca0c51f0e90c5044100c4aed7e0c3b000d0c33e2950c19d8830c116ae00bef28760bda75390bb1a2c40ba523be0b9faaee0b802fe30b5267ab0b37ca880b27aa5a0b1def470b0790860af567840ad222a80abe48610a9c659f0a91bd830a8910280a7fa2dc0a6e173a0a6cb8d8
  | 7, 3 => 0x15c9631715b5e1b915a2072c158ea45c1557faf4153e33c315398ceb14eae91714e9bf2214b99c8214a271321499daaf147c2a31146ac20b1451c209140a07a413db80c413cca60e13b0aa69138e4896137eb200137d159a134d365e1335302c1316358c130fd46b130cb9c813070f6812faf78c12f79db512f4614a12ba189012b27c0d12b0971f12a986431297dbf81280c4e8126ffbcb124f981e12373fbc12344f22122445001217d218120d0f3e11ff049511dd249b11af082f11a581a2119c0cd81171bb401160b519115b86231129b4bb110d8600110bf5911105c6a51104bc041101aadf10ffcc9c10e7aa0c10e7060f10d7525610c2f5051067e67b
  | 7, 4 => 0x1b2b859f1ae869901ae1a8f51ad022891acadce91ac69b8f1aba81ea1aa6076c1aa030a61a8ed1bd1a8af6b41a7a4d401a35a33b19f6988819edad7f19dea58d19a4fbc219a3b79719a3723619724b941948a5cc193520121931313f19011df918e4ea4e188bb0621874ded01865da191815c0da17f731ec17f3691517d3ca0017b81d9317aac0af179f56e017756428176dceee175e0d31175808f017319cfa172d951b1720c06616ff47ca16fa6d0e16f4d72516ebb48e16db87d516ac241d16917be7168b64661677a17616672ff0166030cc165ad6cc165248d916454f52163458ca163044fe162304d016036f6915ff762c15fd516615e7beba15e1007b
  | 7, 5 => 0x205f05c3205b4efb204a2fe5203bddc520312733202c095d2014f6c6200b1fe4200418631fefd0381fdd55ed1fcb55db1fb9b8941f93653c1f8a97fe1f5c86281f53d4e01f4709081f303c131ed15e401e8a09ba1e61d3371e4bb9171e4449d31e21ba521e0615001df8bd821db97ebd1d9eec041d8c053d1d64550a1d5cc8fc1d4a5ce01d48f2521d32d2dd1d1723071cf51ab41ceaccc41cd68fb91cbc460c1caf01861cadccc41c836f8a1c7b67a51c71e4881c717e891c70dd7c1c49a2971c355ec21c1b4f211c0da5871bf5e1041be5404a1be51b771bd7173a1bcad3701baa89ce1ba3207c1b89f36f1b77b3c31b688d7e1b675cdf1b427e711b411cdc
  | 7, 6 => 0x2481a9c52465667b2463cb9e2459f9922457c97323f4142323e7ab3f23dc85f723dab2aa23daaaca23daa7b423ca97f723c8618323be95e823aa150623981680236221852357e12a233bb5892333e8cc231f235d231151c22304fb0d22ee679722df83e322c913e322c1d5fb228d49a222779dbb227764612273fc40226a3c47225358f3222c9cde22296db4221f1fc4221de1df221d024921f97daf21e20b2021dba33e21b89a8621af3d442192358f2182218f2174f9112165feb721330ddb211c5a1e2119934a2111d2b720f3be7620e38a6120daacc320d44a1520c57e8d20b16fa020ae554020a9d5a3209f5c862095c482208cfc25208cecac2086e9f0
  | 7, 7 => 0x2a7f57d22a7509e22a6230c02a5c92ff2a4653372a2b1e1129f1fcab29e3487529da22e2296f9c58296f7d68296d4243296ceded29689b0729018c1128e7344628c747de28b48a2f28a985ec289455042891e9e228727a442822d25f28124cda27c49a3a27c09f97278b7ca5278a8ea82773b8db2772f399277030e427658a05275ec603274d159f274327e327006b9226cf67d326c4706526c083d626bde4b626aad175269f0d2e268b5817267a268c26668a43265d76572650a4c82648ad602636069326089d152604191425c807b9259602d1258e4f99256d331d254d36b025490c782546f25f252993fe250a137524c6e28524b2ba8124a7126b249ed592
  | 7, 8 => 0x2f6d39432f4f3ae72f3605002f2ce4cc2ee99cf62ee22eff2ea2529b2e8511de2e5e87332e51cea52e44bd4a2e30869a2e2d98992e2747c72e1b004c2e17c79a2e06bcc32dfeff862df7d7e62dcef4e22dc2b55f2db8c1c32da938602da842c72d9f33e42d9ef2452d8fa4172d62ead42d5fdab32d3aff422cdd6e902cd3970b2cd197e92cccdd222cc663a72ca25c9e2c9af34c2c933edb2c8c0ea52c76e7bc2c5b9b5e2c5210522c46766c2c3c23272c0bc31d2bf82b272be875e42bbf38c12bb7946e2bb254ba2b895bc02b6264c42b5ace292b57f9062b4fb9e82b4a4e572b46e2812b40d7532b2ee6b12b072acb2ae907422a9d14172a994cca2a8b6488
  | 7, 9 => 0x34f5a8ff34d458c734b668b834b1ebf234a4bb4b349c32e3349b6d7c347febe2347ab70e3441319e33fed9d133e5cd2933be657933b17f8a33af252d33a2557d33a0c5fd336bcf10336456b53350d63c33488212334864763315346132f7a62632efd1de32d9ddf032d8423c32b82aad32988ce53293c93d329185a7328181fc327e91ab327dfa05325fc72432574ada320be6e33204fa4d31e436b031e4291431ce770331bcaba6318250eb3164e7e830f8a76830ea050630e893b330c1874830be6335309f5c53307aa7fa3056d5993051f2103029bc5c2ffe65202fce003c2fc5a7dc2fbed9f72fab20bf2fa77c282fa440a72f996bda2f8cd8d72f81dc8a
  | 7, 10 => 0x3a1361173a12801f39f0b0df39c3ebeb399d3ed8399419c339919f963976f41c395d73d239575b6339529d45393e29753926d0fb39170b0e390fc926390a1faa390150a339001b7438cfb0da38cb14713887afd23881e664386169bc384ca3fc38460891383d38d5382e5ab838153caa38064faa37ed4d1737ae2da3377e8072377e35a0376e87fa3757743e373c43c537235dc33713578636f77f6136e9b4de36c87d1936c2c61036b8760236b585e236ae2358369f1995366f70bd365c1b033652973f3649fda236289c453621d650362166ce35eb4f8235e429ae35d2ac593582d56735681f3035541c583547af683535c065352c5bc1352a871634fd8f94
  | 7, 11 => 0x405830e340438986403b100f40383abf3fea01423fd4d7e63faf4df33f66c3a93f61959f3f565a033f0ca2f23ec2225c3ebace7e3e9706b43e5784fc3e43a00d3e1bb26b3df1af803de137283dc553ef3dbcd7213dab0aa53da1925e3d9687c23d79f0be3d6d90453d53b7463d536e2e3d4e2d983d3953f53d3465aa3d2e7dc53d0b30453cabcc2d3c8b15413c7aba583c763adf3c2e3a943c1464d73bdd40a63bce382f3b909e543b8dcaae3b7ba0d23b772aa23b7246d03b6cdcb23b614e5e3b56b80b3b30234f3b28c8023af7f12a3ae77a163adb77053ad276f63ac53c603ac3bfbf3aaac2103aa6996f3a9dbba63a6769953a6750383a55a3d43a3fb75d
  | 7, 12 => 0x46250cd246235d2a4612e8ec45d8022045d30e8d45cf858c45cebaee45c775f345b0fa9145ae5f8e459acc524598f8e745744023455f45b645553f88454df6fc450e38bb450872be44e8105f44c5664a44a83e8944a7752044a53e48449cab7f4484f4a644832c874474cb99446036eb443f5e334424224d4405252043fe618743f9addb43ed5e4243c3903843807244434e2aa44345d1d14345535f43222be94303b9b342e5da0542dc09804292ce41428bfec1427f1bbf42652395425cbab8424cb66c4246abff421dfd19421a610e41dca50e41d1236f41c9edef41ba6c9041af5a814164619d4128b85840e77b5b40ddf0d5406ff8b6406732c94062af31
  | 7, 13 => 0x4c83a5fa4c5cf5284c44d5cc4c0a60d84bdc2bbb4bd606374bce520b4bcddd2b4bbd0f304bbb928f4ba9c4c84b96cca04b5bdbda4b4d97c54af7ca634af6c6034ad8304c4ac391134abd17144aa8c15b4a80849f4a77870c4a759d3c4a2528ee4a1cc89e49ee6bfb49e766a749e1d71549ddea4d49dd75b749c2e74149a100fa4982a83a4974c0474970e2f8496638ed49632c64495d7fa14958754d494dc8ea492d72574928c800491384b7490117cd48eba98648d4083d48d1af4748a6f85548a0f85a48a074f0485aadf0484fadc848471d16483e998a47f5327947ef523147c397f2470492d146e07fd846ccef2a468b8dc14689f69e464402d346343317
  | 7, 14 => 0x525f0f31522f72ed5229e092521ba0685215aaac5205269551fe637951f3d5ae51bceae6517d032a5149e0dc51326014512a4ed8511e7b255105728150ffbcde50a895735091884c50833f63507963dd5052a9ec50216f3b50163bdf50145d9c500c4cd3500371b34fee32ef4fdc9dd44fc893494fbbe0534f9b58fd4f7a0c0e4f56601e4f3dc68f4f3155844f203c694f0792e54ebd87044ea913474e8b04ec4e50438c4e39e2cc4e28f4034e2650954e14607e4e04f6154deb8f024dd2f6ac4dcababa4db334394d9dd3c94d5727714d51dbb64d4045134d34ddb04d3320ad4d00fea84cdeec904cbfb1264cbd1a7b4cb0d6d94cafc42b4ca848e54ca05528
  | 7, 15 => 0x5744d1d657105f8757070c4f56fefd6556fdf7f356d2ddef56bf48c356befed256b5173b56b3e7e0569d4a9c569b7c1d5683a338566cd1dc56650c9956522feb563011c75627727b5613d8ca5600458e55eca32755e5f96d55d15a3455cf124055ac02c1556ef3b35569db405566d9d9555402c65548e9ca55373103551bf51d5511d2055506e36754ff352254f180ab5497707f54907275548979ee5476faa3546efe65546c8100544b5ee2542b245f53fe502253f4d42853da855c53c58bb153b74a9a5370c7e05359c2aa53560f42533d8a495336fdd7532dee8453197ccd52ffcd5b52effc0552e892b352b1128752b0354c52a5646c5283bea752747b55
  | 7, 16 => 0x5c6c36ae5c5f2fc45c4483305c09abb45bff5dc45bf9ce315bf3cfaa5beaa7ec5be9bf4c5bd7019d5bd210fe5bcef71f5bc1c96e5bbb63e35bb5aa935bac8a5f5b7c97d15b5bdba75b2f385c5b2b97465b2867845b21f82e5b14b1625b0e71645b04081f5b0364165af9d14a5ae9f5855ae63bb05ad6633b5a9e3d925a8818315a659f515a50481d5a42c9925a3f1ea55a25d2055a0910cb59e7324659d3124059cac03a59b96e7759b50b985998ce0d598bd12758ff5b2158e64a2c58d2fcee58bae348588f44ed583bc269582e95fb582d2a595801c42a57d6bebd57d5f08357b6322357b16f6b57a08b135795867e57896fd057836091577cac4657725e56
  | 7, 17 => 0x61ba7c196193ed25614187b8612176f461207369610e0eaf6107235260fd27c860ed95f060da198d60c68db660b4ef9f607aee0f6075527960633bfc602730d0601fdef65ffeb8735ff81b615fe8db155fc444005f7e12cc5f57bf115f37d0405f0aed525f0410315ef28c9d5ee901c75ee1b02f5ecc8c025ec06aa95e849fe05e81e0665e7a70745e5e75555e542e935e2af37d5e240f755e21f32a5e2052c05e168d085e12bb1c5e0501665dfd2e695de5ef405dd449385db4ed4b5daadae75d9bce225d84ee265d81b6995d448e255d3068ad5d2a089a5d296aa35d2738d75ce457105cc5affb5cbea7345ca815a85c9213c65c8733c75c8581a55c6f0635
  | 7, 18 => 0x6747949567429e44671368a26706b16a66c92d0466b227d966a7d9e9669225b2668c6516668c1d896688032766645d6366545b96663e0670662ec6246608295f65f834e665ed416b65c90ccd65a3f96a65a37ef765a24d6f65a07173657582666566451d655cc679654f566d653b971b6534f21a64e7d4c564e4a61b64b2fce36482b77a6451957a643c4cfc643bb936642d2295642b931f6418a9386403b65763d9fb9863d7187c63d279b563a10d9563963ac563794d07636e8a9263686534630d9695630aa44262fe977f62edcbef62e1516562dd408f62d1bbfe62d0306662ccf2c4629bae856236c44d6231c63b6227006461f799d661dffa8f61c4ca09
  | 7, 19 => 0x6cf2899a6cec92016ce793366cd6c8606cb1a1666c8e4d4f6c79d2d16c75d7646c6b71e36c4f90426c3955c36c1245356bfc96c16bdbbe3f6bc734426ba68ec36b9178b06b828e3b6b7f01cc6b7def1f6b78404b6b71051d6b7050d86b5e86cf6b4ae2e26b47c2456b34f9f16b12ba756af397156adf05166ad9efb16ac05b686ab70fe66a91573a6a5d6d8d6a5b11cf6a5568536a38353a69840b4f6974e50a697306c76951591a6931d8966929a8e769157ae768f996fa68cf74db68c8a28a68bb46466889e0736881d343687693c667f6d03567f50e0767bc2ba967a3e580679e9220679d2e7c67828600677aa85d67626fc1675cdf696754fd5867506bad
  | 7, 20 => 0x72311bb1722f1a60722e46e5722a8c64720aae9771deeb4971c0342b71a14ffc719cff2c719afeef7199e6aa715f0c547154dd3a713c407e710f8bf470e818fb70dfdc7e70d40c7e70c409cc70b1481870abd6ca709b5362709007b3708c04e07075e59c7062918c7050e30370509656703d20ac703626aa702138a77011791f700b99306fc74e8e6f85d3036f7281f56f61bd9c6f4173fa6f32ed236f1e2a436f0d31046ed9ebf36ec677196ebba9986eb8d1a76ead79656eabb4126e93a4626e3cf1986e3969a16e356e346e295eb96e026f156defe4d46def1a866dc9ac696dc6791a6dbdcfcb6d85dfee6d82a8a26d5d975f6d5cf94d6cfe8d256cf2dada
  | 7, 21 => 0x786ac26e785f88fd785591a8784cd02878276393781831677816723377fcaf7477f3687c77f13b0877e914aa77e1fdbd77dab3ce77a60b2177999653777eb9f2776d562d775f6f477751c9d576f2570576bc47ef76aa4bf8768812b4768628ac7662a4977655c9c1760eb67b75b65fd375ae762f75a90ab1758fe13d758df98c758401bd7567283f755e06ef753cd87c750cc31e74ffc07c74c31e3374ae44da7484993f7480cfe8747e9d507473effc746f70fc743ee0ce7400684373da92ed73ae49c27389c4c573728860736600f4735aef77735349eb73528da17321822a7318b3507306cebe72fb49e772cc7d5d72c5d439725d1312724f2b1f72395a88
  | 7, 22 => 0x7d96e0037d86201f7d7f39fa7d71db577d6c15fc7d58310d7d475ee27d3698b97d34599b7d2177ed7d0d2faf7d0ce82a7d0061bb7cea26557cb06cc97ca1df8b7c4de4f57bfef9227bf5e21c7bf4613e7be6b32d7bda38337bd969347bc7bc8f7bc4c7417b92d5907b87862a7b72c8097b6994847b57b2a27b4e07a07b3f20127b3c6fc47b31f1ee7b2df68d7b2246947b205a2c7b1c5cd87ae2c92f7acfe91f7ac8128e7ac19d2c7a9af9cf7a804b167a7bde1f7a6cb7da7a6c2b387a3819f47a1d795c79f31e1879a807f8798d44e4796a57c8795d01fa7956c48c794784407928ffe17911f3f078e2703778c5b32378a2fe217897571878892d39788830f1
  | 7, 23 => 0x83802c9c837e504a83772c8d83420aeb8338b34d8327345183134f628303c5de82af60f18266625e82649a20825c0b8682483f67824100268229510381b3e3d881ab1ba0817774a281746671816145a28159c9f08146080f8142ead88140228c8122caca811dfcd68114bdd581123de180cee8fd80b0623380761e00806bd0108064937e8056f2548015fd13800163fe7fefb15a7fd9683d7fb917047fa386e27f7740317f6643967f4cf4837f0d5c5f7f01dd537ed72b9e7ec0c69d7ebd748f7eb5b3787e89b94e7e5e499c7e476e5d7e36f1407e31d1cc7e1a41d17e1641fe7e09bf007e0913087df65ff57ded75287ddf8e827ddaa5077dd0fff87dbea5f7
  | 7, 24 => 0x8802ad1187ef607b87e6404787e5582a87dafcde87bd0df287bc1b078791c6d187629a46875bae168754f2858754db4c86f5959186cccaa286cc72ee86b339ff86a577988698f625868e90528687d549867886b08645f255863b0b6086391725861c2e0f860495ee85d9911b85c8c0fd85af16cb85ad787d85ab29b3858b4554857a9b80856c7e9e85325e86852758b685070f1484e4168c84cdd4de84bc4f7e84b54a5f84b16c75848f9194847892e4846c584a84648dad846045eb84554d61844b1cbb8422344c841fb4a584028cb283fc51d983d55b4e83cb0ce183bdb7d783bda70983b4117e83b3d10983b1fbbd83af0ef983a9d86a8395fa128386b1e2
  | 7, 25 => 0x8e7adc4b8e51afca8e446f9c8e2367cb8e112fb38dff1c228de12f728da15e9c8d6196138d4523778d44168d8d32f1478d31ab898d2739828cf93e198cee458f8ce575f98cbb457b8c64050f8c53b7df8c384a368c1fe3e28bef4d348bd1ab7b8bbbbc3d8b7973b78b7232308b7186288b4ec28a8b313f378b02c9b08af0edc38ad3e6d98ac96ee18abe55c88a9f34e18a702b088a6c67b38a09ebf989fc154189fbe1cc89f3052f89c800c889c5094089a81592898c180c897e9e5c8973e9a4895b62858958e8bf8955c375890870db8907695388f3d1a288dc4f8288b7e00c889e29b8889a5c2c88895147886a1e11884a06e7882df26788177ad2880cee86
  | 7, 26 => 0x94b5fc8c94b35c5a9441725a9430861d93f0f74c93dbdd1893d1fa3b93ca3765937bc7e4934a56b593455bfa9334d6a19331cd6c92f18f6992cbdb9a928f3749927e86e4925a7c4b9248a4349234694091d10b0191cd7d9791c827d091a5cd6491a1690991945fd9918cc9d091890c5591748ace912ca47d9129add9911561299113a2ba9110daea910866ae90faa97290f6c0a690d4009890d13b0d90c20f4b90bc028e9079741d907799549054b4c9903084ac8ff2cada8ff1716e8fe80ac78f599bbe8f561c6c8f4c9c7d8f4736618f212ce38f1c361b8f12e6b88f0e14ce8f0d1f5a8eec82708ec5d16a8ec1da9f8eb24bdd8eac1c1c8e9183138e8f3176
  | 7, 27 => 0x9a8db0ae9a76712c9a74c3bf9a71029c9a5d01ff9a552cae9a3d755e9a383f6a9a27bba49a1ae87b99f0740999eba47299e8769b99d72d4099d39a8b99a96ef699a0b1cc999e74a49969f8b9993a6305991a769d9907b8ee98df513a98d5e95c98d142879886f9ef9876011e981c1dba981a16b3980233ce97e71a9d97e1972497cef76497be88cd97bb0c7997acbdb1979656a297457b0a97332a149705bda697033c9d96ec295d96eaa7f896cabf2796c9855e96c3850396b9161596b6da3896aa27e196a41741968284bd9617017d960ed42695fa8e4195ec4d4595c5ea9c9596f355957ed42b9575994b95738f3a95543da9951075c494cd206b94c45f1a
  | 7, 28 => 0x9f7e5b969f73db939f4f3b7b9f2dd7079ef5815a9ee8402f9ed902429ec525f09ebf4db09e9ddfd89e9a6f8f9e937c8b9e88e1079e5a14da9e57715f9e522e459e2165459e18a1319e176ecb9dede79d9dbfc3e49db3b2ca9d75008d9d693aad9d66ebda9d54cd779d5096479d487c209d1992669d0baa739cf785229cf576d99cf014799cdad31b9cc97e4b9cc1b53c9cbc98229ca0039b9c975c789c8253ef9c797e4c9c663a479c5450049c542b6c9c16ef6f9c1267809c115c8e9bec02c39bada4e99bab27c59ba2ed9c9b7d68289b7673659b6c60a19b69b2ca9b1930ec9b0e5f319b0985389aff38ec9ae44e4e9abd2e659a9a9c9d9a94ac4e9a8f7053
  | 7, 29 => 0xa4d02f53a4cecc16a4cde5cda4c3c76aa4bc5e18a4afd6f8a4a9a228a48ffac4a476667ba458f83ba454e127a450281ba44f2b4aa443ff5ca41cfef3a3f43a8ba3d4c7b5a3d3bf86a357bc29a32921f5a31be8a6a30dbbeda30438a1a2fc614aa2d4b0bba2d128c4a2c66c52a2b7fc6fa2b3e0a9a29e7d11a2849ca0a27fa515a249654ba2410fa2a23c6f93a23980dba20951b7a1d88848a1c4a359a1bba7cca163d53ea150e0c8a14e09a6a144e972a13bc272a1237ddaa11191f4a0fe42e3a0e07800a0d1dff0a0c97d86a0ba5741a0aa0458a0a87e25a0a21810a06ecb91a045b5dfa03607f4a010f3e0a00950c0a00816c69fedda199fc25e919fa9bde3
  | 7, 30 => 0xa9c70475a9be5ca7a9aa8a22a999d69aa9979555a95088d8a93de178a92d13a9a8faef52a8dbced6a8b53967a8b2df49a8a9aaeda890d603a839ef4ba82e5aaba825fb50a80d0559a7df69cca7a9eb0fa7a52599a7a34756a79ffceea7732e94a7642426a7544940a72c74b9a705b2eea6f4aca9a6f0698da6ea0d45a6dfbf41a6d67604a6c3da80a6b9f95aa6b3d68ea699e0a7a6971700a696b787a67d49c5a668c145a6639c7aa6572f44a638dc61a616e4bfa610798ba5f12649a5ecd2b1a5df2d46a5d11986a5b70c88a5b5c75aa5a74b17a5890ca7a586cc79a56db6dba556f62fa54645efa51066fda4ed4832a4dd9dcda4d55030a4d3afe8a4d29ab8
  | 7, 31 => 0xae996afaae68b58cae322b3fae128cf2adf88a58adf40c04addfb1cdadc0bf04adbefb81adac159dada2c284ad8f2f48ad76d7fdad5ae6cdad555646ad49e388ad46c322ad3a037dad3007c6ad0898b4acf5c393acd7d384acc4bd5caca577b9ac9d4b7eac7eb12fac6cb7b4ac65e7a8ac5bd2c7ac564c50ac52b293ac523555ac49ce91ac2c6002ac2a84c5ac262f19ac131e25ac124d99abe451f8abc7603fabb50bbfabb50135aba94887aba17a17ab983b43ab8d39dcab3d6574ab392a54ab2b35feab15b541ab03f4e7aafb48bcaafa63baaae7b580aa98bc22aa95e791aa9420a4aa8bcd7faa886d96aa858678aa5056b2aa1f6845aa1d5a1caa0b4670
  | 7, 32 => 0xb3d65da2b3ae51b1b3a41396b39d0e42b38e477eb33107d2b2fada39b2df2d80b2de4f3db2a1d77eb29ae7e9b289afd8b2789a5bb2754e97b26f6bf1b25f9167b25936aeb2590934b2387ba7b2115aa0b2050e1db1e2dbb3b1d82ae6b1d6f7a8b1d44bd4b1ce3c7ab1bad7c1b17be717b163bc1fb14d5fabb134eff2b1311f94b12b8a76b10fec96b0a26912b09778cab096b845b061e6a8b05ddf64b03e1dc7b03c3f84b03607c1b028fdf2afe89d7eafddf874afc34b1eafc067caafbc9eafafa095e0af95b2a8af7d8e39af7c2f46af6debc9af607fceaf52f188af2f93d3af2f0684af2ac814af18598aaf12edf9aedc33f9aec80526aec2a81daea971b9
  | 7, 33 => 0xba1a5619b9c482a4b9b1511cb966b376b951b987b94cd0e8b9375b9fb9113bbdb9012b50b8d73c9cb8c36772b89cf869b89a4bd5b87ac837b864182bb85bce8cb84bc6d0b82e4e91b7e78a32b7b151b8b7ae08a2b7abe818b7a1f54db78e6097b787051bb777c4cfb7774a5cb7599c14b754e947b73af671b72c1aa2b71eda74b71603e4b7103733b6fda06fb6fad843b6b87180b6a0808bb686362ab678c9cab6783b91b659775cb63c00ebb63bbab2b5f57ea1b5f18713b5f12616b5e07078b5a4d64fb5a3bbd3b5a174f8b587cd94b57b861fb574d8fab56e394bb56d9259b55bb435b5582c3eb4b86120b48ea238b434effcb426320ab4098ec8b3dd09e5
  | 7, 34 => 0xc0623325c05b82abc05b6139c047c27ec03691f8c01ffd49c010bcfdbfee87bcbfb5d86fbf9f4a40bf96f89dbf8f9a32bf83f7c1bf7ad17dbf6b8354bf6134c6bf602095bf5f408abf5169aebf16cc31bef8f484bec27b49bebb03bdbea2e00ebea24833be31eb63be14056cbe0edd4dbe0af7fcbe006b84bdb05b7abdaed146bda6d551bd816734bd67066dbd4bc386bd0ec8cabd0af0f5bcf52ed7bcdc24c8bcb9d0f1bc72706dbc5c52a1bc53f60abc273facbc2492bebc21c0afbbc864ccbbc5da1cbb8dba61bb8b5491bb69eeebbb6018c9bb3418a8bb25247fbb08f23ebafd744cbade83e6bace1b3bbac6341ebaa00935ba8cc0ebba7e2584ba2a447d
  | 7, 35 => 0xc5ba0898c59d699fc59b4121c571c750c56630fac55a2346c5464492c537b917c53386e3c5321e52c53154c8c52ebadcc526a1a9c514f071c506b13dc4de0f1fc4a55fa2c4a27a40c4a1cf13c4a0b950c4a048c2c48c0ad6c47e605ac45af3f8c4552337c43be9b6c41ba014c4198dc8c4177da0c3dcfd5bc3d6a785c3d239f0c3569fdbc350dc04c34f2e97c3376a2fc31dbbbfc3171db2c2f55353c2dd9740c2c60f4ac285137dc27ac551c268d96bc24e5a2fc1ef4465c1e6d52bc1e4520dc1dcdf04c1d7e97bc19e8ce4c19d0f9bc18604b2c1816788c16f202fc16ce0f6c1609695c135f097c1322c55c0c99b53c0c41093c086fbcfc07bc497c0684832
  | 7, 36 => 0xcb761153cb7526edcb5fe99bcb3ef343cb31e78ccb214f4fcb03894ccac3a190caaacbaaca9be243ca7d4a3bca716375c9fd3651c9f7080bc9ebfcccc9e68fbfc9d6be69c9bb3a42c9b8d592c994b0ecc98c4d42c952a32ec945605bc91f10f5c8f6e72fc8e3deddc8c84686c8c66b39c8bc9a67c8677298c863d337c861f688c83e3575c825cba5c820d431c8049e2ac7d6f5bac7adb006c797526fc76de763c7657c34c763f3e1c75afee4c757012bc7560acdc75126b2c73a95c1c731dc37c6db6c58c6d68763c6ca3cd4c6b7e4fdc671ebdfc6629bd9c647bb61c63ab650c639282cc62dc337c61e73d1c607cc53c5ee990cc5ee5549c5c6048cc5c2c8f7
  | 7, 37 => 0xd0d122a8d0ced0ddd0c9ffecd0942b99d07f9071d07db22ed070411cd06336b0d0590796d058266fd0328d07d02833bad008803ecfcce651cfb91ec9cfa4cb5dcf407144cf1008b0cf007eb0cefcf6b9cee0b38fcedfc0f7ceb9b6ddce98c8f3ce860bb7ce2d735ace21b05ace143b7dcdea06cecdd53e1bcdd1fc9ccdcb1680cdb98a2acdb1a3c1cdb17b88cd9e3242cd97494dcd96c8f0cd8b460ccd88a925cd679067cd589bcfcd3d5fe9cd37f8cbcd333cd1cd2dcdf1cd2b7e07ccf611f9ccf1fc32ccd5d24dccba9fc1ccb0237dccab5ddbcc9c318dcc8a0a4acc88d239cc61c1bbcc5c9d4fcc478247cc3dd6abcc32499bcbc0b069cb82671bcb7e32e3
  | 7, 38 => 0xd5fe0f03d5d65817d5d02e6bd5c87293d5b23e5cd58f0a27d58069dad5669d3bd56132d8d523d85ed4faffb6d4f9c91cd4e71ac7d4a27a0dd495cebad4740a49d4550fcad43ee6d4d42cda16d42b8f8dd4149cced40d082cd3fd1c68d3e8f60cd3dcceafd3d6b20ed39c51fed3984e2ad382c7acd37de3dad37a674fd31ebaeed314e09fd2fc7aced2f06e18d2d081b0d2ca58bcd2bdc401d286d008d284f4fad275bea4d271b2e9d25ed2d9d240b5b8d22c0c31d202a09cd1fb5ae4d1d3190cd1b788efd1b7081dd1b12bfdd181a991d17678aed174ff90d15c95a3d153557bd14c61b5d11d97c3d10a9143d0f9b3c2d0f51a75d0e77031d0dcd58ed0d19668
  | 7, 39 => 0xdade628fdac79d07dab1d0d2daa84752da706628da600f6bda39738fda2dc1ecda282a5cda208f12da0f70dcda05f54ed9ec8cf9d9c529f5d9baf25ad97f3887d969bdaed9578854d93b7a9ed9384a3cd92f797bd8cf0c46d8ca2c7fd8c97424d8c49050d8c02ba6d8b3a6c1d8ab8c6dd8a943e7d866ca3bd855a002d83dc38bd8211faad8083958d8034276d7f2c462d7d4ee3dd7c9d0fdd7a57b10d79fc674d761f70dd756daf4d751c0d2d74b9fccd739dc77d728493ad72631afd7227789d71d3c72d70629ebd6e6c563d6e62819d6cf9d79d6cee20ad69e9c4fd69cffafd67fb7add67d2d5cd6699a20d654ba97d64c5e49d633f60ad627f433d600ba5d
  | 7, 40 => 0xdf75648adf752a01df5d562adf358e02deea97d0dee55677dedfcd84debad3e1dea25165de92ec96de83f0e0de6f68a2de6ad105de50faa1de4f43d2de096a95ddff9569ddb7598ddda7b50cdd9a92e1dd93f7e4dd8012f5dd749ccbdd6ea5dadd5ced89dd455094dd3a5e15dd1950dedd18b4c9dcc2863adc9f5b07dc9b0a45dc8abbcedc8733d7dc7605b3dc730046dc4734e7dc3ecb7bdc3e8f5edc203b73dc198727dc185a64dbef145fdbd56cfbdbbbd8b2dbb49797dba99926db8b9fa6db8828b0db640746db6325dcdb57c61adb424db0db2c0f0edb233c7bdb19e051db19108ddb126aabdb125583db0e39a9db0aab17daf1cd85daeafa2fdae8fa02
  | 7, 41 => 0xe4843b31e4802607e4687303e44e0aebe43dce63e43165f4e42b15fce411372be3ff8f57e3fe676ce3f43fd6e3e840e8e3e35d16e3d9d697e3d7df24e3d48edae3c85480e3b596d1e3b16424e36338c0e3609535e358905ce329c42fe323df01e3006fe2e2a5312be2a40986e2989782e270f368e24d3f82e2443485e2279065e1f47ebbe1ed1569e1e899f6e1e5b27fe1db59c8e1d7d1d1e1c871a9e1776341e1510ed0e13de105e123dac1e10476d7e0f8803fe0d56411e0c2e06ae08e32fbe073acfbe062fcdbe05786c3e0466f40e032c682e02ea024e0277a65e025e238e01c9ac7dfd5d471dfcecda7dfcc4edcdfc005fcdfb0ad65df9f2219df7e4a35
  | 7, 42 => 0xea4dbb54ea4cc358ea410a85ea2c7e8aea27aeb4ea267ae4ea088ad5ea010cc7e9d2a346e9bb2045e9a35f3de99e7b6be96612c8e95de944e917f60fe9000c28e8df676ee8d49d57e8bdf12de8b96856e8a85c02e8975068e8881260e84fa8d4e83a225fe835be74e83190e8e825346ae8174263e80e222fe7f9ecdfe7c77049e7bf7392e7b50888e7838ffee776ca17e776c717e73c13c8e6c04563e696a1f6e668c321e65905a8e619fd63e603d098e5eb0704e5d3c32de5cbed1fe5abbc3ae592816be58d429de575d4bfe53031e4e4d8d7a5e4d7878ce4d7559fe4d3fea7e4cb9d88e4b06ecde4adf424e4ad3b7ee4a1cf69e49b19a4e490b85ae485ba91
  | 7, 43 => 0xee667abeee5c41c7ee587d50ee4b3756ee4424d3ee42e1c5ee42a838ee10966dee0f2c2aee0badebee008a88eddb5429edc8dd90edc280a3edb1d2a7edaa811fed853575ed828e9eed7fca7aed7f06a7ed4a3ecaed3ac797ed279227ed0991efecfb6a2aecf442cdecde33eaecc76811ecb8e4d4ecb0f16ceca7257eec975f9aec953893ec8fcd15ec8630b2ec84c87cec581153ec44e646ec3446d8ec1a5c24ec1a55b1ec11b321ec0c0acfebe9a055ebcdba36ebbf6fd7eba62559eb9e5b2beb996810eb7388ebeb5b6847eb57e23beb477ce2eb31f22aeaf3ab7deae72aa7eae637b0eae39d92eae1bf4feab89a10eab25453ea86bbddea72a264ea5ac554
  | 7, 44 => 0xf38b7a51f37cf4a7f37ab0dbf3667e36f3643e79f3324ae0f31cbe89f30e905af2f3bd82f2f19ae5f2f00546f2eaf353f2c866d9f2b68f13f2af6122f2a5904bf293406af28e22a6f264f621f256d183f25253aef25056e8f22a66b7f1ee5b8bf1e5d68df1e4bf45f1cc1a80f1c6f036f1b0ee3df1a46b17f174372bf16e66fcf16413b5f14e7f90f14e6084f1344deaf0efa983f0eb88a8f0e13a7df0ca90eaf0c94cbff0befecff0b3f493f0af8180f0980234f06e3af4f05528faf02e46a4f008d9a9efeb3a30efd50bf6efb97255ef9d6152ef7bc3b0ef5f6388ef5ca711ef222639eefdf988eefaa97bee9f484bee94a760ee8ec002ee85af4bee6744aa
  | 7, 45 => 0xf87f3635f86e9ce7f85ab196f85763bff855dbd0f8534844f84907b6f83767dff82e2b9df7f195c1f7c4f1aef7bd783cf7bb1e67f7aedcd5f7ae3510f7a0f4e2f78595cbf77d9447f778a92bf77333cbf766e720f75ce064f75b0221f6fc1b32f6cd4f05f6be1b59f6a6a6fdf6819ca5f6371d7cf617cac1f5ef30d3f5ed564ff5d07cd1f5c805f0f5c63c0bf5a8419df5a78aebf5a78901f5875316f5708b31f55b6da7f55246cef523895df516e467f50b5f9ef4c76597f4b52652f4a87c20f494a606f494334ef48dc47df477ebd1f47418e3f469caf3f4628877f4586805f4306c1ff4264e6df4119e02f3ff4328f3e928d1f3b3e885f39ffe53f38c6b17
  | 7, 46 => 0xfd8d0b63fd6d0455fd5a7d4ffd41744efd3b8b21fd10e3fffd0886c5fcef2995fcd6132afcd3209dfcb73987fca1b367fc8ae343fc792c06fc6db308fc6c8787fc6a6169fc67ec09fc5978d2fc38c45cfc29c4fafc1ee47efbea10dbfbdf11d5fbdefd77fbd870cdfbb49742fbb3eaeffb9fd784fb7b65c8fb762a92fb70e3a1fb531aaefb4c1dc1fb48ea22fb44f4a7fb449628fb3c0fc5fb3a3182fb3647f0fb0291e7faa06856fa98be21fa86c0f2fa7d7652fa7ade33fa72eb9afa6d2ca9fa51a22ffa16eee0fa157eacfa0eb0fff9ff19d6f9fde3c6f9e394d8f9a492cff988a1b1f94aabf4f9399e66f91a88cbf905cab7f8b68fc1f8b10098f880d5c3
  | 7, 47 => 0xfff848eaffef333fffe836c7ffe094c3ffd52eb8ffc092f1ffa6754effa51c9eff7013abff49b02fff26c921ff15095eff0e5f39fedb5971fed01455feb0c2effe9a3438fe9888c1fe408319fe3e28e3fe3bec45fde618fefdd56a8efdd433f4fdac0e7dfd9c6aa0fd9364ac
  | 8, 0 => 0xc3965cf0bfe0a830b0609310ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d609de22d109d68ccf09cffd8209c00ece09b19a3509362f25092d7b59090539cd08f35af208f2a5d9084ce464082f42f207db97c807c4f17b07a4118e078c230207778738074f5184072f7f9a072b442106a7e25c069910f8068a022605dedabf0542e9eb053879fc04f8aa7204c063540449746d03c5ab7203b7b65303a207df039fa6b50373a7290335e21d030b9f2e02c61e3b029f3d0302211b0c0207384501dbcf08017be39a012c952501203cb5011ae94c00e490f200e34df100ddf2a300cfb35b007ff0220028e6e600274461
  | 8, 1 => 0x17beeb92179e92531758317016fa6d0e168f19c1166637bb165c071915ecdf7b15dc6f6415d5932115c9f8f41526407d14f6021314eae91714e4c6381499daaf143b447a13ed5e2f13e03d4013d5d67113b9b29913b0aa691398ef50137f559c13753dcd13741cbf136e7e0313172ba71312c72d12afea601297dbf812859ef0127e0843120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc11984aaf1134d98b10fb98ac10cf47f7100673930fd78a7a0fc3b1df0f5b4b4d0f3ad1d20f0eb80d0ebf39420e5a47ce0e0eabe20e0815b50ddbe2190dcb36fc0dc84fe20dadfa5a0d82bce40d3268a60c7be21b0c773f860c61d3620c5d09e50c51f0e9
  | 8, 2 => 0x23771c9922a83ace227957f722722fb322628db6224ab5592240676921fceae3216a7a5e213adaef211ed87820fe59dd20e76f1520d53b2f20d44a1520c162cc209f67772073dbac20413c611f6c42e51f598dcd1f521a9e1f3737ef1f233dd11f1de2f31e6e8b4f1e1f0c7f1e0615001dedaf2f1dc4a91f1d6cc1251d48f2521d29cf891cf51ab41cca14431cb620801c4f9d401c429a3b1c0e35fb1bfa5e071bcad3701baa89ce1b7a5e6c1b5837d81b23c1681b1e971e1afe2ed51aea0a4d1ac0a6871aa6076c1a8e34071a8bf4d21a8a871e1a69146e1a3c9bce1a017ca419d9378519cec22119adf713194af0fa191da05119056fde18d249fc182316f1
  | 8, 3 => 0x2eaf12402e8161812e5e87332e5ad0f42e4d59812e1d54c32de250752dc2dfc42dbc729b2da938602d9c2f0a2d8fa4172d85324f2d5db3a82c75d4d22c54b4db2c07c3d52be60a062b7606152b6edaf12b6276682b61d0852b1fd4852b1250252adb030f2a92cbe42a7f57d22a709c152a4383fa2a23fcd82a134ad929d9da5e29cf964b29c1469029bd37e2299e18fb298a64c9294fefd22946da27292cd5a028e43b1e28d33cda28c93b4a28c7ba93281f543527b71d742788a41f2770017726bb1858263c19f42629e4ba2617efd52603f20d25b09a14254a64ef25050bbd24ebbc0224c6e285248ae71724582c84242898c82406283b23d66c0123c8f7f1
  | 8, 4 => 0x3a639c793a5d6d8d3a4adc8f39def1f93958a0f339575b63394fb8b4392c4c5d38e1339038b59803386f3fd6379bce513799a41a37933a5537839df3375cae673758d8c137480a6e36c21e2336b8da2f36a4a3bc3674907336703f8936650291362d840b3621d650360b263135d682b235758c3a353ad8eb352c5bc1351f28e7351a71ab3517af4534fd8f9434fa3e9534f24128346eef693415ef49340a2dc333fa8a6f33af252d3380ffa7335439d7332bc41232f7a62632624d2e326090e2321af59831f62cad31e4c1ee31cd2cc231caa44b31bcaba631a90883316461b0316233783157935130f8a76830ef0df930be63352efa42272ee480802ecb0af8
  | 8, 5 => 0x4424224d43ef3faf4328eb0143222be9431145a443007ac442b3a25d42a966054273a13c426ce2424210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b4123d2d441063c8740fbaa5140c7e70740bb7374404f1c0b404bf199403b100f3ff68f7c3f6bf1183f5b16513f565a033f3c68383f2f8ff33ef803273eaffdf93ea9d6383e95daab3e8e344a3e70b6583dd5d1c13dd3d1193db6d5af3d79f0be3d6e44253d64d1663d5b38783d421e443ceb48163cd658e83c82caf53c5a87423c5548163c4fa8a53c1a0eb13bef7fd43b7a38d33b772aa23b7246d03b6409d33b26574a3ae77a163ad1ad2e3acd677c3ac240543ab903833a93fdb6
  | 8, 6 => 0x4f3dc68f4f23b3f54f0792e54ef8d9b44ee79c974eca5aec4ea4dd984e8b04ec4d8b8bdc4d654bd94d625a1e4d4d1ae64d1f0d0a4c976bcf4c3413564c197ce34beff0934bc1e32f4b8bd0864b7de2204b53c2cf4ad6c4c94a80849f4a3e124249f943504999d4f84982a83a4979bcf24974c04748c49ed048812873487a726248729a87485d335648262bfc47fa03ff47b97a1f47aeab8247aa8650479eb2bf475dbbe84747e7a84729fcca4719203d467d24f34674aa7a466ec9ef466ebc01465f8381462e36a1460f732745f2116545db167245d30e8d4553225e455186bb454ab35b451c491b44fac76444cc331244bce07c44a1f91244832c874464ac9d
  | 8, 7 => 0x5b03cc9f5b0107145abc8ed05ab1743c5aa50f235a718fc25a659f515a3189ca5a04d7e25998ce0d58d9d41758afec95586cdc5d5843cc14582c6ced57d4acff57897d185709eed656fefd6556f6dacc56cab36256bc14ea5627727b5624840a55eec6f455cccda355b5695755b0691a55802c59555817c95531749d551bf51d54faa4b654e7127f54e22ead54b439e854b275115497707f547a381d544945c953f2a6e153af9a6d53a138d5536d36bc53064a7252ffcd5b52f4ce4052d9dbb352c743405288adbf528778155259d3f65214412e51e8ca4851b693ab5184b1505169f3c25146eedb50a5f51e50a4bc874ff6b4164fd860234fb656414f47666b
  | 8, 8 => 0x64fe0ced64ea79b164e8453c648b31c7640b0b2163edca6b63e0daa363c0dad363794d07632cf89862fdb38362e4a82462e1516562c0d36d6256236e623d59bb61c4ca0961acaf4061aab76f619d587e615fcb7161437d3a612176f4611f4c956105d48b60e2837260de9ed760800df6606bdc576068b1075ffebdc45fe8db155faa0f485f9c88fb5f42f66a5f0aed525f0070025efc72495ee1b02f5ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df503545df314645d9313835d2be6265d220a4f5d17cb925cf92bd15cd9d4965ccd19515c99a7b05c9213c65c4f4d0e5c09abb45be9bf4c5bd7019d5b642e405b4549cd5b104e75
  | 8, 9 => 0x6e9f6f316e6019a66def1a866deb298d6ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16ce1db266ccba2d86c9dac1a6c79d2d16c7230226c6fb5386c53776b6c3fb0cc6c3b3fd86c2af9786c21c35c6c0355d96be59fe46bdfc9916bd100ab6ba28d866b6945db6aad1ab56aa615616a64da1869a020e96992b6f76990f250698745fb696c7d4d6905f1de68cac957689a8b93687be4eb687693c6686b79bd67fd978d67faecc967f6d03567c38335679d2e7c670c27f966b03c9966a83bea66a00faf668c0c92668492776673a3f36633c4bb661c891c65b7cff065ac0cb865a9e55465a3f96a65a07173658d4dec6589e6d0657e3cb1653f8376650d0185
  | 8, 10 => 0x79925e63796de2c77947844078bbf1df789c2ad678684b4e781bbe8877cb53567761408c775fe21d7703944876f5200b76ce82737665f6b47656ba3b763fb6b17610422375ae762f75a3384475835276757c98e9757993917546e97a7506df3b748f851c744b2fc67433b9e77432ac4a741e58527400684373f2d57473effae773d6544573ce2ab673c806ee739aba4d736600f4734612e3733f0d8f72f0848b72973ea3723112c2722f1a60722baf25716e180b712eded37124643071219ea570c409cc709f29e0709007b3706ee542703826c06ffb47d66ffad12e6ff842d26fe72bac6fe334a96fdeeb236f08a1796efb5b9c6ee24f846ecdba586ecbe70b
  | 8, 11 => 0x83cb0ce1838f11738379858d8338b34d8335bccb82bdd06b82912c538245fc6c81a96b4a81825f16817a4a498166b812816091638147473580f8674380bf2f2980761e008065600a805cdfa18059a252800163fe7fe33ba27fd0a08c7fc58d287f4e6f717f3218677f07cb617eb1fcf27e66cd0b7e439ce07e3282a17e29b6107e29734e7e1a41d17df89e587ddf8e827dbe67387cd1c3137cc8d37b7c9d6db97c5139427c35fc257c29ac4f7bf5a68f7be7163e7be224367be06ce07ba151157b9511f57b71e4607b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a915ed17a7d51517a73dcc57a72d5957a4a86af79eed83c79eac4a479d6d6de
  | 8, 12 => 0x8cf5db518cbc55858cbb457b8ca08ee28c564a1f8bfe1f158bf9ac1f8bf8ef468bd5dd3d8b44b64e8b313f378af699a08af104c38ad3e6d98abc432d8a80765f8a5c00318a59084f8a31c0758a206f618a1e349e89e55ab8896c6154891d8b73890870db88f3d1a288d9bf0888895147887fc3178836d17687eccaff87d44ae6878f7c00873e4523873abcfc873a781286dc950e86ca8c4986b12f5d86b0ee8f869920c38679d8ee867886b0866a8faf863e8dca85e9baae85ac8cf985a5fba685618e778552cf178538221a8529b7e685096e7584c7ef0684a4eb09848e733984833e2e84800e6c847d64f5847427a6846c584a84554d6184515c62842e0a23
  | 8, 13 => 0x99563c299953801d98dd79eb98a02c33988a940b9856c76d980b9786973ed5bb971d1063971b78fa971576b396f806e596d0746a96bfd52d969dce76961097e39609484e95f6170295beaa369575775e95543da99510fdda9462b9ff943c37c09430861d9422854893ef512a93808039936e5d7d92e0a5cc92b76c1d926d21cf925f47ca92586433924c0e4492271bc392251e769222e770920cf37f916cbbed913ca0a890f3b9b090bff9e990bdf75290bb5efa904481bd9016997d8fd5b8278fac9e2b8f7e85b78f0d1f5a8ebcff4e8e6174548e51afca8e446f9c8e2a5d028d9263128d8d8c8c8d7d2b808d7050208d6196138d4cfa1f8d217f1f8cf9d90f
  | 8, 14 => 0xa4c18116a4bc5e18a46f7ccda443ceb6a4219285a3d3bf86a3bc95ada3a5a005a34e479da31aba40a2dc573ea2856c09a22ad984a1f93924a1b7ccb9a1798e48a1227608a11191f4a0cdf1f5a0996627a0580e3aa02f27bea01ea3699fe86e8d9fdffdca9f9d36f59f7083209f665d639ed6f20d9eb0b8559e937c8b9e7fde839e6b37349e57715f9e3da5289e2ebeaa9ddc40279db428559d99e6009d7dd3be9d74f3089d5b548d9d4346a79cc887c49c975c789c702a6a9c5450049b53d3019b2729919af4a6149ac5a49b9abbdf9e9a74c3bf9a6fb1559a6434249a24df759a1ae87b99f3538199eba47299e605dd99d191d899a889eb9980045f99601a5b
  | 8, 15 => 0xaedf1bd4aec60e88aec42586ae42d19aae13f666ae0204a9adeac070adb40031ada8e087ada2c284ad8f2f48ad5b52d7ad3efc7bad2b887facf5c393acd7d384acd12ef0ac905a35ac857047ac0707d9ac040c56ac03c689abb3b26eaba938e9aba72f48ab8d39dcab8343f3ab623f55ab5143c1ab31a285ab24231eaae6729eaaab0016aa913bfaaa8f5ebaaa83b7faaa57ed2ba9dcb0daa9aa8a22a9167427a8b166afa87d0737a854886da850758ba8249728a7d6ccb2a7b45779a7a52599a7a34756a787170ba7451c10a7325707a707e295a6ca2c42a6c36e48a69ea38aa641cd3da6132c8fa5e1048ba5b90342a5979a20a595d4a4a54897d8a4c3c76a
  | 8, 16 => 0xbaf6b536bac7e909ba84f501ba7e2584ba6412eaba5dd02cba193071ba0fad65ba0d321fb9b6b765b9a9397fb9797ea2b94a71c2b91eec95b917cd8fb91526ddb8c5c946b8a6039ab89cf869b873dd03b7f3667ab787051bb777c4cfb7304f88b6e81122b6d8d75bb6c6f64cb6b9fdb8b6b87180b6ad522db68da774b6074455b5f3d32ab574d8fab54ee1f2b5416367b5295263b4bc9425b428e0a8b3a73663b398956eb38e477eb38388a0b36f1e86b359fd8cb3491b5db3294770b31cb028b2f97e81b2eae545b2b08fa7b288bb04b2840b19b2716118b270e6dfb1c7f7b8b1c03c6db1b9b89cb1835a13b12b8a76b0ba412eafe6373aafb0ccd5af18598a
  | 8, 17 => 0xc6ff1725c6ac745fc6961c3bc665ab70c647bb61c5d12534c5b466f5c5abd254c57e8c6bc56e85b2c520b378c4fea445c4c3a943c4724e40c401c7bcc3de79fcc3c94e1ec397ce49c3951c46c35c2706c31a71ffc2f82f95c2838668c25b793ec24a4dcbc2054b3fc1e4520dc1c961a3c1c7c6d9c1a17268c13ca045c1162fb5c0b1d38bc05ae385c01f313fc010bcfdbffa6377bf604b5fbf203be4bf043721beaa9bedbea0b357be91cc00be9151c1be46a967be447e4cbe3cff8dbe33af47be137c31bdadf2e6bd29a123bceb6dddbca76cc7bc61b383bc493651bc1bf5eebbec2fc5bbe65413bb8c1028bb73ec4ebb3c7291bb25247fbafd744cbafd5248
  | 8, 18 => 0xd3360f72d3261dd9d305d437d303e22ad2f20251d2ef6187d2ef3c3dd2e7ae7fd292fa8ed271b2e9d220727dd1bae1c4d170931fd134612bd0cad57cd0a58c92d0a04b2cd08ef8b3cfe6e6c3cfa4cb5dcf7e006acf539ec1cf3c511ccf2bfc21cee4c0d7cee0b38fce88a557ce21b05ace077de0cdfdc547cde7a1accd75390ecd3d5fe9cd12eb77ccf7257bccf611f9ccaea0ebcc498e70cbf52518cbc2a3a1cb9ed109cb9127c3cb56f0a8cb4cccc0cb0bf4d2cb078035caff024acaea6e3dcacc134fcaada87dcaa8a944ca6f605dca247a61c9ebfcccc9c2ec3ac9a9074bc95ae30ec93813c2c88e04d1c8056c20c78ef939c74fc98cc749d4ecc712a95c
  | 8, 19 => 0xdeea97d0ded08536dec9a6b6de2301cddde64920ddcd7784ddcd5c28dd836026dd2e048add2676c2dcdb46dbdcae7700dc730046dbe4cf51dbcd82d2dba8f6f6db9cc1d4db2bf2bcdb22e5a3db1f1e4fdb1011a3dac79d07da67937eda3e4308da3bba91d9ce1a0cd980a4dad92f797bd909a4cbd8bf007fd8a178c2d8a058a1d886ad6cd7a55292d76b586dd7575791d744e4e4d7202886d70629ebd6d9413cd64c5e49d5d65817d5a17579d5785759d56e1b5dd56ac50dd56a2110d5615f69d54d50f2d544fd3ed4faffb6d4f48d21d4e71ac7d4a43cbbd4950c5cd46d5c29d45b9bcfd4555e61d4289873d4029aa7d3dcceafd3c2bc15d3770f2dd35e22d2
  | 8, 20 => 0xe98d012ee98519f3e955a311e917f60fe90c618ae8975068e8509b6ce815afe5e7b46f4be7ab06f8e7a23e5ee7919837e7629ee4e7484ecae6ede709e6dd75bfe6c9add1e6c5ad87e6b6c017e6666fb2e646e807e60659a2e5ca1755e5b9d19ce5b3348ae548998ee5439b84e4fa4eb6e4f1973be4ee52bee4c69a9de48b24f7e4491768e42de242e3e7eb29e3db6be9e39c45fae3609535e3006fe2e2b31bb3e2699555e24d3f82e1daa23be1b418c1e18cd7c5e145aa89e11b01c6e079795be052c65fe04b7191e02ff8c6e0183b01dffc3c88dff6d8e6dfdddd12dfdc66f4dfdbee33df995cf2df7e4a35df752a01df632782df333469df3041e7def13f23
  | 8, 21 => 0xf50052a3f4ea3e47f4e5aef1f4d53b27f4a87c20f49d0e79f4586805f43ab31cf412b20ef3f7ad9df3b5d1abf39a63bcf2d80fa1f2d2750bf2cdd8a2f2becd6af29d48ebf28e22a6f284aa95f27bd459f2721ab8f2301733f1b3c92ff1714c2bf16dda4df1585dc2f1551f9cf110d2ecf0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbff09436cef08bbb4af07ed1b1f06e3af4f023cf4befced22eef8f5aa1ef602a22ef56e089ef463ff4ee9ef714ee48f08aee43f5cfee40ed3bed529dd5ed4cb68cecdca221ec628b55ec49cb77ec353e28ec02065cebd29a6debbf6fd7eb9a0147eb6e52dfea6b2033ea5ac554ea52f08fe9c11186e9b49d18e9b0e5b2
  | 8, 22 => 0xffa59132ff42f187ff1600c5ff11ddb5fea82cddfe9888c1fe27bbcafe2600bafe1aa226fe02d276fde618fefdcbb131fdae81a5fd833675fcfd74c7fcd07d12fc959272fc6c8787fc481500fbdf11d5fbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb6d6566fb443382faea3f8cfa7d7652fa4cc15dfa3b72c5fa15893bf9305a69f891dd94f886cad6f83767dff8213c27f81e769cf7e6f7f4f7cc7253f7c4f1aef7965a78f7705476f6ba45b7f6b1a46cf65a6128f617cac1f5fca222f5e2e823f5d284e5f5a78aebf589f083f52ca743
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7e0183b01dec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd8cbb457b85e9baae7be7163e7b9511f56c79d2d16aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a00000a0a0a0a0a0a00000ff00ff00ff00ff00ff00ff00ff00ff00ffa00000ffa00000a0a00000a0a00000ffffffffffffffff00000000000000000000000000000000ffffffffffffffffff000000ff000000ff000000ff000000fcfcfcfc00000000fcfcfcfc00000000a0a00000a0a00000a0a00000a0a00000
  | 0, 1 => 0xffff0000ffff00000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0fffcfcfc00000000fffcfcfc000000005f5fffff5f5fffff5f5fffff5f5fffffffffffff00000000ffffffff00000000fcfcfcfcfcfcfcfc000000000000000000ffffff00ffffff00ffffff00fffffffffffcfcffff00000000000000000000
  | 0, 2 => 0xfcfcfcfc00000000f0f0f0f000000000fcfc000000000000fcfc000000000000ffa00000ffa00000ff000000ff000000ffff0000ffff0000fcfc000000000000fcfcfcfc000000000000000000000000ffffffffffff00000000000000000000fffcfcfcfffcfcfc0000000000000000fcfcfcfc00000000fcfc000000000000
  | 0, 3 => 0xffff0000ffff0000ffff0000ffff0000a0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffa00000ffa00000ffa00000ffa00000a000a000a000a000a000a000a000a000a0a0a000a0a0a000a0a0a000a0a0a00003030303ffffffff03030303ffffffffff00a000ff00a000ff00a000ff00a000ff00fc00ff000000ff00fc00ff000000
  | 0, 4 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa03030303ffffffff0f0f0f0ffffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0f0f0f0f000000000f0f0f0f000000000aaaa0000aaaa0000aaaa0000aaaa00000000ffff0000ffff0000ffff0000ffff00ff000000ff000000ff000000ff0000
  | 0, 5 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00ffaa0000ffaa0000ffaa0000ffaa0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aa00aa00aa00aa00aa00aa00aa00aa00ffff0000ffff0000f0f00000f0f00000fcfcfcfcf0f0f0f000000000000000005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffcfcccccf0f00000fcfcccccf0f00000
  | 0, 6 => 0xececececa0a0a0a0a0a0a0a0a0a0a0a0ff00aa00ff00aa00ff00aa00ff00aa00f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0ff00ffffff00ffffff00ffffff00ffffffffffffa0a0a0a0a0a0a0a0a0a0a0a0f0f00000f0f00000f0f00000f0f00000ff00ff00ff00ff00fc00fc000000000000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 7 => 0xffffffff00000000ffffffffcccccccccccccccccccccccccccccccca0a0ffffa0a0ffffa0a0ffffa0a0ffffffff0000ffff0000ffff000000000000fcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0ffffffff0000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffcfcfffffcfc0000000000000000
  | 0, 8 => 0x5555ffff5555ffff5555ffff5555fffffffcfffcff00ff00fffcfffcff00ff00fc00fc0000000000fc00fc0000000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8fcfcfcfc00000000fc00fc00000000000f0fffff0f0fffff0f0fffff0f0fffffa0a0a0a0a0a0a0a0a0a0a0a000000000ffff0000ffff0000a0a00000a0a00000
  | 0, 9 => 0xfcfcfcfc00000000fcf0fcf000000000fcfcfcfca0a0a0a0fcfcfcfca0a0a0a0a0a0a0a000000000a0a0a0a000000000fcfcfcfcccccccccfcfcfcfcccccccccf0f0f0f0a0a00000a0a00000a0a00000f0f0f000f0f0f000f0f0f000f0f0f00003030303030303030303030303030303fcfcfcfc00000000fcfcf0f000000000
  | 0, 10 => 0xfffffcfcffff0000ffff0000ffff0000ff00ff00ff00ff00f000f000f000f000fcfcfcfc00000000ffffffff00000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa055555555555555555555555555555555ff00ff00ff00ff00ff000000ff000000a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0fcfcfcfca0a0a0a0a0a0a0a0a0a0a0a0
  | 0, 11 => 0xffff0000ffff0000fcfc0000fcfc0000fffffffffffffffffcfcfcfc00000000fcfcfcfc00000000a0a0a0a000000000fcfcfcfc00000000fcfccccc00000000fffffcfcffff0000fffffcfcffff0000f0f0f0f0f0f00000f0f0f0f0f0f00000fcfcfcfc00000000a8a8a8a800000000ff00f000ff00f000ff00f000ff00f000
  | 0, 12 => 0xaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0ffff0000ffff0000ff000000ff000000ff00ff00ff000000ff00ff00ff000000ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000fffc0000fffc0000fffc0000fffc0000fcfcfcfcfcfcfcfcccccccccccccccccfcfcfcfc00000000ecececec00000000
  | 0, 13 => 0xffffff00ffffff00ffffff00ffffff00fcfc0000fcfc0000fcfc0000fcfc0000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0fcfcfcfcfcfc0000fcfcfcfcfcfc0000fc00fc00fc00fc00fc00fc00fc00fc00fffcfffcfffcfffc0000000000000000fff00000fff00000fff00000fff00000ffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0
  | 0, 14 => 0xfffcfffcff00ff00ff00ff00ff00ff00ffffffff00000000ffff000000000000fcfcfcfc00000000fcccfccc00000000ff00ff00ff00ff00fc00fc00fc00fc00a8a8a8a8a0a0a0a0a0a0a0a0a0a0a0a0f000f000f000f000f000f000f000f000ffa0ffa0ffa0ffa0ff00ff00ff00ff00ff00cc00ff00cc00ff00cc00ff00cc00
  | 0, 15 => 0xfcfcfcfcfcfcfcfcfc00fc00fc00fc00a0a0a0a0a0a0a0a0a0a00000a0a00000fff0fff0fff0fff00000000000000000ffffa0a0ffffa0a0ffffa0a0ffffa0a0fff00000fff00000f0f00000f0f00000ff00fc00ff00fc00ff00fc00ff00fc00ff00ff00ff00ff00a000a000a000a000fcfcfcfc00000000f8f8f8f800000000
  | 1, 0 => 0xff00ff00ff00ff00aa00aa00aa00aa00a0a0a0a0a0a0a0a0a000a000a000a000fcfcfcfcfcfcfcfcfcfc0000fcfc0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000ff00ff00ff00ff00ff00ff0000000000ff000000ff000000ff00000000000000aaaa0000aaaa0000aaaa000000000000ffccccccff000000ff000000ff000000
  | 1, 1 => 0xffaa0000ffaa0000aaaa0000aaaa0000ffff000000000000ffff000000000000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffffffffffa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000ffffffffffff0000ffffffffffff0000fcfcfcfcfcfcccccfcfcfcfcfcfcccccaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0
  | 1, 2 => 0xfffcfcfcfffcfcfcfffcfcfcfffcfcfc5f5f00005f5f00005f5f00005f5f0000f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffff0000ffff0000aaaa0000aaaa0000a8a80000a8a80000a8a80000a8a80000aaaaa8a8aaaa0000aaaaa8a8aaaa0000cccccccc00000000cccccccc00000000
  | 1, 3 => 0xf0f0f0f0f0f00000f0f0f0f000000000cccccccccccccccccccccccc00000000ffffffff00000000f0f0f0f000000000cc33cc33cc33cc33cc33cc33cc33cc33ffaaff00ffaaff00aaaa0000aaaa000000000000ffffffffffffffffffffffffa0a08080a0a08080a0a08080a0a08080ffffffffffffffffffff0000ffff0000
  | 1, 4 => 0x33333333333333333333333333333333ffccccccffccccccff000000ff000000ffffffffa0a0a0a0ffffffffa0a0a0a0aaaaaaaaaaaa0000aaaa0000aaaa000000333333003333330033333300333333ffccccccffccccccffccccccffcccccccc000000cc000000cc000000cc00000000000000fcfcfcfc00000000fcfcfcfc
  | 1, 5 => 0xa8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0ffffffffaaaa0000ffffffffaaaa0000aaaa000000000000aaaa000000000000cccccccc00000000cccc000000000000fcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0f0f0f0f0f0f0f0f0000000000000000000000000ffffffff0000fffffffffffffffffcfcfffffcfcfffffcfcfffffcfc
  | 1, 6 => 0xff00ff00ff00ff00ff00ff00ff00ff0ffffffffaaaa0000aaaa0000aaaa0000f0f0f0f0f0f0f0f0f0f0f0f000000000aaaaaa00aaaa0000aaaaaa00aaaa0000fffffffff0f0f0f0fffffffff0f0f0f0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffffff00000000ff00ff00000000000f0f0f0f5f5f5f5f5f5f5f5f5f5f5f5f
  | 1, 7 => 0xcccccccc000000000000000000000000f0f0f0f0a0a00000f0f0f0f0a0a00000ff00ff0000ff00ffff00ff0000ff00fffefefefe00000000fefefefe000000003333333333333333ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000ff000000ff000000aa000000aa000000f0f0fffff0f0fffff0f0fffff0f0ffff
  | 1, 8 => 0xcccccccccccccccc0000000000000000aaaa8888aaaa8888aaaa8888aaaa8888fffffcfc00000000fffffcfc00000000ff00cc00ff000000ff00cc00ff000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffffff03030303ffffffff03030303f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffffffff000000000000000000
  | 1, 9 => 0x54545454545454545454545454545454ff00ff0000000000ff00ff0000000000ecececec00000000ecececec00000000fcfcfcfc00000000cccccccc00000000cccccccccccc0000cccccccccccc0000fcfcccccfcfcccccfcfcccccfcfcccccccccccccccccccccc0c0c0c0c0c0c0c0fffff0f0fffff0f00000000000000000
  | 1, 10 => 0x33333333333333330000000000000000fcfcfcfcfcfcfcfcf8f8f8f8f8f8f8f833333333ffffffff33333333ffffffffffaaffaaffaaffaaffaaffaaffaaffaafcfcfcfcecececececececececececec55aa55aa55aa55aa55aa55aa55aa55aafcfcfcfcf0f0f0f0cccccccc00000000aaaaaa00aaaaaa00aa00aa00aa00aa00
  | 1, 11 => 0xfffffffffffffffff0f0f0f0f0f0f0f0aaa00000aaa00000aaa00000aaa00000ababababababababababababababababa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5fffcfffcfffcfffcfffcfffcfffcfffc030303030f0f0f0f030303030f0f0f0f50505050505050505050505050505050ffffffff00000000aaaa000000000000
  | 1, 12 => 0xfcfcfcfcfcfcfcfcfcfcfcfcccccccccf0f0f0f0f0f0f0f0f0f00000f0f00000aaaaaaaaaaaaaaaa0000000000000000cccccccccccc00000000000000000000fff0fff0fff0fff0fff0fff0fff0fff00303030303030303ffffffffffffffffaa55aa55aa55aa55aa55aa55aa55aa55ccccccccccccccccffffffffffffffff
  | 1, 13 => 0xaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a80f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0fcfcfcfcfcfcfcfca0a0a0a0a0a0a0a0ffff0000ffff00000000ffff0000ffffffff0000ffff0000aaaa000000000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0f000f000f000f000ecececececececececececececececec
  | 1, 14 => 0xffffffffffffffffffffffff00000000fcfcfcfcfcf0fcf0fcfcfcfcfcf0fcf00055ffff0055ffff5555ffff5555ffffaaaa0000aaaa0000aaaaaaaaaaaaaaaa57575757575757575757575757575757ff000000ff000000ff00ff00ff00ff00ffffffffffffffffaaaa0000aaaa0000aaaa0000aaaa00000000000000000000
  | 1, 15 => 0xaaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8ff000000ff000000f0000000f0000000fcfcfcfccccccccccccccccccccccccc0f0f0f0fffffffff0f0f0f0ffffffffffcfcfcfcfcfcfcfcfcfcccccfcfcccccfcfcfcfca8a8a8a8a8a8a8a8a8a8a8a8aaaa0000aaaa0000a0a00000a0a00000aaaaaaaaaaaaaaaaa8a8a8a800000000
  | 2, 0 => 0xffff0000ffaa0000aaaa0000aaaa0000afaf0000afaf0000afaf0000afaf0000ffffffffccccccccffffffffccccccccafafafafafafafafafafafafafafafaff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0aaaaa000aaaaa000aaaaa000aaaaa00055550000555500005555000055550000555555555555ffff555555555555ffff
  | 2, 1 => 0xffffffffffffffffcccccccccccccccc000000000000ffffffffffffffffffffffcccccc00000000ffcccccc000000000f0f0f0f0f0fffff0f0f0f0f0f0fffffffffffff00000000aaaaaaaa0000000000ff00ff00ff00ffff00ff00ff00ff0000cccccc00cccccc00cccccc00ccccccf0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 2, 2 => 0xffaaffaaffaaffaa00000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffff0000ffff0000ff00000000000000fcfcfcfcf8f8f8f8fcfcfcfcf8f8f8f8ffffffffffffffffaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0f0f0f0f0f0f0f000f0f0f0f0f0f0f000fcfcfcfcfcfcfcfcffffffffffffffff
  | 2, 3 => 0xfcfcfcfcfcfcfcfcfcfcfcfc00000000fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffff00ff00ffffffffff00ff00aaaaaaaaa0a00000aaaaaaaaa0a00000fcfcfcfca8a8a8a8fcfcfcfca8a8a8a8aaaaaaaa00000000aaaaaaaa00000000cc00cc00cc00cc00cc00cc00cc00cc00ececccccececccccececccccececcccc
  | 2, 4 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaaff00aa00ff00aa00ff000000ff00000000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3
  | 2, 5 => 0xffccffccffccffccffccffccffccffccffffffffff000000ffffffffff000000ff00000000000000ff00000000000000ff008800ff008800ff008800ff008800ececececa0a0a0a0ececececa0a0a0a0aaaaaaaa55555555aaaaaaaa55555555ffffffffaaaaaaaaffffffffaaaaaaaafffffffff0f00000fffffffff0f00000
  | 2, 6 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0cccccccc88888888cccccccc8888888803030303000000000303030300000000cccccccc88880000cccccccc88880000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaeeeecccceeeecccceeeecccceeeecccc888800008888000088880000888800005c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c
  | 2, 7 => 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0aaaa8888aaaa0000aaaa8888aaaa00000000ffffffff00000000ffffffff0000fffff0f0fffff0f0fffff0f0fffff0f0fefefefefefefefefefefefefefefefea3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3cccccccccccccccccc00cc00cc00cc00a8a8a8a800000000a8a8a8a800000000
  | 2, 8 => 0xfcfcfcfcfffffffffcfcfcfcfffffffffafafafafafafafafafafafafafafafacccccccccc000000cccccccccc000000fefefefeaaaaaaaafefefefeaaaaaaaaffffffffffffffffff000000ff000000ff000000ff0000000000000000000000cccc3333cccc3333cccc3333cccc33330f0f00000f0f00000f0f00000f0f0000
  | 2, 9 => 0xfffcfffc00000000fffcfffc00000000aaaa0000aaaa0000aa000000aa000000ccccccccffffffffccccccccffffffffcccccccccccccccc8888888888888888cccccccccccccccccccc0000cccc0000aaa0aa00aaa0aa00aaa0aa00aaa0aa00fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0
  | 2, 10 => 0xffff00000000ffffffff00000000ffff5050f0f05050f0f05050f0f05050f0f0aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaaaaaaaaaaaaaa5555555555555555aa000000aa000000aa000000aa000000ffff0000ffff0000f0f0000000000000afaf0f0fafaf0f0fafaf0f0fafaf0f0facacacacacacacacacacacacacacacac
  | 2, 11 => 0xaaaa8800aaaa8800aaaa8800aaaa8800aaaaffffaaaaffffaaaaffffaaaaffffff00f000ff000000ff00f000ff000000ffff0000aaaa0000aaaa0000aaaa0000ffccccccccccccccffccccccccccccccffffffffff000000ffffffff00000000f0f00f0ff0f00f0ff0f00f0ff0f00f0f55ff55ff55ff55ff55ff55ff55ff55ff
  | 2, 12 => 0xffccccccffcccccc0000000000000000ffffffffffff0000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaa5555aaaa5555aaaa5555aaaa5555aaaaaaaaaaaaaaaa0000aaaaaaaa00000000f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffccccccffcccccccccccccccccccccc00ff55ff00ff55ff00ff55ff00ff55ff
  | 2, 13 => 0xfcfcfcfcccccccccf0f0f0f000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffff00000000fcfcfcfc00000000f0f0f0f0f0f00000f0f00000f0f00000fcfcfcfcfcfcfcfcfcccfcccfcccfcccfcfcfcfcfc00fc00fcfcfcfcfc00fc00fffffffffffffffffcfcfcfcfcfcfcfcffaa0000ffaa0000ff000000ff000000
  | 2, 14 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e080808080808080808080808080808080cccccccccccccccc3333333333333333a8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0ffffffff00000000f0f000000000000003030303030303030000000000000000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3f0f0f0f0f0f0f0f0a0a00000a0a00000
  | 2, 15 => 0xfcccfcccfcccfcccfcccfcccfcccfcccff00aa00ff00aa00aa00aa00aa00aa00ffffaaaaffffaaaaffffaaaaffffaaaaff00ff00ff00ff0000ff00ff00ff00fff0f0f0f0f0f0f0f0f0000000f00000000000ffff0000ffffffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f05a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
  | 3, 0 => 0xaaaaaa00aaaaaa00aaaa0000aaaa0000ffccccccff000000ffccccccff000000cccccccccc00cc00cccccccccc00cc00999999999999999999999999999999990000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffff03030303333333330303030333333333ffffffff00000000ff00000000000000
  | 3, 1 => 0xcccc0000cccc0000cccc0000cccc000000ffff0000ffff0000ffff0000ffff00aaaaaaaaaaaaaaaaaa00aa00aa00aa00cccccccc888888888888888888888888ff333333ff333333ff333333ff333333ccccccccc0c0c0c0ccccccccc0c0c0c0fcfcfcfcececececfcfcfcfcececececcccccccc33333333cccccccc33333333
  | 3, 2 => 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fcccccccc80808080cccccccc80808080aaaaa0a0aaaa0000aaaaa0a0aaaa0000aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8cccccccccccccccc8888000088880000fcfcfcfcfcccfcccfcfcfcfcfcccfcccf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
  | 3, 3 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0afcfcfcfcfcfcf0f0fcfcfcfcfcfcf0f0cccccccccccccccccc000000cc000000ffffffffaaaaaaaa0000000000000000aaaaaaaaaaaaaaaaaaaa0000aaaa00003333333300000000333333330000000088888888888888888888888888888888fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8
  | 3, 4 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a80055ffff0055ffff0055ffff0055ffffffffffff0000000000000000ffffffffff00aa00ff000000ff00aa00ff00000003030303030303030f0f0f0f0f0f0f0feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeef0000000f0000000f0000000f0000000
  | 3, 5 => 0xaaaa0000a0a00000aaaa0000a0a0000000ff00ffff00ff0000ff00ffff00ff00eecccccceecccccceecccccceeccccccff0000ffff0000ffff0000ffff0000ff5555555555555555aaaaaaaaaaaaaaaa0f0ff0f00f0ff0f00f0ff0f00f0ff0f0555555ff555555ff555555ff555555fffcfcfcfcfcfcfcfcecececececececec
  | 3, 6 => 0xf0f0f0f0f0a0f0a0a0a0a0a0a0a0a0a0ffffffff00000000a0a0a0a000000000fffffffffcfcfcfcfffffffffcfcfcfcfefefefeaaaaaaaaaaaaaaaaaaaaaaaa0000ffff0000ffffffff0000ffff0000fcfcfcfccccccccc0000000000000000fcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 3, 7 => 0xaaaaaaaaaaaa8888aaaaaaaaaaaa8888fffff0f0ffff0000ffff0000ffff0000aaaa5555aaaa5555aaaa5555aaaa5555ffffccccffffccccffffccccffffccccfcccccccfcccccccfcccccccfcccccccfafafafa00000000fafafafa0000000003030303030303033333333333333333030303030f0f0f0f0f0f0f0f0f0f0f0f
  | 3, 8 => 0xafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaaaaaaaaaaaa8888aaaa88880f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f13131313131313131313131313131313ffffcc00ffffcc00ffffcc00ffffcc000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affff00ffffff00ffffff00ffffff00ffffff0000ffff0000ffff5555ffff5555
  | 3, 9 => 0xaaaaaaaaafafafafaaaaaaaaafafafafffff0000ffff0000ffffffffffffffffffffffff00000000ffffffff0000ffffdddddddddddddddddddddddddddddddd44444444444444444444444444444444ffff0f0fffff0f0fffff0f0fffff0f0f33333333333333332222222222222222ececececececececa0a0a0a0a0a0a0a0
  | 3, 10 => 0xfcfcccccfcfccccc0000000000000000fff00000fff00000ff000000ff000000ccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000fffff0f0ffff0000fffff0f0ffff0000ffffffffaaaaaaaaffffffff00000000fcfcccccfcfccccccccccccccccccccc
  | 3, 11 => 0xffccfcccffccfcccffccfcccffccfcccfcfcececfcfcececfcfcececfcfcececfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0cc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c55505550555055505550555055505550ccccccccffffccccccccccccffffccccff00ff00ff000000ff000000ff000000ccccccccccccccccccccccccffffffff
  | 3, 12 => 0xffaaffaaffaaffaaff00ff00ff00ff0000000000aaaaaaaaaaaaaaaaaaaaaaaaffaaff00ffaaff00ffaaff00ffaaff00f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffffffffffffffff000000000000ffffff00cc00ff00cc00ff000000ff000000cccccccceeeeeeeecccccccceeeeeeee0f0f0f0f0f0f0f0fffffffffffffffff
  | 3, 13 => 0xccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f000ff00ff00ff00ff00aa00aa00aa00aa
  | 3, 14 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcff0f0f0f0f0f0f0f0f0f0f0f0f0f00000ececececccccccccececececccccccccffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0fffff0000f0f00000ffff0000f0f00000ffffffffffff0000ffff0000ffff0000ff00ffffff00ffffff00ff00ff00ff00
  | 3, 15 => 0xff00ff00ff00ff00ff00cc00ff00cc00aa00aa00aaaaaaaaaa00aa00aaaaaaaaffffffff00000000ffffff0000000000ccfcccfcccfcccfcccfcccfcccfcccfccccccccc0c0c0c0ccccccccc0c0c0c0c00ff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f00000000000000000ffffffff00000000ffffffff55555555
  | 4, 0 => 0x3330333033303330333033303330333fffff0f0fffff0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f0555555555555555555ff55ff55ff55ffcccccccc00000000cc00cc0000000000ccccccccffffffff00000000fffffffffffffffffffffffff0f00000f0f00000f0f0f0f0f0f0f0f0a000a000a000a000
  | 4, 1 => 0x55554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f005050505050505050505050505050505fff0fff000000000fff0fff00000000000ff00ff00ff00ff55ff55ff55ff55ffafafaaaaafafaaaaafafaaaaafafaaaaf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0
  | 4, 2 => 0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4cffff0000ffff0000fff00000fff00000ccccccccddddddddccccccccddddddddffffffff0f0f0f0fffffffff0f0f0f0ff4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aa0000000000
  | 4, 3 => 0xaaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a000ff00ff00ffffff00ff00ff00ffffffcccccccccccccccc444444444444444433333333ffffffff0000000000000000ffff5555ffff5555ffff5555ffff55550f0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaa
  | 4, 4 => 0xaaaaaaaa00aa00aaaaaaaaaa00aa00aa33333333333333333030303030303030ccccccccffccffccccccccccffccffccff00ffccff00ffccff00ffccff00ffcccccccccccccccccceeeeeeeeeeeeeeeef0f0f0f0f0f0f0f0f000f000000000001111111111111111111111111111111155555555505050505555555550505050
  | 4, 5 => 0x55550000555500005555000055550000ffff0000ffff0000000000000000cccccccccccccccc8080808080808080ffffaaaaffff0000ffffaaaaffff0000ffffffffffffffffaa00aa00aa00aa00ccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ffcccccccc00000000ffffffff00000000
  | 4, 6 => 0xf3f3f3f300000000f3f3f3f300000000fffff0f0fffff0f0ffff0000ffff0000aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0f0f00000f0f00000000000000000000055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaacccc0c0ccccc0c0ccccc0c0ccccc0c0cfff0ff00fff0ff00fff0ff00fff0ff00
  | 4, 7 => 0xa8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a000000000ffffffff55555555ffffffffccccccccccccccccccccffffccccffffffaaaaaaffaaaaaaffaaaaaaffaaaaaa00550055005500555555555555555555aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0ccccccccccccccccfcfcfcfcfcfcfcfc0000ffaa0000ffaa0000ffaa0000ffaa
  | 4, 8 => 0xffffffff0000ffffffffffff0000ffffffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f00000f0f0f0f0f0f0000ecececececececec000000000000000000ff00f000ff00f000ff00f000ff00f0ff00fa00ff00fa00ff00fa00ff00fa00
  | 4, 9 => 0xff00ff00ff00ff0fff0fff0fff0fffaaaaaaaaaaaaaaaaaaffaaffaaffaaffffffffffffffffff555555555555555555555555555555550000000000000000ff000000ff00ff00ff000000ff00ff00ffffaaaaffffaaaaffff0000ffff0000ffffffff00000000f000f00000000000fffff0f000000000fffff0f000000000
  | 4, 10 => 0xececececececececccccccccccccccccffffaa00ffffaa00ffffaa00ffffaa00ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000fffffffff0f0f0f00000000000000000aaaaaa88aaaaaa88aaaaaa88aaaaaa88cccccccc00000000ffffffffffffffffccccccccccccccccffccffccffccffcc
  | 4, 11 => 0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaff000000ffff0000ff000000ffff00000000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccff00000000000000005555555555555555ffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000
  | 4, 12 => 0xfcfcfcccfcfcfcccfcfcfcccfcfcfcccff00ff00ff00ff00f000f00000000000ff00ff00ff00ff00ff55ff55ff55ff55ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f0000000333300003333000033330000333300000000555555555555555555555555fcfcccccfcfcccccf0f00000f0f00000
  | 4, 13 => 0xfffcccccfffcccccfffcccccfffcccccffee0000ffee0000ffee0000ffee0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0aaaa00aaaaaa00aaaaaa00aaaaaa00aaffff8888ffff8888ffff8888ffff8888a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaffff0000ffff0000cccc0000cccc0000ffffccccffff0000ffffccccffff0000
  | 4, 14 => 0xf3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0ffff0000ffff0000ffff0000cccc0000ccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000cccc5555777755557777555577775555777700ff00ffffffffff00ff00ffffffffff
  | 4, 15 => 0xfaaafaaafaaafaaaaaaaaaaaaaaaaaaaffffffff55555555ffffffff555555555555555500000000555555550000000000000000ffffffff00000000aaaaaaaa8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cccccccccfffffffffffffffffffffffff0f0f0f000f000f0f0f0f0f000f000f00000ffff0000ffff0000aaaa0000aaaa
  | 5, 0 => 0xff55ff55ff55ff555555555555555555ccccccccffffffff00000000000000000fff0fff0fff0fff0fff0fff0fff0fffaaaaaaaaaaaaaaaaaaaaaaaa88888888ff00ff00ff00ff00ee00ee00ee00ee00aaaa8888aaaa8888aaaa0000aaaa0000ffff0055ffff0055ffff0055ffff005500000000000000003333333333333333
  | 5, 1 => 0xffffffff00000000ffccffcc00000000aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0fffffffffffffffff000f000f000f000ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaa55555555555555555f5f5f5f5f5f5f5f0000ff000000ff000000ff000000ff00ff005500ff005500ff005500ff005500aaaaaaaaa0a0a0a0aaaaaaaa00000000
  | 5, 2 => 0xffcc0000ffcc0000ffcc0000ffcc0000ff00ffaaff00ffaaff00ffaaff00ffaa50500000505000005050000050500000cccccccc000000008888888800000000afafafafaaaaaaaaafafafafaaaaaaaaff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500ffffffffffaaffaaaaaaaaaaaaaaaaaa
  | 5, 3 => 0xfffffffffffffffff0f0f0f000000000ffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccfffafafafafafafafa0000000000000000aaaaaaaaaaaaaaaaaaaa00000000000000aa00aa00aa00aaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0f0f000f0f0f000
  | 5, 4 => 0xffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccaaaaa0a0aaaaa0a0aaaa0000aaaa0000fffff000fffff000fffff000fffff000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0
  | 5, 5 => 0xff00ff00ff00ff00aa000000aa00000000ff00ff00ff00ff00ff00ffffffffff00000f0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff0aaaaaaffaaaaaaffaaaaaaffaaaaaafffffffffff0f0f0f0ffffffff000000000f0f0f0f0f0f0f0f0f000f000f000f0000ff00aa00ff00aa00ff00aa00ff00aa
  | 5, 6 => 0xf3f3f3f3f3f3f3f300000000000000000000fff00000fff00000fff00000fff0ffff00ffffff0000ffff00ffffff00000000ffff0000ffff5555ffff5555ffff33333333333333333333000033330000f0f0f0f0f000f000f0f0f0f0f000f000ffffffff00000000ffffaaaa0000000055555555555500005555555555550000
  | 5, 7 => 0xaaaa8080aaaa8080aaaa8080aaaa8080fafafafafafafafaaaaaaaaaaaaaaaaafcccfcccccccccccfcccfcccccccccccff00f000ff00f000ff000000ff000000ff00ee00ff00ee00ff00ee00ff00ee00ff00ff00ff00ff00f0000000f0000000555555555f5f5f5f555555555f5f5f5f33333333333333333300330033003300
  | 5, 8 => 0xffffff00ffff0000ffffff00ffff0000ffff0000ffff0000f0000000f0000000ffffffff555555555555555555555555ccccccccfcfcfcfcccccccccfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0fffffffff0f0f0f0ffffffffff00f000ff00f000f000f000f000f000ffffffffffffffffff00ff0000000000
  | 5, 9 => 0xf0f0f0f000000000f0f0f0f0ffffffffffffaaaa0000000000000000ff00ff00ff00ff00ff00000000000000eccceccceccceccceccceccceccceccc30303030303030303030303030303030ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00cc0000000000000000ffff0000ffff0000
  | 5, 10 => 0xffff0000ffff0000ffff00ffffff00fffcfcccccccccccccfcfccccccccccccceeee0000eeee0000eeee0000eeee0000aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa00ff00ff00ff00ffffffffffffffffff00000000ffffffff0f0f0f0fffffffff
  | 5, 11 => 0xffff0000ffff0000ffaa0000ffaa0000cccccccc00000000c0c0c0c000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00ffff0000ffff0000ffff0f0fffff0f0ffcecfcecfcecfcecfcecfcecfcecfceca8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a88888a8a88888a8a88888a8a88888
  | 5, 12 => 0xf0f0f0f00000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0f55555555555555555555ffff5555ffffff00ffffff00ff00ff00ffffff00ff00000000000000ffff000000000000ffff
  | 5, 13 => 0xcccccccc00000000ccccccccccccccccfff0fff0ff00ff00ff00ff00ff00ff00ff00c000ff00c000ff00c000ff00c000ff00ff00ff00ff00aa00aa0000000000ff000f00ff000f00ff000f00ff000f00f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f50c0c0c0c0c0c0c0c0000000000000000ffff0000ffff0000eeee0000eeee0000
  | 5, 14 => 0xaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa33333333330033003333333333003300fffffffffff0fff000000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0fff0fff0fff0ffffffa0000fffa0000fffa0000fffa0000fafafafafafafafaf0f0f0f0f0f0f0f0
  | 5, 15 => 0x55555f5f55555f5f55555f5f55555f5f00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa000000000ffffffff00000000ff00ff00b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3aaaaffffaaaaffffaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0f0fffff0f0fffff
  | 6, 0 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaf3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0ffffffff00000000fffff0f000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaefcccfcccf000f000fcccfcccf000f000fcccfccc00000000fcccfccc0000000000000000ffffffff00000000f0f0f0f0aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0
  | 6, 1 => 0xaaaa0000aaaa0000aaaa0000aaaaff00ff00ff000000ff00ff0000000000cccccccccfcfcfcfcccccccccfcfcfcff0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0f0f0f0fff0fff0f0f0f0f0fff0fff0ffffff00ffffff00ff00ff00ff00ff000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0aaaaafafaaaaafafaaaaafafaaaaafafa
  | 6, 2 => 0xff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0ffffffffff00ff000000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaaffff000fffff000fffff000fffff000ffaf0faf0faf0faf0faf0faf0faf0faf0
  | 6, 3 => 0xff00ff00ff00ff000000000000000000000000555555550000000055555555ffffffff00000000eeeeeeee00000000ccccccccccccccccddddddddddddddddaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee555555555555555555555555ffffffff3333333300000000ffffffff0000000055555555555555555050505050505050
  | 6, 4 => 0xff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000aaaaaaaaaaaaaaaaaa88aa88aa88aa8803033333030333330303333303033333cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff
  | 6, 5 => 0xffff0000ffff0000aa000000aa00000055555555ffffffff55555555ffffffffcccccccccccccccc00cc00cc00cc00ccffffff00ffffff000000000000000000ffffffff00000000ffffcccc00000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ccccccccffffffffcccccccccccccccc
  | 6, 6 => 0xffffffffff00ff00ffffffff00000000000f000f000f000f000f000f000f000ffafa0000fafa0000fafa0000fafa0000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0ffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000
  | 6, 7 => 0xfcccfcccfcccfccc0000000000000000aaaa0000aaaaaaaaaaaa0000aaaaaaaa00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaff00ff33ff00ff33ff00ff33ff00ff33f0f0f0f0f0f0f0f0a0a0a0a000000000
  | 6, 8 => 0xffff0000ffff0000ffcc0000ffcc0000ff00ff00ff00aa00ff00ff00ff00aa00ff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0f555555555555555555555555000000000f0f0f0f000000000f0f0f0f00000000
  | 6, 9 => 0xff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffff0000aaaa0000ffff0000aaaa0000f0f0f0f0a0a0a0a0f0f0f0f000000000ffffffffffffffffaaaaaaaa00000000fcfccccc00000000fcfccccc00000000ffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0
  | 6, 10 => 0xf0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00aa00aa00afafffffafafffffafafffffafaffffffafafafaaaaaaaaafafafafaaaaaaaaaaaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0ffffff00ffffff00ffff0000ffff000033333333222222223333333322222222aaaaaaaaaaaaaaaaaa000000aa000000
  | 6, 11 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffffffff00ffffffffffffff0033333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00aaaaaaaaaaaaaaaaa000a000a000a000ff00ff00ff00ff00ff00ff00ff000000aaaaaaaaaaaaaaaaaaaaaaaaaa00aa0000ff00ff00ff000000ff00ff00ff0000
  | 6, 12 => 0xff00cc00ff00cc00ff00cc00ff00cc00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc000000000000000000cccccccccccccccc5555555555555555fffffffffffffffff0f0f0f0f0f0f0f0f0f0000000000000aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050
  | 6, 13 => 0xaaaaaaaaaaaaaaaaafafafafafafafaf000fffff000fffff000fffff000fffffff00ff00ff00ff00fa00fa00fa00fa000000000000ff00ff0000000000ff00ffffff0000ff000000ffff0000ff000000fff0fff0fff0fff0ff00ff00ff00ff000000ffff0000ffff00ffffff00ffffff555f555f555f555f555f555f555f555f
  | 6, 14 => 0xff00ff00ff00ff00ff00ff00000000cccccccc00cc00cccccccccc00cc00ccfafafafaf0f0f0f0fafafafaf0f0f0f0ffffaaaaffffaaaa0000000000000000ffffffff00000000aa00aa00000000000f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f0000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffff
  | 6, 15 => 0xffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff0000000000ff33ff00ff33ff00ff33ff00ff33ffffffffffffffcccc0000000000000000aaa0aaa0aaa0aaa0aa00aa00aa00aa00ffff0000ffff0000fafa0000fafa0000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a00000ffff0000ffff0000ffff00000000
  | 7, 0 => 0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f50c0c0c0c000000000c0c0c0c000000000055005500550055005500550055005533333333000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000
  | 7, 1 => 0xf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0fcccfcccfcccfcccccccccccccccccccaaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aa00000000ffffffff00ff00ffffffffffcccccccccccccccc0c0c0c0c0c0c0c0c0000000000000000ffffffffffff0000cccccccc44444444cccccccc44444444
  | 7, 2 => 0x55555500555555005555550055555500fafafafaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffffffffffffffff0f0f0f0f0f0f0f0f33333333303030303333333330303030fcccfcccfcccfcccf000f000f000f000ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00
  | 7, 3 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbbf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a055555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0aaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0aaaaaaaaaaaaaaaaa0a0a0a000000000
  | 7, 4 => 0xeeeeeeee00000000eeeeeeee00000000ffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeecceecceecceecceecceecceecceeccaaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaaa0a00000a0a0000000ff00ff00ff00ff00f000f000f000f0ffffffffffffffff0000ffff0000ffff
  | 7, 5 => 0xaa00aa0000000000aa00aa0000000000ffccffccff00ff00ffccffccff00ff00f0f0000000000000f0f0000000000000ffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
  | 7, 6 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffcccccccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c0aaaaaaaa88888888aaaaaaaa88888888ffffffffccccccccccccccccccccccccfaaafaaafaaafaaafaaafaaafaaafaaa
  | 7, 7 => 0xf000f00000000000f000f00000000000ffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f0eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffccccccccffffffff00000000ffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaa
  | 7, 8 => 0xffccffccffccffccff00ff00ff00ff00ffffffffaa00aa00ffffffffaa00aa00fffffffffffffffffafafafafafafafaf000f000f000f0000000000000000000ffffffffffccffccffffffffffccffcc22222222222222222222222222222222fffffffffff0fff0fffffffffff0fff033330000333300003333000033330000
  | 7, 9 => 0xee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cccc0000ffff0000cccc0000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
  | 7, 10 => 0xff00ff00aa00aa00ff00ff00aa00aa00ffffffffffffffffcccc0000cccc0000eeeeeeeeeeeeeeee0000000000000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffaaaa00000000ffffaaaa00000000aaaaaaaa000000000000000000000000ff00ff00ff00ff00cc00cc00cc00cc00ff88ff88ff88ff88ff88ff88ff88ff88
  | 7, 11 => 0xffffcccc00000000ffffcccc00000000ffffffff88888888ffffffff88888888ffccffcc00000000ffccffcc00000000ffffffffffaaffaaffffffffffaaffaaffffffff00000000cccccccc00000000fffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaaa00aa00aa00aa000000000000000000
  | 7, 12 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0fffffffff000f000fffffffff000f000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccaa88aa88aa88aa88aa88aa88aa88aa88
  | 7, 13 => 0xffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fa00fa00fa00fa00fa00fa00fa00fa00ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffccffccffccffcccccccccccccccccc
  | 7, 14 => 0xfffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00ffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00eeeeeeeecccccccceeeeeeeeccccccccff00ff00f000f000ff00ff00f000f000ffffffffffffffff8888888888888888ffff0000000000000000000000000000
  | 7, 15 => 0xffffffffcccccccc0000000000000000ff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccffffffffcccc0000ffffffffcccc0000fffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeee
  | 8, 0 => 0xfffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00fafaaaaafafaaaaafafaaaaafafaaaaaffffffffc0c0c0c0ffffffffc0c0c0c0eeeeeeeeeeeeeeeeccccccccccccccccfffafffafffafffafffafffafffafffafffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 8, 1 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc05807008402a00407004400c05007013400400407012401600800011400c0400700f400400400004400400407008401a0080000440040040600440160180280a400200004804400c00400008400400403804400c004028044006008008004
  | 4, 0, 1 => 0x3a0040e00440040040d80440040000d004403200400004403000400004400405c000044
  | 5, 0, 0 => 0x400419027008a07c0083101c01140e80600203802281f02e0381800450040041682f008a0b80082d05801140100104403802280b00c0ac1382a503e01800829008a0081402304e01140f80601c09802280b04a00004804500409011822008a0180080004201140f80101c08002281f00c0040f0045
  | 5, 0, 1 => 0x20b411009008a0180083d04201141e00607609c1d281f01c06818004500607c0301701ca0080082207201140300200200002281f00c00406004503e0180080e070a0180082d04402140f8060460dc02281f06c00407004503e01800835008a00c0f80200203940f83400203802281f00c004198045
  | 5, 0, 2 => 0x400425027008a02c0100009201140f80609003802280600203810804503e00800829008a0080082d08e01140580206409c08a81f08c11407004500400419044008a07c0304301c01140100104e10802281f00c00420804500c00407040008a0081280007e01141e00607c0d41d280b004094060045
  | 5, 0, 3 => 0x3000419027008a0180085104201140101706409c02280d0040b411004503e01800850008a0080080e00803d40300102803802280303e00407030503e0182780e008a07c0301705201140100105a00002281f00c1382680450160180000f014a00c0f80601c06940580209800002280b0040f8258045
  | 5, 0, 4 => 0x3e00414830008a0080083200001140100101c0840228580020c813804503e01800800008a07c0080e01201142b80600203802281f00215807004503e0181481a008a0080082700001142a81f00c03802281f00c05c2a004503e0340300e008a07c0300101c02140100106414c02281f0a4004070045
  | 5, 0, 5 => 0xc40180080e008a02c0106100001140f8060c00d402280303e01800829505c0180080e008a0180085f01c01140f8060bc03809a80602e03810804503e0180705d008a02c0100100001140f8060b803802285b00c0040000450040042d027008a0081902703401140f8060b203802280b004094000045
  | 5, 0, 6 => 0x203818021008a07c030010ce01140f80600203802281f00400400004500c0041580e008a0183300101c01140300e03408402281f0ca00407004500400416822008a00c0100106409d40f86400203831a80b00409407012503e0340100e008a07c0300107a01140580601c10005281f00c004070125
  | 5, 0, 7 => 0x3e01800873008a02c0102d0440454348010e409c02281f0e200407004503e1c00080e008a1bc0100101c01140580201c03c0528020021b807004503e0180b86d008a02c0106c01c01140f80602e00002280b03e1ac0706a50040041900e008a1a40301704e01140581504a03802281f00c004340045
  | 5, 0, 8 => 0x3e0183c00e008a07c3b80101c01140f80600006802280b03e1580700a501607c0300e022a1d80302501c03d4058060dc0381c28000040040000440160081d822008a00c0300101c08540581904a00002281f00c0042880450780181280e074a07c0307501c01140f8010e80380228020020c8110045
  | 5, 0, 9 => 0xb60080080e008a0180082904201140100107c0000228180020b411004500c00419027010a0180087b04e01140102d02e08802281f00c0040d804500c0040f021008a0f00300101c01140f87a00203802281f00400407004501600800004014a02c0102400001140f8010000c002281f0020383c8045
  | 5, 0, 10 => 0x6800407021008a2081683e1020e940588005a08802280b03e1fc07063500607c03001000a0080082d04e02140102500200002281f00c1703f00450061540f80601ca07c0301704e1f540083204e02402281f00c05c0700450f801800800008a02c0e8250380114058060be03805280b0040940d8045
  | 5, 0, 11 => 0x1607c03068014a07c0300110c01140f80601c06802280b00c2140700f503e0180b873008a07c0301001c01140580604a0140228020020b442004500c0401682701ea07c4180101c01140100101c00002280b00c0ac0700a501607c0100e022a1a40300101c01140102d044068022803016008128005
  | 5, 0, 12 => 0x1607c03050008a0080082d04e04940f80202e03802280b00409403804503e0180088c116a2280100101c01140580211201c02281f00c0043f004501607c2b027054a0340103204e01140f8060c003802281f00c00403804500400411000008a07c0080e06001140f80600222002281f00221c070045
  | 5, 0, 13 => 0xc0044980e008a0080082d12401140300100001007a8020020b448804500607c0300101ca0081189000001140301405a09c09a81f03200407004506c00416822008a0180082d11e01144700604a03809280b00423400004503e0600080e008a07c0307510c01140581f0e8038052803004004168225
  | 5, 0, 14 => 0x1f00c0044c80451300180080e01ea02c0307b04e02940589700400002281f00c0044b004500c05816827010a07c0100e03401140f80600203835280b03e0383c80a503e1600080e008a07c0300112a01142d80602c03802281f1280040e0045
  | 6, 0, 0 => 0x2c0109f07c09c0230000780181689e04e0e980001f00c0ec4e827008c0000580204a0380200f600002c0f82d13809c02300000c0041383904201180001f00c0043580e008c0001e08305a0f81383a600007c0301706409c02300011c1941683e04e04980001f00c0044600e008c0000580205a0f84d80460000180100105a08802300003e0041682706001180009a0780181683e04ec0000180b03e094070306
  | 6, 0, 1 => 0x2380302d07c09c0930000160183080e04201180000b14c00816822008c0000f89400c00407004600002c030250a208402300003e018008320a601180000003e01800829008a0005281f00c00407004600002c0102d07c2900230000040941682207e01180000b0041681f027024c0000181f00c0041f00e600007c0302d0c009c0230000160081682214601180000b1440b450822008c0000f80604a038500046
  | 6, 0, 2 => 0x1d80302d15809c07b00001607c030ab01c01180000b00409419053008c0000f89d0ac0f8138aa600002c0f87405a09c05300003e0180082700001180003c05a0f813830074c0000581f0a409407004600007c0102d02e09c02300001607c0303b0a601180008a00400416827008c0000180b06c0b41f02260000181683e04e2a407b00000602c0302d07c23d80000b1500183700e008c0001e00605a09c5383a6
  | 6, 0, 3 => 0x2c0102d07c2d00230000160081683e01c0498000b303e0180080e008c000000020020c813804500007c0300116409c0230000782081683e04e0e980008a11c0181280e008c0000f80604a0381f80460002c40102d07c08802300003e0600082d04e01180000b03e0181f0b0008c0000f8060020b45780460001d80302d04e29c07b00015c0081683e15a01180000303e0181280101cc0000581f12e008070046
  | 6, 0, 4 => 0x7c0300101c08402300003e018008b804e01180000b03e0942b00e008c0000580205a0bc53804600002c0104c05a0880230000160b81682c14e01180000b00409413800008c0000581f07c09c5b804600007c0302d0880680230000ec0b41f02706003d80000b0040b41f0b6008c0000f8020020b429804600002c0102d04412402300011c0181282d04e04980001f00c0040b00e008c0000f88316a0f81383a6
  | 6, 0, 5 => 0x7c030bc05a11002300003e0181902703401180001f00c0040703f008c0000180b0040b448022600002c0102d12009c09300017602c0102d04401180000303e0180082d04ec0000581f00c0a40200a600002c0f80604a00002300003e0180082d17401180000b03e01812029008c000058060480ac13804600002c0105a07c09c02300001607c1280e01201180000b05a0f8110b9008c0000f8060020c8000046
  | 6, 0, 6 => 0x7c0300118603802300001607c0300e0920118000c203e01807049008c0000581f04a0a418004600002c030c107c24c0230000160081283200001180001f0020b422030008c0000580205a0f8138c0600002c0102501c084023000078018168270742fd80000b0042f81f022008c0000f80600224007004600002c2c02506409c02300003e0180085a04e01180000b00c0b41100f014c0000f8bd05a0f8138046
  | 6, 0, 7 => 0x7c0083204e0c00230000160541683e01c01180001f00c004168270d4c0000580204a16813804600007c0300105a31802300003e1600082d04e01180000b03e01800800008c0000580211216813804600002c1b02d1200880230000160181689011e0118000c503e0181280e008c0000581f00c13007004600002c0f88005a09c0230000163101689004401180005b00c05816827008c0000300105a09c498046
  | 6, 0, 8 => 0xf00302d07c2e81d300001607c4680e06001180000b0040b41f022024c0000f80205a09c0d00460002380302d19609c09300001607c1d82706001180001f00c0041f029008c0000f80616209407004600002c0f80606a29c0230000160086502d04401180001f00c0b40b853008c0000f8060020380e004600002c0302b19209c5530000160181902719031d80000b0040c813804014c000058020480c8138046
  | 6, 0, 9 => 0x2c0102d0443540230001300180082d04e03d80001f1a80041682c008c0000f8060c20381f804600002c0f8061a60d402300001607c1683e1a401180001f04624007030008c0000581f00c34407004600002c0102d07c34002300003e0180082d19e01180000b03e0f81a830008c0000f80619c00407004600007c0302319a03802300001607c030cc01c01180001f00c0041680e008c0000581f00c138070046
  | 6, 0, 10 => 0x2c1683e10802402300001607c0303e1b801180001f1b60180080e008c0000f80105a09c10004600002c0103e1080e402300003e018118271b401180001f00c004168d9008c0000580604a17c07004600002c1682214e0240230000040041903e04e01180009803e0180080e008c0000302d07c0886c00f600002c0102214e0e402300003e0181280105201180000b0040b4110041aec0000581f00c358070046
  | 6, 0, 11 => 0x3880581f00c0380230000780181683e01c0e980000b03e0b41f0e1008c0000180b03e01812829600000c0f8060020b422300003e0180083b04e01180001f00c0b413826008c0007000301600816822600007c030011be0380230000160b80302501c01180000b0040b41f0de008c000058020b432c13804600002c0f8060c200002300000602c0102d07c0bd8000030160b81683e058c0000f8060020b46e8046
  | 6, 0, 12 => 0x2c010e607c0880230000040940083204e01180581f00c33807004014e0000f806002038020e560002380102d07c09c0930000160081682702439180000b0320b41f000008c000058a20040b442004600007c030020020380230000040041682704401180000b00409461822008c0000580205a0f81100460000000300101c08402280003e38c0300101c01180000b03e0181a80417ec000058021820f8110046
  | 6, 0, 13 => 0x7c0302d0a60680230000780181689004e0e980007600c0b41f00e01ec0000f8060020381480460000181683e04e3ac1d30000163a80103e00001180000b03e0181283d008c000058021d20f811004600007c0300105803802300003e0180082d04401180000303e0180083204ec0000580205a3a000004600002c0102d08e29c02300001607c030e708201180000b03e0181280e024c0000586200c094070046
  | 6, 0, 14 => 0xc0580204a0c813b0000160081683e1e23c180001f00c004168ef008c0000581f0c809407063600007c0300101c0101d300003e0081280e07e01180001f0020c416827008c0000f80607c09c77004600000c0581f00c23407300000c2741583e04e2a980000b03e0187680e008c0000f80604808c13804600000c0581f00c0ec13b0000160181683e04e3b180001f05a05c13830008c000058020460f8000046
  | 6, 0, 15 => 0x16c0300105a08802300003e0d00082d04e0118000030160081683e1e8c0000580604a0ac07004600002c0306604a03802300003e0041685306001180001f00c004168f3008c0000181f00c08c4800e600002c0f8060fe0380230001660081183e04401180007600c0b44802701ec0000581f0ca09407004600007c0300104e03802300000602c0f80607c0d580000b1e40b41f022008c0000580204a0b4110046
  | 6, 1, 0 => 0x2c0f87204e1f463b00001607c0308901c01180003c00c0b41f022074c000058020020b411004600002c0102d07c3e402300003e20c1683e1740e980000b0040b44802f008c0000f8060020b47c00460003dc0f80607609c1d30000160b81689005801180000b00c03810804014c0000580604803810804600002c0f8061ec0380230000160181683e1ea01180000303e0080082d04ec0000581f004094000046
  | 6, 1, 1 => 0x2c0f8061fa03802300001607c030250ce01180000b03e0181d80e008c0000180b05a0f811009600007c0309001c3f002300001607c0100e09201180000b05a0f813809024c0007b81f00c0f81a83a600000c0580207c0881cb0000160081680014e01180000b03e0181280e008c0000581f00c3ec0700460003080f80604a0380230000160081f02707204980000b03e018168fa008c0000f8060020c8070046
  | 6, 1, 2 => 0x1d80302d07c08807b00003e0180082d04e0e180001f00c18013903008c0000581f00c1b007004600002c0102d07c40802300003e0180082d20201180008e00c0b41f053024c0000581f00c0380202a600002c0102d07c40002300003e0180082d1fe01180000b05a3f81f022008c0000581f00c09434004600002c0f8020980380230000160081688400831d80000b04a03818021008c0000f8360020b4138046
  | 6, 1, 3 => 0x2c0102d0444240230000de07c0300101c01180001f00c4201f027008c0000580205a32c11004600002c0302d07c41c02300000602c5100205a08980000b03e0180700f014c0000580207c4181c804600002c1b03e0440e40230000162880102d04e04980000b00c0f847839008c0000f80602e09c020aa600007c030010dc03802300020a0081689004401180000b0040941900e008c0000f8060024101c8046
  | 6, 1, 4 => 0x7c0302301c3540230000160081683e03601180000b0040943700e008c0000180b0040b41f047600002c0f8061200d402300003e0b41381a06001180010e0160081683e04ec0000181f00c0b40b827600007c0100105a0380230000164340102d04401180000b03e0184600e014c0000580207c09c8600460000180083e01c08402300005c0181683e21601180000b03e0180080e008c0000581f2140b41f0276
  | 6, 1, 5 => 0x2c0102d0c208802300000c4541683e04e0e980001f00c004070040c6c0000f80604827413804600002c0f80622803802300003e0180082d22639580000b0040b464822008c0000102d07c2101f804600007c0300105a4480230000161bc0102501c01180000b0044441f027008c0008800b03e01807004600007c0300121e0380230000160741683e03801180000205a0885383f008c0000f8060021c8070046
  | 6, 1, 6 => 0x2c348250e409c02300001607c3882501c01180001f00c0042200e008c0000f8062360b48d004600007c0304305a09c02300003e0180091901c01180000604a00407021008c0000583605a0f823804600002c0102d23000002300000607c0300105a14d80001f00c0b41f10b22ec0000581f00c23414804600002c0102d04445802300003e0180083204401180000b0041681f053008c0000581f0e0094070046
  | 6, 1, 7 => 0x7c0300105a4880230000160081683e24201180000b00448016822008c0000581f00c47c07004600002c1689004402402300003e0181189005201180001f08c11416827008c0000f80600247813804600002c010900440e402300023a07c0300101c01180000003e01800800008a0000f8060020380208b600002c0102d07c47002300001607c0303b04401180001f00c00413839008c0000582d1fc0f87c8046
  | 6, 1, 8 => 0x2c0102d04e04863b00000002c0102500001140000b24c0b41f022008c0000581f00c1840700460000180082d04e08402300000602c0302501c08580001f00c0b40b80e008c0000581f00c0942880460002380302d04e29c09300024a07c0302d07c09d80000b0040f800004154c0000581f2480f813804600002c0f8250e80380230000160081283204401180000b03e0181d873008c0000581f00c48c148046
  | 6, 1, 9 => 0x7c030c107c42c0230000162081683e04401180001f00c0040700418ec0000f80601c0fc0200a600007c0302401c0fc02300003e0181683e25401180001f00400416822008c0009481f00c0040700460002381683e04e0c009300000602c0102d07c0018000030160081682218ec0000f8060020381800460004a00102307c09c02300003e0180082d24e01180001f00c12016827008c0000580211a0c8138046
  | 6, 1, 10 => 0x2c0102d2644c402300003e0940703007e01180000b03e01816930008c0000581d05a0f81600460000180083204e01007b00003e4bc0300101c01180012e25a0b41f022008c0000583605a088020c7600002c0302d11e01063b00000607c0302d04e06980003c00c0f813839074c0000592c05a0f811004600002c0102d12011c02300000408c1909004e01180001f00c08c9580e008c0000f80204808c138046
  | 6, 1, 11 => 0x1d80303e04e0e407b00003e0180093801c01180001f00c0049b827008c0000102d07c09c1f812600007c0300104603802300003e0181d81704e01180000b03e01846854008c0000f8061824d88d004600002c0f80601c4d40230000160082d02714e01180000b0040b49a022008c0000580605a0f802804600007c0300105a4cc02300001607c0300000802980000b03e01812000008c0000f80200209c070046
  | 6, 1, 12 => 0x7c0313b00203802300001607c0302d27401180001f00c0b40b822008c0000f8060462402a00460004740f8ce04a03802300000c0040a02d04e01180000b03e3a49c8270c6c0001e00605a0f89383a600000c0f80105a09c18300001607c1280006001180000b0040b41f081008c0000581f04a0383c80460000081689d07c08802300003e0182782d04e0118000030040b41f02207ec0000f80611a05c070046
  | 6, 1, 13 => 0x2c0102d12000002300003e0180083e00001180000b00c0940f021008c0000f8060021101c804600002c0f80e0920c002300006c0b41f02207e0118000020020b41380401ec0000302d07c23c1f804600002c1e00604a0380230000160b41f02f01201180000b03e1e81280e008c0009e01f00c00407004600002c0103e05e0e40230000160b81f02c07201180000b0042d41f022008c0000581f004094070046
  | 6, 1, 14 => 0x7c0300104e5000230000160089f83e00001180000b12e00819027008c0000581f00400407004600002c030250f609c0230000162880102d05e01180000b0040b474022008c0000580207c08881804600007c0301704e0380230000160081689027c01180000b03e0181281b008c0000581905a0f811004600016c0f80600203802300003e0181680e03401180000b03e13007030008c0000302d07c09c9e8046
  | 6, 1, 15 => 0x7c030c112046802300003e0340302d04e01180000b00c0b4a0827008c0000f8060020b413808600007c0302500200002300003e0180080e0a601180000b0f801812800008c0000f80105a03818004600007c2900105a09c02300001607c0302926001180000b00c09414821008c000470060b40f813812600002c0102507c00002300000c0041684404201180001f00c09011853008c0000580205a0f8420126
  | 6, 2, 0 => 0x7c0300128c0380230000780181682707431d80000b00c0ec13821008c0002a81f00c0b413804600002c0102d28a0880230000040b44802207e01180000000400416822008a0000582506409c04804600002c0102d07c01c02300003e018a200101c01180001f00c0944e80e008c0000581f00c37c0700a60000f00302d07c2041d300000c0041902704201180000303e0181280e07ec0000594305a0f8111426
  | 6, 2, 1 => 0x2c0102d07c52802300003e0041682701201180000b00437c1f022154c0000180b0041681f027600007c0304c00203802300001607c0314901c01180000b0045201f022008c0000f80200209c1c804600015c0300105a09c02300003e0180084501c01180001f0020b42b027008c0000f80628e0381f804600007c0300101c12402300001607c0303b24e01180000b00c23407021008c0000580205a278110046
  | 6, 2, 2 => 0x2c1f02207202402300000007c0300101c01140000b0040b41f084008c0000580205a0f8a700460000081694d0440fc0230000160d01280e04201180000b0040b4110a7008c0000302312003810804600002c0f80602e0380230000ec0181682701e31d80001f00c0b41101a008c0004700605a0f807012600002c0102d0445300230000160181f03504201180000301607c03025000c0003b00605a52c1380f6
  | 6, 2, 3 => 0x7c0300105a21002300001607c0300e1b401180000605a5481f027074c0000580207c5441c804600007c0304e00203802300001607c0315007201180000b0040b41780418ec0004700605a24013812600000c0581f00c1300730000160b81682c00831d80001f29e0181280e008c0000f80600203800004600000c0581f00c03824b00003e0181f10b06a01180000b03e0083080e008c0000100105a09c108046
  | 6, 2, 4 => 0x7c1202304e0c002300003e0182e02d04e0118000a803e0180080e008c0000f8d400c00407004600002c0102501c0000230000162881682201201180001f00c00407004154c0003b05205a0f81380f600002c0102d0440100530000162880102207201180000b00409016822008c0000f80105a08818004600007c0302701c0680230000161a40302501c01180001f00c0b413859008c0000582e05a0f8a98046
  | 6, 2, 5 => 0x2c1683e08e02402300001607c030e701c01180000303e0180082d01cc0000580207c11c1c804600002c0315907c09c0230000160b81683e2b001180015700c0b41f027008c000058020b40f807004600002c0102d07c55802300003e0182e0e604e01180000b00409416884008c0000580207c5541c804600007c0301704e0e402300001607c0302d07c55180000b0040a016827008c0000581f106094070046
  | 6, 2, 6 => 0x2c0f8062360380230000160085f03e04e01180000b00416848027008c0000581f00c0380200a600002c0102d0440105fb0000160081691804401180000b03e0181200e008c0000302d02e09c1080460002380302d07c0880930000040b41f02f07e01180002e05a0f81603f008c0000581f00c0944300460005680102d07c08802300003e0180080e09a01180000b03e01807004026c0000f80104e038180046
  | 6, 2, 7 => 0x2c1683e04458002300003e0180082200001180001f00c05c0700418ec000030010be0b413804600007c0305e05a09c09b00003e0181282907e0118000020020b41f022008c0000580205a0f8af80460000180082d2bc0840230000162880102d08e01180000b2ba0b41f022008c0000580205a0f8ae004600002c0f80606a01063b00001607c1288701c01180000b2b600816822008c0000f80600214c1c8046
  | 6, 2, 8 => 0x2c0102d07c09c09300003e0181d82707e01180000b0040b41f163008c0000581f00c43c0700a600007c030240462bc02300003e0180096204e01180000b03e158138aa18ec0000300105a14c1080460000b80300105a09c0230000160081696104401180000b0c80b41f08f0c6c0000581f00c0380d00460000180100106409c0230000162081683e10201180000b03e09407030008c0000581f00c094440046
  | 6, 2, 9 => 0x2c0103e0000e40230000160081103900831d8001660040b41f027074c0000f80605a0f8b2804600007c1683e21621c72b000016008168cb10801180001f00c2340703f008c0000586900c2341380460002280f8060020380230000160081282200001180001f00c0048d00e008c0000581f00c22403804600000c0580205a0f81130000040b41f0221b001180000b0040b49b022008c0000580605a0f8b20046
  | 6, 2, 10 => 0x7c0303e06a0fc02300000607c0300105a08980001f00c5a40080e008c02c0f80601c1340200a70000081283204e0fc02300003e0180082d04e04980006200c00416827008c000058020b40f811004600002cb402d07c0b00230000160b41f00001201180000b05a0880480418ec0000f8060020f80700460000081280105a08802300001607c0300e0c602980000b0040b4110042cec0000581f00c094038046
  | 6, 2, 11 => 0x2280580204a0380230000160081683e20c01180000b06c0b41f022008c0000580605a0f847804600002c0f8060980a402300001607c0316b01c01180000303e0181202304ec0003480604624013804600002c0f80605a0dc02300001607c030250fc01180000b03e0187d87e008c0000581f00c5a807004600002c6202d07c08802300001607c0302909201180001f00c00416904008c0000581f002038180046
  | 6, 2, 12 => 0x3dc0102d07c0881d300000602c7902d07c0898000030160081282d044c0000f8640020b413863600002c0f80611a1b40230000160081282d04e04980000b0045b01f027008c000058a20040b40000460000181683e04e36007b0000160181683e16c03d80000b03e0188f027014c0000581f00c0944608b600002c0f80611a00002300003e0181383903401180001f01a00816827008c0004700605a09c090e46
  | 6, 2, 13 => 0x180082d05609c02300001607c0316f01c01180000b02a0b41f027008c000030660020b41380460000181682703408402300003e018118900da01180001f00c00416891008c0000103e0440e41f804600007c0316e12003802300003e018a202d27001180000b0040b42380418ec0000f80604624000004600007c0302500203802300003e1940082d04e01180001f00c094b680e008c0000181f00c0041380e6
  | 6, 2, 14 => 0x7c0300105a09c02300000602c0f80604a03980001f00c00460827008c0000001f00400407004500007c0300105a24802300001607c0c82501c01180000b00413019027008c0000583604a0b411004600002c0302505a23c0230000160081683e12401180000b0040f811170008c0000f80104e0e418004600002c0103204e12402300003e018120271f801180001f00c00416829008c0001683e0440241f8046
  | 6, 2, 15 => 0x7c030011d209c02300000607c0300101c01180000b0040b49c822008c0000302d2e60f81380f600002c0f86101c0c00230000020b41383004201180001f00c00473027008c0000581f1d209c318c7600002c0303204e03c0530000160181280000803d80000b03e018070042e4c0000f80604808c07004600002c0f8062e209c023000016008168900440118000a20040b41103f008c0000582d07c23c5c8046
  | 6, 3, 0 => 0x5e83b00605a0f813b00001607c0317907c09d80000b03e01812895008c0000580205a32c13812600002c0f80607c5e002300003e0180097704e01180001f00c00407176008c0004700607c09c1c812600002c0f80605a09cbab00001607c4a02503801180000b00c0944980e008c0000580204a0b44900460000081683e08e0fc0230000040041683204e01180001f00c0b40b974008c0000581f00c51c070046
  | 6, 3, 1 => 0x2c0f82d07c09cbe30000160081682701e02980011000602c0f80601cc0003b00205a0f81100460000080086e05a09c02300001607c030df04e0a980001f00c08c0700417ec000058022f60f811004600002c0102d29a0880230000160083602d04e01180000b03e1ac168270d4c0007b81f00c0940703a600002c0102d00001063b00001607c0302501c1a980000b03e1601280e008c0000180b03e0180080e6
  | 6, 3, 2 => 0x7c030231202bc02300003e018008c308801180000b0045fc16822008c0000302501c0841f804600007c3800105a09c02300021c2380302d07c09d80000b05a0f81117e008c0000f8060020b42a004600002c0f80604a25802300000c0b41f10b12639580000b03e00807004014c0000581f0040900700460000f00302d07c09c1d300000007c0301701c01140017d00c00416822008c000378020020b4138046
  | 6, 3, 3 => 0x81683e0000fc0230000160081698504401180000205a0881f80418ec0000581f00c0b4c200460001d80302d07c09c07b00000c0b41f0273060e980000b03e01812899008c0000f80600209c1480460000181683e04e6080930000161681f02701201180001f00c09011822008c0000580205a0f806004600002c0f80601c6040230000162600302501c03d8000023000b41f022008c0000181f00c004138396
  | 6, 3, 4 => 0x7c0302d31009c0230000160b81683e05801180000b03e36c3580e008c0000580605609c550c7600007c030010440380230000780181282d04e0e980001f00c1d416827008c0000f8010e80b4138046000018008b804e08402300001607c1280e0400118000b10cc0b41f0270c6c0000581f00c0940f004600002c0102d07c61c02300003e0181402304e01180007600c3981f02701ec0000598600c0b4110046
  | 6, 3, 5 => 0x7c0300105a11002300003e0183a8e904e01180000b31600816822008c0000581f00c09091004600002c0108d05a08802300000c6001683e04e03d80001f0040041f00e008c0007000b0040b411004600007c030233141b402300001607c0313a09201180000b03e018c480e008c0000180b03e0183080e600000c0300105a09c10b0000162880105a04e01180000b00c09400021008c0000580205a0f8178046
  | 6, 3, 6 => 0x3dc0f80600203802300003e0180098f01c01180000b0040b41f08f008c0000f87600c09407004600002c0300e0920840230000160b41f02731c01180000b03e0b42b027014c0000581f00c0b413811600007c0300105a63402300001607c0303531801180000b0040941100e008c0003b00604a0b41380f60001f00f80600203802300001607c0302505201180001f00c0041682f008c000058060dc0b4138386
  | 6, 3, 7 => 0x7c0300105a64c0230000160b41f08f05801180000b0040b411192008c0000300105a0880200f600002c0102505a0bc0230000160b81282d05801180001f00c00407039008c0000581f00c64407004600002c0102d31408802300003e018118d104e01180008e00c0b41381218ec0000f80600264013804600007c0300106409c02300003e2c47483e04e18d80000b00c13007021008c0000102d046240110046
  | 6, 3, 8 => 0x7c0307805a09c02300003e1dc0082d04e0118000060020b407021008c0000581f00c65c24804600002c0f80607c0d402300001607c0303e04e6598000b303e0180b827008c0000580204a0c813804600007c0302332a03802300000007c0300e03401140000b03e018468270fac0000581f00c00414804600002c0f80611a03802300003e0081280101c01180000b0040b41f194008c0000581d00c094070046
  | 6, 3, 9 => 0x7c030012c414c02300003e0180082d33601180001f00400416827008c0000180b03e0081280e600002c0102d0446680230000b60180083204e01180000b0040b41f0f4008c0000581f06809407004600002c0f80624603802300003e0180b83e01c01180000b0040b4420a7008c0000f80604624007004600002c0f80604a0cc02300003e0180080e33201180000b03e018cc00e008c0009e0060020c8138046
  | 6, 3, 10 => 0x2c751a007c0880230000160b41f02201201180000b03e0d81280e008c0000f80600209ccf804600002c0103e0440e402300001607c0302506a01180000b03e018cf00e008c0000580205a67411004600002c1700607c40c02300001607c1683e10e67180000b00400419027008c0000580205a0f829812600002c0105a04e01063b0000780180082d04e01180000003e00407030008a0000f87a0020b4138046
  | 6, 3, 11 => 0x2c1683e0586940230000160182f82d04e02980005b00400416827008c0000581f00c18414804600007c0302d07c09cd2300001668c1683e0440118000a503e0181284d008c0000580205a0f8a8804600007c030011d003802300001607c0300e34401180001f00c004d080e008c0000581f00c0b4a8004600002c0f80604a0381c300001625c0102d04401180001f00c00411039008c0005700205a0f88d0046
  | 6, 3, 12 => 0x7c0302d02e09c02300011c0181683e10804980001f00c004d3827008c0000f8b105a0f8c686360000f00102d07c09c1d300000c0041682204201180001f00c0940003f008c0000580204a0881c804600002c010ca05a00002300003e2380300101c0118000020b40f81383f008c0000f84600c00407004600002c0300204a00002300001607c0302501801180001f00c004169a6008c000058a20040b4110046
  | 6, 3, 13 => 0x7c0300105a57802300000c0901182704201180000b03e09007030008c0000f8060020c822004600002c0f80604a4c002300020a07c0300101c01180000b00c0f8139aa008c0000185503e0181682760000081683e2160880230000160081683e35201180000b0040b41f047008c0000f80600209c21004600002c0f8063500380230000160941682201201180000b00c0941e821008c0000580205a0f8aa8046
  | 6, 3, 14 => 0x1d80302d07c66c07b0000160081906104e01180000b00c09407040008c0003b00205a0f81380f600007c0300e0920fc02300003e0b41f02735c01180001f00c00416847008c0000582e05a0f843804600007c0300116a09c023000016008169ad04401180000b3580b41f027008c0000581f00c0b41f1ab600007c0302307c0cc02300001607c4b80601c01180000b0041681f007008c0000581f01c0c00200a6
  | 6, 3, 15 => 0x7c0304c12003802300000602c0102d04429d80000b00409419044008c0000581f0fe0b413863600002c0102d04e29c09300003e0180082d0a601180001f00c0ec11827008c000059860040b411004600007c0302325609c0230000160081282708401180001f00c1780080e008c0000581f00c09420804600007c0304c01c0fc02300003e0181f00e03401180000b03e018b480e014c0000300104e038108046
  | 6, 4, 0 => 0x7c0300109409c02300001607c0300009201180001f00c004d8027008c0000f8061780f807004600007c0300104e40c02300001607c0316b10c01180000b03e0181293a008c0000580204a0b42380460000000181f00c00407280000602c0102d07c2118000340020b413821008c0000f80600203853804600007c0302304e01015300001607c1205604e01180000b0040b41f1af008c000be81f00c004070046
  | 6, 4, 1 => 0x7c0300101c01009b00001607c0300e26001180000b00c09407021008c0000f8e300c05c13804600007c030233140380230000d20180082d04e01180000b06c0b4110a7008c0000580605a23c53804600007c0083e01c0c00230000160b41f08f10e01180000b03e00812829008c0000f8020020b422004600002c0f8060980000230000160082d03e10801180000b03e0181f04b008c0000118005a0f81380f6
  | 6, 4, 2 => 0xf0030b507c09c1d300003e20c0082d04e01180000b05a0f847830008c0000f8060020380200a600007c0302400203802300003e0080083204e01180000b03e018d880e008c0000582d04402484804600002c0102509409c0230000160081683e00001180000b0040b41100418ec0000580605a0ac1380a600007c0300122603802300001607c0102d04e04580001f00c0940701a008c0000580205a52c110046
  | 6, 4, 3 => 0x2c0302d07c24cce30000780181683e0a60e980000b03e0181f1b7008c0000f80604a038db00460006d40f80600203802300003e0180802d04e01180001f00c00416800008c0000581f0040ec13804600007c0300105a6d002300003e0185e02501c01180000b03e15864827154c0000f80604a42c07004600002cd980605a0f813b0000160081683e27c01180001f0c80180080e008c0000581f00c038021b26
  | 6, 4, 4 => 0x2c011bb05a0880230000160187314b04e03d80001f00c6e84800e008c0000581f00c21407004600002c0f80207c0d402300003e018008df04e2a980000b03e0189d00e008c0000f8060020380d004600007c0302d04e06802300003e0940080e06001180000b00c00407021008c0000580610a0b41380f600002c0f80601c6e402300001607c0302737001180001f00c0041686d008c0000581f004234070046
  | 6, 4, 5 => 0x7c718010e409c0230000160081689010801180000b00c0b41f1bd008c0000102d07c0881f804600007c0300101c01007b00037807c0300101c01180007600c0b41f05301ec0000f80105a09c43804600002c030e604e03c63b0000160081282d00001180001f00408c4800e008c0000581f1820f843804600002c0102d21e08863b0000160081103922c01180000301607c0300e014c0000180b03e0181200e6
  | 7, 0, 0 => 0x2c0f82d07c00018004700002c030ca05a09c10804700002c0f82d0440c0020c7700002c0f80605a14c020bf700002ce000605a0f813804700002c0f8062400b407004700002c0f80605a0f881004700002c0f82d07c0383c804700002c0f8061be09c538aa700002c0f80605a0f8df80470003dc1e00605a0f81383a700007c1689004e0c01f804700002cdf00605a0f81380470000000f80105a09c18004600002c0f80605a0f880004700002c0302d1200880200f7
  | 7, 0, 1 => 0x2c0f8d405a0f843804700002c0f86407c09c1c863700002c0302d07c09c10812700002c0f82d07c1b41800470004140f80605a24011004700002c0f82d04e21ca6004700002c0f80633c0b413804700002c0102d07c4641100470004740f8ce05a0f807004700002c0f80601c010550c7700007c0103e04e0e41f804700002c0f80600209c07004700007c1685607c09c1f804700002c0f82d13c09c18004700002ce082d07c09c10004700002c0f80604a0c8070047
  | 7, 0, 2 => 0x2c0f80607c09ce2804700002c0302d07c41010804700002c0f80604e0e4020d7700002c0f80605a09ce2004700002c0f80605a32c11004700000c0f80605a2741f027700002c0f80604e3541c804700007c030b105a09c020c7700002ce180205a0f813804700002c0f80205a0f807004700007c0300105a0f829804700002c0f80607c4181c804700002c0f80607c09ce1004700000c0580605a0f811021700002c0f82d04e21c53804700007c1683e04e0241f8047
  | 7, 0, 3 => 0xc0581f00c0b4070c7700002c0f80605a09ce4804700000c0581f00c0b41f15e700002c0f80604a0b47f804700002c0102d07c28411004700002c0f80607c09c86004700002c9e00606424013804700002c1e00605a0f807004700002c0302d12003810804700002c0f80605a09ce4004700002c0f80605a0f8e3804700002c0f8df07c09c180aa700002c0f80605a0f8e300470004740580205a0f811004700002c0f83604a0b413804700002c0f86507c09c1c8047
  | 7, 0, 4 => 0x2c0f80604a4101c804700002c0f82d04e29c18004700002c0302d07c07810804700002c0f80605a09cd1004700007c0300105a68413804700002c0306607c09c1c80470007340f80605a0f813804700002c0f80604a0b41383870004380581f00c0b41f027700002c0f80604a0b480804700002c0f8e30e409c53804700002c1700605a0f889804700002c0f82d04e53018004700002c0f8e300c23413804700002c0f80605a730e5804700002ce500205a0f8138047
  | 7, 0, 5 => 0x7c5100205a09c1f80470002cc0f80604662813804700002c0f80605a0f80d804700002c0f80604a1b80700470007380580205a0f813804700000c0581f00c0b41f04770000081683e04e0841f804700002c0f80605a0f8898e5700000c0581f00c2d41f027700002c0f80607c0a41c804700002c0f80605a09ccd004700002c0f80616a0f85d00470004740f8ce05a24013804700002c0302b07c09c1c804700002c0f80605a0f889004700002c0300205a088538047
  | 7, 0, 6 => 0x2ce900605a0f811004700002c0302d07c09c20004700002c0f8062220f813804700002c0302d04e35410804700002c0300205a0f842004700007c0302d3426641f80470007440f80605a0f88d004700007c1694d04e0c01f804700002c4c00605a0f8cd80f700002c0f80205a24013804700002cbe83605a0f811004700002c0f80605a74013804700002c0f80605a0f8e7804700002c3202d07c09c10863700002c4c00205a0f81380f700007c0302d04429c1f8047
  | 7, 0, 7 => 0x7c0302d07c2101f804700002c0f80605a4d829804700007c7180604624013804700002c0302d0560f891004700002c0302d07c09c75804700002c0302714e0e41080470007540581f00c0b413804700002c3282d07c09c10804700002c0302d04e084020d7700002c0f80205a4e413804700007c0302d07c7501f804700002c3781f00c0940700470000004700605a0f813812600002c0f80605a240cd80470003800180b03e01813839700002c0f80605a09ce98047
  | 7, 0, 8 => 0x7c0302d3b409c1f804700002c0f9d905a0f813804700002c0f8060a60e4020c7700002c0f80605a76013804700002c0f80205a0f86c804700002c0102d07c08818004700002c0302d0f60f813804700002c0f80605a49cc6004700002c0f80605a09c021d7700002c0302507c03810804700002c0f80605a3241100470002284700605a0f842004700002c1e00605a24013804700002ce080605a0f811004700000c0581f00c0b41f053700002c031d605a0f8138047
  | 7, 0, 9 => 0x7c0302307c0380203a700002c0f8060b40f829804700002c0f9df00c0b413804700002c0f8063bc0b413804700002c0f8063ba0f807004700002c0f80607c09c1c804700002c0302d2bc084020c7700002c0f80605a18411004700002c0f80204a0b407004700007c1683e0440c01f804700002c0f8063b809c1c804700007c030250020b429804700007c470060020b413804700002c0f80605a0f8ed80470004a40580205a0f811004700007c230060020b4138047
  | 7, 0, 10 => 0x4140f8060020b413804700007c0302d3c209c1f804700002c0f80604a43c07004700000c0581f00c0b474027700000c0581f00c0f813903700002c1f0270720c010804700002c0f80604a1c807004700002c0f80605a4600000470007800581f00c37c1f027700002c0f80605a6a013804700002c0302d07c0a410804700000c0583405a0f813821700007c0303e01c0fc020aa700002c0302d07c11c80804700002c0f80605a0888b004700002c0102d07c088020c77
  | 7, 0, 11 => 0x2c0f80604a0b4898e5700002c0302d07c4cc4780470000000f80604a0381f80460003800581f00c0b4138c7700002c0f80604a0b489004700002c0f80605a0f88e004700002c0f9e205a0f813804700002c0302d07c24c29804700002c0f89700c0b41380470003800180b00c0b413821700002c0f80605a0f891004700002c3e00605a0f800004700007c0302d07c42c020e5700002c0f80605a0f889917700002c0f82d04e0c00200a700002c0f82405a09c180047
  | 7, 0, 12 => 0x2280580205a09c53804700002c0f80205a53413804700007c0302d04e1241f804700007c0302d13a0f807004700002c0f80605a0f8139e3700002c0302d0a6084020c7700002c0f80604a03802063700002c0f80607c69c07004700002c9780205a0f811004700000c0f80605a0f80703f700000c0586900c0b41f027700002c0103207c09c1c804700002c9e0060640f811004700002c1700605a09c020c770003dc0f80616a0f81383a700002c0f8061200881c8047
  | 7, 0, 13 => 0x2c0f80604a0c811004700007c0304c05a09c1f804700007c0302d07c09c0d004700002c0f8a200c0b413804700002c0f8062d20b41380a700002c0f8060c209c07004700002c0f86405a0f899863700002c0302518609c10804700002c0f80605a0f890804700002c0f8063c80f813804700002c0f85805a0f829804700002c0302d07c09c10804700002c0f8062400b411004700002c1683207c09c04804700002c0f8022f60f813804700002c030c107c09c108047
  | 7, 0, 14 => 0x7c3b00605a0f8cd804700002c030e607c09c10804700002c0f80605a0f893804700002c0f82d07c09cf4004700002c0f80604a4640700470003dc0f80605a0f82983a700002c0303e04e24c81804700007c3b00205a0f813804700002c0f80607c000020aa70004740f8ce05a0f811004700002c0f9e705a0f816004700000c0581f00c09416853700007c0305e0020b413804700002c0f80605a0f8f3004700002c0102d07c08898804700002c0f9e505a0f8a98047
  | 7, 0, 15 => 0x2c030e907c09c10804700002c0f80604a0380208b7000000058020b40f813804600002c0302d07c7ac1080470002ec0f80605a09c1f804700002c0f80616a0f807004700002c0102d0460f811004700002c0f80604a09c1c804700000c0581f1060b41f02770005f40f8060020b413804700002c0f88305a0f85d004700002c0f80205a0f811004700002c0f80604a11007004700002c0f9ea07c09cf4804700007c0304c05a24013804700002c7500205a0f8110047
  | 7, 1, 0 => 0x2c0f80611a0c813804700002c0f82d07c09cbf004700002c0f80605a0f8460e5700002c0f80605a09c090c7700007c0303e0a60e41f804700002c0302d3de09cf7004700000c0f80605a2401383f700002c0f80604a4781380470000000181f00c00416827600002c1e00605a0f811004700002c0302d1200881080470004740581f00c09407004700007c0300105a09c5380470000000581f00c09400004600002c0f82d07c09cf6804700002c0f80607c09cf60047
  | 7, 1, 1 => 0x2c0102d07c09c1d00f700007c0302d07c09cdb004700000c0581f00c0b44f027700002c0f82d04e0c0020bf700002cf900205a0f81380470000181683e2bc0841f804700002c0f80605a2785d004700002cf880205a0f813804700002c5100205a0c813804700007c030bc05a0f813804700000c0581f00c0b41f000700007c0302d07c09c85804700002cf802d07c09c10804700000c0581f00c0b4110c770004a00f8060460f813804700007c0302d13a240138047
  | 7, 1, 2 => 0x7c0118005a0f813804700002c0f80205a14c53804700002c0f8063ee09c8b004700002c0f80605a6b413804700002c0f8022fe0b413804700002cbe80607c0881c804700002c0f8063ec0f813804700002c3780207c09c1c80470005e80580205a0f813804700002c0f80605a240af004700000c0581f00c0b41f06d700002c0f80605a7d413804700002cfa00605a0f81380f700002c0f80605a410020c7700002c0f9f305a0f813804700002c0f80604a0b4910047
  | 7, 1, 3 => 0x581f00c03824804600002c0f82d07c09cfd004700007c0300105a09c02013700002c0f8061820f889804700002c0f80605a24023804700007c0302306424013804700002c1a02d07c03810804700002c0302505a09c10804700002c0f80607c1501c804700002c0f80616a24013804700002c0f80605a0f8139f9700007c0302d0466281380470007e00f80605a0f813804700002c3782d07c09c0480470004740f8ce05a61413804700007c0082d07c09c180047
  | 7, 1, 4 => 0x2c0f86405a09c318c770000181683e0a60841f804700002c0f98600c0b41380470002cc0302307c09c10804700000c0581f00c0b41394c70000b80302d07c09c1f804700002c0f87007c09c1c804700002c0f80605a0f899804700002c0f80605a3a007004700002c0f80607c40c07004700007c0300105a44c13804700002c0f80205a61413804700007c0102d04e0fc020c7700002c9e00205a0f811004700007c0302505a09c0d004700002c0112d05a0f8110047
  | 7, 1, 5 => 0x2c0f8060480b457804700002c0f80605a24029804700002c0f80204a0b41100470004a40581f00c09407004700000c0581f00c0b4138a7700000c0581f05a0f813887700002c0f8ea00c0f807004700002c0f92f23209c1c804700002c4c00605a0f82980f700002c0f80605a2e853804700002c0f80604a0381800470000000581f00c1300700460002687b81f00c0b41f027700002c0f80600209c1c804700002c0f80605a3a0bb004700002c0f80604a0b4938047
  | 7, 1, 6 => 0x2c0f8063f609c1c804700002c378a20040b413804700002c0f80605a4d011004700000c0f80605a5341383f700002c3480605a0f807004700002c0f80604a038020c7700002c0f80605a4e429804700007c320060020b413804700002c0f80605a09c021b2700002c0f8060460f80700470003dc0f88305a0f81383a700002c0f86505a09c020c7700002c0f80605a4c898804700007c0300105a09c0200a700007c030240020b413804700002c0f8063620b4138047
  | 7, 1, 7 => 0x2c0300205a0f813812700002c0302d07c15010804700002c0306605a09c020c770006d40f8060020b413804700002c0f82d07c14c10004700002c0f80605a0f8ff004700000c0581f1c61c81f027700002c1a02d12009c1080470007f40f80605a0f813804700002c0f8062080e48b004700007c030ca05a09c1f804700002c0102d07c09c020f0700007c030bc04a0b413804700007c0302505a09c85804700002c0f80605a7f013804700002c0f8060b409c538047
  | 7, 1, 8 => 0x2cf280205a0f813804700002c0302d04e24ca6004700002c0f80211a0b413804700002c0f80612009c81804700000c058060040b41f022700002c0f80605a0a4020c7700000c0581f05a0f813830700002c0303207c09c020c8700002c0302d05609c020c770003dc0f80605a2781383a700002c0f82d26c09c1800470003800581f0040b413804700002c0f8064020f8138aa700002c0f82d07c2e818004700002c0f80607c09d00004700002c0f9ff05a0f8138047
  | 7, 1, 9 => 0x7c0302d13a0f811004700002c0300105a09c10804700002c0302d04e24c53804700002c1683e04e24c43804700002c0f80605a09cdc804700002c0f8a20e00b413804700000c0f80605a0f81103f700002c0102d07c03800004700002c6a00605a0f849804700002c0f8270720c0020c770002284700605a0f813812700002c3802d07c09c10804700007c030b105a80c13804700007c0302d07c09c1f812700002c0f98b0040b413804700002c0f80605a09d010047
  | 7, 1, 10 => 0x2c0f80605a0f840804700002c0f80204a09c07004700002c0f85a07c09c18004700002ca180205a0f811004700002c032060640f813804700002c030b807c09d02804700007c0302d07c4101f80470004140f80612009c1c804700002c0302506409c0200f700007c0300105a09c0d004700002c0f8062760f807004700002c0f80605a0f902004700007c1280105a09c18004700002c9782d23209c10804700002c0f88305a0f807004700002c0f92f00c094070047
  | 7, 1, 11 => 0xc0581f00c0b41380a700002c0f82d07c09d05004700002c0f80604a0b499804700000c0581f00c09016827700002c0f80607c8241c804700002c0f8064100f813804700002c0f80605a09d03804700007c0302d1200381f804700007c031ba05a24013804700000c0580607c09c1c821700002c3480605a24013804700002c0102d07c08823804700002c0f80610a0b41380470000000f8060020b407004600002c0f92f0d60b413804700002cbe80605a0f8238047
  | 7, 1, 12 => 0x2c0f80616a0f811004700002c1683e04e24c1800470003dc0f80605a09c5383a700002c0f80605a53429804700002c0f8061cc52c13804700007c0302d07c09c50004700002c0302d07c66c0200f700002c0f80607c03906004700002c0f80618209c020c7700007c0102d04624013804700002c0f80605a27807004700007d0580605a24013804700002c0102d07c09c0200f700002c0f80605a31853804700002c0f80619609c1c804700002c0f85805a09c538047
  | 7, 1, 13 => 0x2c0f80604a4dc13804700002c0f80604824007004700007c3202d07c09c1f863700002c0f80205a62813804700002c0f80605a0f90800470006f00f8060020b413804700002c0f80205a0f88080470004a40f80605a46853804700002c0303605a0f811004700002c0f80604a08c07004700002c0f80607c0bc1c804700002c0f80605a0f907804700002c0311505a0f81380470008380581f00c8341f027700002c0f80607c1101c804700002c0102d07c088298047
  | 7, 1, 14 => 0x7c3282d07c09c1f804700007c0302d04e0fc020d770004140302d12009c10804700002c0316805a0f813804700002c0f82d07c31818004700002c0f80607c6341c804700007c0302d04e3541f804700002c0f8061be0f8070aa700002c0f88305a24013804700007c0300105a09c0200f700007c3b00605a0f829804700002c0f80605a0f843004700002c16827060084020c7700002c0f80207c4101c804700002c0f8061cc09c020c7700002c0f80605a0f9088047
  | 7, 1, 15 => 0x2c0f80605a03853804700002c0f82d07c21c07004700002c0302d19609c10804700002c0314305a0f81380f700002c0102d06409c020c7700002c0114605a0f811004700002c0f8064260f82980470003dc0f82d07c09c1803a700002c0f80605a24000004700007c0302507c0381f804700002c0f80605a038a6004700000c0581f04a0b413830700002c0f8061d209c020c7700002c0f8064240f81380470002284706505a0f813804700007c0302714e0e41f8047
  | 7, 2, 0 => 0x2d0d80605a0f880804700002c1a02d07c08810804700002c0f80607c09d0d00470008640581f00c0b41f218700002c0f8062760940700470000183302d07c09c1f804700002c0f80605a24036804700002c0f80605a2409f004700002c0f8061d20f843004700000c4500b0040b41f027700002c0f80619209c1c804700002c0f80605a0a50b804700002d0b00605a0f81380470004a40f82d07c46818004700002c0f80605a8541380470008500f80605a240138047
  | 7, 2, 1 => 0x2c0f8063760b413804700002c9e01f00c09407004700007c1f0270720c01f804700002c0f80605a3a011004700002c0f80607c08881804700007c030010d60b413804700002c0f80605a14d0e804700002c9e0060640f889004700007c0302d29a0381f804700002c0f80605a09c0221c700002c0302d07c0bc10804700002c0303e0440e40200f700002c0302d07c11010804700002c3480605a0f86f004700007c0302d07c0a41f80470000181682b07c09c1f8047
  | 7, 2, 2 => 0x2c0f80627e0f80000470003800181f00c0b41383f700002c0f80605a66510804700002c0f80605a0f910004700002c0f80605a0f90f804700002c0f80605a0f8788e5700002c0f80604e0e48b0047000228058020b40f813804700002c0f8e30e40f807004700002c0f8062fe0b429804700002c0f85205a0f813804700002c0f8061be240138aa700002c0102505a09c0200f700000c0581f00c0b4138bf700002c0f8060c209c1c804700002c0f82d07c09d0f0047
  | 7, 2, 3 => 0x2c0f80604a0f800004700002c0f8521cc0f813804700002c4c00605a09c5380f700002c0f8d405a0b053804700002c0f80604a1101c804700002d1202d07c09c1080470000181682714e0841f804700002c0f80605a88c13804700002c0f82d07c03818004700002c0f80605a0f844004700002c0f8064440f813804700002c0f80605a0f842012700002c0302d07c63410804700007c0302505a09c50004700002c0f83405a0f8af004700002c0f80605a324910047
  | 7, 2, 4 => 0x7c0302d07c09c1f804700002c0f80205a0f8898e5700002d1401f00c0b413804700007c030c107c09c1f804700002c0f80205a09ccd004700002c0f80205a0f889004700002c1682b0ac0f813804700002c0f80605a61429804700002c0f82d12009c43804700007c0302d0a60fc020c7700002c0f80605a0f913804700002c0f80605a09d13004700000c0f8060020b41f02770002cc0f80604609c020c7700002c0f80605a89413804700002c3480605a0f8110047
  | 7, 2, 5 => 0x2d1600605a0f811004700007c030e607c09c1f804700002c3780205a09c020c7700002c0f82d07c09d15863700002c0f80605a0380200a700002c0f80605a36453804700002c0f8060480b407004700002c0f80605a0f8ba004700002c0f80605a3341380470000000580205a0f811004600000c05a2a03e01816827700002c0303e01c0e41080470002284700605a0f813804700002c0302d19209c10804700007c0302518609c1f804700002c0f82d07c09d148637
  | 7, 2, 6 => 0x2c0f80205a67413804700002c0f88305a0f811004700002c0302d04e45810804700002c0f80605a03916804700000c0581f0040b41f053700002c540060dc0b413804700002c4c02d07c09c1800f700002c0f80628c0f807004700002c0f8e30e424013804700002c0102d07c08800004700002c0f83405a0f829804700002c0f82d04e29c10004700002c0302d0c209c10804700002cbe80605a088020c7700002c0f80624009c1c80470000b41f0270600841f8047
  | 7, 2, 7 => 0x3800581f00c0b429804700007c0302d1200881f80470000000f8060020b411004600002c0f82d27209c18004700002c0302505a11010804700002d1800205a0f813804700002c0f80607c03824804700002c0302d07c08917804700007c030e907c09c1f804700002c0102d07c09c0222e700002c0f80605a150020c7700002c0f80605a0f803804700002c0300205a24011004700002c0f80604a09ca0004700002c0f82d12009c1800470004740f8ce07c09c1c8047
  | 7, 2, 8 => 0xc0581f00c0b41f0ba70003dc0f80605a09c1d0bf700002c0f85204a0b413804700002c0f82d07c09c04804700002c0f80605a27811004700002c0f8060980f807004700002c0f82d07c36418004700002c0f80607c66c1c804700002c0f86505a0f842004700002c0f80611a0b42980470000081683207c09c1f804700002c0f80646209c1c804700002c0f87005a09c020c7700002c0f80207c09c1c804700007c0302d07c09c54804700002c0f82d0ac0f8138047
  | 7, 2, 9 => 0xc0581f00c09c1c8c7700002c0102d07c088020aa700002c0f80605a0f83f004700002cde07005a63c13804700002d1b0060640f81380470000000f80604808c13804600002c0f82505a03818004700002c0f80605a0f91a804700002c0102d07c09c02234700002c1e00607c09c1c804700002c0f8ea3400f813804700002c0309004e0e410804700002c0f80605a0f919804700002c0302d07c11c0200f700000c0581f00c0b49b027700002c0f80605a0f9190047
  | 7, 2, 10 => 0xc0581f00c1681f027700002c0302506409c10804700002c0102d04e0885380470002280580205a0f807004700002c0f80607c49c1a804700002c6a00205a0f811004700007c320b105a0f813863700002c0312005a09c10804700002c0f80605a09c51804700000c0f80604a00416827700002c0f8970040b413804700002c0f80205a0f891004700002c0f8061560b413804700002c0306605a0f8a7004700002c0f80604a03829804700002c0f80646e0b4138047
  | 7, 2, 11 => 0x2c0f80605a0f91d004700007c3b00605a09c53804700000c0581f00c8e416827700007c3b00605a2b013804700007c0302d0462402980470004a40f80605a0f88580470002284700604a0b413804700002c0f80605a0f84608b70004746702d07c09c10804700007c0302505a09c1f804700002c0302d07c09d1c004700002c0f92f0e00b413804700002c0f80605a0f8a5004700002c0f8061cc0f83f004700002c0f83605a0f829804700002c0f8061be0f8110aa7
  | 7, 2, 12 => 0x2c0f80605a62829804700007c0302d07c09d1f004700007c0300102c0b413804700002c0f80605a8f413804700002c0102d07c09c1080470000000f80600209c07004600002c0102d07c09c42004700002c0f80605a038020bf700002c0f80605a4600700470002cc0f8060020b413804700002c0fa3c05a0f8a9804700002c0f80605a48c29804700002c0f80605a0f91d804700002c0f80605a088a600470000000580204a0b411004600002c0f9a305a0f8138047
  | 7, 2, 13 => 0x2c0f80605a0f8ea004700002c0f82d07c09d20804700002c0f80205a0f893804700002c0f80605a3a0cc80470000185886605a0f813804700002c0f82d29a09c18004700002c0f80618609c24804700002c0fa4005a0f813804700000c0580605a0f813893700002c0f80604a51807004700002c0302d07c66c10804700002c0f80605a0f91f804700002c0f80605a08853804700002c0f8a20040b413804700002c0f82d07c08843804700002c0f80614c0b4138047
  | 7, 2, 14 => 0x2280580205a24013804700007c3b02d07c09c18004700007c0300105a09c10804700002c0f80204a09c1c804700002c0f80607c09d2180470003140f80605a0f81380470005f40302d07c0881f804700002c0f82505a15813804700002c0f80605a0f84200470001bc0102d07c09c1f804700002c0f80605a0f8a7004700007c0302d29a0881f804700002c0f80605a09c02242700000c0580605a09c108c7700002c0f80604a03824804700007c0300105a0f8070047
  | 7, 2, 15 => 0x2c0f80607c5441c804700007c3802d07c09c1f804700002c0f80607c038020aa70004a40f80605a4d88d004700002c0f80605a0bc020c7700007c0102d07c09c85804700002c0f80605a110020c7700002c0fa4405a0f81380470003dc0f80605a0f85d03a700002c0f82d07c08818004700007c0302d07c1501f804700002c0f80605a76813804700002c0f82505a09c04804700002c0f8e30e40f811004700000c0581f00c0b41f0c6700000c0581f0b00b41f0277
  | 7, 3, 0 => 0x2c0f80205a6b413804700002c0f81905a0f807004700002c0f80605a0f926a4c700007d2582d07c09c1f804700007c030b105a0f813804700002c0f80605a634020c7700002d2500605a0f811004700007c0302d4920f81380470009200f80605a24013804700002c0f80605a78413804700007c9782d23209c1f804700091c0580205a0f813804700007c0300105a09c1f804700002d2300605a0f813804700007c0302d07c09d22804700000c9481f00c0b41f11a7
  | 7, 3, 1 => 0x2c0f80605a4d807004700002c0fa5000c0b413804700002c0f82d07c09d27804700002c0102505a09c10804700002c0f80605a0f927004700002c0f8e32fe1c813804700002c0f87207c09c0207d70000000581f00c09407004600002c0f80605a0880200a700007c0309d07c09c1c804700002c0f8060480b41100470002b80580205a0f813804700000c0f80607c09c1c83f700007c0300105a24013804700002c0f80605a24057804700002c0303e0440e4108047
  | 7, 3, 2 => 0x2c0f8060500b413804700002c0f80601c0e4020c7700002c0f9860040b413804700002c0f80607c5781c804700002c0f80605a14ccd004700007c0300105a30c13804700002c0f80205a0f899804700002c0f80605a0f929004700002c0f80205a3a007004700002c0f80605a09c2480470003080f80605a09c24804700002c0f82d0a629c18004700002c0f80604a03800004700000c0581f00c0b41f00e700002c0f97f05a09c1800470009440581f00c0b4138047
  | 7, 3, 3 => 0x7c168270600fc020c7700002c0f80205a24029804700002c0f80604a0b442004700002c0f80607c5541c804700002c0f8060980b413804700000c0581f0040b4138a7700007c0302d13a0f891004700007c030250020b407004700002c0f8ea0040f807004700002c0302d07c0000200f700002c0302d044010078c7700007c030b11d20f813804700002c0f8063740f807004700002c0f83405a09c5380470009540302d07c09d2a004700007c0302307c09c022537
  | 7, 3, 4 => 0x181689d07c09c10804700002c0f80607c44c818e5700002d2c80605a0f813804700002c0102d3400f811004700000c0302d07c09c1083f700002d2c00605a0f813804700002c0f82d07c4cc16004700002c0f82505a08818004700002c0f80605a95c07004700002c0f80607c11c1c804700002c0f8020460f807004700002d2b00205a0f813804700002c0f8060b40f807004700002c0f80605a0f8ab00470003140f80604a0b413804700002c0f82d30a09c180047
  | 7, 3, 5 => 0x2c0f80607c14c1c804700000c0581f00c0b448027700002c0102d07c46811004700002c0f80605a97013804700002c0f89405a0f80e004700002c0f80605a62836804700002c0302d07c24c0700470002284700605a32c13804700002c0f80605a2405d004700002c0f80604e0380200a700007c0302d19609c1f804700002c0f80604809c07004700002c0f80605a0f92d8e5700002c0f80604a038020aa700000c0581f1a80b41f02c700002c0f80605a0f813a5a7
  | 7, 3, 6 => 0x2c9e00606409c020c7700002c0302d01c084020c7700007c0302d07c1101f80470000000581f00c00407004600002c0302d07c57810804700000c0581f00c0b49c827700007c030b104a0b413804700002c0f80605a98013804700002c0f80605a0f92f804700002c5401f00c09407004700002c0f8d400c09407004700002c0300205a0f81780470000192f02d07c09c1f804700091c0302d07c09d2e80470002280580205a0f811004700002c1700605a0f8160047
  | 7, 3, 7 => 0x2c030b507c09c10804700000c0581f05a0f813820700002c1a03e04e0e410804700002c0f80617c0f813804700002c0f8060b424013804700002c0305f05a0f813804700002c0f88d05a09c18004700002c0f85805a0f807004700002c0f80605a088020bf700002c0f80605a46011004700000c0581f00c0b41f0d9700002c0f83605a09c5380470003800581f05a09c18004700002c0f80605a0f930804700007c0302d07c0bc1f804700002c0f80605a0f84a8047
  | 7, 3, 8 => 0x2c0f80605a0f8af804700002c0f80605a33013804700002c0f80605a40453804700002c0f80605a52ccd804700002c3e00605a0f811004700002c0f80605a0f8ae004700002c0f8061d009c1c80470003dc0f80605a0f80703a70004740f8ce05a09c020c7700007c0302d07c6341f804700002c0302d07c11c10804700000c0581f00c0941680e700002c0f80205a52c13804700002c0302d31e09d31004700002c0f8062760b422004700002c0f86505a0f8138127
  | 7, 3, 9 => 0x2c0fa6505a0f813804700002c0302d07c14c10804700002c0f80605a66c020c7700002c0f80604a03826804700002c1700605a0f813804700002c0f82d04e02484804700002c0302d12009c49804700002c0f80205a09c020c7700002c0f80620829c1c804700007c030ce0020b413804700002c0f80635009c81804700007c0300105a0f811004700002c0f82504e03818004700002d3200605a0f813804700002c0fa6305a0f813804700002c1e00605a0f8408047
  | 7, 3, 10 => 0x181683e0440fc0200f700002cde00205a63c13804700007c030240460f813804700002c0102d07c9a413804700002d3400605a0f811004700002c1e00605a09c020c7700007c0303e01c0e41f804700002c3480607c09c1c804700002c0f8064ce0b413804700007c1682312009c18004700002c0f9e505a0f816004700002c0f82d4cc0f813804700002c0f8a200c0b42980470002cc0f80609808c13804700007c0302d19209c1f804700002c0f80605a344138047
  | 7, 3, 11 => 0x2c0113f05a0f811004700002c0f83e2080e418004700002c0fa6f00c0b413804700002c0f80604a14c1c804700007c0302d04e4581f804700002d3700605a0f813804700002c0f8064da0f807004700000c0581f00c0b4a6827700002c0f82d31409c18004700002c0f82d07c40418004700007c0302d0c209c1f804700002c0f80605a24063004700002c0f82d07c9b018004700002c0f85805a24013804700002d3580605a0f811004700007c0302d07c9a81f8047
  | 7, 3, 12 => 0xc0f87600c0b41f02770002600f8060020b413804700002c0f80205a03853804700007c0302505a1101f80470004a40f80605a2408d004700002ca180205a0f81380f700002c0302d4020f81380f700002c0302505a57810804700002c0f8061940b413804700002c0302d1d009c10804700002c0303e04e40c10804700002c0f8061ac0b413804700002c0f91e0e40f813804700002c0f80605a0f84b00470003dc0f80605a2401383a700000c0580205a0f8138227
  | 7, 3, 13 => 0x7c0302d07c0886c004700002c0302d4e409c10804700002c3206605a0f813863700002c0f80605a4d811004700002c0f80605a0f813812700002c3100605a0f813804700002c0f80605a0f93880470004740f82d07c09d38004700002c030250be0b413804700002c0f80605a65407004700007c0300107c09c07004700007c0302d07c42c29804700002c0f88307c09c1c804700002c0f80605a0f8b1804700002c0f82d0ac32413804700002c0102505a0f8110047
  | 7, 3, 14 => 0x2c0f80607c9d01c804700002c0f80605a0f882004700002c0f80607c0001c804700002c0f8060440e4020c770005980f80605a0f81383a70004f00303207c09c1f80470000181683e01c0841f804700002c0f80605a32c42004700002c0f8023760b413804700002c0f80605a0f939804700002c0302d07c3c41100f700007c0309004e0e41f804700007c6d8060020b41380470000000f80600209c1c804600002c0f80604a08800004700000c0581f00c0b41f0227
  | 7, 3, 15 => 0x2c0302d07c09d3c004700002c0f85205a0f8cd804700002c0f80605a44853804700002c0f80605a24007004700007c0312005a09c1f804700002c0f80605a0f84c804700007c030250020b411004700002c0f8064ee0b413804700002d3b00605a0f813804700002c0f80613c09c1c804700002c0f80205a43c138c7700002c0300204a0c813804700002c0f80204e0e48b004700002c0f80605a44ca60e5700002c4c00605a0f80700f700002c0302d4ea09c108047
  | 7, 4, 0 => 0x9e80581f00c0b413804700002c0f8064f20f813804700002c1b02d07c09c11004700002c1683e04e02410004700002c0302d07c09c47804700002c0f80605a4e407004700002c0302505a14c10804700007c0303e04e42c81804700007c030011be0b413804700007c0302506409c1f804700002c1700604a0b413804700002c010ca05a0c813804700002c0f80607c1b41c804700002c0f8060b40f811004700002c0f80605a44c538e5700002c0f82d07c44c438e57
  | 7, 4, 1 => 0x2c0f86405a0f813863700002c0302d07c24c11004700002c0302d07c08880804700007c0302d07c66c1f804700000c0581f00c0b4298a7700002c0f80605a0f93f804700002c0f82d07c0381000470002284700205a0f813804700000c0581f00c5fc16827700002c4182d07c09c1080470009f80f80605a0f93e804700007c0102d07c09c1f804700007c0302d07c09d3e004700002c0f80605a0f80f004700002c0f80604a58813804700002c0f8062089ec1c8047
  | 7, 4, 2 => 0x7c030020020b413804700002c0f82d07c44c180e570000f00302d07c09c1f804700002c0f80627e0f80700470002280581f00c0940700470000181689004e0841f80470000000581f00c18407004600002c0f82d04e6681800470000000300105a09c10804600002c0f80605a0f883004700002c0f80604e5301c804700007c718060020b413804700002c0f82d07c44818004700002c0f80604a46807004700002c0302d2a40f81380470003880581f00c0b4138047
  | 7, 4, 3 => 0x7c0300105a09c020e5700002c0f80605aa08020c7700007c0302d13a09c020c7700002c0f80604e29c1c804700002c0f83e04e21c1c804700000c0581f00c0b4c2827700002d4080605a0f813804700000c0f80605a09c1f8c7700002c0f86505a0f813804700002c0f80605a09c020d7700002c0f80228c0f807004700002c0302d07c00010804700002c0f80605a09d400c7700002c0302d044084020c7700002c4c00605a2401380f700002c0f8d405a240160047
  | 7, 4, 4 => 0x2c0102d07c09c02012700002c0f8062d209407004700002c0f8e307c09d42804700002c0302d07c1b410804700002c0f80604a0b413812700002c0f8a205a46413804700002c3100604a0b413804700002c0f80605a0f942004700007c0302500209c07004700002c0f85805a0f811004700002c0f8062d80f813804700002c0f82d5060f813804700002c0f80604a0f807004701607c030ce05a09c0200a800002c0f8061be0f8910aa700002c0302d13c09c108047
  | 7, 4, 5 => 0x2c0f80605a11024804700002c0306605a0f813804700002c0f80605a0f943804700002c0f89405a0f81600470003dc0f80605a0f81103a700002c0f80605a578020c7700002c0f8641d20f813863700000c0580205a0f811004700002ce082d07c08818004700002c0f8061820f816004700000c0581f05a0f829830700007c030b105a0f8c6804700007c0314d04e0e41f804700007c0302d04e0fc02286700000c0581f00c09416822700002c0f80611a09c020aa7
  | 7, 4, 6 => 0x2c0fa8905a0f813804700002c0102d07c08807004700002c0300207c0881c804700002c0f83e04e0e418004700002c0f80605a0f944004700002c0f80605a53407004700002c030df07c09c108aa700002c0f82d12009c10004700002c0f80605a0f814804700000c0581f0680b41f027700002c0f80605a48853804700002c0f8060463a007004700002c0302d0560f813804700007c0300105a09c16004700002c0f80604a0b482004700002c0f80605a2406c8047
  | 7, 4, 7 => 0x2c1683e04e21c10804700000c0581f00c23416827700007c3b00605a0f80700470003800180b03e01816827700002c0f80205a09c51804700007c0303e0440e41f804700002c0f80605a52c29804700002c0f80605a0f945804700002c0302d07c0880480470008380180b03e0181f00e700002c0f8060c2038020aa700002c0302d04e53010804700002c0f8a205a28413804700002c0302d07c08945004700002c0f80605a11c020c7700002c0f80616a09c020c77
  | 7, 4, 8 => 0x2c0f80605a0f849004700002c0f80607c088b8004700002c0f86404a0b413863700002c0f80205a0f91d004700002c0f80605a14c020c7700002c0f80606409c24804700002c0f82d07c48818004700007c0300105a09c0203a700002c0f80605a0f947004700002c0f82d51a0f813863700002c030661d20f813804700007c0102505a09c1f804700002c0f80605a0f946004700002c0102d07c14c0200f700007c0302312009c020aa700002c0302d04e29c108047
  | 7, 4, 9 => 0x2c0f86504a0b413804700002c0f80205a08853804700007c0302d07c49c8d004700002c0f8a60040b413804700002c0f8060980c81380470002940f8060460f813804700002c0f8060020f807004700002c0f80605a0f948004700000c0581f00c0941380e700007d4780605a0f81380470003080f80605a0f81380470000181694d04e0841f804700002c0f80604e0e40200a700002c0f8061820f813804700002c0f80604809c1c804700002c0f80605a49c538047
  | 7, 4, 10 => 0x2603b00605a0f81380f700007c0302d04e42d4a004700000c0f80605a08c48027700002c1683e04e0c010804700002c1a02d04e084020c7700007c0302d04e42ca6004700002c0f8061cc0f813804700002c0e80605a0f807004700002c0f80607ca4c1c804700002c0f8060fe0b413804700002c0102d12009c11004700000c0581f06c0b41f027700002c0f80205a684cc804700002cde00605a63c29804700002c7187207c09c10804700002c0fa9205a0f9488047
  | 7, 4, 11 => 0x2c0f82d07c49c18004700000c0581f00c0b41f101700002c0306604a0b41380470007380580605a0f81100470000181683e0440841f804700007c0302d04e42c53804700007c1683e04e42c43804700007c3b00605a24013804700002c0f80604e9ec1c804700002c0f80604e40c020c7700002d4b02d07c09c10804700007c6a00605a0f885804700002c0f80205a0f842004700002c510060040b411004700002c0f8a205a09c18004700002c0f80605a0f94a8047
  | 7, 4, 12 => 0x2c0f8061ec0b413804700002c0f80605a0f94d004700002c0f82504e0e418004700002c0102d0640f813804700002c0f80605a24011004700000c0581f00c0f882039700002c0f80605a0f94c804700002c0f80604a0b414804700002c0f8065300f813804700002c0f8061d20f813804700000c0581f00c0b4c5027700002c0302505a0ac13804700002c0f80605a0f8f5804700002c4c00605a0f81100f700002c0f8062fe0b407004700002cde29700c0b4138047
  | 7, 4, 13 => 0x7c5880205a0f813804700007c1683e04e42c18004700002c1a02d07c09d45004700002c0300205a0f82380470002280580207c09c1c804700002c0f80605a0f819804700002c0f80605a61407004700007c0302d01c0fc020c7700002c3480605a09c020c7700002c0302d04e0840200a700007c0302d07c5781f804700002c0302405a09c10804700002c0f80207c038020aa700002c0f80605a4e411004700002c0f80607c0380229b700002c0f9f005a0f8138047
  | 7, 4, 14 => 0x7c1689d0ac0f813804700002c0f80605a4cc53804700002d4f00605a0f813804700002c0302d07c09cd2804700002c0f82d07c4cc43804700007c0302d07c11c1f804700007c0300105a0c813804700002c0f8061120b41380470002280582d07c09c04804700002c0fa9d05a0f813804700007c030b507c09c1f804700002c0f80605aa7013804700002c0f80605a43c298c7700002c0f82d07c08810004700002c0f8060a60e48b004700002c0f85205a0f8298047
  | 7, 4, 15 => 0x7c0302d07c09d5203a700002c0f80605a32c13812700007c0302d04e0fd51804700002c0f80605a0f951004700002c0f80604a00407004700002c0f83405a0f807004700002c0f80604a0b413804700002c0f8061f60b41380470003080f80604a0b413804700002c0f80604e0e4020bf700002d5080205a0f813804700002c0f80604a3041380470000000581f00409407004600002c0f8065400f813804700002c0f80653e0f8138aa700002c0f80604a0b4490047
  | 7, 5, 0 => 0x2c1282d04e0c010804700002c0f80604a39813804700002c0f8061f63981380470002284700605a0f829804700002c0f80605a3f413804700002c0f8060760b413804700007c0302d07c14c1f80470002cc0f8060460f813804700002c0f80605a4ac13804700002c0f80604603853804700002d3400205a24013804700007c0302d12009c7e004700002c0f80205a09c24804700002c0f88305a09c020c7700000c0581f0040b41f00e700002c0faa505a0f8138047
  | 7, 5, 1 => 0x2c0f80605a09c0202a700002c0f82d07c09d54004700000c0581f00c09407004700002c0f80605a000020c7700002c0f82d07c4cc18004700002c0f82d1d003818004700002c0f8063ee0f807004700002c0f80611a0b407004700002c0302d07c09d53804700007cfa00605a0f81383a700002c0106e05a0f813804700002c0302d07c23c02063700007c0300107c09c1c804700002c0f8020980b41380470003800581f00c0b407004700002c0f80605a0f9530047
  | 7, 5, 2 => 0x2c0f82d12014c18004700000c0581f00c0b41399a700002cbe80605a0f81100470000d01683e04e0841f804700000c0581f00c0b41f1127000228058a20040b413804700002c3780205a0f813804700000c0581f05a09c53830700002c0f80605a53411004700002c0f8060d80b413804700002c0f80607c0386c8047000aa80f8060460f813804700002c0f80607c09d54804700002c0f80604a3a41380470005980580205a0f813804700002c0f82d07c09c5c8047
  | 7, 5, 3 => 0x2c0f80604a5dc13804700002c0f80605a0f82a004700002c0f82d0ac0f829804700002c0f80604a038bb004700002c0302d04e084020bf700002c0f83405a24013804700007c030010dc0b413804700007c0302d1d009c1f804700002c0f82307c03818004700002c0f80605a0f81a804700007c0303e04e40c1f80470007380180b0040b41f02770002ec0581f0040b413804700002c0f80605a0f955804700002c0102505a0c813804700002c0f80605a1b4020c77
  | 7, 5, 4 => 0x2c0f80605a49c020bf70001bc0f8060020b413804700000cea80b03e01816827700002c0f87005a0f813804700002c0102d07c57810804700007c0302d04624007004700002c0f82d07c14c04804700002c0f82d3f809c18004700002c0303207c09d56804700002c0f80605a09c0780a700002c0f8061be09c550c7700002d5602d07c09c10804700002c0f83605a0f807004700002c0f80207c14c1c804700000c0581f0040b448027700007c3b00605a0f8110047
  | 7, 5, 5 => 0x2c0f80626c09c1c804700002c0f80607c2e81c804700002c0f82d04e21c020c7700002c0fa4b05a0f813804700002c0f80605a62807004700002c0f80605a0f958004700002c0f82d07c09d57804700002c0f80607c488020aa700002c0f8060c20f80700470001a40302d07c09c1f804700002c0102d04e29c0200f70000180082d07c09c10804700002c0f82d07c09d57004700002c0f86505a32c13804700002c0f8060020b413804700002c0f80628c3a0070047
  | 7, 5, 6 => 0x2c0f82d29609c18004700002c010250dc0b413804700007c0302500209c1c804700002c0f80605a09d59804700002c0302d07c0881d00f700002c0f8c405a24013804700007c0302505a14c1f804700002c0f86405a0f8c686370002cc0f80604a08c13804700002c0302d07c44c498e5700002c0f8065640f8070047000ac40f80605a0f813804700000c0581f00c0f813839700002c0f87105a0f81380470002940f80605a0f82680470004b80f8ce05a0f8138047
  | 7, 5, 7 => 0x7c4182d07c09c1f80470003dc0580205a0f811004700002c0f85805a0f889004700002c0f8062fe0b411004700002c9e0061940c813804700002c0102d07c14c10804700002c0f83605a24013804700002c0302d07c09d5a004700002c0102d07c63c11004700007c0300105a43c1380470005e80580605a0f811004700002c1700205a0f813804700002c0fa3c05a0f816004700007c0300105a1c813804700007c0302d04609c6a804700002c0f80605a4108b0047
  | 7, 5, 8 => 0x2c0f80605a24080804700002c0f80605a09d5c004700002c0f87405a0f813804700002c0f80605a09c022b7700002c0300205a0f800004700002cbe80604a0b411004700002c0300205a088020c7700002c0f82d04e0c0020c7700002c3780204a0b413804700002c0302d07c09d5b004700002c0f80605a0f806004700002d5a80605a0f813804700002c0f8a20040b429804700000c0581f00c0b41f12270004400581f00c0b413804700002c0f8e30e409c020c77
  | 7, 5, 9 => 0x2c0f80605a0f8c3804700002c1702d07c09c16004700002c0f80605a0f95c804700002c0302d07c2e810804700007c0302d13c09c1f804700002c0f80605a038e2004700002c0303e04e24c1c804700002c0f8061204101c804700002c0f80604a0b42a004700007c0300105a09c02063700002c0306605a0f8c6804700007c0302d07c0001f804700002c0f80605a61411004700007c0302d0440fc020c7700002c0102d07c0881c804700002c0f8062280b4138047
  | 7, 5, 10 => 0x2c03027072084020c7700002c0f87004a0b413804700007c0302d07c1b41f804700000c0581f14401816827700002c0f80605a0f904804700002c0f8021940b413804700002c0f80605a48c6c804700002c0fabc05a0f813804700002c0f80605a72007004700002c0fabb05a0f813804700002c0f82d5740f813804700002c0102d07c09c17804700000c0580605a0f813821700002c0302d07c0f410804700002cde02d31e09c18004700002c0302d26c09c108047
  | 7, 5, 11 => 0x2c0f82d5820f813804700002c0f83405a0f811004700007c032c005a0f81383a700002c0f80205a0f813812700002c0f80607c3181c804700002c0f85807c09c1c804700002c0f85205a09c53804700002c0f80605a0f95f804700007c0300105a4641380470000f00302d07c09c0203a700000c0581f00c0b41f12770000181280105a09c10804700002c0325e05a0f813804700002c0f80607caf807004700002c0f80657a0b413804700002c0102d07c088568047
  | 7, 5, 12 => 0x7c0302d58809c1f804700002c0f90d00c0b413804700002c0f80605a038cd004700000c0581f00c09413839700002c0f8065860f813804700007c0300105a09c22004700002c0f80605a0f817804700002c0f82d01c29c18004700002c0f80604a30c22004700007c030df07c09c1f8aa700000c0581f0040b41f022700007c032c207c0381f804700002c0f80605a0f822004700002c0f9df0b00b413804700002c0305a07c09c10804700002c0302d056324138047
  | 7, 5, 13 => 0x2c0302d07c03820004700000c0f80605a0f81390b700002c0f80611a0b411004700002c0f80605a0f8c6804700002c0f80651a0f8138aa700002c0f80205a2400700470004740f8060020b41380470003800581f00c0b41100470004a40f80607c4681c804700007c0302d04e5301f80470000081683e04e0fd2a004700007c030b105a0f829804700002c0f80205a0f882004700002c0f80605a0f962804700002c0f80604a09c1480470003dc0f80607c09c1c83a7
  | 7, 5, 14 => 0x2c750060640f813804700002c0102d07c09c2100470000000580205a08853804600002d6380205a0f813804700002c0f82d21e09c180c770002940f80605a0f88d004700002c1e00605a0f81383a700002c0f82707245818004700002c0f80623e0b413804700002c0f8061d0038020aa700002c0f80605a0f820804700002c0302d58c0f813804700002c0102d07c088cc80470002284700605a09c53804700007c0302d04e29c1f804700007c1683e04e21c1f8047
  | 7, 5, 15 => 0x1f00c00407004500002c0f80604a5b81380470000000580205a0f842004600002c0f82d07c89c18004700002c0f80607c0381c804700002c0302d07c31810804700002c2c02d07c09c10804700002c0f8060980b429804700002c0f80628c0385380470001d80302d07c09c0200f700073805ac800c0b41f027700002c0f80604a08807004700002c0f8df0ac0f8138aa700002c0f8250e80b413804700002c0302517009c10804700002c0f80605a14c248047
  | 7, 6, 0 => 0x7c0302d04624011004700002c0f80605a0f935004700002c0f80205a09c6a804700000c0580604a0b413821700002c0f80605a240898e5700002c0f80607c410cf804700002c0302d07c0880200f700002c0f8061d20f8c6804700002c0f83605a0f81100470002280580205a09c020c7700002c0f82d59409d64804700002c0f80607c09c460aa700002c0f80605a0f847804700002c0f80607609c0203a700007c7187207c09c1f804700002c0f80605a240890047
  | 7, 6, 1 => 0x2c0facd05a0f813804700002c0f80204a0f80700470004a40302d07c46810804700000c0581f00c0b41f133700000c0581f00c0b47400e700002c0f80204e29c1c804700002c0f80605ab3013804700002c0f80607c03965804700002c0f82d0ac09c53804700002c0f80205a09c020d770002284702d07c09c1800470003dc0302d07c09c1083a700002c0f80605a1841380470000180102d07c0881f804700002c0f80605a0f8c9804700007c1683e04e0c01f8047
  | 7, 6, 2 => 0xc0581f00c0b4480537000b440581f0c80b41f027700002c0f94607c03818004700002c3b00605a0f81380f700002c0f80604a0b42200470007c44700605a0f813804700002c0f80611a09c07004700007c0300105a09c1800470003dc0f80605a0f89383a700002c0f80605a62811004700002c0f82d04e29c04804700007c0302d07c09d68004700007c0302d12009d67804700002c0f80605a0f813ace70002ec0581f00c0b42980470000181683e04e42c498047
  | 7, 6, 3 => 0x7c0302d04e0fc0200a700002c4c00607c09c1c80f700002c0f8d407c0b01c804700002c0f80205a0f814804700007c0302405a09c1f804700002c0f80605a0f969004700002c0102d0560f813804700002c3e01f00c09407004700000c0581f00c08c1f00e70000181f0270720841f804700002c0f80607c0d40203a700002c3300205a0f813804700002c0f80605a088c900470004a40f8060020b41380470002380302d07c09c1d00f700002c0f80604a0b4178047
  | 7, 6, 4 => 0x2c0f8065b40b413804700002c0f80604a63c07004700002c0f80605a0f96c804700002c9e0060640f813804700002c0f8061940b56c004700002c0302d07c03810804700002d6b80605a0f813804700002c0f80607c09c1a804700002c0f8065ac0b413804700002c0f80604a0b4c6804700002c0f80612009c1c804700002c0102d5aa0f813804700002c0f80605a0f96a004700002c0f80605a0f8ca004700007c0300105a09c020c7700002c0f8065a60f8138047
  | 7, 6, 5 => 0x2c0f80604a0c813804700002c3780205a0f817804700002c0f80607c3641c804700002c0102d04e29c10804700007c0302312009c07004700002c0f80605a0f96e804700002c0f82d07c09c3c804700007c5882d07c09c0206370003800180b03e00816827700002c0f82d07c8c818004700002c0102d07c0880480470003dc0581f00c09407004700002c0f80605a0f96e004700002c0f80627209c1c804700002c0f8a200c0b407004700002d6d80605a0f8138047
  | 7, 6, 6 => 0x2c0f80204a30c13804700002c0f80205a0f813804700002c0302505a0880200f700002c0f8021820f813804700002c1700605a0f829804700007c978060020b413804700002c0102d3420f811004700002c0f80604a0381c804700002c0f80205a14c020c7700002c0f80605a4c8cc804700002c0f80605a24091004700002c0f83e04e0e410004700002c0102d0940f81380470004740f8ce05a0f813804700002c0f80604a64013804700007c0302d13ab78138047
  | 7, 6, 7 => 0x2c0f8021cc0f813804700002c1e00605a0f813804700002c0302d12009c10804700000c0580205a0f81380f700002c0f87a05a0f813804700002c0f8060020b422004700007c0302d07c42c07004700002c6a02d07c0b010804700002c0f80605a0f8cd804700002c0102d07c09d70004700002d6f80605a0f813804700000c0581f00c0b4a5827700002c0f80605a21053804700007c030b507c09c0203a700002c0f80604a0b4c9804700007c1282d04e0c01f8047
  | 7, 6, 8 => 0x2c0f82d07c0b002117700002c0f80605a088cd004700002c0f80605a7d407004700002c0302d27209c10804700002c0f8061cc0f8cd804700002c0f80607c0387e004700002c0f80605a09c9a804700002c0f82d04429c18004700000c0581f00c0b4138c7700002c0f80605a0f87a004700002c0f80605a2e8020c770002280102d07c09c1f804700002d4b80605a0f811004700002c0f80605a0f971004700007c0302d07c038db004700002d7082d07c09c108047
  | 7, 6, 9 => 0xc059bc00c0b4c7827700002c0f82d07c21018004700002c0f80629a09c1c804700007c0302307c09d71804700002c0f80605a09c02286700002c4700205a0f811004700002c0f80205a24011004700000c0581f00c0b41f211700007c0302d04e0fc020bf700002c0302d07c36410804700002c0f8021d20f813804700007c0300105a08c13804700002c0f8061940b429804700002c0f80601c29c020aa700002c0f82d34266418004700002c0f80605a240938047
  | 7, 6, 10 => 0x2c1683e04e08804804700002c0f8060020c813804700002c0f8065ca0f813804700002c0f80604a038cc804700002d7200605a0f81380470000000581f00c0380200a600002c0f80605a0f82981270000000581f00c09007004600002c9e00604a0c813804700007c030b105a09c53804700002c0302505a03810804700002c0103e04e0881c804700002c0f8060b409c020c7700002c1683e04e08010804700007c0308d05a05c13804700007c0300105a09c9c0047
  | 7, 6, 11 => 0x2c0faeb07c09c1c804700002c0f8065d40f813804700002c0302d04e24c020c7700002c0f80607c0881c804700002c0f80604e0e4022e9700000c0581f00c0b4070a7700002c0f83e01c0c0020aa70004740f8ce04a0b413804700002c0302d07c09cc180470004140580205a0f811004700002c0302d07c0880222e700002c0302d5d00f813804700007c0302d12009c85804700002c0f80607c038022e7700007c3b00607c09c1c804700002c0f80607c09d730047
  | 7, 6, 12 => 0x2c0f87a04a0b41380470002cc0f8020460f81380470004f00f8060020b413804700002c0f80604a58829804700000c0581f00c0b577827700002c0f80604a0b4cd804700002d3786900c0b41380470002b80f80605a0f88d004700002c0faee05a0f813804700002c0f8f205a0f81380470000181689d0560f813804700007c5882d07c09c18004700002c0f80204a0b413804700007c0313b0020b413804700002c0faed05a0f813804700002c0f82d07c09d760047
  | 7, 6, 13 => 0x2c5100205a09c11004700002c0f80607c038022f3700000c0581f05a0f807030700002c0f80605a0f8d3004700002c0f86405a0f829863700002c0f80607c09d79004700002d7880605a0f813804700000c0581f00c09c1c916700002c0f8065e00f807004700000c0581f0a40b41f027700002c1e00604a0b413804700002c0f80605a318020c7700007c0102d07c14c1f804700002c0302d29a09c1080470000000581f04a03818004600002c0f85805a09c020c77
  | 7, 6, 14 => 0x16c0f8060020b413804700002cbe80205a0f811004700002c0f84c05a09c18004700002c0f8060a629c1c804700002c0f86505a0f829804700002c0f80605a14c020d7700002c0f8062fe09c1c80470004a40f80605a468020c7700002cde00605a63c6300470001d80302d07c09c10804700002c0f80605a14c6a80470003dc0f80605a09c1d0c7700002c0f82d04e12418004700002c0f80605a24099804700002c0f80605a0f8a8804700000c0581f00c0b5118277
  | 7, 6, 15 => 0x2c0f80605a09d7a804700002c0f8a200c0b411004700007c0302d13a0f813804700002c0f85607c09c020aa700007c4182d07c09c0203a700000c4508e00c0b41f027700002c0f80604624007004700002c0302d2bc29c10804700002c0f80604a09ccf804700000c0f80605a0f81383f700007c0302d26c09c1f804700002c0302d07c08810804700002c0f80605a0f96c004700000c05a2803e01816827700007c0302d07c2e81f804700002c0f80605a0f813af47
  | 7, 7, 0 => 0x2c0102d07c0380200f700002c0306605a0f829804700002c1682b1fc0f81380470002280580205a0f842004700002c0302d07cbe410804700002c030020b40f813804700002c0f80607c09d7c00470000000180b0040b41f022600002c0f80630a09c1c804700002c0f80205a0f82a004700007c030270720fc020c7700002c0102d07c08853804700002c0f80605a52c07004700007c0302d07cbdd7b00470000000580205a0f813812600002c0f80605a0f9410047
  | 7, 7, 1 => 0xf8060020f807004600002c0f8020020b413804700002c0f80604a0881c804700002c0f8061940b4000047000228470060b40f813804700007c0302d07c09d7d804700002c0f80605a038020c7700007c0305a07c09c1f80470007800581f00c0f807004700007c0302d07c4680219c700002c0f80605a0f8af004700000c0581f00c5181f00e700002c0f80605abe807004700002c0302d0560f82980470002ec0581f05a09c18004700002c0102d07c09c238047
  | 7, 7, 2 => 0x2c0f80605a0f97f804700002c0f83407c09c1c804700002c1683e2bc0c010804700002c0f82d23209d7f004700002c0fafd05a0f813804700002c0f82d07c97c18004700002c0f80604a3a007004700002c0f80605a0f97e004700002c0f80605a0f8aa804700002c0f80604a68407004700002c0fa8905a0f829804700002c0f80605a09c3e8c7700002c0f83e0a60e418004700000c0581f05a24013830700007c1e00605a0f81383a700002c0f80607c40c020e57
  | 7, 7, 3 => 0xc0581f05a0f813809700002c4c00605a52c1380f70000181683e04e24c1f804700007c0302d07c09d80804700002c0302d0a629c10804700002c0f80605a0f980004700007c0302d07c42c11004700002c0f80605a0f8d4804700002c1700605a09c53804700002cde00605a63c07004700002c0317f05a09c10804700002c0f80605a0f823804700000c0581f0040f813839700000c0581f05a1581f027700002c0f80616a0f81380470003800180b03e018168537
  | 7, 7, 4 => 0x583605a0f81100460000000580605a0f847804600002c0302d30a09c108047000018168270420fc020c7700002c0f8061820f829804700002c0f80611a09c1c804700002c0f82d1fc0f813804700002c0102d07c44c11004700002c0f80604a0b4d300470003800581f00c09c1c804700002c0302d07c14410804700002c0f8066060b413804700002ce90060640f813804700002c0f80605a3a014804700002c0f8066040b413804700002c0f8060b40f8038047
  | 7, 7, 5 => 0x2c0f8060460f814804700002c0f8d405a0f8a9804700007c3b00605a0f81380f700002c0f88e00c09407004700002c9e00607c09c21004700007c0302d07c3181f804700007c2c02d07c09c1f8047000c140f80605a0f813804700007c0300105a09c29804700002c0f80605a6b411004700002c4c00605a09c078c7700002c0f8d405a0b0020c7700002c0f80604a30c29804700002c0f80607cc101c804700002c0f80605a0f829804700002c0102d12009c0200f7
  | 7, 7, 6 => 0x2c0f80604a09c21004700002c1a02d07c09c1080470004140f80205a24013804700002c3200205a0f811004700007c031440020b413804700007c0302505a27413804700002c0302d07cc1c11004700002c0f8061be0b41380a700002c1683e0a60c010804700002c0f8061cc0f829804700002c0f80606418413804700002c0f80604a69c13804700000c0f80604a0b41383f700002c1702d07c09c18004700002c0302505a08810804700002c0f80660c0b4138047
  | 7, 7, 7 => 0x2c0f82d04e080020c7700000c0581f14400816827700002c0f8061d20f829804700002c0f80605a3a013804700002c0f80607c09c8180470004140581f00c09407004700002c0f80605a43c070c7700002c0f80601c0e48b004700002c0f85205a0f807004700002c0f80607c09d84804700002ce500607c09ca0004700002c0f83607c09c1c804700002c0f80605a09c53812700000c0580205a0f813821700002c0f80605a364020c7700002c0302d07cc20108047
  | 7, 7, 8 => 0x2c0f80605a41053804700002d2b00605a0f811004700000c0581f00c0b4d0999700002c0f80604ac3013804700002c0102d0640f82980470000000f80604a00407004600007c0330b07c09c1f804700002c0f80605a0f8d7804700002c0f80205a09c84804700007c0300128c0b413804700002c0f80205a32c13804700002c0f80604a0b4af004700007c0302312009c1c804700002d8500205a0f813804700000c0581f00c0b4110a7700002c0f80604a0c8220047
  | 7, 7, 9 => 0xc0581f00c0b41f084700002c0f80605a0390b804700002c0f80205a0f822004700002c0f82e05a0f816004700002c3302d07c09c02063700002c0f80631409c1c804700002c0f8ca05a09c18004700002c0102d07c088a9804700002cde0060dc0b413804700002c0308d05a09c10804700002c0f80607c4041c804700002cf880605a0f81380f700002c0fb0e05a0f813804700007ca780605a0f81380470003800580605a09c10804700002c0f80605ac34138047
  | 7, 7, 10 => 0x2c0f80605a9d413804700002d1e00605a0f81100470002284700605a0f807004700002c0102d07c088020f0700007c0302d07c0381f804700002c3480605a0f813804700002c0f8062920b413804700002c0f8066200f807004700002c0f90d0040b413804700007c0300108a0b413804700002c0f80604a0b423804700007c0314705a09c1f804700002c0f80205a0f817804700002c0f80604a2d413804700007c0300105a09c24804700002c0102d07c09d878047
  | 7, 7, 11 => 0x2c0f85205a24013804700002c0f82d07c41018004700002c0f80604a0b429804700002d8880605a0f813804700000c0581f00c0f8070aa700007c0102d04e29c1f804700002c0f8060b40f842004700002c4c05205a0f81380f700002cf280205a0f811004700002c0f80205a0f8c6804700002c0f80605a33407004700000c0581f05a0f811030700002c0302504e03810804700002c0f8d405a0f8ac004700007c0304c0020b413804700002c0f82d07c09c180127
  | 7, 7, 12 => 0x7c6702d07c09c02313700002c0f8060480f807004700002cbe81f00c09407004700002c0102d07c09c0000470002cc0f8060460f829804700002c0102d04e088020c770000181682312009c10804700002c0f82d12003818004700002c0302d07cc4810804700002c0f80605a05c13804700002ce900205a0f813804700002c750020640f813804700007c3b00605a52c13804700002c0f80611a038020c7700002c0f86405a09c53863700002c1b02d07c09c108047
  | 7, 7, 13 => 0x2c0f80604a03853804700002c030df0560f8138aa700007c3b00605a09c020c7700002c0fa7907c09c18004700002c0f80207c0381c804700002c0302d07c40410804700002c0f82d0ac0f807004700002c0f82d07c21c020e5700002c010230640f813804700002c0f80605a52c11004700002cde00205a0f811004700002c0f86505a09c53804700002c0f80205a32413804700002c0f88305a0f813804700002c0f80607c0380200a700000c0f8061620b41f0277
  | 7, 7, 14 => 0x2c0f80205a18413804700002c0f80607c71c1c80470002284700605a24013804700002c0f82d07c03804804700007c0302d12009c1f80470000000f8060020b413804600002c0303e2080e410804700002c0102d07c0880200f700002c0102d07c09d8b80470000000180b03e0181280e600002c1a02505a09c10804700007c0302d07c09d8b31570002600302d07c09c1f80f700002c0302d07c09d8a004700007c6a02d07c0b01f804700002c0302d31409c108047
  | 7, 7, 15 => 0x2c0302d05609c53804700002ce500207c09c1c804700002c0306605a09c53804700002c0f80205a09c8b004700007c0302d27209c1f80470000000580205a24011004600000c0581f00c0b413849700002c3780205a0f829804700002c0f80605a0f93a004700002c0f80604a12813804700002c0f80605a0f800004700002c0f80605a088020c7700002c0f80604a6c01380470009440180b03e01816827700002c0f80604a09c81804700000c0581f4a0018168277
  | 7, 8, 0 => 0x2c0f82714e0e418004700002cde00605a63c11004700002c0302d07c9a411004700002c0f80605a0f98c004700002c0f82d04e0c0020d7700002c1700605a0f88d004700002c0f80204a0b422004700000c0581f00c13016827700002c0f80628c24007004700007c0302d07c3641f804700002c0f80605a0f836804700002c0f80605a0f89f004700002c0f82d04e35418004700002c0102d07c09c10004700002c0f80605a0a453804700007ca780604a0b4138047
  | 7, 8, 1 => 0x2c0f8061be0f8138aa700002c0f8065840f807004700002c2c02d0640f813804700002c0f80205a0f969004700002c0f87005a0f829804700002c0f80605a4113d804700002c0f8062900f813804700007c0302505a0381f804700002c3480604a0b413804700002c0f80607c44c1c8e5700002c0f82507c03818004700002c0f80604e6681c804700007c1683e04e0801f804700002c0f80605a09c6d004700002c0f80607c4481c804700002c0f8e907c09c020637
  | 7, 8, 2 => 0x2c0f82d12009c04804700002c0f8a20040b407004700002c0102d0640f800004700002c3302d07c09c18004700002c0302d07cc6c10804700002c9e0020640f813804700002c0f80605ab101380470002ec0180b03e01816827700002c0f80604a44c07004700002c0102d07c03810804700002c0f80605a0f98d004700002c0f92f05a46429804700002c0f80212009c1c804700002d8c81f00c0b413804700002c0f82d0ac24013804700002c0f8060020b4298047
  | 7, 8, 3 => 0x2c0f80604a0380200a700002c0f80204a0c81380470002a00f8060020b413804700007c6a0060020b413804700002c0f82d07c09c43804700002c0f80618209c53804700002c0f8022400b413804700000c0581f00c0f829839700007c0302d07c4698f004700002c0f82d07c0a41800470002280580205a0f813812700007c0300105a09c020aa700002c1682b07c09c18004700007c0302d63a0f813804700002c0102d07c09d2a004700002c0f80605ac70138047
  | 7, 8, 4 => 0x2c0f82d07c09d9031f700002c0302d04e66810804700002c0f80605a43c110c7700002c0f8060440e48b004700002c0302d07c44810804700007c0302d29a09c1f804700002c0f85205a0f811004700002c0f8060460f82a004700002c1682714e0c010804700002c0f8061cc09c5380470003800180b03e0b413830700002c0f86400c09407004700002c0f80605a03802242700002c0f88304a0b413804700007c3b05205a0f813804700000c0580605a0f8af0217
  | 7, 8, 5 => 0x7c0302d29a24013804700002c0f8c107c09c18004700002c0f8061ce0b413804700002c0f80605a09d91004700002c0f8e30e40f813804700002c0f80605ac841380470006d40581f00c09407004700002c0302d07c57987804700002c0f82d0a60c0020c7700002c0f92605a0f813804700002c0f80205a0f8cd804700002c0f80604a0b40000470000081683e04e0881f804700002c3480605a0f82a004700002c0302d07c44c108e5700002c0102d0b40f8138047
  | 7, 8, 6 => 0xc940f80605a0f813804700002c0102d06409c53804700000c0581f0040b4138c7700002c0f80604a0b43680470004140f80605a24029804700002c0f80607c4881c804700002c0f82518609c18004700002c0fb2405a0f813804700002c0300205a0f811004700002c0f82d07c09c18004700002c0f83405a09c020c7700002c0f80605a0f991804700002c0f8061d209c53804700002c0f80628c0f814804700002c1e00205a0f813804700002c0102d12009c108047
  | 7, 8, 7 => 0x1e00605a0f81383a600002c0f80604a37c138aa700002c0f80605a24042004700002c0f80605a32c29804700007c0302d13a32413804700002c0fb2705a0f813804700002c0f8e607c09c18004700002c0302d04e0859300470002cc0f8060460f83680470002284700605a0f811004700007c030b105a0f807004700007c0302d07c0881f804700000c0580605a0f829821700002c0f80605a09c02013700000c0582e00c0b41f027700002c0fa9605a0f8138047
  | 7, 8, 8 => 0x7c0302d07c2e80203a700002c0f82d12008818004700002c0f80616a0f820804700002c0f80605a03824804700002c0f8062360b413804700002c0f8e907c09c18004700002c0f80605a09c0200a700002c0f8a200c09c1c804700002c0f8060480b413804700007c0302d07c44c858e57000ca80581f6520b41f027700002c0f80605a0f84d804700007c0302d65009c1f804700002d0d80205a0f813804700002c0303e04e0e410804700002c0f88205a0f8138047
  | 7, 8, 9 => 0x7c0302d0a629c1f80470002cc0f80604609c53804700002c0302d07c48810804700007c0317f05a09c1f804700002cde01f00c09407004700002c0f80207c0881c804700002c0f80605a0f949804700002c0f82d0ac0f811004700002c0f8060980b407004700002c0f806120038020aa700000c0581f00c32816827700002c0102d07c09c0232c700002c0f82505a09c43804700002c0f92c05a0f813804700002c0f80607c49c1c8047000cac0f80605a0f8138047
  | 7, 8, 10 => 0x2c0302d07c09d9780470000003b00605a0f81380f600002c0f8e304a1c813804700007c030b105a4e413804700007c030250020f807004700002c0f80605a3a022004700002c0f80613e0f813804700007c0302d02e09c020c7700002c0f80605a6842200470004a40f80605a0f997004700007c030b105a24013804700002c0f82d04e0c196804700002c0f80604a0380200f700002c0f82d07c0880480470004b80f92d05a0f813804700002c0f83605a09c020c77
  | 7, 8, 11 => 0x2c0f80605a09c0d004700000c0581f00c0b44800e700002c0f8060b40f813812700002c3780205a09c53804700002c0f80605a0f999004700002c0300204a0b411004700002c0f82505a09c18004700002c0f80605a32429804700002c0f80605a404020c7700007c0333105a0f813804700007d9800605a0f81380470002cc0580205a0f811004700000c0581f00c0b41f104700007c0302d30a09c1f804700007c0303e04e42c1c80470002ec0581f00c0b4070047
  | 7, 8, 12 => 0x2c0302d07c49c1080470005680f80605a0f813804700002c0133505a0f813804700002c0f80605a18429804700007c1683e0a60c01f804700002c0f80605a0f852004700002c1a00205a0f813804700002c0f8066680f81380470002cc0f82307c09c18004700007c0302505a0881f804700007c031b00460f813804700002c0fb3305a0f813804700002c5100605a09c10804700002c0f80604a23007004700002cbe80605a08853804700002c0f8062080e4020c77
  | 7, 8, 13 => 0x2c0f80607c09d9c004700002c0f8a20040b411004700007c0102d13a0f813804700002c0f80605a43c1380a700002c0f87005a09c53804700002c0302504e0e410804700000c0f80205a0f81383f700002c0f80604a1ac07004700002c0102d07c08810804700007c1a02d07c09c1f804700002c0f8066080e48b004700002c0f80605a14c8b0047000cdc0f8ce05a0f813804700002c0f87207c09d9b004700002c0f80605a1505380470002280580205a0f8138047
  | 7, 8, 14 => 0x2c0f95b00c0b41380470003800f80605a09c1f804700000c0581f00c0b4138d5700002c0f80605a37424804700002c0faac05a0f813804700007c0300105a09c8d004700002c0f80607c0a4020aa700002cbe82d07c08818004700002c0302b07c09c020aa700002c0f80607c4cc1c804700002c0f8061d00381c804700002c0fb3905a0f81380470000000580205a0f817804600002c0f80605a4601380470000000582e05a0f816004600002c0f8061820f88d0047
  | 7, 8, 15 => 0x2c0f80612014c1c804700002c0f80604837c13804700002c2902d07c09c0200f700002c0f80205a038020c7700000c0581f00c09c53839700007d9e00605a0f813804700000c0581f0ca0b41f027700002c0f80605a0f99d804700000c0581f00c0b4138d7700007c0316d05a0f813804700002c0f80605a0f99d004700002c0f80205a0f8af00470000181683e04e42c10804700007c0308d05a09c1f804700002c0f8e30e40f82a00470002280f8060020b4138047
  | 7, 9, 0 => 0x7c0302d07ccf81f80470000000f8060020b422004600007c0302d07c49c85804700002c0302d12057810804700007c0302500230c13804700002c0102d07c3c411004700007c0300105a0f813804700002c0f80611a0b4ba004700002c9e0060640f829804700002c0f80605a0f857804700007c0302d29a09d9e804700002c0f80605a09c3180a700000c0581f00c0941f00e700002c1700605a0f807004700002c0f82d07c15018004700002c0102d07c0881f8047
  | 7, 9, 1 => 0xc0580605a0ac1f027700002d1501f00c0b413804700002c0f82d07c63402063700002c0f80604a0c829804700000c058060cc0b41f027700002c0f8650b40f813804700002c0f80105a09c18004700002c0f80205a0f82380470000000581f00c09414804600002c0102d07c24011004700007c0302504e0381f80470002940581f00c0940700470004a40581f00c0f881804700002c0f8062400b429804700007c031690020b413804700002c0f80216a0f8138047
  | 7, 9, 2 => 0x2c0302d1d003810804700007c030b105a0f811004700002c0f80605a58413804700002c0f80605a44c638e5700002c0102d07c30c1100470008500f80607c09da0004700000c0581f07c09c1c830700002c0f80605a448020c770002b80f80605a0f856804700002c0f8062d40b413804700002c1e00616a0f813804700002c0f89400c09407004700007c1b02d07c09c1f804700000c0581f00c0b41f029700002c0f80605a09c0233f70004740f8ce05a0f8298047
  | 7, 9, 3 => 0x7c0303e2080e41f804700002c0302d12014c10804700002c0f81905a0f813804700002c1700605a2401380470000000f8060020c813804600000c0580605a09c53821700007c0302d31409c1f804700007c0302d07c4041f804700002c0302d07c24c020e5700002c6a02e05a0f81600470002280580204a0b41380470002b80580205a0f811004700002c0f8062d60b413804700002c0302d07c4cc10804700002c0f80205a0f829804700002c0f8061940b4070047
  | 7, 9, 4 => 0x2c0f80605a0f85b004700000c0581f00c3041f027700007c030240462401380470002380302d07c09c02012700002c0f8061824d813804700002c0fb4205a0f813804700002d3400605a24011004700002c0f80605a0f9a0804700002c0f80605a08824804700002d5a82d07c09c18004700002c0f80629609c1c804700000c0581f00c0b4298c7700002c0302307c03810804700002c0f80605a0f85a004700002c1e00605a0f829804700002c0f80605a0f8070127
  | 7, 9, 5 => 0x2c0f8062d63a413804700002c0f8060980b41100470000000581f00c0ec13804600002c0f80205a3a013804700002c0f80605a11053804700002c0f80207c09c81804700002c0302d07c09c7880f700002c0fb4507c09da2004700000c0581f00c09461827700002c0f80604a09c00004700000c0581f00c0b41f027700002c0103e04e0e40200f700007c0302d07c09c6c004700002c0f8066860f813804700002c0f80605a0f81e804700002c0f80605a0f85d0047
  | 7, 9, 6 => 0xd240f80605a0f813804700002c0f8066900f813804700000c0582d07c09c18021700000c0581f00c3981f027700007c030250020b41380470000000581f00c23407004600002c0f8062c40f86c804700002c0f80605a09c02167700002da380605a0f813804700002c1683e04e0240200f700002c0f80604e0e4020c770004140f82d12009c18004700002c0103207c09c020aa700002c0fb4605a0f813804700002c0f80605a0bc53804700007c030252da0b4138047
  | 7, 9, 7 => 0x580204a0c813804600002c0f80605a24013812700002c0f8066940b413804700002c0f8064720b413804700007c0102d07c0381f804700002c3480205a0f813804700002c0302d07c0880214270007380180b00c0b41f02270002ec0581f00c0b411004700002c0f80604a2c813804700007c0302d2dc24013804700002cde00631e09c1c804700002c0f8061be324138aa700002c0f82d19609c18004700002c0f80605a63453804700002c0f8060b40f8138047
  | 7, 9, 8 => 0x2c0f8066980f813804700002c0f8061be184138aa700002c0f82d07c0bc18004700007c0302d07c09da583a700002c0f82d07c11018004700002c0f9e205a09c020c770000000581f00c0f81a804600000c0581f00c0b448022700002c0f86405a0f807063700002c0f80605a5bc13804700002c0f80605a488020c7700000c0581f00c3a41f02770002cc0581f00c09407004700002d1e00205a0f811004700002c0f80605a95c13804700002c4700605a0f8138127
  | 7, 9, 9 => 0xf8060462400700460008500f80612009c1c804700002c0f80601c29c1c804700002c0f86505a0f807004700002c9e0060640f800004700002c0f80605a038020d7700002c0f80604e03824804700002c0f80204a0b429804700002c0f82d07c09da7804700002c0302d07c09c49804700002c0f80605a24082004700002c0f80605ad3813804700002c0f80605a0386a804700002c0302d29609c10804700002da680205a0f813804700000c0580205a0c81f0277
  | 7, 9, 10 => 0x7c0302d04e6681f804700002c0f80605a0f8138c0700007c0302d07c4481f804700002c0f80604a03810804700002c0f94305a0f813942700007c1682714e0c01f804700002c0f80604a2e013804700002c0f80617c0f811004700002c0302d04e084020c7700002c0f80609809c0700470005e80589800c0b41f027700002c0f82d07c63418004700002c0302d04429c0200f700002c5100205a09c0200f700002d1600205a0f813804700002c6700205a0f8110047
  | 7, 9, 11 => 0x2c1e08305a0f813804700000c0581f00c09416827700007c0102d12009c1f804700002c0302d0560f80700470000000f8020020b413804600002c0f80604a0b45d004700002c0f80605a49c020c7700002c0f80605a0f81386a700002c0306605a0f807004700002c0f80605a1100200a700002c0f80605a0f863004700002c0f80605a0f9a8004700002c0f85805a0f813804700007c0302d07c44c1f8e5700002c0f80604a0c800004700002c0f80601c29d658047
  | 7, 9, 12 => 0x2c0f80205a2781380470004a40f80605a0f88d004700002c0f80605a09da8804700002c1700605a0f811004700002c0f83e01c0e418004700002c0fac005a0f81386370004a40f8061820f88d004700002c0f86405a24013863700002c0f80205a51413804700002c0f80205a0f800004700002c0f80205a088020c7700002c0f82d19209c1800470003dc0f80605a0f81383a700002c0f80621e09c1c8c770004a40581f05a0f843804700002c0f85207c09c1c8047
  | 7, 9, 13 => 0x2c0f86505a2401380470003800180b03e0181680e700002c0f82d0c209c18004700002c0f80205a0f836804700002c0f8066a80f807004700002c0f80605a0f9a9804700007c0302d13a0f829804700002c0f86405a4e413863700002c1683e0440c00200f700002c0f80605a09c02172700007c0302405a08c13804700000c0f80605a0f82983f700002da900205a0f813804700002c0f80604a0381f804700000c5981f00c08c1f027700002c0f806112168138047
  | 7, 9, 14 => 0x2284700607c09c1c804700002c0f8060480c813804700000c0f8060020b413804700002c0f8022900f813804700007c0303e04e0e41f804700002c0f82d04e45818004700007c0302d04e42c020c7700002c0f80604a24007004700002c0fb5605a0f813804700002c9e00606409c53804700002c1e00605a27813804700002c0302d01c29c10804700002c0f8066160f813804700002c0f80605a0f9aa804700002c4c00205a0f811004700002c0f80604a168138047
  | 7, 9, 15 => 0x2c0f8061940b411004700002c0f80605a0f807004700002c0306605a24013804700002c0f82d07c09dac004700002c0f94305a0f813863700002c0f8061820f80700470002280580205a32c1380470000000580207c0881c804600002c0f80628e0b413804700000c0597d00c0b41f022700002c0f82505a11018004700002c0f8021be0f8138aa700000c0586f0040b41f027700002c0f80607c09dab8aa700007c0302d2e60f813804700002c0f80606409c0200a7
  | 7, 10, 0 => 0x2c0f80616a0f829804700002c0f80605a0f9ad804700002c0f80205a09ca6004700002c0fb5a05a0f813804700002c0f80605a24014804700002c0f80607c09cb800470000000582d07c08804804600007c0300105a09c07004700002c0302d05624013804700002c0f80605a0f9ac80470002940f8060460f807004700002c0102d2640f811004700002c0302505a09c49804700002c0f80604a30c07004700002c0f80605a0f9a58e570004740f8ce05a09c538047
  | 7, 10, 1 => 0x2c1683e01c0c010804700002c0f8061cc0f807004700002c0f80605a0f811012700002c0f80205a09c53804700002c1a02d07c57810804700002c0f80605a0f833804700002c0f80605a0f867804700002c0f89004e0e418004700002c0f80605a09dae804700007c0302d07c4881f804700002c0302d21e09c108c7700002c0302707245810804700002c2902d07c09c10804700002c0306605a4e413804700007dae0ce05a0f813804700000c0581f00c0b41f0547
  | 7, 10, 2 => 0x2c0f80604a0b41386a700002c0f92005a09c18004700000c0581f25e0b48c827700002c0f80605a4cc020c7700002c0f80604a0b463004700002c0f85804a0b413804700002c0f80605a0f9b0004700002c0f85607c09c1c804700000c0581f00c00416827700002c0f8066be0f813804700002c0f80605a0f834004700002c0f80605a66c538047000d780580205a0f813804700000c0581f0e00b41f027700002c9e03207c09c18004700002c010df05a0f8110047
  | 7, 10, 3 => 0x7c5100605a09c1f804700002c0f8d405a0f816004700002c0102d0640f80700470005984700605a0f81380470000181683e04e0841f80470003dc0f80604a0b41383a70002cc0f80607c09c7e0047000d8c0581f00c0b41f113700002c1683e04e24c5c804700002c0f83e04e0e404804700002c0f8061d20f807004700002c0f8066c40f813804700002c0f82506409c18004700002c0f80605a0f9b0804700007c0102d29a09c1f804700002c1e00605a09c538047
  | 7, 10, 4 => 0x58a20040b411004600002c0fae105a0f813804700002c0f82d0ac0f891004700007c0300105a0f822004700007c0302d04609c020bf700007c0302d12009db3004700002c0fb6505a0f813804700002c0f80604a0380e00470003800581f00c0b5b2027700002c0f806046038020c7700002c7180205a0f811004700002c0f80605a0f868004700007c032c207c09d67804700002c0f8061822401380470004a40f80604a0b48d004700002c4c00605a0f81380f7
  | 7, 10, 5 => 0x2c0f80605a3a029804700002c0f80607c40c29804700002c1e02d07c09c1800470004400180b03e01816827700002c1689004e0c010804700002c0f8061cc24013804700007c0302504e0e41f804700007c0102d07c0881f804700002c0102d07c088020e5700002c4c0061cc0f81380f700002c0314607c03810804700002c1a02d07c14c10804700002c0f82d07c66c18004700002c0f80604a0f81480470004a00580205a0f813804700007c0302d07c49c1f8047
  | 7, 10, 6 => 0x2c0f86505a0f811004700002c0f80605a088020d7700002c0102d07c0881600470000000f80605a05c13804600002c0f80604a0b407004700002c0103e04e0e410804700002c1685607c09c10804700002c0f80605a0886a804700002c0f82d07c09c10004700002c0302d07c09db4804700000c0581f05a09c180c7700002c0f80605a0f9b4004700002c0f80605a0f9158e5700002c0f80605a0f86c804700002c0f86405a0f811063700002c0f82d07c09db38047
  | 7, 10, 7 => 0x2c0f80619c09407004700002c0f87005a0f863004700002c0102d07c09d02804700002c1683e04e02410804700002db580605a0f811004700002c0fb6a0e40f813804700002c0f80607c41007004700002c0f80605a09c640c7700002c0f80205a09c0200a700002c0f80605a0f86e804700002c0f80624009c24804700002c0f80604429c1c804700002c0f8a200409c1c804700000c8281f00c0b448027700002c0f8020480b413804700002c0f8061d2240138047
  | 7, 10, 8 => 0xc0581f00c0b465827700002c0f8060481c813804700002c0302d07c09db7004700002c0fb6d05a0f813804700002c0f8a205a09c04804700002c0f80604a0b467804700002c0f8061d24e413804700002c3480605a0f829804700002c0f8063426641c80470002cc0f8060460f807004700002c0102d06424013804700002c0f80605a4ac07004700007c030010640f813804700002c1e08205a0f81380470000000580205a0f823804600007c6702d07c09db60047
  | 7, 10, 9 => 0x7c030df13a0f8138aa700002c0102d07c0880203a70000181282d04e0841f804700002c3780205a0f807004700000c0581f00c0b41f02f700000c0581f00c0b41f044700002c0302d0560f811004700002c0102d04e010078c770002280302d07c09cc1004700002c0306605a0f811004700002c0302d07c09db8804700002c0f88316a0f813804700002c0f80607c2101c804700002c0302d07c09db800f70002cc0581f00c23413804700002c0f80605a0f9b78047
  | 7, 10, 10 => 0x7c030250020b422004700002c0f8062f60f813804700002c0f88305a0f829804700002c0f80616a27813804700007c0302d07c4cc1f804700002c0f80605a53413804700007c0302d1d00381f804700002c0f80611a0f807004700007c0302d07c09db9804700002c0f80605a0f86f004700002c0f80605a09cc0804700002c0f80607c09db9004700002c4c00604a0b41380f700002c0f8d404a0b416004700002c0f8060b432c13804700002c0f83e0440e4180047
  | 7, 10, 11 => 0x7c030b107c09c1c804700002c0f87005a0f807004700002c010250640f813804700007c0302d13a09c53804700002c0f8066ea0f807004700007c0302d12014c1f80470000000f8060020b42980460002cc0f80604624013804700000c0f80605a09c5383f700002c4c01f00c09407004700002c0302d04429c10804700002c5100205a09c10804700002c0302d07c08802374700000c0581f00c0b41f18d700002c0102d07c09c1100470003800180b03e018168227
  | 7, 10, 12 => 0x2c0f82505a09c10004700002c0f80605a27829804700002c0f80605a0f9bc804700002c0f8061820f811004700002c0302d07c09dbc004700002c0f92f05a46407004700002c0f8ea0e40f813804700002c0f8060020b407004700002c0f80604a0b46c804700007c0302307c0381f804700002c348060460f813804700002c0f82d07c09dbb80470005680f80205a0f813804700002c0302d34266410804700002c0f82d6ec09c18004700007c3b00605a0f8138047
  | 7, 10, 13 => 0xc0581f00c0f807039700002c0f87105a0f807004700007c4700605a0f813812700007c0302307c24007004700002c0f80605a09c090e4700002c0faeb05a0f813804700002c0f80605a0f9bd804700007c3b0061cc0f813804700000c0581f00c0b464827700007c0300105a09c11004700002c0f80605a57853804700002c0f80604a30c11004700002c0337a05a0f813804700002c0f80605a0f811004700002c0302d07c21010804700002c0f8db00c094070047
  | 7, 10, 14 => 0x2c0f85205a52c13804700002c1683e0440c010804700002c0f95b0040b413804700002c0f8061cc0f811004700002c0f80605a0f97c804700007c030250020c813804700000c0580605a0f81100f700007c0302d07c7f81f804700002cbe80605a24011004700002c0f80604e0e424804700002c0f8db0d60b413804700002c3780205a24013804700002c0f80205a09c020bf700002c0f80605a0f813b7c700002c3482d0e40f813804700002c0f80604a0b46e8047
  | 7, 10, 15 => 0x2c0f80605a2402a004700002c0f8061be0f8298aa7000dfc0f82d07c09dbf004700002c0f80605a11c53804700002c0f80609809c1c804700002c0f8063120b413804700002c0f95d05a0f813804700007c0302d04e8081f804700002c0f80616a09c53804700007c1689d07c09c18004700002c0f80604a37c07004700002c0f80631230413804700000c0581f00c0b430827700002c0f80605aca013804700000c0f82d07c09c1803f700002c0f82d07c09dbe8047
  | 7, 11, 0 => 0x185882d07c09c10804700002c0f82d07c57818004700000c0581f00c09416844700002c0f80605a53029804700002c0f87005a24013804700002c0f8061d20f811004700002c0f85205a09c020c7700002c0f80605a09c02382700007c0100105a0f813804700002c0f8067020f81380470004b80580205a0f811004700002c0fb8005a0f813804700000c0581f00c0b413916700002c0e80605a0f813804700002c0f80605a3a000004700002c0303e01c084020aa7
  | 7, 11, 1 => 0x4140f80605a24007004700002d3400205a0f81380470000000580604a03810804600002c0f8e300c09407004700002c0f80605a0f87780470002ec0581f00c09c1c804700002c0f8060460f800004700007c0318005a0f813804700002c0f80605a14c53804700002c0f82d07c21c29804700007c0302d29609c1f804700002c0f82d07c0b1c1804700002c0f82d07c09cb0004700002c0f8062fe0b413804700002c0102d0640f811004700002c0f82d01c0c0020c77
  | 7, 11, 2 => 0x2c0f80205a58413804700007c0302d04e0fc020c7700000c0593c00c0c81f027700002c0f8060460f836804700002c0f80670a0f813804700000c0580605a0f807021700002c0f82d07c11c18004700002c0f8b507c09c18004700000c0581f00c24013839700002c0f80605a0f828804700002c0f8062dc0f807004700002c0f80600409407004700002c0102505a09c1100470000081683e04e0fc0200f700002c0f8061ce2d413804700002c0f80604e0e5c20047
  | 7, 11, 3 => 0x2c1a02d04e29c10804700000c0581f00c4801682770003dc0f8060020b4138047000e240581f00c0b41f027700002c0f80604e40ca6004700002c0f80605ae2029804700002c0f80605a32c07004700007c0300105a63c13804700007c3b00604a0b413804700002c0303e2bc0e410804700002c0338707c09c10804700002c0f80670c0f80700470002284700605a09c020c7700002c0f80604a038020e5700002c0302d04e12410804700007c0302d29a14c1f8047
  | 7, 11, 4 => 0x6f00302d31e09c1f804700002c0f80607c0a46c804700000c8e81f19c0b41f027700002c0f80605a0f879804700002c0f80604e40c53804700002c0f83e04e21c81804700002c0f80604e0e5c5004700002c0f80604a0b411004700000c0581f00c09419027700002c0f8d400c0f881804700002c0f80605a0f8788f0700002c0304c05a09c10804700002c0f8e30e40f829804700002c0f80605a5d0020c770000000580205a0f80000460000000580205a088020c76
  | 7, 11, 5 => 0x2c0f80205a0f85d004700002c0f80605a0f984004700002c0f80607c039a000470002cc0f8060460f811004700002c0f83405a0f813804700002c0f80604a03814804700007c0300105a09c1c804700002c0f8063220b413804700002c0f80605ae3813804700002c0f82d07ce35c6004700007c0302d53e0f81383a700002c0f80604a0b00700470004a40580605a0f849804700002c0f80628c038020c7700007c0302d07c09dc5804700002c0f82d07c14c180047
  | 7, 11, 6 => 0x2c0f80605a0f88999c70008380581f00c0f807004700002c1700607c09c1c804700002c0f80205a09c02167700002c1e00605a0f85d004700007c0302d01c29c1f804700002c3480605a09c53804700002c0f80204e0e4020c7700002c0f82d0ac09c020c7700000c0581f00c0b41f19b70002ec0580605a09c10804700002c0f80671e0f813804700002c0302d0560f87c804700000c0581f0040b41f027700002c0f88305a27813804700002c0f80205a4d8138047
  | 7, 11, 7 => 0x2c0f8020b40f813804700002c3780205a0f811004700002c0f82d1d009c18004700007dc882d07c09dc8004700002c0f80605a14c0200a700002c0f83e04e40c18004700000c0581f00c0b41f0f4700002c0f80611a0b413804700002c0f8060480b429804700002c0f82d04e024020c770003800581f00c0b413804700002d0d80205a0f829804700007c010250020b413804700002c0303e0a60e410804700000c0583c00c0b41f027700000c0580605a240138217
  | 7, 11, 8 => 0x2c0f80605a24017804700002c0f80605a24022004700002c0f80605a0f9cb004700002c9e0580640f813804700002c0f80672a0f813804700002c0f80605a0f99f004700002c5100205a0f811004700002c0f80605a32407004700002c0f80604a0b477804700002c0102d07c0880214270000000f80605a09c0d004600002c0f80604a0380203a700002c0f80607c09dca2f3700002c0f80605a09dc9804700002c0302d07c57811004700002c0f80605ae48138047
  | 7, 11, 9 => 0x2c0f80605a18407004700002c0102d07c09c49804700002c0f80605a0f9cc004700002c0f88305a09c53804700002c0f87005a0f811004700007c1683e01c0c01f804700002c3482d07c09c18004700002c0f80605a0f87c804700002c0f80605a0f9cb804700007c0302d21e09c1f8c7700002c0f80607c230070aa700007c030270724581f804700002c0f80604a09c07004700002c718690e40f813804700002c0f8c405a0f813804700007c2902d07c09c1f8047
  | 7, 11, 10 => 0x7c0302d44a09c1f804700002c0f80605a0f98900470002380302d07c09d70004700002c0f80605a240c6804700002c0f92f05a46411004700002c0f80605a0388b004700007c0300105a09ccc804700002c0f83605a0f813804700002c0f8060020b411004700002c0f80605a09ccc004700002c0f80605ab3007004700002c0f8067380f813804700002c0f80605a0f9cd804700002c0f8067340f813804700002c0f80605a0f9cc804700002c0f80619409c1c8047
  | 7, 11, 11 => 0xc0581f00c0f811039700002c0f80605a48c13804700002c0f80605a00053804700002c0f82505a14c18004700002c0f80605a4e4c6804700002c0f80604a0b479804700002c0f80607c09c1c812700002c0f80605a0f87f804700002c0102d21e0f811004700007c0302d02e0f813804700002c0102d04e084020c7700002c0f82d07c08957804700002c0102d0e40f8110047000e7dcf01f00c0b41f027700002c0f80605a0f9ce804700007c0302d046240138047
  | 7, 11, 12 => 0x2280580205a0f829804700002c0f82d07c09dd0804700000c0581f1e40b41f027700002c0f80605a1b453804700000c0581f0040941682770000000102d07c0881f804600002c0f80607c4101c804700002c0f83404a0b413804700002c0f80605a0f813838700002c0f80604808c13804700002c0f80605a0f880804700002c0f80205a0f863004700002c0f80205a0f9a8004700002c030e607c09c0200f700002c0302d07c09dd022e700002c0f80605a0f9360047
  | 7, 11, 13 => 0x2c0f80609808c07004700002c9e0060640f807004700007c0309d07c09c020aa70004a40f80205a0f88d004700007c0314607c0381f804700002c1700205a0f811004700002c0102d07c08802063700002c0f80605a0f9d1004700002c0f8061200381c804700002c0f80605a210020c770003dc0f80205a0f81383a7
  | 8, 0, 0 => 0x1607c0302d07c09d31004820a02c0f80605a0f829804801607c0302505a24013804801607c0302d29a0f81380480160181683e2bc09c10804801607c0102d07c09ca9804801607c0335405a0f813804801607c0302d07c09d8b004803e0181683e23209c1f804801607c0302d07c09c0e004801607c0302d07c09dc6004801607c0303e04e14c1c80480169580f80605a0f813804801607c0302505a09c1f804801607c4700605a0f829804801607c1683e04e0e4180048
  | 8, 0, 1 => 0x166f00f80205a0f81380480160181683e04e14c10804801607c1683e04e66418004801607c0302d1cc0f813804801607c030ce05a0f813804801607c0302d07c09dd1804801607c9780605a09c020c7801607c0314607c09c1c804801607c0302505a30c13804811402c0f80605a0f811004801607c0302d1820f813804800002c0f80205a0f807004723a07c0302d07c09c1f804801607c0302d07c46811004801607c0302d07c09c0219c801607d1e00605a0f8138048
  | 8, 0, 2 => 0x1607c0302d74e0f813804801607c0302d07c09dbf004801607c0302d04609c020c7801607c030b105a0f81380480165f40f80605a0f829804800002c0f80205a240138047016e980f80605a09c020c7801607c0302d74a09c020c7801607c0302d1d20f813804800002c0f80605a0f8898e5701607c0102d07c09c0200f801607c0302d7480f813804800002c0f80605a09ccd004700002c0f80605a0f889004700002c0f82d04e29c18004700602c0f80605a0f8070048
  | 8, 0, 3 => 0x162600f8061cc0f813804803e0181683e04e0fc020c780160181683e04e0852e804825207c0302d07c09c1f80480166f00f80605a63c13804801607c0302d07c9a4138048016018a302d07c09c1080480162600f80605a0f813804800000c0581f00c0b41f053701607c0302d07c14c53804801607c0302d7500f813804803e0181683e04e0c01f804801607c0317f05a0f813804801607c0302d2ee0f813804801607c0302d07c038bb00480160186f82d0560f8138048
  | 8, 0, 4 => 0x160181683e04e08587804801607c030df05a0f813804801607c0302d12009c07004801607c0302d07c0b0020e5816607c0302d0460f813804801607c030ce04a0b413804801607c0302d34209c53804801607c0302505a0f811004801607c0302d07cea413804801607c0302d07c41013804801607c0302d2640f813804800602c0f80605a24013804800602c0f80605a0f813822801607c0313f05a0f811004801607c6d80605a0f813804800002c0f80607c09c1c8047
  | 8, 0, 5 => 0x1607c3200605a0f829804800002c0302d07c09c10804701607c0303e04e0e4020aa8016eac0f80605a0f813804801607c7180605a0f813804801607c169a107c09c18004801607c0308d05a0f813804801607c030ca05a0c81380481c002c0f80605a0f813804823a07c030ce05a0f813804801607c0302d07c09db8004803e4bc0302d07c09c1f804875402c0f80605a0f813804801607c0302d07c44c2980480164f00f80605a09c020c7800002c0f80605a0f8910047
  | 8, 0, 6 => 0x3e0181682307c09c1f804801607c0302507c09c0700480063dc0581f00c0b41f027811407c4700605a0f813804801607c0302d07c09d2d804800002c0f80605a0f89380471ee02c0f80605a0f85d004801607c0337505a0f813804801607c0302d07c09c020e5800602c0f80605a0f8c7827801607c0303e22609c81804801607c6a00607c09c1c80480162600f80604a0b413804801607c4700605a09c53804800002c0f8a200c0b413804701607c0300205a0f8138048
  | 8, 0, 7 => 0x160181683e04e084020aa801607c0302d07c09c02012801607c030251be0b413804800007c0302d07c09c85804701607c4702d07c09c18004801607c0302d07c09c14804801607c0302d75a0f813804800602c0f80605a0f813839803e0181682307c24013804801607c0302d07c09c16004801607c0302d07c09c023ac820a02c0f80605a09c53804801607c6d80604a0b413804800002c0f80604a09c1c804701607c0302d07c09d71804800002c0f80205a0f8110047
  | 8, 0, 8 => 0x1607dd700605a0f813804800002c0302505a09c10804716602c0f80205a0f813804801607c7180604a0b413804801607c0302d07c09c02117827807c0302d07c09c1f804801607c0302d04e14c020c7801607c0302d07c08807004801607c0302d07c09c0203a80160185c02d07c09c10804801607c0302d07c09d8f004801607c031ea05a0f813804801607c0302d07c09dd0004820a02c0f82d07c09c1800480163500302d07c09c10804800602c0f80605a0f8110048
  | 8, 0, 9 => 0x1607c0302d07c09d9b004800000c0581f00c0b4138a7701607c0302d07c14c0224c801607c033b005a0f813804800602c0f80605a0f813999801607c0338605a0f813804801607c0302505a09c020e5801607c0302d07c14c0200f800002c0f80605a0f899804700002c0f80605a3a00700470165f40f80605a09c53804801607da280605a0f813804801607c0302d2dc0f813804801607c0300204a0b41380480166f00f80605a0f829804801607c0302d07c09dd78048
  | 8, 0, 10 => 0x1607c1683e04e29c18004801607c0302d7620f813804801607c7180605a0f82a004801607c0302d07cbdc1380480165f40f82d07c09c18004801607c0302d12009c1100480161f00f80605a0f807004801607c0332905a0f813804801607c0302d07c09da0004801607c0302505a09c16004801607c0314605a09c020c7800002c0f8060460f807004742802c0f80607c09c1c804801607c0102d07c09c10804801607c3202d07c09c02063800002c0f80605a240298047
  | 8, 0, 11 => 0x1607c0302d07c0381c804801607c0302d3200f813804801607c0302d0640f813804801607c0302505a09c0203a801607c0102d07c24013804801607c0302d22609c53804801607c1683e22609c43804801607c6a00605a0f88980481ee02c0f80605a0f807004801607c0302d22609ca6004825c02c0f80605a0f813804801607c0302d07c63c07004801607c0302d07c09ccd004841c02c0f80605a0f813804800000c0581f05a0f813830701607c0102d07c09c1f8048
  | 8, 0, 12 => 0x1ee02c0f80605a240138048016a840f80605a0f813804801607c1683e22609c18004801607c0302d07cecc13804800602dcf01f00c0b41f027800002c0f80605a09c020c7703e0181683e04e14c1f804801607c3200605a09c53804801607c0302d07c09dd9004800002c0102d07c09c0200f701607c0102d07c30c13804811402c0f80607c09c1c80481c000c0581f00c0b413804801607c0303e04e4681c804800002c0f80605a52c13804701607c0302d07c09d900048
  | 8, 0, 13 => 0x16ed80f80605a0f81380480160181683e04e46810804801607c0302d76a0f81380480160d00302d07c09c10804801607c0302d07c09c2a004801607c0304c05a08c1380480164f00302d0640f813804803e018a302d07c09c1f804801607c3202d07c09c18004801607c0302d7680f813804801607c0306e05a0f813804801607c0302d12009c1c80480165f40302d07c09c11004800002cde00605a63c1380470169a00f80605a24013804800602c0f80605a6841f0278
  | 8, 0, 14 => 0x1607c5100605a0f813804801607d1e00205a0f8138048016ee40f80605a0f813804801607c0302d07c09c02142801607c0302d04e010550c7839c00c0581f00c0b41f027801607c0302d07c09db3004801607c0302505a0c8138048016ee00f80605a0f81380480161bc0f80605a0f813804800002c0f80605a03853804703e0181683e04e0fd7b004801607c0302d76e0f81380482cc02c0f80605a0f813804811402c0302d07c09c10804801607c0302d07c038cc8048
  | 8, 0, 15 => 0x1607c0302d0e40f813804801607c0302d04e29c0200f800002c0f82d07c03818004701607c0302507c09c1c804801607c0302d07c14ce5804801607c6700205a0f813804873e02c0f80605a0f813804800002c0f80605a43c138c7701607c0316205a0f829804800002c0f80604e0e48b004701607c030df05a32413804800002c0f85205a0f81380470166f00f80605a09c53804801607c0302d07c57810804801607c6a00605a09c020c7800602c0f88e00c0b41f0278
  | 8, 1, 0 => 0x1607c0302d07c14c10804801607c0302d07c63c11004801607c1700605a0f813804801607c0302d07c09ccf804801607c0302d07c09c0206380000000580205a0f811004601607c0302d7760f81380480166f00f82d07c09c18004801607c030250dc0b413804801607c0308305a0f81380480002284700605a0f813804777402c0f80605a0f813804800007c0302d07c09c1f804701607c0302d21e0f813804816602c0f80605a0f82980480064140581f00c0b41f0278
  | 8, 1, 1 => 0x1607c0302d1d00f807004801607c0302d07c14c1f804800002c0f82d0ac0f813804701607c0302d3420f807004816602c0f8060460f813804801607c0302d07c0881c80480160181282d07c09c10804843200c0581f00c0b41f02780162600f80605a0f8cd804800002c0f82d12009c18004700602c0fac800c0b41f02780162600f80205a0f81380480161bc0f80604a0b413804800002c0f80628c0f80700471ee02c0f80605a0f811004801607c1683e04e0c00200f8
  | 8, 1, 2 => 0x1607c0302d07c09dab804801607c0302505a1c813804823a02c0f80605a0f813804801607c0302d07c24029804801607c0302d07c08856804801607c0302d07c09c0208b803e0181683e04e0fc020aa800602c0f80605a0f8138a7803e0181682307c09c0203a800002c0f82d07c09c04804700602c0f80605a8341f027801607c031dd05a0f813804801607c0302d07c09c17804801607c0302d07c09c22004800002c0f80207c09c1c804700602cbe81f00c0b41f0278
  | 8, 1, 3 => 0x1607c0302505a09c02063801607c0302d07c69c13804801607c0302d34224013804801607c4700605a0f807004801607c0302d07c09c43804800007c0302505a09c1f804703e0181683e04e0fd2a004801607dde00605a0f813804801607c0302d07c30c29804800602c0f80607c09c1c804825202c0f80605a0f816004801607c0302d07c09d56804801607c010df05a0f813804801607c0302505a43c13804803e3500302d07c09c1f804801607c0302d07c09cc68048
  | 8, 1, 4 => 0x2c0f80605a684cc804720a02c0f80605a0f807004801607c0102d07c09c020e5801607c0302d07c09da2004800602c0f80605a0f889827801607c0302d07c09c21004800002c0f80605a08853804700002c0f8a20040b4138047016b1c0f80605a0f81380480160181683e04e0880200f800002c0102d07c09c10804701607c0302d07c088cc804801607c7180205a0f813804801607ddf00605a0f813804801607c0302d07c09c023bd801607c0303e04e0381c8048
  | 8, 1, 5 => 0x1607c0102d07c09c16004800602c0f86400c0b41f027801607c0302d16a0f813804801607c0302d07c09c0231f800602c0302d07c09c10804825202c0f80605a0f813804801607c0302505a09c22004811402c0f80605a09c020c7800002c0f80605a0f842004725202c0f8061820f813804801607c0302d04e468020c7801607c0302d6180f813804801607c0302d07c09c18004816602c0f80605a0f836804801607c0302505a46413804801607c718060e40f8138048
  | 8, 1, 6 => 0x1607c0302d07c09d5200480160181683e22609c49804801607c0302d07c09de1004801607c031f707c09c1c804801607c0302d07c09d26804878202c0f80605a0f81380480160181683e04e03810804801607c0302d04e29de0004800002c0f80607c038020aa701607c0302d77e0f813804801607db500605a0f813804823a02c0f80604a0b413804800002c0f82d07c08818004701607db580605a0f813804801607c4700605a24013804801607c0302d07c09d0c0048
  | 8, 1, 7 => 0xc0581f00c0b41f00e701607c0302d07c03853804801607c9780605a0f81380480000000581f00c09407004601607cfa00605a0f813804801607c0302d07c09c023c4801607c0102d07c09c0203a80165f40f80605a0f807004801607c030ce05a0f829804801607c0302d5aa0f813804878602c0f80605a0f813804800007c030b105a0f813804701607c0302d0560f813804820a02c0f80605a24013804816602c0f80605a09c53804801607c0306605a0f8138048
  | 8, 1, 8 => 0x1607c0302d07ce9413804801607c7500605a0f813804801607c033c505a0f813804801607c0302d3420f811004801607c0302505a09c18004800002c0f8060980b413804703e0186f82d13a0f813804801607c0302d0940f813804816602c0f82d07c09c18004801607c031b005a0f813804801607c0302d07c09c8180480161bc0f80605a0f817804801607c0302d07c09ccd804801607c0302d04e29c10804800002c0f80605a09c24804701607c0302d07c09c023748
  | 8, 1, 9 => 0x3e0181683e04e4681f804865402c0f80605a0f813804800602c0f80605a0f81380f80165f40f80605a24013804801607c0302505a09c020c7811402c0300205a0f81380480162600f80605a0f829804801607c0302d04e29c1f804801607c0302d0460f813804801607c0302d07c09d70004800602cde01f00c0b41f027801607c0303e04e0e48b0048016e980f80605a0f813804801607de380605a09c020c7825202c0f80604a0b413804878c02c0f80605a0f8138048
  | 8, 1, 10 => 0x1607c030df05a0f829804801607c9780604a0b413804801607c0303e04e0881c804801607c1683e04e0c01f804801607c0102d0640f813804801607c4700605a0f811004800002c0302d07c57810804701607de400605a0f813804825c02c0f80205a0f813804801607c0302d3980f813804800002c0f80607c14c1c804701607c0302d07c44c07004800000c0581f00c0b448027711407c0302d07c09c1f804801607c1683e04e0c01080480002ec0581f00c0b4138047
  | 8, 1, 11 => 0x2c0302d07c14c10804701607c7180605a0f829804800002c1700605a0f813804779202c0f80605a0f81380480166f00f80605a0f863004801607c0302d12044c13804801607c0302d07c09d06004800002c0f80205a09c020c770164f00f80605a0f813804801607c0312d05a0f813804801607c6702d07c09c02063820a02c0f80605a0f811004801607c1683e12009c1800480160181683e04e08502804801607c3200605a0f807004801607c0313b05a0f8138048
  | 8, 1, 12 => 0x3e0181282d07c09c1f804801607c0303e31e09c1c804801607c3200605a4e413804823a02c0f8ce05a0f813804800602c0f80605a09c020c78016018169ef07c09c10804801607c032c005a0f813804801607c3200605a24013804801607c030df05a0f8138aa80160181683e04e08810804801607c0302d07c14c020e5801607c0302405a24013804801607c0302505a08c13804879402c0f80605a0f813804801607c0300205a0f829804801607c1683e18609c180048
  | 8, 1, 13 => 0x1607c030ce05a09c53804801607c0302d07c08853804801607c5100205a0f81380480166f00f80605a0f807004801607c0313b04a0b413804800002c0f80605a0f813812701607c1683e04e0c1c6004801607c0102d07c09c02142801607c0302d04e038020c7801607c0302d07c5781380480165f40f80605a0f81100480161bc0f80205a0f813804801607c0302d07c0b029804800002c0f8061940b41380471ee02c0f80607c09c1c804801607c16aca07c09c180048
  | 8, 1, 14 => 0x1607c0102d0e40f813804801607c0302d07c14c0203a800002c0f80605a24007004701607c7182d0e40f813804801607de580605a0f813804801607c0302d07c09c02313800002c0f80605a0f88200470164f00f80604a0b413804801607c0302d07c09c2380480163501700605a0f813804801638c3480605a0f813804801607c0302d07c0380200f811402c0f80605a0f842004801607c0314305a0f813804801607c718060460f813804800000c0581f00c0b41f0227
  | 8, 1, 15 => 0x162380302d07c09c0200f801607c0302d12009c0200f80160181683e04e0e410804801607c0305805a0f813804801607c0102d07c09c02063801607c0302d07c44c11004800002c0f86405a0f81386370162600f80605a09c5380480166f00f80605a24013804800007c0102d07c09c1f804701607c6702d07c09c1800481ee02c0302d07c09c10804801607c0302d07c09c2980480160181683e31e09c10804801607c0302d07c23007004801607c0102d21e0f8138048
  | 8, 2, 0 => 0x1607c0302d07c09d7b004801607c3200605a0f811004800607c0302d07c09c1f804801607c0102d07c46413804801607c0302d07c09d40004801607c0302d07c09d2e804801607c1683e04e0c1bf0048016f300f80605a0f813804800002c0f80604a0f807004701607c0314605a0f813804800002c0f80604e29c1c804700002c0f86505a0f813804700002c0f80605a09c020d7701607c0303e04e6641c804800002c0f80605a09c6a80470062cc0581f00c0b41f0278
  | 8, 2, 1 => 0x1607c0302d0640f829804823a02c0f80205a0f813804801607c0304c05a0f813804800002c0f80605a0f814804703e0181683e04e0381f804814a02c0f80605a0f807004800002c0302d0560f813804701607d8500605a0f813804879a02c0f80605a0f813804800002c0306605a0f813804701607c030df05a09c53804800602c0f80605a0f81382180162600f82d07c09c1800485a202c0f80605a0f813804801607c1683e04e0b002063801607c0302d07c09c248048
  | 8, 2, 2 => 0x2c0302d04e29c10804701607c0302d07c088020f0801607c7180605a09c53804801607c0302d13a0f813804801607c0302d79e0f813804800602c0f80605a0f81383f80003800180b03e0181682770160181683e04e66410804801607c0302505a09c29804801607c0302d07c09d87804879c02c0f80605a0f813804801607c0302d07c088a9804801607c4a00605a0f807004801607c0102d07c28413804813402c0f80605a0f813804800002c0f83e04e0e4180047
  | 8, 2, 3 => 0x1607c0302d07c09c00004801607c0302d04e088020c7801607c0302528c0b41380480167480f80605a0f813804800002c0f80604a30c13804701607de800605a0f813804800002c0f80605a0f81380470165f40f83605a0f813804800002c0f8061820f813804701607c0302d04e29c020e5801607cf280605a0f811004800602c0f80605a0f848027800002c0f80605a14c020c7701607c0302d07c09d97004801607c6f82d07c09c18004801607c0300205a09c538048
  | 8, 2, 4 => 0x1607c0302d07c09d8b804801607c0302505a09c24804801607c031a107c09c1c804801607c0302d07c09c36804803e0181683e04e0fc02315801607c0102d07c09c18004801607c030230640f81380480166f00f80605a0f811004801607c0302d07cf4413804800002c1683e04e0c010804700002c0f8061cc0f813804701607c0302d04e0b053804801607c7182d07c09c1800480167040f80605a0f813804801607c6a00605a0f816004800602c0f80605a0f8618278
  | 8, 2, 5 => 0x1607c0303e04e0e4022f3801607c1683e04e0b0180048016f4c0f80605a0f813804801607c0302d07c09c10004816602c0f80605a0f807004801607c0302d07c09c023d2800002c0102d0640f81380470167280f80607c09c1c804801607c0302d1640f813804801607c0102d07c09c020c7800002c0f80605a2401100470161bc0f80605a0f829804800002c0f8061d20f813804701607c1683e04e0c0020e5825202c0f80205a0f813804801607c0302d07c0880200f8
  | 8, 2, 6 => 0x16018169a107c09c10804801607c0302d0640f800004801607c0302d21e0f829804801607dea00605a0f813804801607c9780205a0f81380480164f00f8060640f813804801607c0302d0e40f829804801607c0302d07c03810804801607c030b805a0f813804801607c4700607c09c1c80480162a00f80605a0f813804801607c6a00605a0f813804803e0181683e04e4680203a80160181683e04e08545004801607c0302d07c09c020aa801607c0302d04e29c0203a8
  | 8, 2, 7 => 0x602c0f80619c0b41f027801607c0302d04e0e4020c7800007c0302d07c14c1f804716602c0f80605a24013804820a02c0f80607c09c1c804866e02c0f80605a0f81380480002cc0f8060460f813804701607c0302d07c09c023d5801607c1683e04e0c00203a801607cf502d07c09c18004801607c0302d07c09d7f004811402c0f80605a0f813812800002c0f80604a0b413804701607c0302d07c09d2a004801607c030ca05a0f81380481ee02c0f80605a09c020c78
  | 8, 2, 8 => 0x2cbe80605a0f811004701607c0302d04e29ccd004800002c3780205a0f813804701607c0302d07c24007004801607c0102d0460f813804801607d0580605a0f813804801607d4900605a0f813804803e0181683e04e0881f80483a202c0f80605a0f813804801607c0302d0b40f813804801607c0302d07c09c26804801607c7500205a0f813804801607c0302d07c14c0206380160180102d07c09c11004801607c0302d07c0381f804801607c031ba05a0f8138048
  | 8, 2, 9 => 0x602c4c01f00c0b41f027801607c0302d07c468020e5801607c0303e04e0e4a0004820a02c0302d07c09c10804800002c0f87005a0f81380470162a00f80604a0b413804801607c6a00604a0b413804801607c0302d07cf5813804801607c0302d07c30c07004801607c0302d06409c53804800002c0f80605a0f82a004701607c0302505a09c020aa801607c0302d07c46429804801607c1e00605a0f81380480162380302d07c09c10804801607c0302d12009c108048
  | 8, 2, 10 => 0x1607c1683207c09c18004800000c0581f00c0f813839701607dec80605a0f813804801607c0302d07c09c023d8842802c0f80605a0f813804801607c0303e04e29c1c804801607c0302d07c09c020d7801607c033d705a0f813804801686c0f80605a0f813804800002c0f92f05a4641380470165f40f80607c09c1c804801607c030df07c09c020aa801607c0302d12009c1f804800002c0f8060020b413804723a02c0f80605a0f829804811402c0f86505a0f8138048
  | 8, 2, 11 => 0x16602c0f80605a0f811004803e0181683e04e0e41f804800002c0f82d04e0c0020c7701607c0302d07cf6c13804800602c0f80605a0f9b2027801607c0302d07c09cc1004800602c0f8061be0b41f027801607c0302d07c0380e00481ee07c0302d07c09c1f804801607c1683e04ec801800487b402c0f80605a0f813804803e0181683e31e09c1f804801607c1687207c09c0206380164f00f80205a0f813804801607c0302d07c09c0232c801607c0112d05a0f8138048
  | 8, 2, 12 => 0x1607c0302d07c09c8d004801607c1a00605a0f813804800000c0580605a0f813821701607c0326d05a0f813804800602c0f8e300c0b41f02780160181683e04e29c10804825202c0f80605a0f829804801607c0303e22609c1c80481c000c0581f00c0b41f02780004140f80605a24013804701607c0302d3400f813804801607c0302d07c14c1800480161bc0f80605a09c5380480165f40302d07c09c1080487b802c0f80605a0f813804801607c0302d04e0101d0bf8
  | 8, 2, 13 => 0x1607c0302d4020f813804800002c0f80605a0f817804701607c0302d07c93429804800002c0f80605a0f822004701607c3200607c09c1c804800602c0f80605a0f8138e5801607c0302d07c08810804801607c0302d29a09c1f804801607c0302d07c14c020c7800002c0f80605a32c13804701607c030ce05a0f807004801607dee80605a0f813804811402c0f80605a0f813804800602c0f8060040b41f027801607c0302d07c09dc1804801607c0333505a0f8138048
  | 8, 2, 14 => 0x7c0302d04e29c1f804701607c0302d07c3c4110048016f7c0f80605a0f813804801607c9780605a0f829804800002c0f80605a0f8c6804701607c0302d34209c020c7803e0181683e04e6641f804801607c0302d07c0881f804803ee440302d07c09c1f804800602c0f80605a0f81382c87bc02c0f80605a0f813804801607c0302d21e09c53804801607c0302d0e409c53804801607c0316905a0f813804801607ca180205a0f81380480161bc0f82d07c09c180048
  | 8, 2, 15 => 0x2c0302d07c0880200f701607c0302d07c30c1100480161900302d07c09c10804800002c0f80607c0381c804700602c0f80605a0f81383a800002c0f80605a32413804701607c1690f07c09c18004801607c1687207c09c18004801607c0303605a0f813804801607c0302d04e29c02063801607c030ce05a24013804801607c0302d07c2401100480162600f80605a0f807004801607c0102d07c09c2980480160181683e04e084f700480160181683e22609c108048
  | 8, 3, 0 => 0x1607c1683e04e0c00206384fc02c0f80605a0f813804800002c0f80605a09c8b004701607c0114605a0f813804801607c0302d07c09cf4804801607c4700605a09c020c7801607de380605a0f813804801607c0302d0460f829804801607c0313f05a0f813804811402c0f80604a0b413804801607c0302d07c09df0004815c02c0f80605a0f811004800002c0f80605a18413804700007c1683e04e0c01f804701607c0302d07c09c5d004801607c0302505a09c8d0048
  | 8, 3, 1 => 0x7c402c0f80605a0f813804820a02c0f80605a09c020c7801607c0303e04e0e40200f801607dae00605a0f813804801607c0316904a0b413804801607c0302d3980f82980480162600f80605a24013804801607c1a02d07c09c108048016f840f80605a0f813804823a02c0f80605a09c53804800002c0f80604a0b422004701607c0302d7502401380480166f00f80607c09c1c804801607c0302505a0f813804803e0181683e22609c85804801607c030df05a0f8070048
  | 8, 3, 2 => 0x1607c0302d07c038020e5823a02c0f82d07c09c18004841c00c0581f00c0b41f027800002c0f8062400b413804701607c0302d0c209c020aa801607c0302d75224013804801607c0300205a0f8070048016f900f80605a0f813804800002c9e0060640f813804700002c0302d07c03810804701607c7180605a0f807004800002c0f80612009c1c804700602c0f8066520b41f02787c602c0f80605a0f813804801607c0303207c09c020aa801607c1683e23209c180048
  | 8, 3, 3 => 0x160181683e04e0840200f801607c0302d07c0b007004800002c0f80205a0f81380470169200f80605a0f813804801607c0302d07c09c63004801607da680605a0f81380480166f00302d07c09c10804816602c0f80605a62813804800602c0f80605a0c81f027801607c0302d7ca0f81380480004740f8ce05a0f813804701607c030df05a24013804803e018169a107c09c1f804800002c0f80604a0c81380470164f00f80605a0f829804801607c3480605a0f8138048
  | 8, 3, 4 => 0x1607c0302d12009c020e5801607c0302d07c09d17804800000c0581f00c0b4138c7701607c0300205a24013804825207c0302d07c09c8d004800002c1e00605a0f813804700002c0302d12009c10804701607c7180605a2401380480165f40f80605a09c020c7825202c0f80605a09c5380480168b00f80605a0f813804801607c0300105a0f813804800002c0f80605a0f8cd804701607c0302d07c03814804801607c030ce05a0f811004801607c0302d04e29c180048
  | 8, 3, 5 => 0x16f9c0f80605a0f81380480162600f80605a0f811004820a07c0302d07c09c1f804801607c0302d07c09c0229b801607c1683e04e0c00231f801607c0302d07c09c07004801607c0302d12009c16004825202c0f82d07c09c180048016d480f80605a0f813804813007c3b00605a0f813804801607c0302d07c0380203a801607c0302d04e29de100487cc02c0f80605a0f813804800602c0f80605a0f813804801607c0302d07c09db6004803e2380302d07c09c1f8048
  | 8, 3, 6 => 0x1607c030250020b41380486fe02c0f80605a0f813804801607c0302d07c09d48804801607c0302d07ce3413804800002c0f80204a0b413804701607c0302d2640f811004801607c0302d22609c020c7811402c0f80605a32c13804800002c0f80607c0881c804701607c0307207c09c020aa800602c3781f00c0b41f027801607c6a00205a0f813804801607c0302d7d00f813804801607c9780605a09c53804801607c1683e04e0c0020c7801607c0102d07c09c020aa8
  | 8, 3, 7 => 0x1607c0302d07c09c0231581ee07c0302d07c09c0203a800602c0f80604a0b41380482fa07c0302d07c09c1f804801607c0302d3ee0f813804800602c0f80605a43c1f027800602c0f80605a1c81f027873e00c0581f00c0b41f027801607c3200605a09c020c786bc02c0f80605a0f813804801607c0302d04609c53804801607dd700605a24013804801607c6a02d07c09c16004801607c9782d07c09c18004801607c030df05a0f811004801607c0302d12009c0203a8
  | 8, 3, 8 => 0x602c0f80605a0f813863801607c1682307c09c18004825002c0f80605a0f813804801607c0302505a09c07004800007c0302d13a0f813804701607c033ea05a0f813804801607c0300205a0f811004816602c0f80607c09c1c804800000c0f80605a0f81383f701607df480605a0f813804800002c0302d07c08810804703e0181683e04e29c1f804801607c7180605a0f811004801607c0302d07c09c6c804801607c0314605a0f829804801607c0302d0640f8070048
  | 8, 3, 9 => 0x1607c0302d07c09d02804800002c0f80616a0f813804701607cf380605a0f813804825202c0f80605a0f88d004801607c0302d0c20f813804801607c0302d07c08816004800602c0f80605a0f88c827803e0181683e04e0fd6780481ee02c0f80605a0f81383a801607c0303e04e0e41080480164f00f80605a09c5380480169280f80605a0f813804800002c0f80605a038020c770160181683e04e0840222e800002c0f80605a0f8af004701607c0302d07c088020e58
  | 8, 3, 10 => 0x164f00f82d07c09c18004800002c0f80605a0f829804701607df600605a0f813804801607c0302d04e010078c7801607c0303e04e0e41f804801607c033eb05a0f81380480064740581f00c0b41f027801607c0302505a0f822004816602c0302d07c09c1080480166f00f80605a09c020c7803e0181683e22609c1f804801607c0302d5640f813804801607c0302d07c4101c804801607c0302d06424013804800002c0f80605a0f823804701607c0302d07c09c0207d8
  | 8, 3, 11 => 0x11402c0f80205a0f813804800002c0f80607c09c81804701607c0102d07c09c8d004801607c030250640f813804801607c0303e18609c1c804800002c1a02d07c09c10804701607c0302d3de0f81380480166f00f92f00c0b413804801607c0102d3400f813804801607c0302d07c09c110048016fb40f80605a0f81380480162600302d07c09c0200f803e1900302d07c09c1f804801607c0303e12009c1c804801607c0302d07c0880203a80161bc0f80605a0f8070048
  | 8, 3, 12 => 0x2c3480605a0f813804701607c0303e04ee501c804803e0196102d07c09c1f80480064a40581f00c0b41f027825202c0f80605a4d81380480161bc0f80605a24013804801607c0302d07c14c020aa800602c0f80605a0f813830801607c0302d07caf81380480160181683e04e0841f804801607c0302d21e0f807004801607c0302d07c09da5804801607c0302d07cfbc13804801607c0302d0e40f807004801607c0302d07c09df7004800002c0f80605a3a0138047
  | 8, 3, 13 => 0x37807c0302d07c09c1f80480160180102d07c09c0200f801607c0302d07c09c023f081ee02c0f80605a0f813804801607c0302d0640f81100480160181683e18609c10804800002c0f80604a0b429804748e02c0302d07c09c10804801607c0302d07c03802063800602c0f80605a0f8138c7800602c0f80605a0f813a1880161f00f80605a0f813804801607c0302d04e14c53804801607c6a00605a0f82980480160181683e12009c10804800007c0302d07c0381f8047
  | 8, 3, 14 => 0x1607c0302307c09c020aa801607c0302d07c09c1c804800602c0f92f00c0b41f027801607c0314605a09c5380480169ac0f80605a0f813804801607c1683e04e14c18004801607c0302505a09c11004801607c0302d07c09d14804803e0181683e04e0fc0200f800002c0f88305a0f813804701607c033f205a0f813804801607c0302d07c09df880480169a00f80605a0f813804801607c0302d21e24013804801607c0302d07c46407004801607c0302d0e4240138048
  | 8, 3, 15 => 0x1607c0302d7e60f813804801607c0302d07c09c56804801607c0102505a0f813804800002c0f80605a27813804701607c0302d07c09d65804801607c0302d12009c02063801607c0311e05a0f813804801607c030ce07c09c1c804823a02c0f80605a0f807004800002c0f80605a0f800004700002c0f80605a088020c7701607c0302d07c0380208b801607c0302d07c09d15804801607d4900605a0f829804800007c0302d12009c1f80470000000f8060020b4138046
  | 8, 4, 0 => 0x23a02c0f80605a2401380480162600f80607c09c1c804801607c0302505a63c13804800002c0f80605a09ca6004701607dfa00605a0f81380480161bc0f80605a0f811004801607dc880605a0f813804803e2380302d07c09c0203a801686c0f80605a0f829804865400c0581f00c0b41f027801607c3b00605a0f813804800002c0f8061be0f8138aa700602c0f80605a08c1f027801607ca302d07c09c18004801607c0302d07c09d10804800002c0f80605a0f8368047
  | 8, 4, 1 => 0x1607c0303e20809c1c804800007c0302d29a09c1f804701607c0302d07c09c49804801607c0302d07c09c80804801607c0302505a09c1c804825202c0f80605a0f807004801607c0302d07c0381800484aa07c0302d07c09c1f804800002c0f80605a09c53804700002c0f82d07c09c43804716602c0f80605a09c020c780160186702d07c09c10804801607c0305205a0f813804803e190030b105a0f8138048016fd40f80605a0f81380481ee02c0f80604a0b4138048
  | 8, 4, 2 => 0x1607c0302d07c4682980480162600302d07c09c10804800007c0302d07c0881f804701607c0302d07c09c7e0048016fdc0f80605a0f813804800002c0300205a0f811004700002c0f82d07c09c18004701607c030df07c09c1c804800602c9e01f00c0b41f027801607c0302d21e0f811004801607c0302d07c09d3e804801607c0302d04e084020c7800002c0f8e30e40f813804701607dfb00605a0f813804801607c0302d0e40f811004801607c0302d07c038020c78
  | 8, 4, 3 => 0x1607c0300207c09c1c804801607c0302d0ac0f81380480160181683207c09c0200f800002c0303e04e0e410804701607c7180607c09c1c804801607c6a00605a09c53804801607c030df05a0f891004801607c9780605a0f807004825202c0f80605a24013804801607c0302d04e0fc020c7801607c0302d07c08802063801607c0302d12009c18004801607c0302d04e29c020aa800602c0f80205a0f813804811402c0f80605a0f82980480167040f82d07c09c180048
  | 8, 4, 4 => 0x1607c0302d3420f813804801670c0f80605a0f813804801607c1683e04e0c0020aa80160186f82d07c09c108048016e780f80605a0f813804801607c1683e04e0c010004801607c0302d07c09c022e7801607c0302d07c46411004801607c0302d07c09c04804801607c0303e04e0e4020e5801607c0302505a09ccc804801607c0302d07c09d45004801607c0317f05a1c813804800002c0f80605a09c0200a700002c0f8060480b413804701607c0102d07c09c070048
  | 8, 4, 5 => 0x160180102d07c09c10804801607c032f005a0f813804801638c0302d07c09c10804800002c0f82505a09c1800470167280f80605a0f813804801607c9780605a24013804801607c0302d07c44c138e5801607c0302d26e0f813804801607c0302d07c09c89004823a02c0f80605a0f81100480164f00f85805a0f813804816607c0302d07c09c1f804801607c0303e04e0b01c804801607c0302d0460f807004801607c6a02d07c09c18004801607c0302d1d00f8138048
  | 8, 4, 6 => 0x1607da280607c09c1c804803e0181683e04e0fdc8004801607c0302d046240138048016fe00f80605a0f813804801607c0302505a0f829804801607c4700605a0f81380484fc02c0f80605a0f82980480162600f80605a0f81380f801607c0303e04e0e40203a839c02c0f80605a0f81380480002280580205a0f813804700602c0f80605a0f813853803e0181683e04e0841f80480160181683e04e084020e5801607c510060040b413804801607c0302d07c09c022f38
  | 8, 4, 7 => 0x1607c0302d07c088020c7801607c0302505a68413804801607c0302d07c09c91004803e0181683e12009c1f804800007c0300105a0f81380473c002c0f80605a0f813804825202c0f80605a0f811004800602c0f80628c0b41f027823a02c0f80605a61413804820a02c0f80605a0f813804801607c0302d07c08818004801607c0302d04e29c020d787f202c0f80605a0f81380480164f00f80605a0f80700480160181683e04e0b010804800002c0f80605a09c020bf7
  | 8, 4, 8 => 0x1607c0302d07c44c020e5843202c0f80605a0f813804801607dfd80605a0f81380480162600f80605a52c13804801607d6400605a0f813804800002c0f80205a0f82980470164f00f80605a24013804801607c0302d07c49c0203a801607c0302d53e0f813804801607c0302d07c09c02253803e0181683e18609c1f80480160181683e04e0840203a801607c0303e04e0e5a00048016fe80f80605a0f81380480160181683e04ee8010804801607c030ce05a09c020c78
  | 8, 4, 9 => 0xc0581f00c0b41f027700002c0f80605a4d813804701607c0302d07c08898804800002c0f80605a0f85d004701607c0302d41a0f81380480162600f80605a09c020c7801607c0102d07c09c1100480165f40f80605a0f813804811402c0f80605a09c53804801607c4700604a0b413804801607c0302d07c09ca0004801607c0302d04e46853804801607c0302d07c49c13804801607c9780605a0f811004801607c6a00605a0f88d004801607c0303207c09c1c8048
  | 8, 4, 10 => 0x1607c0302d07c09d67804801607c030df05a09c020c780161900306605a0f813804800002c0f8060b40f813804711402c0f82d07c09c18004801607c0302d07c03829804801607c0302d0460f811004801607c1683e04e46818004803e0181694d07c09c1f804800007c030250020b413804701607c0302d07c09d38004800002c0f80604e0e4020c7720a02c0f80604a0b413804803e0181683e04ec581f804801607c0302d04e0e48b004800602c0f80605a0f8298048
  | 8, 4, 11 => 0x1607c0314605a0f807004801607c0302d07c4cc13804801607c0302d1d009c0700480161bc0f80607c09c1c804801607c0102d07c63c13804801607c0302d07c14d48804800602c0f80605a0f8138aa82f402c0f80605a0f813804801607c0302d07c44c13804800002c0302d07c09c49804703e0186702d07c09c1f804801607c0302d07c09c1d00f801607cf900605a0f81380480167c40f80605a0f813804801607c0331005a0f81380480160181683207c09c108048
  | 8, 4, 12 => 0x1607c3200605a0f813804801607c0302d04e010638e5800002c0f80605a0f86300471ee02c1e00605a0f813804800002c0f85805a0f813804701607c0302d12009c29804801607c0302d07c09c0200a801607c0302405a0f81380480165f40f80604a0b413804801607c0300205a09c020c780162600f85205a0f813804800602c0f8d400c0b41f027800002c0302d04e084020c7701607c7180605a09c020c7801607c0308d05a09c020c781ee02c0f80205a0f8138048
  | 8, 4, 13 => 0x1607c0314605a24013804801607c0302d04e0b0020c7801607c0310f07c09c1c804813007c0302d07c09c1f804836a02c0f80605a0f813804801607c0307207c09c1c80480004a40f80605a0f88d004701607c0302d07c14c6c80480003dc0f80605a0f81383a700000c0581f00c09416827701607c0302505a09c53804801607c0302d07c09d42804803e0181683e04e0fd9e804801607c0102d07c09c1c80480164f00f80605a0f811004801607c0302307c09c070048
  | 8, 4, 14 => 0x3e0186f82d07c09c1f804801607c0302505a44c13804801607c1683e04e0c164804801607cf280605a0f81380487f802c0f80605a0f813804800002c0f80605a0f807004701607c032c205a0f813804801607c0303e04e0e4cf804801607c0303e04e0e402063801607c0302d07c09c020f0801607c1282d07c09c18004800007c0303e04e0e41f804701607c320061d20f81380480161bc0302d07c09c10804801607c0302d07c09ca9804801607c1683e04e0c0f48048
  | 8, 4, 15 => 0x181683e04e0841f804703e38c0302d07c09c1f804801607c0302d07c09c0200f801607c0302d07c09c85804801607c3200604a0b41380480166f00f80605a0f813804801607c0302d07c08823804801607c0302d51a0f813804801607c0302505a09c0200a80160181690f07c09c1080480160181687207c09c10804801607c0303e23209c1c804800002c0f80205a09c53804701607c0302d07c03800004801607c0102d07c09ccc804801607c0302d04e0101d0c78
  | 8, 5, 0 => 0x3e0181683e04e0fc020e5801607c0302d07c08829804801607c3200605a0f813863800002c0f80605a24013804700602c0f80605a09c5380480160181683e04e08402063836a02c0f80604a0b413804801607c0302d07c09c023fe801607c6f82d0ac0f813804801607c0302d07c09c0224c800002c4c00605a0f81380f700002c0f8d405a0f816004703e0180102d07c09c1f804823a02c0f80607c09c1c804801607dfe80605a0f813804801607c0302d07c09cac0048
  | 8, 5, 1 => 0x1607c0302d06409c020c7801607c0314605a0f811004801607c0302d07c09c023ff800602c0f82d07c09c18004801607c0306b05a0f813804800002c0f80604a0b407004700002c0f82d07c09c10004703e0181683e04e0b01f80480160181683e23209c10804800002c0f80605a0f86c804701607c0302d04e03853804801607c0306505a0f813804801607c6a00605a0f807004801607c0302d07c09c46004800002c0f80605a4e413804701607c0302d07c038020aa8
  | 8, 5, 2 => 0x169540f80605a0f813804801607c0302d07c03826804803e0181683e04e0fc0203a80166f00f80604a0b413804825202c0f80607c09c1c80480170000f80605a0f813804801607c0302d12009c020aa801607c1683e04e03818004801607c0303e04e0e418004801607c0302d07c09c020c880062280581f00c0b41f02781ee02c0f80616a0f813804800602c0f80605a0f81391a823a02c0302d07c09c10804801607c0102d07c09c04804801607c0303e04e0e5a20048
  | 8, 5, 3 => 0x6fe02c0f82d07c09c18004801607c4a00605a0f813804801607e0080605a0f813804800002c0102d07c09c11004701607c1683e71a09c18004800002c0f80605a53413804703e0181280105a0f813804814a02c0f80605a0f81380481ee02c0f80605a0f829804811402c0f8060b40f813804801607c0320605a0f813804801607c0303e04e0e4020c7801607c0302505a09c0200f801607c0302d07c63c29804801607c0102d3420f813804801607c6a00605a240138048
  | 8, 5, 4 => 0x160181683e04e084020c7801607c0302d07c0880000480161bc0f80605a09c020c7803e0181683e5ee09c1f804801607c030250d60b413804825202c0302d07c09c10804801607c4700205a0f813804800002c0f80605a0f811004701607c9780607c09c1c80480160181683e04e0c01080486c602c0f80605a0f813804800007c3b00605a0f813804701607c0314607c09c07004801607c0302d07c14c1c804801607c0302d07c4cc02063801607d4b80605a0f8138048
  | 8, 5, 5 => 0x2c0f80605a14c53804701607c0302d07c09de0004801607c0316205a0f813804801607c0302d0e409c020c7800002c0f8062fe0b413804701607c0302d07c66429804801607c0302307c09c1c804880602c0f80605a0f813804801607c0302d8040f813804803e0181683207c09c1f804800602c0f80604a0b41f027801607d1800605a0f813804820a02c0f80205a0f813804801607c0302d07c09c0222e80160180102d0640f81380480166f00f87005a0f8138048
  | 8, 5, 6 => 0x2c0f80605a61413804700007c0302d04e0fc020c7701607c6a00605a0f811004801607c0302d07c46807004801607c0302d07c14c8080481ee02c0f88305a0f813804816602c0f80605a0f813804801607c0302d07c088020aa801607c3200605a0f8c6804801607e0300605a0f81380480164bc0302d07c09c10804801607c0302d07c09e02804801607c0340405a0f81380480164f00f80605a0f889004801607c0302d07c09c02234801607c0302d21e09c020c78
  | 8, 5, 7 => 0x1607c0302d04e29df7004801607c0302d07c09c1080481ee02c0f80605a27813804801607c0302d07c09c42004800002c0f82d07c14c1800470165f40f80205a0f813804800002c0f80604a0b411004755402c0f80605a0f813804803e0186702d07c09c0203a801607c0302d07c14d3e804801607c0302d34209ccc804801607c0302d04e010318c7880e02c0f80605a0f813804801607c0302d04e08853804811402c0f80605a0f807004877402c0f80605a09c020c78
  | 8, 5, 8 => 0x11402c0f80605a24013804801607c0302d07c09c1f804801607c0302d12009c8d00480003800581f00c0b413804701607c0303e04e038020aa80de07c0302d07c09c1f804801607c0302d07c09dc8004801607c1683e04e0881800480161bc0300205a0f813804800000c0581f0040b41f02770164f00f80607c09c1c804801607c0102d07c09c5380480170200f80605a0f813804800002c0f83405a0f81380470160181682307c09c10804825202c0f80605a0f8898048
  | 8, 5, 9 => 0x164f00302d07c09c1080480168d80f80605a0f813804803e0181687207c09c1f804800602c0f80605a0f81380e801607c0102d07c44c13804801607c0302d3420f829804848e02c0f80605a0f813804800002c0f80604a09c07004716602c0f80604a0b41380481ee02c0f80605a09c53804801607c9780605a46413804801607c0307005a0f813804823a02c0f80605a09c020c7801607c0302d07c09c78804800002c0f80611a0b413804711402c4700605a0f8138048
  | 8, 5, 10 => 0x2c0f80607c4101c804701607c3200205a0f813804800002c0f80605a6281380471ee02c0f82d07c09c18004801607c0302d07cc1c13804800002c0f80605a0f880804701607c0302d04e29d65804801607c1683e31e09c18004801607c0302505a09c10804881202c0f80605a0f813804801607c0302505a0f807004815c02c0f80605a0f813804800007c0302d04624013804701607c0302d04e29c1c804800002c0f83605a0f813804703e0181690f07c09c1f8048
  | 8, 5, 11 => 0x25202c0f80605a09c020c7801607c0302d5940f813804801607c0302d07c09dca004801607c0302d04e0c0020c7803e0181683e04e0fc020638
  | 9, 0, 0 => 0x7c0302d07c09c1f804701607c0302d21e0f813804801607c0302d0e40f81380480161bc0f80605a0f813804800002c0f80605a09c020c7701607c0302d0640f813804801607c0302d07c09c0203a801607c0302d07c09c16004801607c0302d07c09c020e5801607c0300205a0f813804800002c0302d07c09c10804701607c7180605a0f813804801607c030df05a0f813804800002c0f80607c09c1c80470162600f80605a0f813804801607c030ce05a0f8138048
  | 9, 0, 1 => 0x1607c0302d07c09c8d004800002c0f80604a0b413804701607c6a00605a0f813804801607c0302d07c09c020aa800002c0f80605a0f813804701607c0314605a0f813804801607c0302d07c09c2980480164f00f80605a0f813804801607c0302d0460f813804801607c9780605a0f813804801607c0302d07c09c020c7825202c0f80605a0f813804801607c0302d07c09c18004823a02c0f80605a0f813804801607c0302d07c46413804801607c0302d07c09c020638
  | 9, 0, 2 => 0x20a02c0f80605a0f813804801607c4700605a0f813804801607c0302d3420f813804800002c0f82d07c09c18004700002c0f80605a09c53804701607c0302d07c09ccc804801607c0302d07c09c1c80481ee02c0f80605a0f813804801607c0302d07c63c13804801607c0302d07c09c11004800002c0f80605a0f829804701607c0302d07c09c07004800602c0f80605a0f813804800002c0f80205a0f813804701607c0302505a0f813804811402c0f80605a0f8138048
  | 9, 0, 3 => 0x1607c0302d07c30c13804801607c0302d07c24013804801607c0302d07c09c1f804801607c0302d07c09c10804816602c0f80605a0f813804800002c0f80605a0f811004700002c0f80605a24013804701607c0302d07c09c0200f80166f00f80605a0f813804800002c0f80605a0f807004701607c3200605a0f813804801607c0302d07c44c13804800000c0581f00c0b41f027701607c0302d07c09c5380480165f40f80605a0f8138048
  | 10, 0, 0 => 0x2c0f80605a0f8138047
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 48
  | 5 => 59
  | 6 => 81
  | 7 => 92
  | 8 => 92
  | 9 => 92
  | 10 => 81
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 11 0) :: stateWires n (ids >>> 11)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x363628d8303f00003fff00ffc03fc0ffc000000000000000360000d83fffffffffffff000000000000000000000000fffffffffff0000000000000ffc00000ffc0000000000000fe3fffff000000000000000000360000d83
  | 0, 1 => 0xfc00fffc000000000000000000000003300d800363628d830000000000000ffffffff000fffffffffffffffc9ffff27cffff000000000ffffffff0000000ffe3ffcff00000000000fffffffffffff003fffff003fc00fffc0000000000000000
  | 0, 2 => 0xf03f3f3c0000000000000000fe3fc0000000000000000000ffc00000ffcfc00fffc00000fe3fc000000000000000000000000000000fffffffc00000000000000000000ffe3ffcff000000000000000000000000fe3fc000000
  | 0, 3 => 0xfc00fffc00000ffffc000fff038c0003332da003636aad830000000000000fff60000fff000000033000000003600d80000000033000000363600d83fffffffffffff01c00000fff0000000330000ffc03600ffc0000000000000ffc03fc0ffc
  | 0, 4 => 0xe38c039b332da0db6b6aadabfffffffffffff0fc0c0c3fff0000ffe3ffcfffe3fffffff30000fc03fc0fcfe3ffffffc30000000000000f03f3f3c000e0000398000000db68000dab03ff0003fffff00003fff000fc00fffc00000003fc000003
  | 0, 5 => 0xe380039b332000db6b680dabe000039800000fff68000fff0000fc03fc0fcf03f3f3cfc303800003332000d803680da8fc00fffc00000f03f0000fc30000fc03fc0fc00000000000fffffffccff27ffc9c9d727c0000fc0000000fe3ff8f3fc3
  | 0, 6 => 0x3300d800363628d830380000333200ffc03680ffc00000003300d800363628d8303ff0003fffffffc03fffffcffff0003300d800363628d830000fc0000000f03f0000fc303f00003fff00fe003fc0000fc0ffffc000ff003fc03f003
  | 0, 7 => 0xfffffffff00000000fff0000e3e3c3ce3ce38f8f3e3203ff0003fffff00363fffd83fc00fffc00000ffffc0000000000fc03fc0fcf03f3f3cfc3ffff00000000000000000000ffff03fc03f030fc0c0c303cfc00ffffffcff00000000000
  | 0, 8 => 0x1ffffc67ffffff2497fff25403f00003fff00ffffffffffc0000000000000fe003fc000000000383330da0c36b6aada30000000000000fe003fc0000ffff03fffffff0fc0ffff03c00000003300d800363628000fc00fffc0000000360000d83
  | 0, 9 => 0xfe3f3ffc00000000003300d8fe3fffffd830000000000000003636280000000e3e3c3ce3fe3fffffe32000000000000000360000d830000fc03fc000f03f3f00fc3ffff001c0030001c0000000c0000000000000fe3fff3c000
  | 0, 10 => 0xfc00fffc00000ffffc000fff03f00003fff00f0003f00fc00000000000000ffffffff00003800003332d80db636a8dab1c73fc64ccd25f249495525403f00003fff00ffc00000ffc00000003fc0fc00363f3cd8300000003300d800363628d83
  | 0, 11 => 0xfc00fffc00000fe3fc000ff3ffffffffffffffe3fffff0000000000000000003636280000000000000000fe3ff8f3000fc00fffc00000fffffffffff0000fc0000000f03f3f3cfc300000000000000c36b6aa00000000003fc000ffc03f00ffc
  | 0, 12 => 0x3800003332d800363628d83fc00fffc00000ffc00000ffc03f0000000000ffc03fc0ffcfffffffffffffffc03fc0ffc03f00003fff00000000000000000ffe000000ffffc000fff0000ffe3ffcffce38f8f3e320000000000000ce3efefb000
  | 0, 13 => 0xfff0fffffff00ffffffc0fff0000ffe000000fe3fc000ff3e38c0003300d80db6b6aad830000ffe000000fe3fffffff300000003ffc00fe003fc0ff003f0ffe3fffff000000000000000fc0000000ffff0000fff03f00003fffd800363628d83
  | 0, 14 => 0x3f00003fff00ffc03fc0ffcffff000000000ffffc0000000000000000000fe38fff300003f00003fff00fe003fc0ff000000003300d800363628d8300000003fc000f0003f00fc003f00003fffd8ffc03fc0ffc00000003c3c00ffc038c0ffc
  | 0, 15 => 0xffe3ffcfffe003fc0ff000000003300d800360000d8303f0fc03ffffc00000000000fc00ffff300d8fffff628fff0000fc0000000f03f0000fc300000003ffc00ffc03fc0ffc03f00003fff0000003600d800000000000000fc3fbfbe000
  | 1, 0 => 0x3f00003fff000d803680da800000003300d800003600d800000ffe3ffcfffe3fc000ff3e38c0398000000db6b6aadab03f00003fff00ffc03fc00000000000000000ffc00000000e0000398000000db680000000000000000000ffc00000ffc
  | 1, 1 => 0xe0000398000000db68000dabfc00000000000ffffc0000000000ffe3ffcfff03f3f3cfc3fffffffffffff00363628d8300000003300d800000000000fffffffc00000fffffffffff0000ffe3c3ce3fe3fffffff3e38c0003300d800363628d83
  | 1, 2 => 0xffe3ffcffffffffffffffc00fffc00000ffc9c00027c00000003fc0d800363628d8303f00003fffd8fff63fe8ffffc00fffc000000db68000dab00000380000000c368000da3e0000398000000db6b6aadab0000000000000ce38f8f3000
  | 1, 3 => 0xfc0000000f03f3f3c0000000e3e3c3ce3ce38f8f3000ffff000000000f03f3f3c000fc0f1c1fc3c1cce0738cce31e3f0039bfff000db68000dab0000ffffffffffffffffffff00000003000c000363020d83fffffffffffffffffc000fff
  | 1, 4 => 0xffff1c1c3c31c31c7070c1cd0000e3e3c3ce3ffc00000ffcffff0003300d8ffffffffd83e38c0398000000db68000dabffff1c1c3c31c0007070c0010000e3e3c3ce3fff8f8f3ffe0000000000000ce000000e300000ffe3ffcff00000000ff3
  | 1, 5 => 0x3300d80c36b6aad83ffff039800000ffffffffdabe0000000000000db680000000000000000000ce38c0000000000ffe3ffcfffe3f3ffcff30000fc03fc0fc000000000000000fffffffff00003fffffffc00ffffffcfffffffffffff
  | 1, 6 => 0x3f0fc0003ffc0fff00fc03fffff0398000000db68000dab0000fc03fc0fcf03f3f3c000e3800398000000db6b680dabfffffc03fc0fcfffffffffc30000fc03300d8f03f3628fc3ffff000000000ffc03fc0000fffffffccff27ffc9c9d727c
  | 1, 7 => 0xf03f3f3cd8303f0fffc000ffffc03fc0003e38c000000000ffbfffff000ffff1c1c3c31cfffffffffffe38c039b332da0db6b6aa00000000000000000d800000da803fffc03ffffff03f3ffffc3
  | 1, 8 => 0xe3e3c3ce300000000000e000039b030c20db6b0a2dabfc00000000000ffffffff0000000000000000ffc038c0ffc0000e003c00e0c0383830e02ffff001c00300ffffffff00c00000003300d8f03f3f3cd83fffffffffff0000000000000
  | 1, 9 => 0xfc60ccc25f209495525003f0000000000ffc03fc00000000000000000ce3efefb0000000000000000ce38f8f30000000e3e000000ce38f8f3e320000ffe3c3ce3fe3ff8f3ff30000e3e3c3ce3c0383830e02fc00fffffc0fc00000000000
  | 1, 10 => 0xffff1c1c3c31c000000000000000ffe3ffcfffc3fbfbefe3fffffffffffff31c7070cfffe3fc039bfffdafff6bfeafff0000e3e3f3cfbce3efefbfb3e07c0398ccddaf276896a2570000fc03fc0fcce38f8f3000e380039b332000d803680da8
  | 1, 11 => 0xffffffffffffff03f3f3cfc300000000000000db60000dabffff039f333da0df6b6aadaf1c73006730dd902767669d9703f0ffe3ffffffffffffffffffff03fc03f0301c0000003c0000fc00cc024f0090914240ffff0000000000db68000000
  | 1, 12 => 0xffe3ffcfffe3fffffe320000fc03fc0fcf03f0000fc3e38c039b332da000000000000000e3e0000000000000000003f0fc03ffffcffff3ffcfffffff001c00300fffffffffff1f83fc67332250d897695da80000e3e3c3ce3fffffffffff
  | 1, 13 => 0xe38c0383330da0db6b6aada3fffffc03fc0fc0fc0c0c3fc30000ffe3ffcff00363628d83fc00fffc0000000003fff000fc00fffc000000db680000000000fc03fc0fcffff3f3cfff0000fc03fc0fcf0003f00fc00000e3e3f3cfbce3efefbfb3
  | 1, 14 => 0xfffffffffffffffffffff0000000fc03ffcfcfe3fffffff31ffffc67ffffff2497fff254e0000398000000db6b6aadabfffffc7cccf25f3c9495525c0000000000000ffc03fc0ffcfffffffffffff0db68000dabe00003980000000000000000
  | 1, 15 => 0xe38c039b332da0c36b6aada30000000000000f0000000fc00000e3e3c3ce3ce38f8f3e32fffffffffffff0fc0c0c3fff0000ffe3ffcfffe3ff8f3ff300000383330da0c36b6aada3e00003980000000360000d83e38c039b332da0c36b6aa000
  | 2, 0 => 0xfc000398000000db68000dabfc0003fc000000ff6c000dbfffffe3e3c3ce3ffffffffe32ffff03ff33fdb0ff6f6ebdbf0000fc03fc0fc00363628d83e000039b300000db6b600dab1c00fc6400000f24940002541c73fc67ffffff2494955254
  | 2, 1 => 0xfffffffffffffce38f8f3e3200000003ffffffffffffffff0000000000000fff8f8f3000ffff03fffffff0fc0c0c303cffff0000000000db6b6aa000fc0ffffc000ffffc03fc0ffc0000e3e3c3ce30038f8f3002000003fc03f03f03f3f3c03c
  | 2, 2 => 0xe3fc039bfffda00000000000000003e003c030e00c0c3030fc00fffc00000ffc000000000000ff83ff0fefe3ffffffe3fffffffffffff0db6b6aadabe000039b300d80db6b628dab0000fc03fc000f03f3f3cfc30000ffe3ffcfffffffffffff
  | 2, 3 => 0xffe3ffcfffe3fffff00003f0fc03ffffcf03f3f3cfc3ffff0003fff00ffffffffffce38c0000000000db6b6aad8300000383330dafe3fffffda3e38c0000000000db6b6aa00000000003c3c00ce0038c0e300000e3e3c3ce3ce3ef8f3fb3
  | 2, 4 => 0xffff039b332da0db6b6aadab0380000333200ffc00000ffc0000fffffffffffffffff000fc0f03fffc003f000ff03fc00000ffe3cfce7fe39f9f7e72e38c039b332da00363628d83e38c039b332000db6b6aadabfffffc1ffc3fcf1ff3f3cfcf
  | 2, 5 => 0x3f0e3e3fffe3fff8fff3ffeffff000000000ffffffffffc0000000000000ffc000000000000000303000ffc03080ffc00000003300d8ce3efefbd83e38cfc64ccd250db6b6aa254ffff039b332daffffffffdabfffffc0000000fffffffffc3
  | 2, 6 => 0x3fc0d8f0363f28fc300000383030c2ce38f8f3c22ffff00000000001c000000000000038000000ce38f8f3c22e3fc039bfffda0db6b6aadabe000e3fbc3ce3cfbef8f3fbb00000380000000c308000c220000ffe0cfc27fe09c9d7270
  | 2, 7 => 0xe000ff9bfc0fcfdbfbf3cfebe0000398000000db6b0a2dab03fffffc0000000003fffffffc00fffffc0fcffffff3cfffe38cfffbffeffffbfffffffbffff001f303d801f63628d8f0000e3e3c3ce3ce0038c0e3000000000000000c36b6aa000
  | 2, 8 => 0xffffffffffe3ffffffffe38cff9bff2fefdbfbfbefeb0000000000000ce38f8f3e30e38c039b332daffbfffffdabfffffffffffffffc00000ffc00000000000000000000000003ffe3e03c31cce38c70ce32fc0003fc000000fc0c00003c
  | 2, 9 => 0x3f0000000000ffffffff000e0000398000000d800000da80000fffffffffce38f8f3fff0000e3e3c3ce30c30b0a2c220000e3e3c3ce3ce38c000e3203800003332000db63680dab0000ffe3ffcfffe3ffffffc30000fc03fc0fcf03f3f3cfc3
  | 2, 10 => 0xfc000003fffffffffc0000000000fc03fc0fcf0093f3c240e38c0398032020db68082dabe38c039b332daf249495525400000000000000d800000da8fc00fffc00000f03f0000000ffff03fc03f030ff6c0c3dbf000003e333cdb0e36f6ebdb3
  | 2, 11 => 0xe000039b030000db6b080dabe3ff039bfffff0db6bfffdab0000000000000ffc03f00ffcfc000398000000db68000dab0000e3e3c3ce3fff8f8f3e32ffff000000000ffffffff00003fffc0003f03f03f00c3fc3fc7ffffcccdfff27fc97f257
  | 2, 12 => 0xe3e3c3ce300000000000fffffffc00000ffffffff0001c73039b332daf2494955dab1f8cfc67332daf24976aa254e38c0398000000db6b6aa0001c73fc67fcdfdf27f7f7dfd70000e3e3c3ce3ce38f8f3e32fc7ffffcccdff003fc97f003
  | 2, 13 => 0xe3e3c3ce3f03f3f3c0000000e003c00e0f03f3f3ce02ffff000000000fe3fffff0000000fc0000000f03f0000fc30000ffe3ffcfffe38fff3ff200000003ffc00fe3fffffff0ffffffffffffffe3fffffff3e000039800000ffc00000ffc
  | 2, 14 => 0xe003f00f8c03e3e38f8300000003000c000303020c020000e3e3c3ce331c7070c1cd00000383330da00363628d83ffff000000000f03f0000000ffff001c0030000000000000ffffe01fc03e0c1f83830e0e0000fc03fc0fc00360000d83
  | 2, 15 => 0xe3e3ffce3fe38fff3ff203800003332000d803680da8ff8cffff332dafffff6aafff03f00003fff00003fc03f0030000fc03fc0fcf0000000fc003ff0003ffffffffffffffffffff03fc03f03f03f3f3cfc3e38cff98cf226fd898996268
  | 3, 0 => 0xe380039b332000db68000dab0000000000000fff8f8f3ffc00000003c3c00ce38f8f3e301c731f870f1c63c71b1a6c6603ff0003fffff00003ffffff03fffffffffff00003ffffffffff1c1c3c31c01c000001cdffff000000000ffc00000000
  | 3, 1 => 0xe3e000000ce38c000e32fff0fffffff00003fffc0003e38c039b332da0d803680da800000383030c20c30b0a2c22ffff1c1c3c31cffc7070cffd0000e003c00e0ce38f8f3e020000e3e3f3cfbfe3ffffffb300001c1c3c31cce38f8f31cd
  | 3, 2 => 0xe38c001b302d801b63628d8b0000fc03fc0fc0fc0c0c303c00000003000c0ce38f8f3c02e0000398000000db6b628dab03800383332da0db6b6aadab0000e3e3c3ce30c308000c220000e3e3ffce3fe3fffffff20000fc03c00e0f03f3830fc3
  | 3, 3 => 0xe38c0398032020d8080820280000ffe3fc0fcfe3fffffff30000e3e3c3ce3ce000000e30ffff039b332da00000000000e38c039b332da0db68000dabffff00000000031c7070c00000000383030c20c30b0a2c220000ffe3ffcff0c36b6aada3
  | 3, 4 => 0xfc03fc0fcc0383830e02e000039b330da0db6b6aadab1ffffc67fffff00097fff000ffff00000000000000000fff0380000000000ffc03680ffcffff001c003000fc0c0c303ce38ce3fbf3efbcfbefefbfbb0000000000000f0000000fc0
  | 3, 5 => 0xe0000000000000db68000d83fc0f0003fff00003fc03fffc0000e3e3c3ce3cfb8f8f3fba000f0000000ffffc0003fffc1c73fc64ccd250db6b6aadabfc0003fffc0fc0fc0ff3c03c1c7ffc64ccdfff249497f2540000ffe3ffcffce3efefbfb3
  | 3, 6 => 0x3fc0d800363628d83ffff00000000000363628000ffffffe3ffcffffffffffff3e38c039b332da0db6b6aadab03ff0003fffffffffc000fff0000e3e3c3ce3000000000000000ffe3ffcfffe3fff3cff3fffffc03fc0fcf03f3f3cfc3
  | 3, 7 => 0xe38c039b030c20db6b6aadabfc00fffc00000ffffc000fffe0730398ccd250db68955dabfc00ffffc3ce3fffff8f3fff0000e3e3c3ce3fe38f8f3ff2e38c000000000fdbfbfbe000ffff001c0030031c7070c1cdffff03fc03f030fc0c0c303c
  | 3, 8 => 0xe3fc039b33fda0ff6b6eadbfe38c039b332da0db6b0a2dabffff03fc03f03ffc9c9d727cffff1c1c0c30431c1010404cfc00ffffc3c00fffff8c0fffffff03fc03f030d808082028fc0ffffc000ffffffc03fffffc00fffc00000ffffc955fff
  | 3, 9 => 0xe38c03ff33fdb0db6b6aadbffc00fffc00000fffffffffffffff000000000ffffffff0001c73ffe7cfde7fe79f9f7e760000e060c0c21c2084851210fffffffc03f03ffffc0c3fffffff1c1c3c31c018606081890000e3e3f3cfb00363628d83
  | 3, 10 => 0xffe3c3ce3000000000000000fc0000000ffc00000ffc0000e3e3c3ce3ffffffffe32e38c039bfffda0db6b6aafffffff1c1c0000031c7070c1cdfc00fffc00000ffffff3cfffffff039b332daffffffff0000000ffe3c3ce3ce38f8f3e32
  | 3, 11 => 0xe3e3ffce3fff8fff3ffe0000ffe3f3cfbfe3ffefbff30000ffe3fc0fcfe3fff3cff3000003e3c3c03ce00f8c3e300070fc00ccd24f24909542540000ffffc3ce3ce38f8f3fff03f0000000000ffc00000ffc0000e3e3c3ce3ce38f8f3fff
  | 3, 12 => 0xe3fc039bfffdaffc03fc0ffc0000039b332da0db6b6aadabe3f0039bfff00fff6bfc0fff0000fc03fc0fcf03f3628fc3fffffffffffff0000000000000000003c3c00ffc00000ffc0000e3fbf3efbce38f8f3fbbffff03fc03f03fffffffffff
  | 3, 13 => 0x3ffe3e3fffffce38ffffe3200000003c3ce3000038f3000fc0ffffc000ff003fffff003ffff03fc03f030fc0c0c3000e3fc039bfffda0db6bfeadabfc0ffffffc0fff03fff3ffc30000fc00000fc003f003c003fc0ffffc000ff0036802a003
  | 3, 14 => 0xffffe3ffc3fe3cff8f8f3e3e0000fc03fc0fcf03f3f3cfc30000e3e3c3ce3ce3efefbe32fffffffffffffffffc00000003ff0003fff03ffc03fc3ffcfc00fc0000000ffffc000fc3fffffffc00000ffffc000fff03ff0003fffffffc03fc0ffc
  | 3, 15 => 0x3f00003fff00ffc038c0ffc0380039b332da0d803680dabffff000000000ffffffc00000000ffe3c3cffce3ff8ffe33000003e003c03ce38f8f3030fffffffc03fff003fc0ff003fffffffffc0fc00000000000ffff000000000ffffffff254
  | 4, 0 => 0xffff1c1c0031c01c7000c00dfc00fffffc0fcf03f3f3cfc300000003fc0fc00003f3c0001c73fc64ccd25f27fc97f2570000000000000ce0038c00000000fffffffff00000000fffffffffffffffff03f0000fc30000fc03fc0fc00003600d80
  | 4, 1 => 0x1c00fc64c0c21f24948512540000fc03fc0fcfffffffffff0000000000000f03f3f3cfc31c73006400d010240404101403f0000000000ffff3ffc000fc0ffffc000fff27fc97f257ff8c03ff332da0ff6f6aadbf0000fc03c00e0f03f3f3cfc3
  | 4, 2 => 0xe3e0c3c23ce08c8d3230fc00fffc00000ffff0000fff0000ffe7cfde7ce38f8f3e76ffff03fc03f03ffffffff03c0000fc63fccfdf23f7f7dfd30000e003f00f8f03f3f3cf8300000003300d80db6b6aadabe38c039b332da0d803680000
  | 4, 3 => 0xe000039b300d800363628d83fc0ffffffffff003fc03f0030000e3e3c3ce3c2084851210fffffffffffff00000000000fc73fffcccd25ffffc955fffffff03fc03f030fc0c00003ce38c039b332dafffffffffff00000000000000db6b6aadab
  | 4, 4 => 0xe38c0398000da0db6b6aa003ffff1c1c3c31c3007070c1c10000e3e3fffe3ce38f8f3ffe03f00003fffe3ffc03ff3ffc0000e3e3c3ce3cfbefefbfbb0000fc03fc0fcf0003f000001c731c040c104304101040441c73fc00cc024f2494955240
  | 4, 5 => 0x730000ccd250000095500003ff0003fffff000000000000000e3e3c3ce300303020c02ff8cfffc00000fffff6aaffffffffffffffff0d803680da80000e3e3c3ce3fffff8f3fff0000000000000003fc03f0030000000000000ffffffff000
  | 4, 6 => 0xffff000000000f1ff3f3c000fc00fffffc0fcffffc000fffe380039b332d80db6b6a8dab0000fc0000000000000000001c73fc64ccd25f2400940254ff8f039b332da0dbff6bfdab0000e3e003c03ce38c0c3e3203f0fc03fff00ffff3fc0fff
  | 4, 7 => 0x383300d80c36b628da30000ffffffffff2494955fff0000e3e3c3ce3ce38ffffe32e38c039b332dafff6b6aafff1c03fc6400025f249495525400000003300d80db63628dab0000e3e3c3ce3fe3fffffff303fc0003fffda00003fea000
  | 4, 8 => 0xffff0003fffffffffffff000fc00039800000ffffc000fff0000fffffffff00000000fff03f00003fffffffc03fc0ffcffff03fc000000fc0c0c303c0000e3e3f3cfb00000000000fc00fffc000fc003fc03c00303800003ff200ffc03f80ffc
  | 4, 9 => 0xfc0ffffc000ff0fffc0ff03fe38c039b332da0dbff6bfdabffffffffffffff24949552541c73fc64ccd250000000000000000003fff00ffc00000ffcff8cffff332daffffc000fffffff000000000f0003f00000fc00000000000ffffff3c000
  | 4, 10 => 0xe3e3f3cfbce38f8f3e32ff80ffff33200fffff680ffffc00fffffffffffffc000fff0000fffc0000000000000ffffffffc03fc0fc00000000000e380039b332c20db6b6a2dab0000000000000fffffffffff0000e3e3c3ce3fff8fff3ffe
  | 4, 11 => 0xe00c039b300da0036b62ad830000fffc00000ffc00000fff03ff00000000000003fff0000000ffffc3cffce38f8f3e330000000000000f2494955254ffff039bfffda00000000000fc00fffc00000ffffc000dabfc00fc0000000ffffc000fff
  | 4, 12 => 0xffe3ffce3fe3ffff3ff303f00003fff00f0003f0000003f00003fff00ffc97fd5ffcfc00fffc00000ffffc000fc303f00003fc000ffc03fc0ffc03ff00003c31c0000070c0000000fc64ccd25f24949552540000ffe3c3ce3f03f0000fc3
  | 4, 13 => 0xffe3c3ce3fffff8f3fffe000e3f800000fffec000fff0000fc03ffcfcfe3f3ffcff3e00c0398000da0db6802adabfc00ffff030c2fffff0a2fff0000039b332da00363628dabfc00fffc00000ce38c000e32fc00fffc00000fffff8f3fff
  | 4, 14 => 0xfffffc03fc0fcf1ff3f3cfc3fc00fffc00000ffffc000e320000e3e3ffcffce38ffffe32ffff03ff33fdb0db6b6aadabe3ff039b33fdb0db6b6ebdab00000003c3ce3ce38f8f30001ffffc64fcf3df2494f5d254fc0ffffffffff003fc03ffff
  | 4, 15 => 0xe38c039bff2da0db6b6aadabfffffc64ccd25ffffffff2541c73000000000f24949550000000fffffffff00000000dab000003e303cc30e30f0e3c320000ffffffffffffffffffff0000fc00000fcf03f3f3c00303ff0003fffff000036aa000
  | 5, 0 => 0x1ff3fc67fff25f24949552540000fffffffff00000000000fffffffc03fff0fffc0ff03fe38c039b332da0db6b6aac2203f00003fff00cf803ec0fb8e000039b030c20db68000dabfc03fffc00025ffffc015fff000000000000031c7070c1cd
  | 5, 1 => 0xffff000000000fff8fff3000e38c039b332da0db6b628dabffffffffffffff0003f00fc0e3fc039b332da0db6b6aadab1c73fc64ccd25ffc9c9d727c03f00003fff0000003fc000000700000ccd00ffc00940ffce38c0003300d80db6b6aa000
  | 5, 2 => 0xe3e000000fff8c000ffe03fc0003fffdaffc03feaffc0000fc0000000f009000024000000000000000c30b0a2000ffff039b332da0ff6f6ebdab1ff3fc67fff25ffc97fd5ffc00700000ccd00f2400940254ffff039bfffda0db6b6aadab
  | 5, 3 => 0xffffffffffffff03f3f3c000fc00fffc00000ffffc000ffc03f30003fff25ffc03fd5ffc0000e3e3c3ce3ce3ff8ffe33e38cff9bff2fe00000000000e38c039b332da0db68000000e00c0398000da0db6b6aadab0000fc03fc0fcf03f3f00fc3
  | 5, 4 => 0x3ff0003fffff00003fc0000e38c039b332da0db6bfffdab03f00003fff00ffc03680ffc000000000000000000000fff0000e3e3c3ce300000000e32e000039b300d80db68000dabfc00fffffc000ffffff00fff00000003fc0d8f03f3f3cfc3
  | 5, 5 => 0x3f00003fff000d800000da8fc0ffffc000ff003fc03ffff03ff000003f03000000c300003f00003ffffcffc03ffcffce38f039b332ff0db6b6bfdabfffffc03fc0fcffffffff000ffff03fc03f030fc000c003cfc0cfffc000da003fc02a003
  | 5, 6 => 0xfffffc1ffc3fc0000000000003f00003ffffc00003ffc000fc0ffffc00000ffffc03ffff03ff0003ffffff2497fff254ffff1c1c3c31c31c700001cd00000003fc000f03f3f3cfc0ffff000000000fffff6aa0001c73fc6400000f2494955254
  | 5, 7 => 0xe000039b000c00db6b020dabe38cff9bff2fe0db6b6aadab0000e3e3c3ce3fe38fff3e3200000003fc000ffc00000ffc03800003f3e00ffc03ec0ffc03f00003fff00f0000000fc01c73fffccff27f249495527cffff1c1c3c31c31c007001cc
  | 5, 8 => 0xfff0fffc00000ffffffc0ffffc00fffc00000f0000000fc0fffffc64ccd25f24949552540000ffe3ffcffce38f8f3ff30000fc03fc0fcf03f3f3cfc00000ffffffffff03f3f3cfff00000003fc000f0003f00fc0fffffffffffffffc03fc0000
  | 5, 9 => 0xfc03fc0fc00000000fc3ffffffff332da0000000000003f00003fff00ffc000000000000e3e3f3ce3ce38fef3fb200001c003c01c3007070c1c1fc0fffffc3cffce3ff8ffe330000e3e0000e30038c0330020000000000000ffffc000fff
  | 5, 10 => 0xfc00fffc00000ffffc03ffff0000e3e3c3ce3fe3ff8f3e32e000e3f800000cfbec000fbbff8f03ff332db0db6f6abdab0000fc03fc0fcf03fff3ffc3e38c039b332da0db6b6aadabfc0ffffc000fffffffffffff0000fffffffff0fc0c0c3fff
  | 5, 11 => 0xfc00fffc00000fff68000fff0000000000000c0383830000e38c039b332da0db6b6aadabe38c039b332da0db6b680dabfc00fffc00000ffffc0c3fff0000e3e3ffcfbfe3efffbff300000003330d80c3636a8da300000383030c20c36b0a2da3
  | 5, 12 => 0xffff03fc03f030fc0c0c3fff0000fc03ffffff03f3f3cfc3fc00fffc00000ffffc000fff000003fc03f030000000003c1c73fc64ccd25f2497fff25403ff0003fff00ffc03fffffc00000003fffff00000000000
  | 5, 13 => 0xce38f8f3e3203f00003fff00ffc03fc0ffc00000003c0000ffc03800ffc03f00003fff000d80368000003f0000003f00ffc000c0ffc0000fc03fc0fcf27f7f7dfd7000003e003c0300000000000fc00fffc00000cfbec000fbb
  | 5, 14 => 0xe38cfffffffff0db6b6aafff0000039b332da00000000dabffff00003c30031c7070c1ccfffffc03ffffc00000000000ffff03fc03f0300000000000ffff03fc03f030fffc0ff03fe000ff9800000ffff8000fffe38cff9bff2fef03f3f3cfc3
  | 5, 15 => 0x1ffffc64cff27f24949d7254fc0f1c1c0001c0007000c00103f00003fff00ffc03fc0e30e38c039b332da0db636a8dab0000fffffffff00000000ffcffff1c1f3c3dc31f7372cdcfe3ff039bfffff0db6b6aadabffff03fc03f030fc0ffff03c
  | 6, 0 => 0xff8cffff332da0db6b6aadabfffffc1ffc3fcf03f3f3cfc3ffff000000000ffffff3c000e38c03fb33edb0fb6f6ebdbb00000003fc000fe38fff3fc00000000000000fe38fff30000000fffffffff00000000fc3e38c0003332d80db6b6aadab
  | 6, 1 => 0x38c0003332da000036aa00003f0000000000ffc03fc00000000e3ffc3fe3ce38f8f3e3e0000e003fc0e0f0383f30fc20000fc03ffffcf03f3f3cffffff0fffffff00ffc03fc0ffcffff0398032020fc0c0c3028e38c039bff2fe0db6bfbedab
  | 6, 2 => 0xf0000000ff0000003f000fffffffffffff00000000fff0000fffffffff0000000000003ff0003fffff00003f3c000ffff0003fff0000000000000e3ff039b332da0db6bfffdabfc0ffffc00003ffffc003fff0380fc03ff2fcfdbf3fbcfeb
  | 6, 3 => 0xfc0ffffc000ff000000000000000fc64ccd2500000000254ffff000000000cfbefefb0000000e3e3c3ce3fe79f9f7e76e38c039bf3efb0db6befbdab1c73fc64ccd25f2494955fffffff000000000ffffffff0001c73fc64ccd25f0090914240
  | 6, 4 => 0x3f00003fff00ffc03fffffc0000e3e3c3ce3000038f3000ffff000000000ffffffff00303f00003fff00ffc03f00ffce38c039b332da0db0b6a2daaffff001c3c31c01c0070c00c0000e3e3c3ce3cff8f8f3e3efffffffffffff003fc03f003
  | 6, 5 => 0xfc00fffc000000d800000da81c73ffffffffff2494955fff0000e3e3c3ce30038c033002fff0fffffff0000000000000ffff000000000fffff8f300003f00003fff00fffffffffff0000000000000ffc03fc0ffc0000fffffffffce38f8f3e32
  | 6, 6 => 0xffff0003fff00ffffffff000fc0f03fc000030000c003000e000ff9800000fdbf8000feb0000fc03fc0fcc03e3e38f8303f00003fff00ffc03fc0fffe38c039b332da0db6b6aad83ffff000000000fdbfbfbe000ffff000000000fff6bfea000
  | 6, 7 => 0xe3e3ffce300000000000e000039b332da0db68000dab0000e3e3c3ce300000000e32ffff000000000ffff3ffc000e38c039bfffff0db6b6aadabff8c039b332da0db6b6aadab03ff0003fff1cffc03fccffc0000fc03fc0fc00363628000
  | 6, 8 => 0xfc00fffc00000fff8c000ffe03f0000333200ffc03fc0ffcffff03fffff03ffc0ffc3ffc03f0000003f000fc000c003c0000fc03fc0fcf03f3f3cfff03f00003fff00ffc0ffc3ffc1c73fc64ccd25f2494955000ffff0000000000fc0c0c3000
  | 6, 9 => 0xfc0ffffc000ff003fc0000030000e3e3fffffce38f8f3e32fc00039800000ffffc000dab00000003300d8f03f3f3c000fffffffffffff0db6b6aa0000000000000000fe3ff8f3000ffff000000000ffffffff03c0000fc03fc0fcf03f3830fc3
  | 6, 10 => 0xfc0c0c303c03f00003fff00ffc03fc0da8ffff03fffffff0ff6ffffdbfe38c039b332dafdbfbfbedabe0000003300d80db6b628d83fff0fffffff00ffffc000fffffff00183021831c7070c189e38c039b332da0d800000da8
  | 6, 11 => 0xfc03fc0fcf03f3ffffc3fffffffffff00fffffffffffffff1c1c3c31c31c7070c000ffff0003fff00ffc03fc0ffce38c039b332da00003600d8003f00003fff00ffc03fc0ffce38c039b332da0db6b6aada8fc0ffffc00000003fc03f003
  | 6, 12 => 0xfc00fffc000e3003fc03300300001c1c3c31c000000001cd03f00003c3c00ffc03fc0ffc0000000000000ce38f8f3e321c73fc64ccd25fffffffffff0000fc03fc0fcf03f0000000e38c039b332da0db6b6aafff1c00fc64cc024f2494914254
  | 6, 13 => 0xe38c039b332da0ff6f6ebdbfffff03fffffff0000ffff00003f00003fff00fd803f80fe80000fffc000ff00000000003fc00000000000ffffc000ffc03f0fc03ffffcffc03fc0ffc03ff0003fffff003fffff003fc7ffffcccd27f249c957254
  | 6, 14 => 0xfc0ffffc000ff003fc03f0000000e3e0000e3ce38f8f3002e38cfc03fc0fcfdbfbfbefc3ff8cffff332da00000000000ffff0000000000d803680000fffffffccff270fc0c0c327c03ff0003fffff0fc0ffff03c000000000000000003fff000
  | 6, 15 => 0xfffffffc000ffffffffff003fc0f000000000003fc03f000fffffffc3c3ff003fc73f003ffffffffc3ce30000000000003800003332d80d803680da8fc00fffc00000fdbf8000febe38c039b300d80db6b6aadab03ff0003fffff00003fff000
  | 7, 0 => 0xfc03ffcfff03f3ffffc30000ff83ff0fefc3fbfbefe30000fc67fcdfdf03f3f3cfd700000000000000e00c0c30001c03fc640002500094015000ffff000000000000000000000000fc03fc0fcf03f3f3ce0203f00003fff00ffc03fc0fc0
  | 7, 1 => 0xfc03fc0fcf0383f30fc20000e3e3ffce3ce38f8f3e32ff8fffff332ff0dbff6bfdabe00c0398000da0036802a0030000fffffffff003fc03ffff0000e3e3c3ce30e00c0c30300000000000000fffffffffff0000e060c0c21ce38f8f3210
  | 7, 2 => 0x1c70fc64ccd00f2494940254e38c039b332da0db6b6aadab0000fc03300d8f03f3f3cfc3fffffffffffff0fc0c0c303cffff1c003c01c31c7070c1c10000e3e3ffce3f0003f00fc003f0fffffffffffc03fc0fff00000003fff0000000000ffc
  | 7, 3 => 0xffff000000000fffffffffff0000000000000ffffffff000e3ff039b3f3de0db6b7aedab0000fc03fc0fcf0363f28fc31c73fc64ccd25f24940002540000fc03fc0fcf03f3f3cd8303800003300d80db636a8d83e38c039b332da00363628000
  | 7, 4 => 0xe38c000000000cfbefefb000fc00ffffc3ce3ffffc000fffe38ce3fbf3efb0db6b6aadab0380e3e3f3ee3cfb8fef3fbae38c039b332da0c30b0a2c22e38c039b332da00360000d83fc0ffffc000ff003f003c003fffffffffffff00003fff000
  | 7, 5 => 0x3800000000000d80368000003f00003fff00fff8fff3ffc0000000000000f03f000000003f0e3e3fffe300000000000fff0fffffffe3fffffff3fffffffe3fbf3efbfffffffffbbfffffffffffffce38f8f3000e38c039b332dacfbefefbdab
  | 7, 6 => 0xfffffffffffffcfbefefbfbbfc00e3e3c3ce3fffff8f3e32e38ce39bf32facdbebebafabfc00ffffc3ce3ce38f8f3e32fffffffffffffc0383830e02e38c0383030c20db6b6aac22ffffe3e3c3ce3ce38f8f3e32e38c039bff2dafdb6bfaafeb
  | 7, 7 => 0xf0003f00000e3fce3fbffffbfffefffbffffc00ffffc3ce30000000000003f0fc03fc0fcffff3ffcfc3e38ce3fb332dacfbef6aafbbffffe3e3c3ce3ffffffff000fffcfffffffdaffffffeafffffffffffffffffffff6aafff
  | 7, 8 => 0x3f0e3e3fffe3ffc03fc0ffcffff000333200ffffffffda8ffffffffffffffdbfbfbefeb00000003fc00000000000000ffffe3e3fffe3ffffffffffee38c00183021801860608189fffffc03ffffcffffffffffffc001c1c0000031c700001cd
  | 7, 9 => 0x3800003f3e00cf803ec0fb8ffffffffc3ce3fffffffffffffffffff332dafffffffffffff8c039b332dafffff6aadabfc00e3e000000ffffc000e32ffffffffffffffffffffffc3fffffffffffffffffffffffc03f0e003fffe0fff83ff0ffe
  | 7, 10 => 0x3f0000333200ffc03fc0da8fffffffffffffce38c000e32e38ce3fbf3efb00000000000e3fc039b332dafff6bfeadabff8c000000000fffff6aa000e38c0000000000000000000003f00003fff00ce0038c0e3003f00383fffc2fff0bfe2ffe
  | 7, 11 => 0xfc00000000000fffff8f3000ffff0383030c2ffffffffc2203f0000000000fff8fff3000ffff039bfffdafffffffffffffff000000000ce38f8f3000ffffff9bff2fefffffffffebffffffffffffffff6bfeafff038000033320000000000000
  | 7, 12 => 0xfc00ffffc00e0fffff830fffffff0003fc000fffffffffc0e38c039bf3edacfb6beeafbbff8cffffff2feffffffbefffffff0003c3c00ffffffffe30fffffffffffffffffffffdabffffffffffffffffff8f3fff03800383332c20db0b6a2daa
  | 7, 13 => 0xfffffffffffffce0038c0e3003f000003c30031c007001ccfff0ffffffffcfffffffcfff03f0e3e3fff00fff8ffc0ffe03800003ff200fd803f80fe803f00003c3c00ffc03fc0e30ffffffffffffffff8fff3ffe03f0e3e3fffe3ce38f8f3e32
  | 7, 14 => 0xfffffffffffffffffff3cfff03f00003fff00ffff3ffcffcfff00003fff00ffffffc0ffce3fc0003fff00fff6bfeaffce38ce3e3c3ce3cfbefefbe3203f00003fc000ffc03fc0fc0fffffffffffff0c30b0a2c22fc0000000000000000000000
  | 7, 15 => 0xffffe3e3c3ce30000000000003f00000000000000000000003f0e3e3c3ce3fff8fff3e32ffffe3e000000ffffffffe32fffffffffffffffff3ffcffffff0000000000ffffffc0000ffffffffffffffffffffffffff8cfffff3efbfffffefbfff
  | 8, 0 => 0xfffffffffc0fcfffffffffffe3fc000000000fff6bfea000e38c0003332000db6b6aada8e38cff9b332dafdbfb6aafebffffe003c00e0ffffffffe02e38ce3fbf3efbce38f8f3e32e3fcff9bffffeffffbffeffffc00fc03fc0fcffffff3cfc3
  | 8, 1 => 0xfffffffffffffffffffffe32fffffffffffffffffffc0fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4108248b300d854b63628d8393f04937fff00ffd23fc0ffcd2406dbd55748fff61200ffffffffffffffffab6dedffb7f0000000000000549212004809240493555700ffd21200ffc6dbf9242aa8b7febfffff480400024891004854b61200d83
  | 0, 1 => 0xfe40fffd55748ab6dc000b7f4108248b300d854b63628d83ffff9242aa8b7ffffffff480bfffdb76effb7ab49edff27cffff9242aa8b7ffffffff4806dbfffebffcffaa2dedffb736dbfb6caaa8ff002dedff003fffffffffffffab6dedffb7f
  | 0, 2 => 0x6dbf9242aa8b7febfffff4806c00924000000febfd200480d2406dbd55748fff61200ffffe40fffd55748ffffd200fff6dbf9242aa8b7aa2dedff000fffffffffffffab6dedffb7ffffffffffffffab6dedffb7f6dbf9242aa8b7febfffff480
  | 0, 3 => 0xfe40fffd55748ffffd200fff418c248b320da54b636aad83d2406dbd55748fff61200fff010000033000054923600d804100248b3004854b63600d8392406dbd5574801400000b7f9340493775700ffd23600ffc93f04937fff00ffd23fc0ffc
  | 0, 4 => 0xe38c279b332da5db6b6aadab92406dbd5574801400000b7f6dbfffebffcfffebfffffff36dbffecbfe8fffebffffffc3492a9002a80b4f4bf3f3c480e2002799112485db69200dab01bf0002aa8b700002dff0006c00b6c800048002dc000003
  | 0, 5 => 0xe380279b332485db6b680dabf2406fbd55748fff69200fff492afc8bfc0fcf4bf3f3cfc383800113332005d923680da8fe40fffd55748ffffd200fff6dbffecbfe8ffaa2dedffb43bef7db74cff27ab49c9d727c6c95fecbd68ebfebffaf3fc3
  | 0, 6 => 0x659da6cbb28fbdebefefbd8393c0493777700ffd23680ffc492ab48bb80fcf4bf3f3cd8393ff4937fffb7ffd23fffffcffffb6cbba8ffffffffffd834800fc8954048f4bf1200fc393f04937fff00ffd23fc0ffc6c0fb6c8000ff002dc03f003
  | 0, 7 => 0x6dbd5574800000000b7f2495e3e3c3ce3ce38f8f3e3241bf248bba8ff54b63fffd83fe40fffd55748ffffd200fff6dbffecbfe8fffebffffffc3ffff9242aa8b7ab6dedff000b6d5037403f030b40c0c303cfffffffffffffab6dedffb7f
  | 0, 8 => 0x1dffd866eedb7a2496dff254ffffdb77fffb7ffffffffffc01b00002aa800fe923fc0480618c278b330da5cb6b6aada36dbf9242aa8b7febfffff480b7ff0376abfb70b40edff03c4108248b300d854b63628d83fe40fffd55748ffffd200fff
  | 0, 9 => 0x6dbf9242aa8b7febfffff4806dbfb6cbba8fffebfffffd83410800022009054b636284806dbff3e3ebcf7febfffffeb2492ab48bb80fcf4bf3f3cd834920fc8bfc048f4bf3f00fc392400014003000140000000c6dbf9242aa8b7febfffff480
  | 0, 10 => 0xffffffffffffffffffffffff93f04937fff00ffd23fc0ffc6dbf9242aa8b7febfffff480c388259b332d85db636a8dab1c73d864ccd25a249495525493f04937fff00ffd23fc0ffc412a248bb80fc54b63f3cd836dbfb6cbba8fffebfffffd83
  | 0, 11 => 0xfe40fffd55748ffffd200fffffffffffffffffffffffffff6dbf9242aa8b7febfffff4806dbf9242aa8b7febfffff480ffffffffffffffffffffffff492afc8bfc0fcf4bf3f3cfc36dbf9242aa8b7febfffff48093604937fd700ffd23f00ffc
  | 0, 12 => 0xc388259b332d85db636a8dabfe40fffd55748ffffd200fff93f04937fff00ffd23fc0ffcffffffffffffffffffffffff93f04937fff00ab402dc0b7cfe40fffd55748ffffd200fff6dbfffebffcffee3dfdfff736dbf9242aa8b7febfffff480
  | 0, 13 => 0xfff0fffffff48ffffffc0fff6c00ffe955448febfd200ff3e38c268b320da5db6b6aad836dbfffebffcfffebfffffff301b04923ffc00fe923fc0ff0fffffffffffffab6dedffb7fda40fdbd55748ffff1200fffd3f86dbffffd8fff63fe8fff
  | 0, 14 => 0xffffdb77fffb7ffffffffffcffff9242aa8b7ffffffff4806dbf9242aa8b7febfffff48093f04937fff00ffd23fc0ffc618c268b320da5cb6b6aad8301204803fc000f4923f00fc0d3f86dbffffd8fff63fe8fff92d04937d7f00ffd23ac0ffc
  | 0, 15 => 0x6dbfffebffcfffebfffffff34108248b300d854b63628d83dbfafdbfffffcab6d2dfcb7fff48ffff757d8fffff628fffda40fdbd55748ffff1200fff93f04937fff00ffd23fc0ffc93f04937fff00ffd23fc0ffc6dbf9242aa8b7febfffff480
  | 1, 0 => 0x93f04937fff00ffd23fc0ffc4108248b300d854b63628d836dbfffebffcfffebfffffff3e38c279b332da5db6b6aadab93f04937fff00ffd23fc0ffc9240493555700ffd21200ffce2002799112485db69200dabb6d5cb77d7fa3fffafaf3ffc
  | 1, 1 => 0xf2406fbd55748fff69200ffffe40924000000ffffd2004806dbfffebffcfffebfffffff3ffffffffffffffffffffffff4108248b300d800242428903ffffffffffffffffffffffff6dbfffebffcfffebfffffff3e38c268b320da5db6b6aad83
  | 1, 2 => 0xffffffffffffffffffffffffbe40db7445700ab49c00027c41286c8bfc0d8f4b63f28fc3d3f86dbffffd8fff63fe8ffffe40fffd55748ffffd200fff60002789110485cb69200da3e38c279b332da5db6b6aadab24958242828a3ce38f8f3400
  | 1, 3 => 0x492afc8bfc0fcf4bf3f3cfc32495e3e3c3ce3ce38f8f3e32ffff9242aa8b7ffffffff480489a552bc3c1cce1538cce31f3f06fbffff48fff6bfc0fff00006dbd5574854921200fff4000248b100c854b63220d83ffffffffffffffffffffffff
  | 1, 4 => 0xdb6a1c1c3c31c31c7070c1cdb6d5ebf7d7fe3fffafaf3ffeffffb6cbba8ffffffffffd83e38c279b332da5db6b6aadab492a14082801c0005050c001b6d5ebf7d7fe3fffafaf3ffe0000412141400ce101000e3000006da95544800000000b73
  | 1, 5 => 0x618c268b320da5cb6b6aad83ffffb7dbbbaffffffffffdabe2000200000005db6920048024958242828a3ce38f8f34006dbfffebffcfffebfffffff3492afc8bfc0fca02d2d3cb4300006dbd5574800000000b7fffffffffffffffffffffffff
  | 1, 6 => 0xdadab5bc03ffc0b6d00fc03fffffb7dbbbaffffffffffdab492afc8bfc0fcf4bf3f3cfc3e380279b332485db6b680dabfffffecbfe8fffffffffffc34908fc8b740d8f4bf3628fc3ffff9242aa8b7ffffffff480b6d54b7447f030b40c0c327c
  | 1, 7 => 0x24958242828a38a28e8f3000492ab48bb80fcf4bf3f3cd8393f0248aaa848ffd23fc0483efbf9242aa8b7ffbfffff480db6a1c1c3c31c75d7170c5cde38c279b332da5db6b6aadab9240493555700ffd21200ffc49bffc8bfe8fff4bf3ffffc3
  | 1, 8 => 0x2495e3e3c3ce38a28e8f3a32e284279b132ca5db6b2a2dabffff9242aa8b7ffffffff48092d04937d7f00ffd23ac0ffc0000e083c00e0c4383830e02ffff9256aabb7ffffffff48c492ab48bb80fcf4bf3f3cd83fffffffffffffab6dedffb7f
  | 1, 9 => 0xc33d860ccc25a209495525093f00002aa800ffd23fc0480659d8242a28b3debefefb4806dbf9242aa8b7ee3dfdff4002495e3e3c3ce3ce38f8f3e326c95ffebd7cebfebffaf3ff32495e3e3c3ce3ce38f8f3e32ff6afffffd7fcab6ded3cb7f
  | 1, 10 => 0xdb6a1c1c3c31c2145050c14d6dbfffebffcfffebfffffff3db6a7dbd7d75c31c7070cbfff3fc6fbffffdafff6bfeafff6dbff7ebfbcfffebffffffb3707c6eacccddaa264896a2576dbffecbfe8ffee3dfdfff43e380279b332485db6b680dab
  | 1, 11 => 0xffffffffffffffffffffffffc2002599112485db61200dabf3cc279f333da5df6b6aadaf555924ef30dd956f67669d97ffffffffffffffffffffffff92400134017000140000003c0822d800cc024a0090914240ffff9242aa8b7ffffffff480
  | 1, 12 => 0x6dbfffebffcfffebfffffff3492afc8bfc0fcf4bf3f3cfc3e38c279b332da0924a4aa92b2495e3e3c3ce38a28e8f3a32dbfafdbfffffcffff3ffcfff924000140030055d2120048c8f839153332255d9b7695da82495e3e3c3ce3debafaf3eb2
  | 1, 13 => 0xe38c278b330da5db6b6aada3b6d56ec95684b0b40c0c3b436dbfffebffcfffebfffffff3fe40fffd55748ab6dc000b7ffe40fffd55748ffffd200fffdb6afdbffd7fcffff3f3cfff492afc8bfc0fcf4bf3f3cfc3659de7ebf3cfbdebefefbfb3
  | 1, 14 => 0xffffffffffffffffffffffff6dbfffebffcfffebfffffff30dbf9042aa8b700096dff000e2002799112485db69200dab9e73d874ccf25a349495525c9240493555700ffd21200ffcffffffffffffffffffffffffe2002799112480924800092b
  | 1, 15 => 0xe38c279b332da5db6b6aadab9240493555700ffd21200ffc6dbff3e3ebcf7ee3dfdffe32b6d56ffd57f4b0b40c0c3b7f6dbfffebffcfffebfffffff36dbfb7cbbb8fffebfffffda3e2002799112485db69200dabe38c279b332da5db6b6aadab
  | 2, 0 => 0xfe40fffd55748ffffd200ffff64027fd117485ff6d200dbffffff3e3ebcf7ffffffffeb2f7dd27ff33fdb5ff6f6ebdbf492afc8bfc0fcf4bf3f3cfc3e300279b312485db6b600dab1c40d86444500a24940002541c73d864ccd25a2494955254
  | 2, 1 => 0xfffffffffffffef7dfdfff7f000000000000054921200480b6d58242828a3fffafaf3480b6d5037403f030b40c0c303cffff9242aa8b7ffffffff4806c0fb6c8000ff54bfd23f4832495a2c2828e30028e8f3002492a9136a97b4f4bf3f3c4bc
  | 2, 2 => 0xf3fc6fbffffdaab64adeab7f2495036003c030a00c0c3030fe40fffd55748ffffd200fff6dbfffcbff8fffebffffffe3ffffffffffffffffffffffffe308279b312d85db6b628dab492afc8bfc0fcf4bf3f3cfc36dbfffebffcfffebfffffff3
  | 2, 3 => 0x6dbfffebffcfffebfffffff3dbfafdbfffffcffff3ffcfffffffdb77fffb7ffffffffffce38c268b320da5db6b6aad836dbfb7cbbb8fffebfffffda3e38c0202220925db6b6aa48000904123c3c00ce1038c0e306495e7ebd3cebdebefaf3fb3
  | 2, 4 => 0xffffb7dbbbaffffffffffdab93c0493777700ffd23680ffc00006dbd5574854921200fff25254a43fc003f492ff03fc02cb7fbe3cfce7ee39f9f7e72e38c279b332da5db6b6aadabe38c279b332da5db6b6aadabdb6afc9ffc3fcf5ff3f3cfcf
  | 2, 5 => 0xb7f5ebf7fffe3fffafff3ffeffffdb77fffb7ffffffffffc9240000000000ffd2120048092c0493757700ffd23280ffc659da6cbb28fbdebefefbd83e38c4a26665925db6b6aa6d4ffffb7dbbbaffffffffffdabfffffecbfe8fffffffffffc3
  | 2, 6 => 0x41286c8bfc0d8f4b63f28fc32495a3c3838e3ce38f8f3c229240000000000014000000002495a3c3838e3ce38f8f3c22f3fc6fbffffdafff6bfeafffe695e7fbd3eebdfbefaf3fbb20002381010404c309000c222cb7db60cfc27aa09c9d7270
  | 2, 7 => 0xeb2aff9bfd2fcfdbfbf3cfebe284279b132ca5db6b2a2dab01bf6dbffffff00002dffb7fff6afffffd7fcffffff3cfffefbffffbffeffffbfffffffbd348249f303d855f63628d8f2495e3e3c3ce3ce38f8f3e32618c0202220925cb6b6aa480
  | 2, 8 => 0x6dbfffffffffffebffffffffebaeff9bff2fefdbfbfbefeb2495c363c3ca3ce38f8f3e30efbfb7dbbbaffffbfffffdabffffffffffffffffffffffff9240493555700ab400000b7c252ae3e169454ce38d50ce32b6400374017000b40c00003c
  | 2, 9 => 0xffff9242aa8b7ffffffff480e2002799112485db69200dab2495efffd7febce38f8f3f7f2495e3e3c3ce3ce38f8f3e322495e3e3c3ce3ce38f8f3e32c380259b332485db63680dab6dbfffebffcfffebfffffff3db6afdbffd7fcffff3f3cfff
  | 2, 10 => 0xfe40924000000ffffd200480092ad802ec0b4a0092d3c240e28427991324a5db69282dabe38c279b332da0924a4aa92b82000111112005d921200da8fe40fffd55748ffffd200ffff6d527fd13f4b5ff6d2c3dbf659d27eb33cdb5eb6f6ebdb3
  | 2, 11 => 0xe280279b132485db6b280dabe3bf279bbbaff5db6bfffdab93604937fd700ffd23f00ffcfe40b7d911248ffffd200dabb6d5e3e3c3ce3fffafaf3eb2ffffdb77fffb7ffffffffffc4895fc895684bf4bf12c3fc37c7ffeecccdffa26dc97f257
  | 2, 12 => 0xb6d5ebf7d7fe3ab68e8f3b7effffffffffffffffffffffff1c73b5d999a6da249495592b1dccd86666592a24964aa254e38c279b332da5db6b6aadab5d7bfceffcdfdf6ff7f7dfd7b6d5ebf7d7fe3ef78f8f3f7e6c3fb6c8888ff002dc97f003
  | 2, 13 => 0x6dbff3e3ebcf7febfffffeb2492af083e80f4f4bf3f3ce82ffff9242aa8b7ffffffff480492afc8bfc0fcf4bf3f3cfc36dbfffebffcfffebfffffff36dbfdb63ffcb7febfffffff0fffffffffffffffffffffffff2406fbd55748fff69200fff
  | 2, 14 => 0x4108e48bf00f8d4be3e38f8300002083000c044303020c022495e3e3c3ce39aaaeaf3ab2618c278b330da5cb6b6aada3ffff9242aa8b7ffffffff48092400014003000140000000c9240e097c03e0c5783830e0e492afc8bfc0fcf4bf3f3cfc3
  | 2, 15 => 0x25b5ebe3ffce3febafff3ff293c0493777700ffd23680ffcffccffff777dafffff6aafff93f04937fff00ab402dc0b7c492afc8bfc0fcf4bf3f3cfc301bf0002aa8b754923fff480b6d5037403f035fd2d2c34bcaaa6db10cf226a9098996268
  | 3, 0 => 0xe380279b332485db6b680dabb6d5cb77d7fa3fffafaf3ffc2495c363c3ca3ce38f8f3e3038e63b870f1c66c71b1a6c6601bf0002aa8b700002dff00001bf6dbffffff00002dffb7f92400c1c143080140000014dffff9242aa8b7ffffffff480
  | 3, 1 => 0x2400e3e141440ce38d000e326db0b6caaa848002dedc0003e38c279b332da5db6b6aadab2495a3c3838e3ce38f8f3c22db6a5d3d7d71cffd7170cffd2495e2c3c28e3ce38f8f3e026dbff7ebfbcfffebffffffb324958e5e96babce38f8f354d
  | 3, 2 => 0xc308249b302d855b63628d8b492afc8bfc0fca02d2d3cb432495a2c3828e3ce38f8f3c02e308279b312d85db6b628dabe38c279b332da5db6b6aadab2495e3e3c3ce3ce38f8f3e326dbffbe3ffcf7febfffffff24800fc8bd40e8f4bf3a30fc3
  | 3, 3 => 0xa284031003202090080820286dbfffebffcfffebfffffff32495e3e3c3ce3ce38f8f3e32ffffb7dbbbaffab6dedff92be38c279b332da5db6b6aadabdb6a10002801431c7070c08020842383030c24c30b0a2c226dbfffebffcfffebfffffff3
  | 3, 4 => 0x492afc8bfc0fce43d3d3cf43e38c279b332da5db6b6aadab0dbf9042aa8b700096dff000ffff9242aa8b7ab6dedff00093c0493777700ffd23680ffc92400014003000140000000ce79de7fbf3efbdfbefefbfbb0000480154000f4921200fc0
  | 3, 5 => 0xe2002689100485db69200d836c0fdb75557b7002dc03fb7ca695e3f3d3ee3dfbafaf3fba924f4935557b7ffd2123fffc1c73d864ccd25f6db5b556d4b76a0376a97b40b40ed3c03c1c7fd864ccdb7a249497f2546dbfffebffcfffebfffffff3
  | 3, 6 => 0x492afc8bfc0fcf4bf3f3cfc3ffff9242aa8b7ffffffff480ffffffebffcffffffffffff3efbfb7dbbbaffffbfffffdab01bf0002aa8b754923fff4806dbff3e3ebcf7aa2dedffa326dbfffebffcfffebfffffff3fffffecbfe8fffffffffffc3
  | 3, 7 => 0xe38c279b332da5db6b6aadabff6afffffd7fcffffff3cfffe233279999a6d5db69b55dabfed5ffffd7febfffffaf3fff2495ebe3d7ce3febafaf3ff2ebae9202aa0b6fdbfbfbe480924000140030011c2020008c92400134017000140000003c
  | 3, 8 => 0xf3dc27bf33fda5ff6b6eadbfe38c279b332da5db6b6aadabb6d5037403f030b40c0c303c9a6218140c3042141010404cfed0ffffd7f48fffffac0fffb6d5037403f030b40c0c303cfe4ffffd557ffffffd23fffffe40fffd55748ffffd200fff
  | 3, 9 => 0xe38c27bf337da5db6b6aadbffe40fffd55748ffffd200fffffff9242aa8b7ffffffff4803cf7fbe7cfde7ee79f9f7e760411c060c0c2182084851210fed5fffd57f4bffffd2c3fffdb6a1c1c3c31c31c7070c1cd659de7ebf3cfbdebefefbfb3
  | 3, 10 => 0x6c95ffebd7cebaa2de8f3b73da40fdbd55748ffff1200fff2495e3e3c3ce3debafaf3eb2e38c6fbf777da5db6b6aafffdb6a1c1c3c31c31c7070c1cdff6afffffd7fcffffff3cfffffffb7dbbbaffffffffffdab6c95ffebd7cebee3df8f3f73
  | 3, 11 => 0xb7f5ebf7fffe3fffafff3ffe6d9dffebf7cfbfebffefbff36d2affebfd4fcfebfff3cff324954363c3c03ce10f8c3e301872d824ccd24a24909542542495efffd7febce38f8f3f7f93f04937fff00ffd23fc0ffc2495e3e3c3ce3ce38f8f3e32
  | 3, 12 => 0xf3fc6fbffffdafff6bfeafff000025991124854921200dabf3f06fbffff48fff6bfc0fff492afc8bfc0fcf4bf3f3cfc3fffffffffffffab6dedffb7f92d04937d7f00ffd23ac0ffc2495e7fbd3eebce38f8f3f3bb6d5037403f035fd2d2c34bc
  | 3, 13 => 0x25bfe3e3ebcf7ce38fdffe3200950002828a3000028f30006c0fb6c8000ff002dc03f003b6d5037403f030b40c0c303ce3bc279bbbada5db6bfeadab6d2ffecbfc0fff4bfff3ffc3480ab488000fc002d003c0036c0fb6c8000ff002dc03f003
  | 3, 14 => 0xb6d5e3f7c3fe3cf78f8f3e3e492afc8bfc0fcf4bf3f3cfc3659de3e3e3cf3debefefbeb2ffffffffffffffffffffffff93f54937fff03ffd23fc3ffcfe40fec954048ffffd200fc3ffffffffffffffffffffffff93ff4937fffb7ffd23fffffc
  | 3, 15 => 0x93f04937fff00ffd23fc0ffc8380259b332485d923680dabffff9242aa8b7ffffffff4806c9ff7ebc3cffce3df8ffe332495836283ca3ce38f8f34306c9fb6c8028ff002dc0ff003fffffffffffffab6dedffb7fffff9242aa8b7ffffffff480
  | 4, 0 => 0xda4a141c0031c0145000c00dff6afffffd7fcffffff3cfff012a0002a80b400002d3c0001c73d864ccd25a249495525424958242828a3ce38f8f34002495efffd7feb8a28e8f3b7fffffffffffffffffffffffff492afc8bfc0fcf4bf3f3cfc3
  | 4, 1 => 0x1c51d864c4d21a2494851254492afc8bfc0fcf4bf3f3cfc30000000000000549212004801451006400d0102404041014dbfa9002aa8b4ffff3ffc4806c0fb6c8000ff002dc03f003f7cc27ff337da5ff6f6aadbf492afc8bfc0fcf4bf3f3cfc3
  | 4, 2 => 0x2495c360c3c238a08c8d3230fe40fffd55748ffffd200fff2495ebe7c7de3ce38f8f3e76ffff9376abfb7ffffffff4bc4d3bfcebfccfdf6bf7f7dfd3492af48bf80fcf4bf3f3cf834108248b300d854b63628d83e38c279b332da5db6b6aadab
  | 4, 3 => 0xe308279b312d85db6b628dab6c0fb6c8000ff002dc03f0032495e3e3c3ce38a28e8f3a32db6a7dbd7d75c2145050cb7ffe73fffdddf6dffffdb55fffb6d5037403f030b40c0c303ce38c279b332da5db6b6aadab000000000000054921200480
  | 4, 4 => 0xe38c268a220da5db6b6aa483db6a1c1c3c31c31c7070c1cd2495ebf7d7fe3ce38f8f3f7e93f54937fffa3ffd23ff3ffc2495e3e3c3ce3debafaf3eb2492afc8bfc0fcf4bf3f3cfc3186218040c104204101040441c73d840cc825a2494955240
  | 4, 5 => 0x330000888250000095500001bf0002aa8b700002dff0002495e3e3c3ce3ce38f8f3e32ffccffff777dafffff6aafffffffffffffffffffffffffff2495e3e3c3ce3debafaf3eb200000000000000000000000024958242828a3debafaf3480
  | 4, 6 => 0xdb6a9002a80b4f5ff3f3c480ff6afffffd7fcffffff3cfffe388279b332d85db6b6a8dab4800fc8954048a02d0000b431c73d864ccd25a2494955254ef8fb7db332ff5dbff6bfdab2495e3e143c43ce38d0c3e32dbf0fdbffff48ffff3fc0fff
  | 4, 7 => 0x6108278b310d85cb6b628da300006dbd5574800000000b7f2495e3e3c3ce3ce38f8f3e32f3cc6fbf777dafff6b6aafff0c0390400002500094015000c308259b312d85db63628dab2495e3e3c3ce3debafaf3eb201bc0002aa89200002dea000
  | 4, 8 => 0xffff9242aa8b7ffffffff480fe40fffd55748ffffd200fff00006dbd5574800000000b7f93f04937fff00ffd23fc0ffcb6d5037403f030b40c0c303c659de7ebf3cfb8a2cecfbb336c0ab6c8000fc002dc03c00393e04937ff700ffd23f80ffc
  | 4, 9 => 0x6c0fb6c8000ff002dc03f003e38c279b332da5db6b6aadabfffffffffffffab6dedffb7f1c73d864ccd25a24949552549240493555700ffd21200ffcffccffff777dafffff6aafffffff9242aa8b7ffffffff480ff6a9242a80b4ffffff3c480
  | 4, 10 => 0x659de7ebf3cfbce3cfcfbf33ffc0ffff77748fffff680ffffe40fffd55748ffffd200fff00006dbd5574800000000b7ffffffecbfe8ffab6dedffb43e384279b332ca5db6b6a2dab24958242828a3debafaf34802495e3e3c3ce3debafaf3eb2
  | 4, 11 => 0x610c268b300da54b6b62ad8392406dbd55748ffd21200fff01bf0002aa8b700002dff0002495e7ebc3cebce38f8f3e33000000000000000000000000fffffffffffffab6dedffb7ffe40fffd55748ffffd200ffffe40fffd55748ffffd200fff
  | 4, 12 => 0x6db5ffebffcebfebffff3ff393f04937fff00ffd23fc0ffc93f04937fff00ffd23fc0ffcfe40fffd55748ffffd200fff93f04937fff00ffd23fc0ffc012a0000280140000050c0000000482444500000000002546c95ffebd7cebfebffaf3ff3
  | 4, 13 => 0xfed5ffffd7febfffffaf3ffff640effd55748fffed200fff49bafdabffcfcfebf3ffcff3e20c2799112da5db6922adabfec4ffff577cafffff2a2fff4108259b312d854b63628dabfe40fffd55748ef7dd000f7ffed5ffffd7febfffffaf3fff
  | 4, 14 => 0xdb6afc8bfc0fcf5ff3f3cfc3fe40fffd55748ffffd200fff25bfe3e3ebcf7ce38fdffe32f7dd27ff33fdb5ff6f6ebdbfe39d279b33adb5db6b6ebdab24958242828a3ce38f8f34001d7bd864ecd35a2494d5d2546c0ffffd557ff002dc03fb7f
  | 4, 15 => 0xe3ac6f9bff2dafdb6bfaafebffffda66eedb7ffffffff6d41c73904088825a249495500000006dbd5574800000000b7f249523e303cc34e30f0e3c322495efffd7febdebafaf3fff492ab48aa80fcf4bf3f3c48301bf0002aa8b700002dff000
  | 5, 0 => 0x9ff3d977fff25ab496dd5b7c2495efffd7feb8a28e8f3b7ffedfb7fc03fff0b6dc0ff03fe38c279b332da5db6b6aadab93f04937fff00ffd23fc0ffce284279b132ca5db6b2a2dabfe43fffd5576dffffd215fff000000000000010820200080
  | 5, 1 => 0xffff9242aa8b7ffffffff480e38c279b332da5db6b6aadabfffffffffffffffffffffffff3fc279bbbadafff6bfeadab1c73d864ccd25a249495525401b00002aa80000002dc000092704935ddf00ffd21b40ffce38c268b320da5db6b6aad83
  | 5, 2 => 0xb640ebf555740fffad200ffe93fc4937fff92ffd23feaffc0800d80044000a009000024024958242828a3ce38f8f3400f7dd27db33adb5ff6f6ebdab9ff3d977fff25ffdb7fd5ffc10704824ccd00a2400940254ffffffffffffffffffffffff
  | 5, 3 => 0xfffffffffffffffffffffffffe40fffd55748ffffd200fff93f34937fff25ffd23fd5ffc2495e3e3c3ce3ce38f8f3e32ebaeff9bff2fea92dadbeb6be38c279b332da5db6b6aadab600c2688000da54b6922a483492afc8bfc0fcf4bf3f3cfc3
  | 5, 4 => 0x1bf0002aa8b700002dff000e38c279b332da5db6b6aadab93f04937fff00ffd23fc0ffc0000000000000000000000002495e3e3c3ce38a28e8f3a32e308279b312d85db6b628dabff60fffffd748ffffff00fff492afc8bfc0fcf4bf3f3cfc3
  | 5, 5 => 0x93f04937fff00ffd23fc0ffc6c0fb6c8000ff002dc03f0030095000002803000000c300093fa4937fffb4ffd23ffcffce38f279b332ff5db6b6bfdabfffffecbfe8fffffffffffc3b6d5037403f030b40c0c303c6c0cb6c8000da002dc02a003
  | 5, 6 => 0xdb6afc9ffc3fca16d2d3cb4f01ba0002aa8b400002dfc000fe4ffffd557ffffffd23ffff01bf0002aa8b700002dff000db6a1c1c3c31c31c7070c1cd492ad803fc0b4f4bf3f3cfc0ffff9242aa8b7ffffffff4801c73d864ccd25a2494955254
  | 5, 7 => 0xe200279b112c85db6b220dabebaeff9bff2fefdbfbfbefeb25b5e3e3ebce3febafff3eb293604937fd700ffd23f00ffc93d04937f7f00ffd23ec0ffc93f04937fff00ffd23fc0ffc1c73d974cdf25a249495527cdb6a1c1c3c31c31c7070c1cd
  | 5, 8 => 0xfff0fffffff48ffffffc0ffffe40fffd55748ffffd200fffffffda66eedb7ab6dedff2542495efebd7cebce38f8f3f73492afc8bfc0fcf4bf3f3cfc3492afdbffd7fcf4bf3f3cfff93604937fd700ffd23f00ffcffffffffffffffffffffffff
  | 5, 9 => 0x6c895404800000000b43fffffffffffffab6dedffb7f93f04937fff00ffd23fc0ffc2595e3e3f3ce3debafef3fb2492a1c083c01c3087070c1c16c9ff7ebc3cffce3df8ffe332405a2c0000e30028c033002000000000000054921200480
  | 5, 10 => 0xfe40fffd55748ffffd200fff6c95f3e3c3ce3febffaf3eb2e600e7f951648dfbed200fbbe78d27db332db5db6f6abdab492afc8bfc0fcf4bf3f3cfc3f3cc6fbf777dafff6b6aafff6c0fb6c8000ff54bfd23f48300006dbd5574800000000b7f
  | 5, 11 => 0xfe40fffd55748ffffd200fff24958242828a3ce38f8f3400e38c279b332da5db6b6aadabe38c279b332da5db6b6aadabfe40fffd55748ffffd200fff65bdefebffcfbfebefffbff34188258b330d85cb636a8da36084278b130ca5cb6b2a2da3
  | 5, 12 => 0x492a9002a80b4a02d2d3c000b6d5037403f030b40c0c303c492afc8bfc0fcf4bf3f3cfc3fe40fffd55748ffffd200fff00000134017000000000003c1c73d864ccd25a249495525493ff4937fffb7ffd23fffffc000000000000000000000000
  | 5, 13 => 0x24958242828a3ce38f8f3400dbfad937fffb4ffff3ffcffc92404937d5700ffd23a00ffc93f04937fff00ffd23fc0ffc92d0493557f00ffd212c0ffc492afc8bfc0fcf4bf3f3cfc32495036003c030a00c0c3030fe40fffd55748ffffd200fff
  | 5, 14 => 0xe38c6fbf777da5db6b6aafff00002599112480000000092bdb6a18143c31431c7070c1ccfffffffffffffab6dedffb7fb6d5037403f030b40c0c303cb6d5037403f030b40c0c303cfa40ffbd55748ffff9200fffebaeff9bff2fefdbfbfbefeb
  | 5, 15 => 0x1cf7d864ced27a24949d7254480a14080001c0005000c00193f04937fff00ffd23fc0ffce38c279b332da5db6b6aadab00006dbd5574800000000b7fdb6a3c9f3c3dc75f7372cdcfe3bf279bbbaff5db6bfffdabb6d5037403f030b40c0c303c
  | 6, 0 => 0xffccffff777dafffff6aafffdb6afc9ffc3fcf5ff3f3cfcfffff9242aa8b7ffffffff480e79d27fb33edb5fb6f6ebdbb25b5ca43fe8a3febafff3fc025b58242aa8a3febafff348000006dbd5574800000000b7fe38c279b332da5db6b6aadab
  | 6, 1 => 0x18c000222092000024aa00093f04937fff00ffd23fc0ffc2495e3f7c3fe3ce38f8f3e3e0120e883fc0e0f4ba3f30fc2492afdbffd7fcf4bf3f3cffffff0fffffff48ffffffc0fffb6d5035003a030b40c0c3028e3ae279bbb2fe5db6bfbedab
  | 6, 2 => 0xf0000000b70000003f000fffffffffffffab6dedffb7f00006dbd5574800000000b7f01bf0002aa8b700002dff000ffffdb77fffb7ab6dedffb7ce3bf279bbbaff5db6bfffdabfe45fffd5574bffffd203fffcbaafd9bff2fcfdbf3fbcfeb
  | 6, 3 => 0x6c0fb6c8000ff002dc03f003000048244450000000000254ffff9242aa8b7ffffffff4802495e3e3c3ce3ce38f8f3e32e39d279bb3afb5db6befbdab1c73d864ccd25a2494955254db6a10002801475d7170c4801c73d864ccd25a2494955254
  | 6, 4 => 0x93f04937fff00ffd23fc0ffc2495e3e3c3ce38a28e8f3a32ffff9242aa8b7ffffffff48093f04937fff00ffd23fc0ffce38c279b332da5db6b6aadab936a0014283140140050c00c2495e3e3c3ce3ce38f8f3e32fffffffffffffab6dedffb7f
  | 6, 5 => 0xfe40fffd55748ffffd200fff1c73fdfdddf6da2494955b7f2495e3e3c3ce38a28e8f3a32fff0fffffff48ab6dedc0b7fffff9242aa8b7ffffffff48093f04937fff00ffd23fc0ffc0000000000000549212004802495efffd7febce38f8f3f7f
  | 6, 6 => 0xffffdb77fffb7ffffffffffc24050240000030000c003000ea00ff9955248fdbf9200feb492afc8bfc0fcf4bf3f3cfc393f04937fff00ffd23fc0ffce38c279b332da5db6b6aadabffff9242aa8b7ffffffff480ffff9242aa8b7ffffffff480
  | 6, 7 => 0x25b5ebe3ffce3aa28edf3b72e2002799112485db69200dab000061a14144000000000a32ffff9242aa8b7ffffffff480e38c279b332da5db6b6aadabffccb7db332dafffff6aadab93fa4937fff14ffd23fccffc492afc8bfc0fcf4bf3f3cfc3
  | 6, 8 => 0xfe40fffd55748ffffd200fff93f04937fff00ffd23fc0ffcb7f54b77fff03ffd2ffc3ffc92d0013403f000b4000c003c492afc8bfc0fcf4bf3f3cfc393f04937fff00ffd23fc0ffc1c73d864ccd25a2494955254b6d50240028030b40c0c3000
  | 6, 9 => 0x6c0fb6c8000ff002dc03f0032495e3e3c3ce3ce38f8f3e32fe40b7d911248ffffd200dab492ab48bb80fcf4bf3f3cd83ffffffffffffffffffffffff6c959242828a3febffaf3480ffff9242aa8b7ffffffff480492afc8bfc0fcf4bf3f3cfc3
  | 6, 10 => 0x93f04937fff00ffd23fc0ffcf7ff27ffbbfff5ff6ffffdbfebaeb79bbb2fefdbfbfbedabe308268b300d85db6b628d83fff0fffffff48ffffffc0fffdb6a14183821c31c7070c189e38c279b332da5db6b6aadab
  | 6, 11 => 0x492afc8bfc0fcf4bf3f3cfc3ffffffffffffffffffffffffdb6a1c1c3c31c31c7070c1cdffffdb77fffb7ffffffffffce38c279b332da5db6b6aadab93f04937fff00ffd23fc0ffce38c279b332da5db6b6aadab6c0fb6c8000ff002dc03f003
  | 6, 12 => 0x6c05b6c8000eb002dc03300300000c1c143080000000014d93f04937fff00ffd23fc0ffc0000000000000441010004001c73d864ccd25f6db5b556d4492afc8bfc0fcf4bf3f3cfc3e38c279b332da5db6b6aadab1c62d864cc524a2494914254
  | 6, 13 => 0xe38c279b332da5db6b6aadab25bf0242aa8b70000edff00093f04937fff00ffd23fc0ffc000024880004800000000003fe40db7555700ffffd200ffcdbfafdbfffffcffff3ffcfff01bf0002aa8b700002dff0003c77da64ccd27a249c957254
  | 6, 14 => 0x6c0fb6c8000ff002dc03f0032495a2c2828e3ce38f8f3402ebaefe8bfe0fefdbfbfbefc3ffccffff777daab6de4aab7fffff9242aa8b7ffffffff480b6d54b7447f030b40c0c327c01bf0002aa8b700002dff000000000000000000000000000
  | 6, 15 => 0xffffb6caaa8ffffffffff4836c0f9240000b7002dc03f0006d2fb6c8280ff002dc53f003fffffffffffffab6dedffb7fc388259b332d85db636a8dabfe40fffd55748ffffd200fffe38c279b332da5db6b6aadab01bf0002aa8b700002dff000
  | 7, 0 => 0x49bffc8bfe8fff4bf3ffffc369aeff8bff0fefcbfbfbefe3492afcaffc5fcf4bf3f3cfd724950240028030a00c0c30000c0390400002500094015000db6a1000280142145050c000492afc8bfc0fcf4bf3f3cfc393f04937fff00ffd23fc0ffc
  | 7, 1 => 0x492afc8bfc0fcf4bf3f3cfc325b5ebe3ffce3ee38fdf3f72ef8fb7db332ff5dbff6bfdab600c2688000da0024802a00300006dbd5574800000000b7f2495e3e3c3ce38a28e8f3a320000000000000549212004802495c262c2ca3ce38f8f3610
  | 7, 2 => 0x1c70d864ccd00a2494940254ebaeb79bbb2fefdbfbfbedab492afc8bfc0fcf4bf3f3cfc3fffffffffffffab6dedffb7fdb6a1c083c01c31c7070c1c125b5ebe3ffce3febafff3ff293f06dbffff48ffd23fc0fff000049355570000000000b7c
  | 7, 3 => 0xffff9242aa8b7ffffffff480000000000000054921200480e3ae279b3b2de5db6b7aedab492afc8bfc0fcf4bf3f3cfc31c73d864ccd25a2494955254492afc8bfc0fcf4bf3f3cfc3c388248b320d85db636a8d83e38c279b332da5db6b6aadab
  | 7, 4 => 0xe79d8242a28b3dfbefefb480fed5ffffd7febfffffaf3fffe79de7fbf3efbdfbefefbfbba795e3f3f3ee3dfbafef3fbae38c279b332da4d34b4aad2be38c279b332da5db6b6aadab6c0fb6c8000ff002dc03f003fffffffffffffab6dedffb7f
  | 7, 5 => 0x83800002220005d923680480b7f5cb77fffa3fffafff3ffc4800900000000f4bf1200480b7f5ebf7fffe3ab68edf3b7efff5fffffffebfffffff3ffffffff7fbfbefffffffffffbbfffffffffffffef7dfdfff7fe79da7dbb3afbdfbefefbdab
  | 7, 6 => 0xfffffffffffffffffffffffffed5f3e3c3ce3fffffaf3eb2e38ce79bf32faddbebebafabfed5ffffd7febef7df8f3f7ffffffffffffffef7dfdfff7fe38c2383230d25db6b6aaca2fffff3e3ebcf7ef7dfdffe32e3ac6f9bff2dafdb6bfaafeb
  | 7, 7 => 0x1200002a8000f4923f00480f7fdefffffffbfffefffbffffed5ffffd7febab6de8f3b7fdbfafc8bfe8fcffff3ffcfc3e78ce7fb736dadfbef6aafbbfffff3e3ebcf7ffffffffeb2fffcfffffffdaffffffeafffffffffffffffffffffffffff
  | 7, 8 => 0xb7f5ebf7fffe3fffafff3ffeffff9353bbab7ffffffffda8ffffffffffffffffffffffff01204803fc000a0002d00b40fffffbf7ffff7ffffffffffec30804183021811860608189ffffffffffffffffffffffffda401c1c1430831c702001cd
  | 7, 9 => 0x83904133f3e00df923ec0fb8ffffffffffffffffffffffffffffffffffffffffffffffffffccb7db332dafffff6aadabfe40f3e141440ffffd200eb2ffffffffffffffffffffffffffffffffffffffffffffffff93f0e9b7fffe0fffa3ff0ffe
  | 7, 10 => 0x93f00113bba00ffd23fc0da8fffffffffffffef7dfdfff7fe79de7fbf3efb8b2cecfbb3bf3fc279bbbadafff6bfeadabffcc924222092fffff6aa480e38c0202220920924a4aa00093f04937fff00ef503dc0f7cb3f46bb7fffc2fff2bfe2ffe
  | 7, 11 => 0xfed59242828a3fffffaf3480ffffb3c3ab8f7ffffffffca2b7f58242aa8a3fffafff3480ffffffffffffffffffffffffffff9242aa8b7ef7dfdff400ffffffdbffafffffffffffebffffffffffffffffffffffff838001133320009002480928
  | 7, 12 => 0xfe40ffffd57e8fffffa30fffffffda43fe8b7fffffffffc0e39c67bbf3edadfb6beeafbbffeeffffff7feffffffbefffffffd363ebcb7ffffffffeb0ffffffffffffffffffffffffffffffffffffffffffffffffa3842393332c25db2b6a2daa
  | 7, 13 => 0xfffffffffffffef7dfdfff7f936008143c30031c207001ccfffaffffffffcfffffffcfffb7f0ebf7fff40fffaffc0ffe83a04913ff200fd923f80fe893f04123ebc00ffd23fc0eb0ffffffffffffffffffffffffb7f5ebf7fffe3ef78fdf3f7e
  | 7, 14 => 0xffffffffffffffffffffffffdbfad937fffb4ffff3ffcffcfff0db77fff00ffffffc0ffcf3fc4b37fff92fff6bfeaffce79de3e3e3cf3dfbefefbeb293f04803fe800ffd23fc0fc0fffffffffffffef7dfdfff7ffe40924000000ab6dc000000
  | 7, 15 => 0xfffff3e3ebcf7ab6dedffa3293f00002aa800ab402dc0000b7f5e3e3ebce3fffafff3eb2fffff3e3ebcf7ffffffffeb2fffffffffffffffffffffffffff09242aa800ffffffc0480ffffffffffffffffffffffffffddfffff7ffbfffffefbfff
  | 8, 0 => 0xfffffffffffffffffffffffff3fc0202aa892fff6bfea480e38c0313332925db6b6aada8eb8cff9b772dafdbfb6aafebfffff2c3ea8f7ffffffffe82e79de7fbf3efbcf3cfcfbf3bfbfeffbfffffeffffbffefffff6afecbfc0fcffffff3cfc3
  | 8, 1 => 0xffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 96 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 96 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 1034 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 1034 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1034 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1034 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 11 0) :: stateWiresD n (ids >>> 11)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 11 0) :: stateWiresS n (ids >>> 11)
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
  | 6 => 1
  | 7 => 165
  | 8 => 94
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xcdb17b88
  | 7, 0 => 0x63e0daa363a8c23d5d8b50955b4549cd5b2597be5aa9b199545d04a753877f1851b27c0b51234980508cb8124f794c924f29e0d14f10b6a24d599d444bf172314be2eb4c48fd50b6487a7262471f02be44b8afa143c02be143865724411cef863fa462ac3e06d4c33d459d153c5a8742398723eb34169700341521d832dee43232607e9c30fdb59830cc821c2fdd181c2dc2dfc42d3c4e342cb24ee02ba14e5f28d8faf32898237227b71d742616ccf425b09a1425302d0b24e08d7223d66c011f88a60e1c9b82401a09af0b16f443d116d9da4613a9910b11ed677b0c7697f70beae6200ae507220ac65b25070298d90508f76c039d8bc802dd72760285c8da
  | 7, 1 => 0xc11c134cbe1b4ed0bd3559e1bc6a13d8ba389469b7539b0ab601938fb5c738d6b5c72fceb44b4698b398956eb34a013ab2d3af00b28eac9cb288bb04ae88d311ae42d19aada54cd5ac013418aaa477dfaa2adcf2a9430d46a84c7657a7d3d57ba6daaecca49e2640a46037bda257c8cfa00a0aa499cf7a309845fb439751a6df973c8cc796dbb83896d95f659066cae3901edd428cd699228c5bedf68a206f61887a3a628538221a82bdd06b7f34ac6f7f16c98d7d6d98b07c7c8b577c35fc257b694c667a7d515179f6d0847966c62c78273e6276e2be9a744b2fc6740f871771b922286b56c2126a77f3216a7398016770f19466dbb401640b0b2163e67dd5
  | 7, 2 => 0xff17005dfe2600bafba17b77fb43ca00f88b93dff72cb833f6bc8ae0f5aa601df53ae9b1f43eadc1f323f456f29d48ebf0a61e59efc8a02fef5b5754eda1b045eb7fe106eab87239e74e6f55e5fdd998e59e1bbbe11b01c6e0183b01dfd6128edf1e4874dd85be9cdc2f9540db38df51d5f63ab4d53a5323cdb5eb8acd12eb77cc76e58bc9c41893c946e21fc4a68e92c3de79fc
  | 8, 0 => 0xb8d96746b87c35b6b2f317fab074c118aa179779a390573e9f1e214a9ea809f79d88b8ae9c2db8489a2e810c95cf9faa95a5e40293ed392e92e93b1e8ed83cbc8dbb17a38d6ad0bf878bfb7783f51b858162dfe37e6dab6a7d7af2fe77e7dc9d769239d874c2d76b74b531aa73f5bfea6be756ea61ea5a3f5985c23757071c3855ca6f1f4b68370a493fdda94732c7a146710d2045189047412705513f2081f13ebff62d3d4653de3cecc752378e462f343d60ba2f2a7858264ef7d723ba19b02337f35b1795e8971207000811f56dd8113370610fccaf800f3fa5900ebc67fb0dd52f760c0d30c8089092cb0833f081074f616d04d9263802aad2c502364b0c
  | 8, 1 => 0xff4ee851fbb07c3ffad91c3efa8ae9a3f9cf5244f98822def60d202bf4062968f3481209f11ca230f0ec9208ed407379eb937f53e682d354dd4e61d9d85ec19bd3803890d2cc32a8d12c9509cfa4eee7cd087d4bcbf8a2e1cad798a1c7b2b977c28895cfc23db30dc11ea7c2bf932072bd803bb0bb57e24f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | 7, 1 => 0x0
  | 7, 2 => 0x0
  | 7, 3 => 0x0
  | 7, 4 => 0x0
  | 7, 5 => 0x0
  | 8, 0 => 0x0
  | 8, 1 => 0x0
  | 8, 2 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 22 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 22 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 237 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 224 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 237 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224))))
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
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1120 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256))))) (range_split (range_split (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400)))) (range_split (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544)))))) (range_split (range_split (range_split (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)) (range_split (range_split z6_624 z6_640) (range_split z6_656 z6_672))) (range_split (range_split (range_split z6_688 z6_704) (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816))))) (range_split (range_split (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880)) (range_split (range_split z6_896 z6_912) (range_split z6_928 (range_split z6_944 z6_960)))) (range_split (range_split (range_split z6_976 z6_992) (range_split z6_1008 z6_1024)) (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 (range_split z6_1088 z6_1104)))))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2528 : ∀ i, 2528 ≤ i → i < 2544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2544 : ∀ i, 2544 ≤ i → i < 2560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2560 : ∀ i, 2560 ≤ i → i < 2576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2576 : ∀ i, 2576 ≤ i → i < 2592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2592 : ∀ i, 2592 ≤ i → i < 2608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2608 : ∀ i, 2608 ≤ i → i < 2624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2624 : ∀ i, 2624 ≤ i → i < 2640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2640 : ∀ i, 2640 ≤ i → i < 2656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2656 : ∀ i, 2656 ≤ i → i < 2672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2672 : ∀ i, 2672 ≤ i → i < 2688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2688 : ∀ i, 2688 ≤ i → i < 2704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2704 : ∀ i, 2704 ≤ i → i < 2720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2720 : ∀ i, 2720 ≤ i → i < 2736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2736 : ∀ i, 2736 ≤ i → i < 2752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2752 : ∀ i, 2752 ≤ i → i < 2768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2768 : ∀ i, 2768 ≤ i → i < 2784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2784 : ∀ i, 2784 ≤ i → i < 2800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2800 : ∀ i, 2800 ≤ i → i < 2816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2816 : ∀ i, 2816 ≤ i → i < 2832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2832 : ∀ i, 2832 ≤ i → i < 2848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2848 : ∀ i, 2848 ≤ i → i < 2864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2864 : ∀ i, 2864 ≤ i → i < 2880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2880 : ∀ i, 2880 ≤ i → i < 2896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2896 : ∀ i, 2896 ≤ i → i < 2912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2912 : ∀ i, 2912 ≤ i → i < 2928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2928 : ∀ i, 2928 ≤ i → i < 2944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2944 : ∀ i, 2944 ≤ i → i < 2960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2960 : ∀ i, 2960 ≤ i → i < 2976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2976 : ∀ i, 2976 ≤ i → i < 2992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2992 : ∀ i, 2992 ≤ i → i < 3008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3008 : ∀ i, 3008 ≤ i → i < 3024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3024 : ∀ i, 3024 ≤ i → i < 3035 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 3024 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 3035 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 (range_split z7_384 z7_400)) (range_split z7_416 (range_split z7_432 z7_448))) (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split z7_512 (range_split z7_528 z7_544)))) (range_split (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))) (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split z7_704 (range_split z7_720 z7_736)))))) (range_split (range_split (range_split (range_split (range_split z7_752 (range_split z7_768 z7_784)) (range_split z7_800 (range_split z7_816 z7_832))) (range_split (range_split z7_848 (range_split z7_864 z7_880)) (range_split z7_896 (range_split z7_912 z7_928)))) (range_split (range_split (range_split z7_944 (range_split z7_960 z7_976)) (range_split z7_992 (range_split z7_1008 z7_1024))) (range_split (range_split z7_1040 (range_split z7_1056 z7_1072)) (range_split z7_1088 (range_split z7_1104 z7_1120))))) (range_split (range_split (range_split (range_split z7_1136 (range_split z7_1152 z7_1168)) (range_split z7_1184 (range_split z7_1200 z7_1216))) (range_split (range_split z7_1232 (range_split z7_1248 z7_1264)) (range_split z7_1280 (range_split z7_1296 z7_1312)))) (range_split (range_split (range_split z7_1328 (range_split z7_1344 z7_1360)) (range_split z7_1376 (range_split z7_1392 z7_1408))) (range_split (range_split z7_1424 (range_split z7_1440 z7_1456)) (range_split z7_1472 (range_split z7_1488 z7_1504))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1520 z7_1536) (range_split z7_1552 (range_split z7_1568 z7_1584))) (range_split (range_split z7_1600 (range_split z7_1616 z7_1632)) (range_split z7_1648 (range_split z7_1664 z7_1680)))) (range_split (range_split (range_split z7_1696 (range_split z7_1712 z7_1728)) (range_split z7_1744 (range_split z7_1760 z7_1776))) (range_split (range_split z7_1792 (range_split z7_1808 z7_1824)) (range_split z7_1840 (range_split z7_1856 z7_1872))))) (range_split (range_split (range_split (range_split z7_1888 (range_split z7_1904 z7_1920)) (range_split z7_1936 (range_split z7_1952 z7_1968))) (range_split (range_split z7_1984 (range_split z7_2000 z7_2016)) (range_split z7_2032 (range_split z7_2048 z7_2064)))) (range_split (range_split (range_split z7_2080 (range_split z7_2096 z7_2112)) (range_split z7_2128 (range_split z7_2144 z7_2160))) (range_split (range_split z7_2176 (range_split z7_2192 z7_2208)) (range_split z7_2224 (range_split z7_2240 z7_2256)))))) (range_split (range_split (range_split (range_split (range_split z7_2272 (range_split z7_2288 z7_2304)) (range_split z7_2320 (range_split z7_2336 z7_2352))) (range_split (range_split z7_2368 (range_split z7_2384 z7_2400)) (range_split z7_2416 (range_split z7_2432 z7_2448)))) (range_split (range_split (range_split z7_2464 (range_split z7_2480 z7_2496)) (range_split z7_2512 (range_split z7_2528 z7_2544))) (range_split (range_split z7_2560 (range_split z7_2576 z7_2592)) (range_split z7_2608 (range_split z7_2624 z7_2640))))) (range_split (range_split (range_split (range_split z7_2656 (range_split z7_2672 z7_2688)) (range_split z7_2704 (range_split z7_2720 z7_2736))) (range_split (range_split z7_2752 (range_split z7_2768 z7_2784)) (range_split z7_2800 (range_split z7_2816 z7_2832)))) (range_split (range_split (range_split z7_2848 (range_split z7_2864 z7_2880)) (range_split z7_2896 (range_split z7_2912 z7_2928))) (range_split (range_split z7_2944 (range_split z7_2960 z7_2976)) (range_split z7_2992 (range_split z7_3008 z7_3024))))))))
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
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1456 : ∀ i, 1456 ≤ i → i < 1461 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 1456 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1461 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352))))) (range_split (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432))) (range_split (range_split z8_448 (range_split z8_464 z8_480)) (range_split z8_496 (range_split z8_512 z8_528)))) (range_split (range_split (range_split z8_544 (range_split z8_560 z8_576)) (range_split z8_592 (range_split z8_608 z8_624))) (range_split (range_split z8_640 (range_split z8_656 z8_672)) (range_split z8_688 (range_split z8_704 z8_720)))))) (range_split (range_split (range_split (range_split (range_split z8_736 z8_752) (range_split z8_768 (range_split z8_784 z8_800))) (range_split (range_split z8_816 (range_split z8_832 z8_848)) (range_split z8_864 (range_split z8_880 z8_896)))) (range_split (range_split (range_split z8_912 (range_split z8_928 z8_944)) (range_split z8_960 (range_split z8_976 z8_992))) (range_split (range_split z8_1008 (range_split z8_1024 z8_1040)) (range_split z8_1056 (range_split z8_1072 z8_1088))))) (range_split (range_split (range_split (range_split z8_1104 z8_1120) (range_split z8_1136 (range_split z8_1152 z8_1168))) (range_split (range_split z8_1184 (range_split z8_1200 z8_1216)) (range_split z8_1232 (range_split z8_1248 z8_1264)))) (range_split (range_split (range_split z8_1280 (range_split z8_1296 z8_1312)) (range_split z8_1328 (range_split z8_1344 z8_1360))) (range_split (range_split z8_1376 (range_split z8_1392 z8_1408)) (range_split z8_1424 (range_split z8_1440 z8_1456)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 63 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 63 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340266728945333503615530941965691518976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [2, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101041__k11_aux

theorem PEqualNP.Outside.V_meta_101041__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266728945333503615530941965691518976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266728945333503615530941965691518976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101041__k11_aux.upper, PEqualNP.Outside.V_meta_101041__k11_aux.lower⟩
