import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101349__k11_aux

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

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffff0000ff000000f000000000000000ffff0000ff000000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffa000ff00a000f000000000000000ffffa000ff00a000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffccccff000000f000000000000000ffffccccff000000f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffecccff00a000f000000000000000ffffecccff00a000f000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_124
def pairsG : List (Nat × Nat) := [(24, 88), (28, 60), (28, 92), (44, 60), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (72, 88), (76, 92), (80, 88), (80, 112), (84, 92), (84, 116), (96, 112), (100, 116), (104, 120), (108, 124)]
def r1sG : List Nat := [24, 28, 28, 44, 48, 52, 52, 56, 56, 72, 76, 80, 80, 84, 84, 96, 100, 104, 108]
def r2sG : List Nat := [88, 60, 92, 60, 112, 60, 116, 60, 120, 88, 92, 88, 112, 92, 116, 112, 116, 120, 124]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [92480112193624, 92582788749424]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1111111100000000111111110000000088880000888800008888000088880004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x781f80f3ef81e3eb2377fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d1fafffff8bebeb2777ff55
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(13, 77), (24, 88), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (44, 60), (45, 61), (45, 109), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (69, 77), (72, 88), (73, 77), (73, 89), (76, 77), (76, 92), (80, 88), (80, 112), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (96, 112), (97, 113), (100, 116), (101, 109), (101, 117), (104, 120), (105, 109), (105, 121), (108, 109), (108, 124)]
def r1sG : List Nat := [13, 24, 25, 28, 28, 29, 29, 44, 45, 45, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 69, 72, 73, 73, 76, 76, 80, 80, 81, 81, 84, 84, 85, 85, 96, 97, 100, 101, 101, 104, 105, 105, 108, 108]
def r2sG : List Nat := [77, 88, 89, 60, 92, 61, 93, 60, 61, 109, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 77, 88, 77, 89, 77, 92, 88, 112, 89, 113, 92, 116, 93, 117, 112, 113, 116, 109, 117, 120, 109, 121, 109, 124]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [93686612121712, 62867202988092, 93704194650200, 31250941037912, 58400103749692, 115574235224141, 114590487493720, 93686613228656, 93687937521776, 92480129036632, 58400439294012, 49604010727484, 115815492710488, 118993835612220, 92484423938136]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 7
  | 5 => 72
  | 6 => 157
  | 7 => 43
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc6ffbb5aac87a606a34f7d537518543e50de745e18fc6d9d13e74ab2
  | 5, 0 => 0xde68cd3ed2af8459c7c7f57ec634a835c0128c1bbfeb9b9ebe3b2638b8791b11b402c0c8b3ad9fc1adca23cda496a5b8a3c74d43a1f53875a16cc2789fd9752f9a53ff3c97dff3328e60095a8daf92f38da78dc2875e66e3843cb679836ccb0a81e3472a807e88978010e6667f73c3867b85cbc87b6b89c576846bac76124bb17559d01974f11e6373ba221170c0d4906ea811cc6cf79c6663e1dec662bf36f65aef761e5851d2e6552a98c251e731704a71794d49662d114585bead42bd9aa93e76e4c23bd2fad9388832ab380aad4033fd13bd3193ac5230071f5228cb8c8823f30e2b21ca459a1c32fd6a1789b94a129e54f410a15a2b09abec4c00d0872d
  | 5, 1 => 0xfeb23d16fd97db25f6d3ec3af4f17b52f314b5b8f11190a9efbe809be3c2ca22
  | 6, 0 => 0x668cf683663b838f6478d98762fb93fc62bf36f66248cd755cc76fa45b719aa55b39f38a5a72ab855a53b4c6554b41735323d7064f975d44488d192b470e2b1246026f204596fb26458b199e45881f9e44bcb20b4406d36a43459c034022414e3fe498da3fb962893f47d2d13e8d54623e73a5743cc3300e3b42634e34e8fd4b34ca3c1f345f24ad34311f7533d087b33178ef1d2c9f57d52c52ce992c07dfb32bfbe4872a0e0a4f2964535429605de027d1060b2516073023d79c13230cc3612253daa82187f9741fd7840e1b82ca0a1a83daea1a3d0cf5171a6844159f1e9e102099030c33af110a89ffb009dd871f09a8cf5e04958a0f00cc62f9009bc430
  | 6, 1 => 0xc812d1f5c600064cc57e3c9cc568cf9fc54e5d6bbf0550d4bdc46414bd54db6ebcc574f4bc8bd3f4b9bb98d8b77b577db67c685db5cae217b58fc8c5b4cbf2f7b402c0c8b1f1b266ae2f43c7ab927ca7ab643628aa2f3cf5a5d9237fa426f42ba27b1801a0e1cb029ff5a5989d952cbd9cc79a979b8a75cc9aceb855974c2026959baac09245cfde91a37d28912822ac8da78dc28b6345508987a60b876613cf85f13fbb858f6c0181c111387ff87baf7df7bdbe7d9a8d127d33b5df7a9f80fe78a78b397451403e742122b773f5c72173bf584e731587a7721698877151dd386fd08d8f6f59a2026ea831c66e8678806dc694426b6a8dd46accefa6683d6be9
  | 6, 2 => 0xfd5160f5fb5392b3fa0dd59efa09d4bdf56a379cf3a58fe0f23c4207e9b1ff7ee9a5ec47e6ec9396e3afa5b1e2e706fae269e89ce1fafc93e04a872dde7e15d9dd22299eda017a96d7daa985d7ca5fdad7a56f06d61221bdd11059c6d070ae89cfc91526cf57856ece189fc0cc8fa5d9cc44de76
  | 7, 0 => 0xfe062aa8f36265a2f2c48082f0d71c25f0619e8fd61221bdcfc91526ce189fc0cdd223a0cccb0285c3e03a50bdf27411bcf88b7eb31c75feab927ca7aa938d87a916c3b2a3933c6a9b78a86890b8d5e98b6345508b1f343282fe92577f48a6dc73bf584e7225d74b68cbee9b66f7d17c62c57de85d899d495c5491135588ceb150560ced4962669d459f7b6233d087b3328aca9e3012a4f72b929a811a9e14f319fc30e9159f1e9e13fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033003300330033003300330033003300c0c08080c0c08080c0c00000c0c000033330000333300000000000000000000cccc0000cc000000cccc00000000000300030003000300030003000300030008888888888888888888888888888888b3333333333333330000000000000000
  | 0, 1 => 0xcc008000cc008000cc008000cc0080033000000330000003300000033000000cccc8800cccc880000000000000000033330000000000003333000000000000cc008800cc008800cc000000cc0000030303030303030303030303030303030c0c00000c0c00000c0c00000c0c000033332020333320200000000000000000
  | 0, 2 => 0xc0c0c0c0c0c0c0c000000000000000003030303030303030303030303030303cccccccc00000000c0c0c0c0000000020202020202020202020202020202020cc008800cc008800cc008800cc0088030302020303020203030202030302020cccc0000cccc0000cccc0000cccc00030302020202020203030202020202020
  | 0, 3 => 0xcccc0000cc000000cccc0000cc0000020002000200020002000200020002000cc00cc00cc00cc0000000000000000033333300333333000000000000000000cccc8888cccc888800000000000000022002200220022002200220022002200cc00cc00cc00cc00cc000000cc0000033330000333300003030000030300000
  | 0, 4 => 0xc0008000c0008000c0008000c00080000000000333333330000000033333333cccccccc00000000cc00cc00000000000330033003300330033003300330033cccccccccc00cc00cccccccc000000000000000000000003333333333333333cccc8080cccc8080cccc8080cccc80833333030333330300000000000000000
  | 0, 5 => 0xcc00cc00cc00cc00cc00cc0000000003333333300000000000000000000000000cc44cc00cc44cc00cc44cc00cc44cf0202020302020203020202030202020c0c08000c0c08000c0c08000c0c0800333322220000000033332222000000008080808080808080c0c0c0c0c0c0c0c00003333000033330000333300003333
  | 0, 6 => 0x8888888888888888000000000000000333322003333220033332200333322000000444400004444cccccccccccccccf3003300000000003300330000000000cccccccccc00cc0000000000000000033003000330030003000300030003000c0c0c0c0c0c0c0c0c0c00000c0c000033003300330033003000300030003000
  | 0, 7 => 0xc0c0c0c080808080c0c0c0c0808080833333333303030303333333330303030c0c0c0c000000000c0c0c0c000000003333000033330000333300000000000000000000cccc000000000000cccc00033330000333300003300000033000000cccc8888cccc8888cccc0000cccc00003031313030313130303131303031313
  | 0, 8 => 0xcccccccccccccccccccccccc000000022332233223322332233223322332233ccccccccccccccccc0c0c0c0c0c0c0c33333333333333333300330033003300444444444444444444444444444444470333033303330333033303330333033cccc8888cccc8888cccc8888cccc888a2222222222222223333333333333333
  | 0, 9 => 0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8f2322222323222223232222232322222440044004400440044004400440044033333300000000003333330000000000cccc888888888888cccc8888888888880003333333333330000333333333333ccccc0c0ccccc0c0ccccc0c0ccccc0c33303330333033303330333033303330
  | 0, 10 => 0xcccc8888cccc8888888888888888888b3333333000033333333333300003333cc00c000cc00c000cc00c000cc00c0033333333333300003333333333330000ccccc0c0ccccc0c0c0c0c0c0c0c0c0c03330333033303330333033303330333c080c080c080c080c080c080c080c0803000300030003000300030003000300
  | 0, 11 => 0xc0c0c0c0c000c000c0c0c0c0c000c0033333333330033003333333333003300c0c0c0c0c0c0c0c0c0c0c0c0000000030303030303030303000300030003000000044440000444400004444000044473222222332222223322222233222222cccccccc00000000cccc0000000000030303000303030003030300030303000
  | 0, 12 => 0xcccccccc88888888cccccccc8888888b23232323232323232323232323232320000888800008888000088880000888b3333333333333333333000033330000cccccc00cccccc00cccccc00cccccc010101010101010101010101010101010444444444444444400000000000000033333030000000003333303000000000
  | 0, 13 => 0xcc88cc88cc88cc88cc88cc88cc88cc8b3333333333333332222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x183c50040e3850d4181850840e2c50440e1848840e18284406080804
  | 5, 0, 0 => 0x30702020140073e0808051818101001180070c60a0050e4411e0075800722182805001c893146d40071c2809c50044606146d400c1c28d005001cc8a021140070c600975001c8932c0140110c54a005001c8932401400722188005
  | 5, 0, 1 => 0x883910c49400726294005001c8864e01401118188005001c8930401401126293005001c8862c6d4007224c5005001c886246d40114a2809d5001c89248014023220808050088391262940030c2808050084606140140070c240a05
  | 5, 0, 2 => 0x1c8b2020140110c493005001c88652014007222c5005001c886240140070cc408450e441010875800722c0a005004578a02b940072229680522301010075800722196005001c88a486d40072219580500a8893140140220e443295
  | 5, 0, 3 => 0x1c88670014011184c500500a8886146d40070c2941b5001c88614214007221811b5004430a4c6d438e140421d6001c886146d400c0c282375001c886143540076c38500500d43910c29401168280b3500a8886240140070c494005
  | 5, 0, 4 => 0x1c88202cd4011181890050e4411400758007742809d5001d0861201400772185045001c8934e014007223c5005
  | 6, 0, 0 => 0x1c8c41404eb000f0488604018041221852600c0111118185016004460614500300441c886150d800723080a400c003c122185006001c8820200eb000e4431600dd80400e4430a00c003910cfc0806001dc910c2803007c4433d02018007781850100c008861405d806
  | 6, 0, 1 => 0x1c899140403000f2430902018007221850166c0088c0c280806001c8c8040403001818501001183910c28a003ae023910c280ae6001c88a8c9003000e4430a02718041544430a00c008864a280806001e08614a003000e44345025d800722292006ec0088c0c28d006
  | 6, 0, 2 => 0x3030a02a003000e4434528018007221854f00c003910d385006001c30a86a00300441c88614dd8007221854d00c026110c280806001c8931404030022303020201804b223030a00c003911c28d006001c886050c030022185434c0180072204b2400c0088614065006
  | 6, 0, 3 => 0x4430a4c01bb00a83030a02018007221854600c003910c68b0060000391262802800e8488614018007221a98100c0110722180966001c88e040403000e443142c01839114080803ae1c88604040047001c886034803000e4434202018007221a88100c003910c068006
  | 6, 0, 4 => 0x1c886156c03000e46d06140180110c28a8100c006061c280806001c88602580300441c88a029180072228a2400c0039f0c2808060046c86140403000e4435802018007221855700c0038614a003760158886140403000e46a8a02018007221890100c003910c080376
  | 6, 0, 5 => 0x4450148980300441c88614518007824498a00c003910c2809b600003910c4802800e44501480183861c2808008e011910c280806001c3012ca0030082446061401805e22d050100c02b061405400600443012c9803000e4435d02018007221ae0100c0039114692006
  | 6, 0, 6 => 0x3910c28da800e4430a02818007221856200c0110722185016001c8af140403000e4430a018580076c4430a00c003910c4c50060044606150c0300c04430a02018007221988100c0038a02914006001c886be0403000e18518020180220e4430a34c0039104052006
  | 6, 0, 7 => 0x1c886125003000e19d0a02018007824431600c003910c2801b6001c30a34a003000e44302340180220e1850150c0088614693006001c30a28a003000f04886240183910c280843ae0110722181016001c88604500300444430a0299888c0c280803ae0088614513006
  | 6, 0, 8 => 0x1c30202a003000c280a84c01805e0e4410100c003c1222920060044302029803000e4430a24018007c81850108c015110c280806001c30a02a0030722385010075c00722185046ec003910c080806001e5910c28030022185014c018007c63850100c0088c0c280376
  | 6, 0, 9 => 0x1107824430a6004460a029003000e44543480180072219e9400c003910d3cb006001c8860478030080883910c2980070c2946500c1c60614040047001c88a6004030022303012c018007824430a36c003910d0cb006
  | 7, 0, 0 => 0xe464061404038722185015001c3910c29e8100e003910c2803768e1c886140403e70e4430a0201c3910c2808008e1c886140401d70044606140403000e4430a860183910cd050100e1c886142408070e443661404038722185020201c007824430a00d783910c280807
  | 7, 0, 1 => 0xe4430a025803a20e4430a0201c007221851a00c0110722185016001c88614500307221a28a0201c3c9221850100e1c886140401770e4430e140403800e44501480183910c280a600f503910c2808070e4430ad00403800e443012c019f07221850100e1c886140402e7
  | 7, 0, 2 => 0x723a430a0201c391881850100e1e0910c2808070e4460614040387c84430a0201c0070c280a800c003910c080806004430a02980307c64430a0201c3910c280a400e003910c280806
  | 8, 0, 0 => 0x3910c280806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000fff80f8003ef03ff063c010f078003fc000000000000ffc00c00030003f936b30dccb65ffffff00000
  | 0, 1 => 0xf037f000000f007e303fcc00000000000ffc0030000cf007ec73c310f3f9003c000f078063fc100000
  | 0, 2 => 0xc73c310000038c3cef0c06ffc0000f3800630010c36130000cf037f063c010f379003fc0ffc7e0630010f361
  | 0, 3 => 0xffc7e00000000361f8003e00000f83ffe0000036bfcd0000030000cc0365f8003ef007e003fc00f078
  | 0, 4 => 0x379003fff0007fffc000f038007ffc10fc00ffc03efff80000000fffff063fc1fff7fc73ff100000
  | 0, 5 => 0xf8003ef0380ffc00000000cffff30fc800630010c379003c000f379368000fff000630010f3f9ffc03f00381
  | 0, 6 => 0x36b30d00000303fccfff7fc94032ffffff80000f0380ffc03e00000c00030003f9c73c310f078f8003e003f9
  | 0, 7 => 0xc730010f3e1fffc31ffff9c700000f380003fc0ffc00003fc00007e003fc0f007e36bfcdffc7ef9c3fef0c86
  | 0, 8 => 0xfffffffff8037ffcdcff65ffffff0f3f9fffffff03ffc94cf23349ac7fff10fff936bfcdfff7f36b30dfffff
  | 0, 9 => 0x3ef3cffcf6736bf0dcfb7dc800323009af80000fff8036b30dfff65ffffff003ffc73ff1fffffff3c3fff3ff
  | 0, 10 => 0x36bfcdccb65ffc03ffff81c00030f03ffffffc0ffffec73ff10f3f93fffcfffc06c630310c3f938000ef0006
  | 0, 11 => 0xc700300f3f9ffc03efffffc73c310f380c73c31003f9c940320008036b30dfcb7fffc000ffc00c03c300f3f9
  | 0, 12 => 0xfff30dfffe5f7bf3dcfbfd36800d00301ffffffffc7ef83ffefffffc10c3003098c94cf200000c70000fff80
  | 0, 13 => 0xfeb33ffcbffffffffccb65
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffea80fffa8fa157ff53ffd73c355f3f9adffeaaac56adffeaffdfed21435553f976b31dccb65ffffffaae57
  | 0, 1 => 0xfa157ff53ffa8156af51feffffffaae57adea80ffda8fa157ff53ffd73c355f3f9853c205f1f8ffffffaae57
  | 0, 2 => 0xd73c350a25128c3caa0c06ffea80fffa85630154c361fa157ff53ffd73c355f3f9adffeaffdfed738155f3e9
  | 0, 3 => 0xadffeaffdfe52101544361fa157fa0257ffffffaae57ffffffaae5772111dc4365fa157ff53ffadffeaffdfe
  | 0, 4 => 0xd21435553f900157f00057ffea80fffa805ea800ac00fffffffffff000000551a8fffffffffffffffffaae57
  | 0, 5 => 0xfa157ff53ffffea80aae0005ea800ac00d634355d3f9d73c355f3f9ffea80fffa85630155d3e952001500201
  | 0, 6 => 0x76b31d88a45fffffffffff000000551a8fa0000f53a8ffffffaae57fa157ff53ffd73c355f3f9fa157ff53ff
  | 0, 7 => 0xd738155f3e9fffeb5ffff9d728005f3a8adffeaffdfe00156a00056adffeaffdfefffffffffff28c3caa0c06
  | 0, 8 => 0xfffffffffff77fb9dcef65ffffffffffffffffffffff894ce23349ad7feb55fff9fffffffffff76b31dddbed
  | 0, 9 => 0x7ef3dfecf67f7bf3ddfbfd8804623109affea80fffa8fffb9dfffed52157f00257fffffffffffff3d7fff3ff
  | 0, 10 => 0xffffffeef77ffea95fffa9fa157ff53ffffffeaffffefffffffffff2debcaaac06d634355d3f928014aa0006
  | 0, 11 => 0xd73c355f3f9fffffffffffd73c355f3f9d73c355f3f900000000000feb77ffdbffffea80fffa8d73c355f3f9
  | 0, 12 => 0xfffb9dfffedf7bf3ddfbfd52001500201ffffffffffffffffffffff810c2013098894ce222412ffea80fffa8
  | 0, 13 => 0xfeb77ffdbffffffffeef77
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 106 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 106 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 106 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 106 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 27
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf11d51c2e7bcb50ad7801811d5ff1043c3e03a50c3c59946bff9652cb71e4c67b598b56bb31c75feabdaa921aa938d87a07f801a96a7afdc954d41447e417bfd746d3b225c5491134feaa6fa46e10234328aca9e23fd6e6c2034d4b712a98a23111bbd090b3484ef0656eec8
  | 7, 0 => 0xd19c27b99041d7e28bf79fb687b8ef6b3979f2f70fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 72 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 157 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 157 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 43 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 43 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 9 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 9 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(24, 88), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (38, 102), (42, 106), (44, 60), (46, 62), (46, 110), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (66, 98), (70, 102), (72, 88), (74, 90), (74, 106), (76, 92), (78, 94), (78, 110), (80, 88), (80, 112), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (96, 98), (96, 112), (100, 102), (100, 116), (104, 106), (104, 120), (108, 110), (108, 124)]
def r1sG : List Nat := [24, 26, 28, 28, 30, 30, 34, 38, 42, 44, 46, 46, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 66, 70, 72, 74, 74, 76, 78, 78, 80, 80, 82, 82, 84, 84, 86, 86, 96, 96, 100, 100, 104, 104, 108, 108]
def r2sG : List Nat := [88, 90, 60, 92, 62, 94, 98, 102, 106, 60, 62, 110, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 98, 102, 88, 90, 106, 92, 94, 110, 88, 112, 90, 114, 92, 116, 94, 118, 98, 112, 102, 116, 106, 120, 110, 124]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [94687758938200, 85959982733410, 119117938055280, 59503926204476, 31250957886040, 81613747010648]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 2
  | 5 => 6
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x725ae2cd3892e8c6
  | 5, 0 => 0xdabfe077769233776a1b29a2639e433329d6492c1055db83
  | 6, 0 => 0xfb022fcef1c05751ef1d8f74e20f5ce8c9dcc0d1afb03a38989b570177c76deb74fd958254c670e04900c2cb01993be9
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aa0155551111555511115555111155551112aaaaaaa800000002aaaaaaa8000000055554444555544440000000000000000aaaa888800000000aaaa88880000000154000001540000015400000154000002828282828282828282828282828282855555555555555550000000000000000
  | 0, 1 => 0xaaaaaaaa00000000aaaaaaab414141400000000141414140000000000000000000000002aaaaaaaaaaaaaaad5550000555500005050000050500000aa00aa00aa00aa00a000a000a000a00155555554000000014141414000000002222222222222222222222222222222255550000555500005555000055550000
  | 0, 2 => 0x1540154015401540154015401540156800280028002800280028002800280000005555000055550000555500005555aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a014141414141414141414141414141416aaaaaaa80000000000000000000000050500000505000005050000050500000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x288244188204
  | 5, 0, 0 => 0xa76240a542d20541d490295070914683840a5308205
  | 6, 0, 0 => 0x15014d80c02a0f5481805385340300a83cd206015074c80c541c29045c0541e090301070a5e06015020a40c02a0ee48180d2a0e14b00a641c206
  | 7, 0, 0 => 0xa8385206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 39
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf000fcf03cfc03ff6fffdffff0000ffff0003ff6c00000000000fff700000003c003fccf0e20f3af3fffffc00000
  | 0, 1 => 0xffff0000ff3000003ce80000000fffffc03fc003c03cf000fc0038f3fc00003ce8000ccdbccb7c803fc03ff03f
  | 0, 2 => 0x3ffc0c3f0c0c000e00038f3fc03fc00fc0ffffff0f3af0cc3c77c3143ff000000000003c0003c03c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf055fcf53cfffffffffffffffaa93ffff53fffffeab9ebffaa93ffff528155b3d463fccf0e25f3af3fffffeab9eb
  | 0, 1 => 0x556c0000af3282097ce94000000551852abfdb3ff63ff055fcf53cfffeaa4ffffd455ccdbccb7caabfdb3ff63f
  | 0, 2 => 0x3ea80c2b0c0c050e05538f154024c009c0fffffffffffccc3c7683143ffaa93aae70223c1817c63c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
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
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd37497c9a2731a4ea17fd5a814e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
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
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
def pairsG : List (Nat × Nat) := [(13, 77), (15, 79), (24, 88), (25, 89), (26, 90), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (38, 102), (39, 103), (42, 106), (43, 107), (44, 60), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 114), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (66, 98), (67, 99), (69, 77), (70, 102), (71, 79), (71, 103), (72, 88), (73, 77), (73, 89), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 77), (76, 92), (78, 79), (78, 94), (78, 110), (80, 88), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (96, 98), (96, 112), (97, 99), (97, 113), (100, 102), (100, 116), (101, 103), (101, 109), (101, 117), (104, 106), (104, 120), (105, 107), (105, 109), (105, 121), (108, 109), (108, 110), (108, 124)]
def r1sG : List Nat := [13, 15, 24, 25, 26, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 38, 39, 42, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 66, 67, 69, 70, 71, 71, 72, 73, 73, 74, 74, 75, 75, 75, 76, 76, 78, 78, 78, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 96, 96, 97, 97, 100, 100, 101, 101, 101, 104, 104, 105, 105, 105, 108, 108, 108]
def r2sG : List Nat := [77, 79, 88, 89, 90, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 102, 103, 106, 107, 60, 61, 109, 62, 110, 63, 111, 112, 113, 114, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 98, 99, 77, 102, 79, 103, 88, 77, 89, 90, 106, 79, 91, 107, 77, 92, 79, 94, 110, 88, 112, 89, 113, 90, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 98, 112, 99, 113, 102, 116, 103, 109, 117, 106, 120, 107, 109, 121, 109, 110, 124]
def mpG : Nat := 0x7ffffffffffffffffffffffff
def pool6G : List Nat := [95894258866288, 65074312861756, 119122233022576, 95860301783629, 85959999573346, 82597509879885, 115694326670936, 59503943044412, 115815492710488, 81613761105240, 65005593387580, 51811455227964, 91513798540376, 111279100289648, 60676702564412, 93583969247832, 82597509882445, 82666229356621, 65074816178236, 95791649413197, 95859900366434, 60607750494268, 85891548537688, 65108672600124, 119117887789424, 111425601296496, 119001922230332, 111425650254448, 94687775777624, 95791582310488]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 5
  | 5 => 99
  | 6 => 802
  | 7 => 1952
  | 8 => 821
  | 9 => 42
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcaf952e78b650c93748543c76f32423b5907e84c
  | 5, 0 => 0x9fde56669df8d3859dc779df9d7b14079c0e95f394a71d5f93cb6edd89c19dbe88cc232f884c449487382f8986e49e488654147984fc171883d8e9608130e31980674fce7da114ee79adf26b7712f5a07520402d745df0547377fca2716d91a97042a1b26ec70b726cf152b0685598835f40b33f5e5205605d024dd4538fd286524d9d3b4fe827944d8224764c4788284c476c3a4c2ee5124bd7d50349db293249b7922f4789710e4214eef34008cc3e3d08366d3ae1b555346af4992e9384692e8807f82c4f53d92935066c28e26a4028d8661426f3e1a0193bff19180f017e179f6a47130aac7d0c3cbd890aeadb3a095a8bf4088a85e6022689000117bd06
  | 5, 1 => 0xfffb0602fd899288facee2cefa73a0d5f95f4c22f820e747f5f9d90bf262d052ecec6b2beb34ffe2e9c3d514e4819639e445a36cde3b33ccdd90ff26d8b869add33af068cfceb56bcbc88d7bcb552d23c7081cb3c6c96307c0d7ebbabe08ec4cbcf60aefb9b7fdfab90e6080b71ab23eb5a3f180b55367b3affe3935ab08e3afaaf71e1faa5a1f02a47ffef1
  | 6, 0 => 0x137000f9133958aa13075f6912b3e27b1273a1891264c5ce1227029f121b803611cc76e711bea050119b9431116ec17411614ffe10caa3291063e3d810516d25101cdc24101026180ff44ca10e5d01b60e4f15d20dfdc9e40dc952420da480290d9296b70d3fefbe0c4eb0900c28f2e30bb430b00ba5e8ac0b64b9640b09fc0a0afd79a90af3911209925fae08e2426408ded00e08d99a5b0886fa3c0784e8a70758b19b06e8a88606a6be380648e9330641cbc40631a943061a405d0557f08404a7472e0425aabe03ba566003a2b6a3035737e502d4606e026791d9022a2bc801ec086f01e5ae7c01e21a6a01c8225901c6b552015a010c0124ae0b00018ef3
  | 6, 1 => 0x22ceb9e7227f91d72242a7d72239690821d376c72165b4d42150c5bd214b1abc213c20d7205d20be2054bf431f9b40991f4951721f46944e1f3e2cc31f0ccd771ea494851e5d7d7e1e30c7e41e22d3d81deb1b821d7b666a1d518fe81d3fca581d1310e81cba13e91ca379b11c4a57c31c1276de1bec1dbd1be2f3fd1b9102d91b61d2971ae8091f1a9305ad1a91ee081a892e081a7c48b81a6be9501a46e82f1a37877a19fdb5571975e40f19437770192da59b1862c5a817f6bf5a17cacb7a1776efc3176b1b611697420c165d42ca162be8e215dcdad6156ec5da14f2891e148ca6ca1486977c147a45a71406c3b014049f3213fd840713fd0e8f13c8e5b8
  | 6, 2 => 0x37c6296637c29a3737b4486c37a3d91f3701c37136ac9a0f3699b29236382c0035e13fd735341c4835288fe73505397134e3dcaf342bad8733b0b69c33a2ba243313d607325eb33a32319b26323081b2314696aa3115b9d130f8c67e30d8569630b380b3308c04822fa987072f8407dc2ec17a0f2e2f3ae42d8103c92d6656b22d23b2882ce5dfa02cd8b3842c7210212be063e42bbe52762b5266962abe0e472a8b95a62a3aba842a206e8829fb12f329ece04229d6479c29b05f14298dfb442806c1db27f0c34627ec9db92771a87126e1397026cc1f032684f6ec25f9708a2554cb7b255462ca24d0775124b7de4a249432a4243e0e2623589b25232f8d6f
  | 6, 3 => 0x4826f64f478fe48d46f7ccf446b4fbfd46a866f9469df1b046519f9c46435e3c4629b06145e448cf4572f0fd4483c76c44467953441c39d043fae6624332d9e642cee7604239d1c841c463bd413af3ba4102b36640e8683640a0009b4083a961406e920c406b17814037fc4b3f849cf83f1d5d3d3ea633133e946d833e6ee3d23e6d54463e55655c3e28a6163ddbb5d13dd52bbb3dbe216e3d0225f83ca82e203c3896e93c02e3df3bf11e4f3b8f33c43b0b7c793ae829a13ad4b8ff3a7c11233a55e29c3a21b14539b913ce396b60a13944079d393cb7cb38d83596387a67f2386e5ce638525395382d9d2937fcf2a737ea9a4a37e2bb0737e1ea7f37d2952f
  | 6, 4 => 0x5e9937f15cb7d2775c711a155c6a72525c4f2d535c2e3b755c0c814d5aa956375a75ad375a47a9ca59e99d6259e930cc59e3407e59af7477594311d4591270ca5904213b58f5e649587f2a5a5810431157fb97b657d69f4757ba96f95743172b56ae0350569f2e1c568e4fa556594c9c565162f8549143af546f6d42543f391b535b726b532cb10b52a5068e522fdf425169e0ff50f658525083e005507c2b11500c01514ff9fee14fd9ab5f4f47ac9b4f35e6764ec126b24e6c99324e3ca28f4e386a314dce330e4d7192b64d04f6b64c5f4dac4c476c3a4c1e56634bb797624b8d0e424b1e5a344ab6670c4a722e714a219f0048a0c92e488a05b548401b45
  | 6, 5 => 0x755c976c753fa39c7521280875026df2749879cc748154367457dfdf72320c487228ff49721b511871de0502714cac37711d766f711d1cd770e117f670e0b4ca70e098dc70c811b4707101a57009635a6f6609b36f3533fc6f255b4d6f1395bd6ef49c936e8aff566e50bed16de1cc956d949f836c8e5b796c229db06c1df2636b3c9a976a8133516a420f9569f42cf669ab5da469732c7968fdab2e685ab239669d5e57665065466625665e662306ed6530406d64219aeb63face0463de4bac63cc861c63c5110a63b3c650638b36cd6211bdc461f7e22f61e3f17d61dfc58a61a1630f612d65e960373c28600190a25f7ae1f75f0ad68e5eaafd815ea16579
  | 6, 6 => 0x8811384587dc5ec087c2b5428793dd27876a8163874aaaf287246f2a866a68b2864f85b785b60a38858496b5858214c68566309c8557f154855358b6854fb53c836b2d9e83475d7482cf677e828b106f816a23fc810ae0e480ecb88e808033e180674fce8008fa4d8007aaaf7ff3c7527ff05f1d7fc6f6717fb9c8107f058baf7efa5e287ef4bc1e7ebaf18e7dd076e67d6124787c7e922e7c5f610b7ba544237b6b22467b17b0887af5de7e7adaafeb7abdd5447aad95327a5847507a18671479cd74b179c0691e79ba7b6a7950d1e778f6d2f9788065f1780b706f77e2f2d0777b720276f8cf2076d9f7ce769b4f5c75e2df4975ab1f43759910e57585ba35
  | 6, 7 => 0x9f93981b9f5cd5699ee68e8d9e845a6a9e471f0d9dfc2c559da8f5ac9da4d1549d1b0b699bcc63779bac10fa9b7db2a59b21124d9ac538919a5df8d69a2d2dec99b96ccf98f71cf698aa92bf9842c1919709c9fd96ddce89965048c5964927b3961bc69a9617c5c39606be4b95d93f9395ce9567951a599d93f11f199396f606920afadd91d625c691ce773f91878c0b912efd0190952a70903ec51b9013b4168f71a4c18ddef54c8d3db4998cf978fa8ceec5258cdb9e198c6b83428c01536a8b84ab528b7658a98b73deac8b6da1058b214ef18aeb1b478a3e0a0689c3dcd589bfe84e89a79a22892536c88920f373890e09fe88daf1118885219f8840ee12
  | 6, 8 => 0xb7765df2b74d1ce6b6ef4b12b57adba9b4f01010b4293538b3ab687cb36cc8c7b3149fb2b2536edab1ab2ca0b191fe91b169cf96b14341cfb08fd671b0634b72affc9d3caf612a56aeca5daaae5aca60ae3afceeae12a2c2ade04cb2ad654fd1ad2a618eace57136ac739015ac355d46abd15c2babce82d2abc278a3aa635289aa35ff49aa11fcbfa9e2f76ba8bcaf9aa805b11fa7f283d3a7edf324a783a1a8a76f4339a73a5173a72e3c89a6ef2f5ca6b3a0d2a5aa7685a5007c70a4ffca84a447fae3a4416bbaa404acada3e1cbc6a380b6dea351d6e1a2cc6d9da2993d11a257ab6aa1900002a18781cca186b2bda183f9d5a038174ba035da689fe0fe6c
  | 6, 9 => 0xc9cea30dc97127dfc964491dc9451e75c9439cb4c93a3d31c8ecea96c8d5fc1fc6f4f36dc6d2baefc67c407bc634091bc564f4c9c4ed9f6bc4ebf93dc4d75a04c4b40703c4897765c4778308c409d16cc38f1bd3c3383bf2c2dc1695c28d4a17c260a681c230d3cdc18e893ec18e6182c11ed75ac02136fec01f2421bfe6b102bf9dc66cbf8d8499bf2e0c2ebf22e275bf1c3bafbf1ae52dbeab4df6be901873be84960abe574b45be20813cbdf8c20abdbf3211bce2b7a3bcc2567bbc75b578bbe65e32bbe4ec60bab77778ba2f069cba017312b9fdca33b9d87749b9d26644b9d21d47b9a766e0b990185cb96108cfb896f78ab8926bbcb79977cbb798594b
  | 6, 10 => 0xdf43ad0bde512a9cde0ad488dd7bb09ddd5876b7dd416c6adcd1d533dbe2cc9adbd7c590dbb3dee0db6e5603daa2069fda79a21dda3d1e22da3af9c1da12ad4cd9d957a7d8b869add883713ed881e093d8701b03d867de77d8594c43d7f1e4ccd7bf2dc7d77a01e4d755e02bd727241bd6f95bebd69a1b69d63905ebd5918f78d4e87d8fd4993ca6d3e1b467d3a1ee62d3904613d3521977d2f13651d232ae7ed1ef4e40d1d1c21dd199d1dbd12d4ba0d0f13856d03d9291cff64b37cfa21051cf987b78cf904ac1cf8ef8eccf063c7fce69a420ce02369dcdcc24dbcd57534acbdbb585cbcbe275cafdb21dcab14746ca35382cc9f92327c9f4b815c9d77dea
  | 6, 11 => 0xf3117ccdf2c731c9f2affc07f29bf9e2f1dc80f9f184c1bef1695614f1628940f11927f1f1029b37f00b7391f00641c6efee59c5ee5fae43edf4bb46edbfa262ed0f12d8ed040e66ecf4ddb2eca62c8eec85d586eb9465f2eafbe1ece900e687e8dffbfae86049dbe84918cce824142ae7ac0757e770c23ee768ec66e704dad0e6cd19f1e6a69c8de5bbe651e571185ce56ac16be564a16ce508611de49e8dcee4547855e386cfb8e3750f8fe33acb5ce3157cc8e2bd823fe2af5e00e272baade24a55abe23a7a59e1adce11e18098c9e10e99b1e0f6a5d1e0e227c4e0e1f70ee0a272b6e05d2cebe05b0ce9e0530d16dfce5c8adfcae0e0df9518d8df4548b4
  | 6, 12 => 0xffcf5291ff82d690ff6eeca7ff68ba9eff1d9768feec28d9fe771635fd51964ffc82dddffbbe1c20fa53ecaff9ff1d63f95dc6ccf94f98b3f9067990f8ce2a07f8bbf7e0f8876c37f864d957f8281e4bf67f8808f661ade6f5f8d346f5ee9596f5d78a13f5c80888f54460f0f497bf82f490ecd5f426137df346236ff33ac8c1f32e9c2ef3284a41
  | 7, 0 => 0x920e84b090bc32608ff05a508f32e1e08d2564308b8619108a9fb46089a90f10898c72f0891d3ec0821da9d081ffc5a08188a6807c812d807b3f6a507a62c03079c6dbe079bf508076ca8b50752c675072b8fbc070be74f06efe27e06eb86ba06e6a5af06ce89bb06931115067fba6505f3d59705bb124b05a6873d058fd273056a15c80538722e05382aab04f4398b04daee2e04d04f7504c8ed3704c5fceb04c274a20453a7160439375003d149050393a405038ed97903864bf0031c44c002e3c52702d6b59702c36ffb02b3099f02af43b60268c7ad02225ac90218019b0217769f01db182601c0a2e7012c01f60124ae0b00dc2c9a00bd3370002483ea
  | 7, 1 => 0x1063e3d81050cf871043e408102d929410042c160ffd0bac0ff44ca10f9bb3750f950e8e0f682ec40f63c4990f5e0e0a0f51ff090f4f3f2a0f4dab8f0f160fd70f00ef090e9ae28d0e8e90370e7682f00e7231730e6fa2b50e617db40e150fb00e0131d90d903e330d69f8b30d314a0d0d1cb5990ce5b7c40ce2456e0cdd0dd30cd5dd230cd142340cb37f490c52c6710c18f2de0c0c0fe80c09eee00bda75390bd4b01b0ba5e8ac0b9faaee0b7defd80b5bab720b47ee570b37ca880b35b8ad0af91c830aec1de60ad222a80ad0f4b90a9bb57a0a3ba75e0a3974680a16031a0a0e18860a03ee0d09fcc31209d4292b09928d3a097a66210975d7d2094a70cc
  | 7, 2 => 0x17291e9616ab2569169ee8941666cf1b166030cc165d42ca1651f184162a77ff1626f0081615c02c15f2029c15e7beba15e1007b15c9631715c215b015bcb0921588fb13157da31b153e33c3153bfe361538356615192c5f150382cc14ea93a514e9bf2214a27132146ac20b144a6dfb14415da4141078c914049f3213ffcb9c13f3707213e604af13db80c413cca60e13c0d0781399e5af1385109f137d159a13271eb912e3be4f12c267c912a4adf7128de7e8126d911412244500122291eb1217d21811ef46d711ea18a711bef23911a83f7a11a7f58911a581a211614ffe115b86231145afce1130d954111f02281101aadf10c2f5051092fa65106f59aa
  | 7, 3 => 0x1fdd55ed1f72cf5a1f60509a1f545e271f4709081f384a711ef8e0651ed15e401ec9a6f71ec773911e78be8a1e502afe1e42d59d1df8bd821de50b0d1d79596f1d73a4101d63285b1d5524821caf01861c8e841f1c71e4881c4519d01c1b4f211bfb7b761bf9dfd31bf5e1041be289bb1bd03fd31bce40da1bc4a2331baa94c31b84f9731b6db82a1b56186d1b2a1a5a1afada881ae869901ae259f31aad2f181aa030a61a8af6b41a4dca101a1c587a19fed26a19f6988819d173c119823467193f3be61931313f190d62d619011df918b84a50188ddd571874ded018673850182592c01823ad111815c0da17f3691517c7c8d01773765917650aec17352684
  | 7, 4 => 0x293cc1c12931c02928fb3b4428c1248b28aeba1c28ab0abf28727a44286a1f7328538302283be3452829122c28124cda2800a8b127db75e5278b7ca5275e02f42757fe68274327e32738bc492699e792268b58172686edaf2680a5b6267858ab2671e171266ee02626668a43265d7657263cde682634f4c425f32dae25c8bcd825c807b925a9658c25615580251ff9a02507996624eb13512490f636246cacb82457c973241e76af23daaaca231f235d231151c2231042d72304fb0d22ed62c022cbbd5722c9928a2273fc402254bfff224549752116864820cf6a4720c57e8d20a799122095c482208cfc25205b4efb204dcd232037593c2014f6c620041863
  | 7, 5 => 0x318250eb3164e7e8311bb38730d7469130cdc6a930c1874830bb4465307aa7fa3056d5992ffe65202fd35c222fc5c9d62fa0901b2f96fda92f8cd8d72f8cbdb42f4f3ae72f45eb3b2efc0c8a2edc79862ea3725f2e44bd4a2e31d6302e2e78a52e2d98992e2c747f2e2bc1752dfeff862dcef4e22dc3a2622d9f33e42d9751912d8fa4172d7306ce2d72c6fd2d36a8552d2026de2ce16d0d2cd197e92cc663a72c76e7bc2c7210212c5b9b5e2c4f33532c46766c2c2bc37a2c1e15492bffecee2bf013192bbf38c12bba257a2b92157d2b8dda0b2b895bc02b57f9062b46e2812ae907422adb17f52acad5e52a994cca2a5c92ff2a2a827c29e3487529930643
  | 7, 6 => 0x39732b50395d73d2393cb7cb3927368d39170b0e391372493904278738fe7c8638b4604b389ff05238963b31387a67f2386169bc384608913845b19637e5da1437364ba437235dc3370cce2b36c9134d36c2c61036b4acd836ae2358365c1b033652973f364a85543633f712361b784d360bb4e535fff72035e429ae35d2ac5935a76e1935a094a8358a09473580e82b357a787a3563cfcb3539ee0d352a87163513e2cb34fde58b34fd8f9434f5a8ff34ea99c734dc0e5934dbcbf634d5f650347ab70e3433a31b33ca805633aaa62733a2557d338539b5335a973e3352c3963315346132b48d08328181fc327dfa053233e70f322ea59131fa49f931df1fd5
  | 7, 7 => 0x424ae69e4213fc7641fd432741ebe01041e8299341e127b141dca50e41c1df4a41c196ce41ba6c90419f9392417fc0944126724d40f69d6c40aba380406ff8b6406732c93ffaff393fec9e6d3f9cedd33f67d1eb3f674cd43f61959f3f0ca2f23f08ed193ee014d13ed82e5f3ec2225c3ea9a69d3e96e1f93e43a00d3df1af803de22c653d6d90453d27aa493cf239d73ced208a3cc78af23cc3b7f93cabcc2d3c766e513c763adf3c7613233c58ab683c2e3a943c26095c3c0448033c018eec3bdd40a63bb7bdcc3b8dcaae3b7d12d03b3596cf3af7f12a3aef7cbf3abb8bde3a15bdcf39f3234e39f0b0df39caa02339ac2e7f39a231d3398eef70398bb5c0
  | 7, 8 => 0x4b49022a4b38e61c4afd9c0d4afb42544af7ca634ad77a584aa2c1a44aa167104a8dc97d4a35a3c04a07da0049dd75b749d394c249a8dea7498c6bec496638ed494aa0a1493fe19848a6f85548a0f85a48a08456485b9b8f485aadf048471d16483e998a4835794b47cdac8a47bfe513478b049c4776b23b4763d51246dcc42c46a7880d468b8dc1465d576145ea104045e9f25f45e4475e45cebaee4598f8e7458405e845791cda45553f88454df6fc452fd3f84523356844e41845448c154e4483c76c444248e84440ce37443b71ab43ed5e4243c39038438a343e4387f5ca434e2aa44345535f42e5da0542c9f486429614b6428bfec1428448244264aa9e
  | 7, 9 => 0x549851f05476faa354323c2253fe502253f79ead53b74a9a53874a47536a91e2533f520a533ce560532dee8452cde0da52bede4352b2bba452b0354c529eb812526e5563522f72ed5229e09251f84f4f51f3d5ae51d1fa4751bd31125171e026511c35dd50ffbcde504ae19a5025c54b50163bdf4fdc9dd44fd24aa64fc893494f56b0d64eddeff44ed3e7264ec9c2a14ec417a04e6927524e04f6154df097a04deb8f024de6d4564dd685064daf738d4d993b704d9065bf4d76db8b4d3320ad4cdeec904cd089404cbf4ce24cb89b3b4c940c4e4c83a5fa4c6223fa4c350c634be803844bd8e9f74bd466e34bcddd2b4bb054c54ba9c4c84b6418664b5bdbda
  | 7, 10 => 0x5c5f392f5c5bc6d95c40e5725c13b8715bbae5095b8875b95b72c7095b2f385c5ae670115ae63bb05a9e3d925a91c5055a82492a5a51b0685a3f1ea559e6eac659cd48ea59b96e7759b2f5d359a76ea1599e6613597b1e44595d7527595a8fb5593190ac5913de895913636a58fc3f3e58ee558458bae34858743a1a585f81d55849e33e584142ca5821f3d6581f726857eebc4c57bd690357896fd05761663a571ac8f057105f875706c12f5705487256f8a74456e1b73756b3893556832d61567f2d78567b129356650c99563011c755e79f9b55e5f96d55d15a3455bcbfe755999c04556ef3b35525312454ff352254ff0d6654d6a6b054d37ec054d1cc66
  | 7, 11 => 0x63face0463f6989a63f3d62663a10d95637cb390632c73bd6322d02c62fa3f2962d1bbfe62c30789629bae85627e36556236c44d62369c9161e3f17d61b8fef361b2090b61b05537618665d9614187b86119da726105ed1760b1a4a160ab469e60927ba8603d677f603cf8c26039df8860171ebd5fd6473d5fbd65735fa4a91b5f8d5de55f7e12cc5f57bf115f543a115f4875a95f2610855f153dc55ee1b02f5ed23b835ece81bf5ec9c80b5ebadde75e8bc3305e84028c5e7a70745e79d2f75e5ce0595e21f32a5e1458e55e0501665dfd2e695de5ef405ddd122b5dd98a345dd449385d81b6995d448e255d2039a05d02ad7d5cef65475c8a03075c8581a5
  | 7, 12 => 0x6d2f510b6d2332576cf2dada6cf2899a6c6c735f6c4a3ae16c3955c36c0ef7276bdbbe3f6bc734426b9178b06b8bf8496b7f01cc6b47c2456b34f9f16b2975c86b12ba756b04a4196aeacc3e6ac2dd036ac05b686a929aa26a5d6d8d69c0783c6989a0f66963e90868c9207468b92df768afb5526884795d68631a7e685f1858685d432567f50e0767e35a9167d1926167cc068867ba188f679e9220679d2e7c67681402673ef015672a9d2f66e9484066e0d04a66765446662ec6246609cdbe6602c52a6602152165fb578f65f834e665d4205c65a07173657748676566451d653b971b65392d3d6526cf0a6507beae64e4a61b646ec04a644556d464320024
  | 7, 13 => 0x75eb62dc75b65fd3757497bc7567283f74e005d2746f70fc7415c8647404374373fad5ba73eaf0f673cf131873a5f5c373a2ad4573728860731dec597318b35072bf372772a5a685729d4aaf726aa55e7263b161725cb80172562a0c724ed3ca722e46e5721be5d971f0a60171ee1d66719cff2c719899b9718e10147165b75e7145a06f713c407e7137565e711d1cd770e76e8670e098dc70abd6ca709b34bc705a60a2705096567047e444703d20ac702172806fe36aab6fc74e8e6fc629b76fb786d66f7b38ca6f255b4d6f1395bd6f0d31046ed9ebf36eb3f09e6eabb4126e93a4626e295eb96dee6d9f6de78ef06dd475796dae2cad6d9e203b6d47ea12
  | 7, 14 => 0x7eb5b3787e8f65687e89b94e7e82ca047e69d7817e5bbcb07e4846677e36f1407e0913087ded75287dadb6747d96e0037d8f9bac7d7fd5b67d7f39fa7d78da657d595e407d58310d7d29f06f7d2177ed7cfc958b7cc503b47caee35a7c8e66227c5f610b7c0960437bf5e21c7bf4613e7be6b32d7bd4fcb57bc7bc8f7b87862a7b286e4b7b2246947acfa6757a9af9cf79cd94e079c0691e79bc33b479b95a2379945916794318fc792b006d7925a6a6790c87ae78bfda437897571878804a33787a557c786ac26e78632f64785591a87827639377f49f0d7791900277658d6776ffd320769c8be5768628ac76658cb37664c19b76402316760eb67b76030299
  | 7, 15 => 0x874670d2871697bc86f8dd9a86ef078086e9adc286d4761386d2dcde8698f625868b433b868ac88b86798d9d864f6fe9864a17618645f25585caad4c85c8c0fd85ad787d857a9b80856d995c8560921684f56da284c8866884bc4dc284948c6384931988848f9194847892e484289c5e84219e8283bdb7d783af9dc383a36f5383a1def08395fa12836a57f88341444a83134f62830d852c82f8317e8266625e82649a208250d81882483f6782433bf58218446381d05a27815f16448150ff198141899c81123de181039ef480fa3ff280b740cc80945194806070987ffa9d427fefb15a7feaedc87f6653577f4282d97f1603c37f0d5c5f7eeebb767ebd748f
  | 7, 16 => 0x8ebddac68e826e848e70a8f48e51afca8e4e612b8e223d3d8e1d882c8e0c591b8dde53a18dc931fe8d8fe7568d4c72af8d44168d8d391bff8d3346fe8d2b7cd68d2739828d1a424e8d0962348c8f94688c4661908c3351a28c1c911a8c0e11948bee0bd78bd4864e8bbf66068bb145458b4cafeb8b34b7658b26a4c38b00c48f8ac96ee18abe93008abe55c88aa5a0ec8a55d2268a4056c289fc154189f3052f89b5f81089b3c79a897e9e5c897430fa8973e9a489717e80896f143e890a3ec588eb1ddf88dc4f8288d0d83988bb8eed88bac78d889e29b8885e3dac884a06e78822531b880cee8687ef607b87bd0df287a8c8a687629a46875cc5a7875bae16
  | 7, 17 => 0x97fd7bc697bb0c79979656a2976f57a397457b0a972ba9739725890996ec295d96c9241496c38503969f2afe96908a209675137a95e6026195e2726695b6a311957a44989575994b95738f3a950e31d494b45690949e925d949cb6d39414be2693e5cbe993e0da4193b4f316939971f69393c6f5937bc7e493646bf09360c8a592cbdb9a92addc80928f3749928e11b59254013c922dcc259208ed7491d10b0191c74ca4919a97cf917cc61591755c6c9172b72491704221913fc5b2912d4e19910866ae90fc68cc90faa97290f6c0a690c20f4b9097c24a9079741d9033c7bb903084ac901e67d39004c8ca8f71a4c18f7116658f212ce38f1c361b8edb3c37
  | 7, 18 => 0x9e9673539e7e74ea9e6d2d9b9e6b8d929e5a14da9e57715f9e522e459e36d2649e27bfa99e1e2fe69db3b2ca9d8085719d735a129d4c36309d1992939d1992669d0b531e9cf37fb29cc227399cbee8b19ca0039b9c60dd669c4501d19c3d3e8a9c1267809bdba5659bab27c59b7fba939b69b2ca9b6496b69b1fd6049b0d9c679afabf3e9ae143e99ac7f5119a74c3bf9a71029c9a5e12cf9a5dd11a9a5d01ff9a552cae9a3e72399a323d879a1ee6d799dcb4f399d72d4099d39a8b99cef8a799a96ef699a7df6a9997dd09998ff080998be1649980fa6c99664168991dcefd98f0df7498db660998c5d5839886f9ef987ee8d79832d570982fde0a97fff7a5
  | 7, 19 => 0xa74de5aaa73eb1aba736751fa7243d11a6f4aca9a6b712faa6a8f0bfa699e0a7a696b787a690a317a6899dc3a6746854a626a7f1a5fdff43a5fb676fa5f962d5a5f12649a5ecd2b1a5763f59a53e5d47a5196083a5131d6fa500c3e0a5007c70a4d55030a4cde5cda4a0d751a476667ba46a0129a458f83ba454e127a450281ba41daf15a3c6529da3c54633a39b1c5ea36da1b9a356fa03a3120dc9a2feb719a2d4b0bba2d128c4a2595a12a257ab6aa20951b7a1ff49c0a1f55bb8a1c4a359a1bba7cca1ad76c4a16d477ca1631757a11e80c9a03c146ba03607f4a0033c269fac8b849f73dc8d9f473ef19f3571869f2dd7079f215fbd9f1a8dee9eb04ee4
  | 7, 20 => 0xb00e470fb0040d53aff6235bafe2b6a0afc067caafbc9eafafba7b93afae72acafa7a811af8447e9af842c8daf7c2f46af4ca8e9af2ac814af1f112caef18a41aee51bb2ade04cb2adc0bf04adbefb81adadf1bbad5428b2ad49e388ad3a037dacc4bd5cac9d4b7eac65e7a8ac5bd2c7ac564c50ac2d09c9ac2c6002ac20b071abe451f8abc4f88baba20c32ab8d39dcab54532fab53a18eab4a57d0ab40e85fab392a54ab2b35feab1e6490aafa63baaaf7b587aa91324faa85986baa2b5d25aa0b4670aa011079a9ff5d3ea9f11df6a9be5ca7a964a337a92d13a9a8aa1022a8651b91a8621b0aa853accfa84df81ca84b7043a7e08a16a7df69cca76d6ab2
  | 7, 21 => 0xb94cd0e8b9375b9fb9012b50b8e17e1bb8d0c4b4b8c36772b89a4bd5b875425cb84bc6d0b83022a8b7f16464b7d46b43b7ca9ea0b7abe818b7993085b78e6097b7103733b6fcd834b6fad843b6a4277fb6a0808bb69bac16b684474bb63d3effb633bef0b5f03dbbb5c10d88b5a4d64fb57b861fb557d550b54488cab51dcba2b5179399b50cda0bb4b86120b4b230d2b4acccbbb48a66c7b42bb93eb4098ec8b3839ff3b335e757b30d6536b2df5fd5b2df2d80b2d0ee38b2b73e45b2789a5bb25f9167b24ac5edb2451aecb2115aa0b1e481e1b1d82ae6b1c5f320b1c24a7fb15c40dfb151df95b10fec96b0c05a58b0a24d24b08b28f8b05ddf64b032b5ed
  | 7, 22 => 0xc27ca925c25b691bc24e5a2fc244f79fc242224ec222162cc1ef4465c1d7e97bc18604b2c17e92afc1609695c1322c55c12ffee5c10ff2eac0e62d03c0c99b53c0c41093c0659019bfe9d392bfdddf5fbf9f4a40bf96f89dbf83f7c1bf6c937fbf5e6533bf4c849dbf3fd4d6bf3f0888bf2d29afbf08a825bf071140bef72578be9910eebe901873be8be309be7605d9be4a9776be44c167be1065d6bdd2b3b4bda3342ebd8f8998bd67066dbcf52ed7bcdbee33bcb499b3bc6486b8bc5c52a1bc53f60abc38850dbbcae68abbc3745abb8b5491bb424277bb3418a8bb08f23ebb0557aabae25455bace1b3bbab4f33cbaa00935ba83e1f0b9d3c315b9b383c1
  | 7, 23 => 0xcc9c318dcc88d239cc63f5ddcc32499bcc280a1fcc057ca9cbdc9702cb82671bcb761153cb308965caf15b03ca9d5ba4ca543156ca4e20e1ca377e7bc9f3fa85c9e68fbfc9ba31ecc9b8d592c9815435c952a32ec945605bc90df1b9c8c84686c8bc9a67c8b0bf57c87af868c861f688c83e3575c825cba5c819e380c813aa97c7dd3481c7d6f5bac7afff06c74f970ac73cdfefc6f4f36dc65c40bac639282cc620ae6ec61d2677c5ff39a1c5e44d54c5c6048cc5bbbe75c59b4121c55a2346c53154c8c506b13dc5049210c4dc8a9bc4aab6ccc4a55fa2c4a27a40c47e3942c47709d4c4552337c3f6020bc31e5a8dc30144a4c2ac51bfc2aac395c2938dd3
  | 7, 24 => 0xd3c8e790d3c3a301d3c0abc0d3baf971d39c51fed3984e2ad345fb93d33069ccd2bf91f9d2b03036d2abcf64d275bea4d256b5f8d240b5b8d234f3ead1cf9a3bd1b12bfdd18bd187d168923cd15ac8aad14c61b5d144a0a0d140a754d129873cd10cbcb7d0f9b3c2d0e5cc5ed0e5aa67d0c9ffecd0af28cfd0942b99d067af74d0497d0ad045cd86d0344fcdcfce2b98cf8088dccf755041cf4c4c6acf407144cf007eb0cefcf6b9cefc612ccec931e8ce98c8f3ce85770ace7c240dce6bcf8ace638dd7ce46616dcdf4766dcded8847cdd53e1bcdb88d33cd88a925cd55dc3ccd2dcdf1cd203388ccf20270ccd5d24dccb0796dccb0237dccaad94dcca371da
  | 7, 25 => 0xdb2aea41dac23ca4da9523e5da706628da40abe1da222d67da17b84ad9ec8cf9d9c529f5d9baf25ad9a827dbd9893cb2d98405e5d969bdaed90c5cb6d8c49050d8c261dad8b8d13ed8b84927d889e4bdd844951ed8233b4ed8083958d7f90f4ad7b888aed7b762f6d7a57b10d75e0c44d755e02bd74b9fccd73a597fd739dc77d727241bd72631afd723b091d715d519d707244bd6f55ebbd6cf9d79d6cee20ad69cd7bbd66a4724d63069a2d62b2b33d6210114d61d082dd600ba5dd5fe0f03d5c87293d5be59ddd58d2b10d56c63b2d56132d8d5290313d4fca1f7d4e71ac7d4c61c2dd4ac1b9bd495c9ded43ee6d4d42cda16d41d58d6d417075ad405f18b
  | 7, 26 => 0xe2079320e1e899f6e1a4f3d6e1a2321ce18f4f1fe17f25fde172a024e13de105e0f8803fe0df838de0d06929e0a04c60e07e1902e06867e6e05786c3e02fe6a6e004a74bdfdd4bbcdfc005fcdf8a22f0df87101adf75648adf565032df358e02dedfcd84de96f6d5de83f0e0de6f68a2de50faa1de4dad80de409382de1e15cfde1a2cf5de1622acddd3ba28dd99ddf7dd777b33dd759a20dd749ccbdd6ea5dadd5876b7dd455094dd416c6add3d3700dd2b985edd191330dcf51a56dca10135dc9f5b07dc8abbcedc8733d7dc40dd8fdc2743b2dc185a64dc0f8a94dbe64988dbbbd8b2dba99926db8b9fa6db8828b0db8792ffdb57c61adb43e105db321b75
  | 7, 27 => 0xe9bcf800e986cc0de98525dfe97db2a0e97086a6e95de944e8d49d57e8bdf12de873e297e840a3c7e825346ae824142ae7e1bd1ee7d16894e7ce666ee7bf7392e776ca17e776c717e74bdd42e72676b9e668c321e667405ce619fd63e603d098e5e5d6b4e5d3c32de5c116a7e5c06ca2e5abbc3ae5840e29e580e850e578952ae5661d35e53031e4e4fa7372e4f43369e4d20265e4b06ecde485ba91e47fdda4e43165f4e401dd14e3fec1e6e3efa473e3e115d3e3e10bace3bc0f17e3b56851e3ae8bf7e37b7936e36622a8e353a926e3452758e330be7de329c42fe31dc2ace302c866e2e37376e2a5312be293de15e2690cf4e243d4c0e2269ec9e2134819
  | 7, 28 => 0xf256d183f2536c16f25253aef25056e8f2366f09f22a0267f1fa5ccff1ee5b8bf1e57f38f0e7b5d2f0ca90eaf0b138d6f0980234f0771b39f040f900f008d9a9f00646fbeffe0a6feff34a12efd58197efd50b66ef728f91ef62260bef2bee39ef189e53eece64ceee9f484bee8de4b7ee70aa8cee67cfafee5ea42fee5c41c7ee587d50ee26a438ee0badebedde4b17edc280a3edb1d2a7ed861738ed517e0aed235c24ed22a832ed10b0eaed0991efed046031ecf4ddb2ec953893ec63bf3bec20b726ec1a5c24ebcdba36ebadf43beba35667eb50b2f4eb477ce2eb1cbbc8eaf3ab7deae39d92eab89a10ea993233ea5ac554ea58daf6ea4dbb54e9c52779
  | 7, 29 => 0xfb0291e7faf178c3fa979d7ffa7c244efa6d2ca9fa67561afa0eb0fffa0e9511fa009b7ef9ff19d6f9dc8960f9c1622cf992519bf981aa31f9573119f926833ff905cab7f8d54773f8aa079bf8876c37f85763bff82972b5f7ea53a7f7b57b24f7aedcd5f7ae3510f7a652a3f7a09d8df785e04af766e720f7610cd8f6be1b59f6ba9977f665e77af64bfdecf5c63c0bf59009adf523895df51b9b1bf4efb4c2f4ddef32f4d3bca8f4c4b163f4b52652f48dc47df47bcb1df431a81af4216b0bf3e928d1f3e0c51df3d3eb8bf35b4d31f345da00f3412ecff33ec79ef3288bb9f2e64f6cf2affc07f2a5904bf295e96df2669c4ff264f621f26323a3f25e5fc3
  | 7, 30 => 0xffef333fffe836c7ff8e117aff76e918ff6b44a2ff3faf68ff27f417ff0e5f39fefe2cf3fed42663fe8e9fb3fe728449fde2aba2fdd7a6affdac0e7dfd9c6aa0fd3d5f87fd31deb4fd1e2335fc792c06fc6a6169fc5978d2fc585a69fc098cb2fbb3eaeffb9fd784fb952075fb8189c6fb7b65c8fb763187fb70e3a1fb3c0fc5
  | 8, 0 => 0x143b447a13e03d4013d5d67113b9b2991398ef5013525e1413172ba71297dbf8127e0843121250461203cd3d11984aaf10fb98ac10cf47f71063e3d8105fae6e0f6354fd0f4b63b70e0815b50d82bce40d1f0d050d0d0f390cd5cba30ca67d530c96cc030c8c6ab90c3965cf0b0609310b006cfe0abeb7b10ab35a530a7b81a90a6e173a0a4627ff0a2c15650a1fa6d609c00ece095975070958a75709362f25090539cd08132e7707db97c8072b442106f8520306eb5efe05dedabf05576b5805133d1404c06354048b09aa0455b23903b7b653039fa6b50335e21d030b9f2e02b2e7c001dbcf08018e46f8012c952501203cb50028e6e600274461000825aa
  | 8, 1 => 0x294880552946da27292cd5a028f77bf628e43b1e283e128926e82b01263c19f42629e4ba2603f20d258b0893252c39f924bbdf5924582c84242898c823d8dc0a23c8f7f123771c992374e49922cbe4a52276c645216a7a5e21491ba6211ed87820d53b2f20d44a1520413c611f7a0c981f6c42e51f598dcd1f233dd11f1de2f31ec5cdd51e0615001dedaf2f1d6cc1251d29cf891d12c60c1cb620801c4397801bfa5e071b5837d81b2c93f61ab270b81a8a871e1a69146e1a19358c19cec22119b0ffe619adf713198c7073194af0fa191da05118d249fc1884162217f479d317beeb92179e9253168f19c1165c071915ecdf7b14e4c6381472a59a14577e26
  | 8, 2 => 0x3c82caf53c1a0eb13bef7fd43b7a38d33b6409d33b44520b3a909cad39def1f939a40a0839a231d33958a0f3394fb8b4394f0793392c4c5d38b5980337db8c59379bce5137839df33758d8c136703f89362d840b360b263135ca05f6357b37053539ee0d351f28e73517af4535099d5034fd8f9434f24128340a2dc333fa8a6f3380ffa7330faf92326090e2322fe9df321af59831e4c1ee31b11721315b8c383157935130f8a7682fd2b83c2fa0f73f2f407caf2efb36e42ee480802e5e87332de250752dba14ed2d8fa4172c6d94d32c6412602c54b4db2c3f58a52b7606152b6edaf12b61d0852b57d14a2adb030f2a23fcd82a134ad92a03bd0c299e18fb
  | 8, 3 => 0x4fb656414f3dc68f4f23b3f54ef8d9b44ea4dd984d654bd94d625a1e4d0926484c976bcf4c3413564beff0934bb054c54b7de2204982a83a497468f248c49ed048812873485d335648262bfc4824f9f147aa86504763d5124747e7a84745eed146a7880d462e36a1460f732745c4a49d4553225e455186bb454ab35b451c491b44fac76444cc33124483c76c446905d64464ac9d4424224d431145a443007ac44273a13c41f729fd41dca50e41bedf3841579f7d4129e34b40cb005240bb73744005044c3ff68f7c3fb6052e3f96d4a93f6bf1183f465bba3f3c68383ef727893ea9d6383e95daab3e8e344a3e70b6583d6e44253d156d413ceb48163c9cdd8f
  | 8, 4 => 0x6589e6d0657e3cb1648b31c7642c250c63c0dad363794d076342d33f6256236e61cbcfb8619d587e6151ec7461437d3a612176f45ffebdc45fe8db155faa0f485ee1b02f5ed814615ec4e5225e7a70745e46c38d5e10b92b5dfdfb1f5d220a4f5d16d8ca5cd9d4965ccd19515c99a7b05c5f392f5c5a729c5b4e31865b104e755b0a368f5b03cc9f5abc8ed05ab1743c5aa50f235a659f5159ad0f6d58d9d41758afec955863acf8582b812f57b36da457897d185709eed656f6dacc56bc14ea5627727b55b0691a5566f34b555817c955229a3553af9a6d536d36bc52ffcd5b52f4ce40526dcb4f5259d3f652307e3351b693ab5169f3c250cbe8454fd86023
  | 8, 5 => 0x757c98e97506df3b74e40e3c7433b9e77432ac4a74202eff741914da73f2d57473d6544573c806ee737eae2a730253f47289c442728000f8726fb1a871ed8a39712eded371246430709007b36ffb47d66fe334a96f7703606f3bee466efb5b9c6ecdba586ecbe70b6e9f6f316def1a866ddf391b6dc9ac696d9049156d7021b16ce1db266ccea5ed6c7230226c21c35c6be59fe46bdfc9916bd100ab6bc50eb06ba28d866b6945db6af684036a865dcd69a020e9698745fb6905f1de68cac957689a8b93686b79bd6865a01267fe436467fd978d67d1ec9567c38335679d2e7c66ecf7c466a00faf669636966633c4bb661c891c65bf9eef65a3f96a65a07173
  | 8, 6 => 0x88f3d1a288d9bf08887fc317887d9a7e87eccaff878f7c008754b390873abcfc873a781286df1b5f86a9c1b585d3cf8785a5fba685618e7785096e7584cb225e848e733984554d618379858d8338b34d8335bccb8324efd28319792382f60cfb8245fc6c81a96b4a8160916380bf2f297f4e6f717e29b6107e29734e7dc3de7e7dbe67387caee35a7c9d6db97c29ac4f7be224367be06ce07bc5fc4b7ba151157b71e4607b6994847b4f81ea7b0410d47a73dcc57a72d5957a55ec8979eed83c79eac4a4796de2c7790c87ae78684b4e7845acd6781bbe88781b5a2d7761408c775fe21d7703944876ce8273768084537656ba3b7610422375ae762f75a33844
  | 8, 7 => 0x9d74f3089d5b548d9c702a6a9bdba5659b35b8879b2729919af4a6149ac5a49b9a74c3bf9a24df759a1ae87b99601a5b99563c299953801d98a02c33980b9786973ed5bb973ed327971b78fa95f617029575775e9535e3b294c203989422854893ef512a93b4f3169247594f92271bc392251e76916cbbed913ca0a8913b183990f3b9b090e1f93d90ca03d590bff9e990bb5efa902524eb9016997d8fd5b8278f7e85b78f50254b8f2bc7448ebfc4d98e51afca8dc667328d0962348cf5db518ca08ee28c11d1b58bfe1f158bd5dd3d8b313f378b0f80e88addefd28abc432d8a80765f8a59084f8a4c21108a31c075896c6154891d8b73890a1709890870db
  | 8, 8 => 0xb270e6dfb21132e4b1c7f7b8b1b9b89cb1835a13b12b8a76b0ba412eb0a24d24afe6373aafb0dd90ae0840e0adeac070adb40031ada8e087acd12ef0ac65906aaba938e9aba72f48ab8d39dcab8343f3aa913bfaaa8f5ebaa9167427a8b166afa86d7689a7da70eca7a52599a787170ba7451c10a7325707a729c84aa6c36e48a69ea38aa676e48fa641cd3da6132c8fa595d4a4a570bcdca53e5d47a51d260fa5131d6fa503ab16a4c972f6a2dc573ea2bcd0bba2856c09a23a47c4a22ad984a1798e48a1227608a0580e3aa02f27bea01ea3699fdffdca9fc463059f7083209f665d639ed6f20d9e7fde839e6b37349e57715f9e5286c59dbed3489d7dd3be
  | 8, 9 => 0xc2938dd3c2797b39c25b793ec24ca125c24a4dcbc2054b3fc1c7c6d9c1905420c15b53dbc13ca045c1162fb5c0b1d38bc01f313fbffa6377bf45b7d7bf043721bef6fdbcbe91cc00be9151c1be447e4cbe3cff8dbd919daabd29a123bceb6dddbcd86f7ebccc0212bca76cc7bc96a868bc61b383bc493651bbec2fc5bb73ec4ebb4b2d4bbb314856bb004d94baf6b536bad4500ebac7e909ba84f501ba7e2584ba6412eaba193071b917cd8fb91526ddb8a6039ab873dd03b7f3667ab77b7096b74b13ccb7304f88b6e81122b6b87180b6ad522db5f3d32ab5c96880b574d8fab54ee1f2b428e0a8b3a73663b36f1e86b359fd8cb3491b5db3294770b2eae545
  | 8, 10 => 0xd92f797bd909a4cbd8bf007fd8a058a1d8233b4ed7575791d7202886d702bf77d6901927d64c5e49d5785759d513864bd4f48d21d4e71ac7d4289873d4029aa7d3261dd9d303e22ad2ffd68cd2ef3c3dd2e7ae7fd220727dd2093797d170931fd134612bd0a58c92d0a04b2ccfe6e6c3cfe6bf07cf7e006ace88a557cdfdc547cd8669b3cd75390eccaea0ebcca371dacba16045cb56f0a8cb29cfb9cb22ca65cb0bf4d2caea6e3dcaada87dcaa8a944ca5fb61aca4e20e1ca247a61ca0f6bfbc95ae30ec93813c2c8056c20c7d6cdfec7bf2e41c78ef939c74fc98cc749d4ecc5d12534c5abd254c57678aac4c3a943c4724e40c3c94e1ec397ce49c30c1d85
  | 8, 11 => 0xee43f5cfedc89cd9ed87fde6ed235708ec4d3744ec49cb77ec02065ceb6e52dfea5ac554e9ece1f0e9c11186e98d012ee956365ee955a311e90c618ae8975068e7b46f4be7a23e5ee7489cb8e715d5c7e6c9add1e6b6c017e646e807e60659a2e5b3348ae56d3d5be567925ae548998ee5439b84e4fa4eb6e4ee52bee48b24f7e3db6be9e25122e0e24d3f82e2079320e1b418c1e144e1cae0d994a5e079795be02ff8c6dff6d8e6dfdc66f4dfdbee33df7e4a35df632782df3590d5df333469deea97d0ded08536de635fcdde2301cdde1a2cf5dd836026dcdb46dbdc63cb42dbfc84aadb9cc1d4db8792ffdb6181a4db194a79da67937eda3bba91d96314cb
  | 8, 12 => 0xffdd1f43ffdc5800ff27f417ff1600c5fea82cddfe9888c1fe1aa226fe120a71fe02d276fd7c02acfd22c8dffbdf11d5fbb7c077fba678c4fb8c9ad2faea3f8cfa551912f921b10ff83aaf27f8213c27f7e43a7df7cd2e3af7c4f1aef7705476f6ba45b7f65a6128f65271f2f6028035f5fca222f5d284e5f589f083f4eb2b32f4a87c20f43ab31cf412b20ef2d80fa1f2cdd8a2f2806609f2301733f16dda4df1585dc2f0fd7c3cf0fa02bdf0f52b22f0cb414af0c136c1f02010b5efced22eef83ac5cef56e089eeed5df8ee9ef714ee5c5056
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6dac79d07d54d50f2d292fa8ecd3d5fe9cbc2a3a1c45d8fa7c2f82f95b777c4cfac905a35aa83b7faa11191f4904481bd8e70a8f47be7163e6aa615616992b6f75e7a48b85c4f4d0e5c19f3644d8b8bdc475dbbe83dd5d1c13d421e4436c21e2331caa44b30be63352eaf12402a92cbe4227957f719d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00a000ff00a000ff00a000ff00a000f0f00000f0f00000f0f00000f0f00000f0f0e0c0a000a000f0f0e0c0a000a000f0f0a000f0f0a000f0f0a000f0f0a000ffffcccc00000000ffffcccc00000000ff000000ff000000ff000000ff000000f000a000f000a000f000a000f000a000ffffffffffffffff0000000000000000
  | 0, 1 => 0xff00ff00ff00ff00ff00ff00ff00ff000f0f1f1f5f5f5f5f0f0f1f1f5f5f5f5fffff0000ffff0000ffff0000ffff0000ffffffff00000000ff00aa0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccff00aa00ff00aa000000000000000000f000e000a000a000f000e000a000a000
  | 0, 2 => 0xa000a000a000a000a000a000a000a000ff00ff00ff00ff000000000000000000aa00aa00aa00aa00aa00aa00aa00aa00ff00ff00ff00ff00ff00cc0000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffcccc000000000000000000000000f000f000f000f000f000f000f000f000aaaaaaaaaaaaaaaa0000000000000000
  | 0, 3 => 0x3333ffffffff00003333ffffffffff00aa00ff00aa00ff00aa00ff00aa000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f000f0f0f000f0f0f000f0f0f000ff00f000ff00f000f000f000f000f000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0ffffffff00000000f000f00000000000
  | 0, 4 => 0xffffffffffffffffaa00aa00aa00aa000000000000000000ffff0000ff000000ffff0000ff000000ff00aa00ff00aa00ff000000ff000000a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f00000ffff0000ffff0000ffff0000fffff0f0e0e0a0a0a0a0f0f0e0e0a0a0a0a000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 5 => 0xffffeeeeaaaaaaaaffffeeeeaaaaaaaaff00ff00ff00ff00f000f00000000000ffffffff00000000000000000000000055555555555555555555555555555555ff00f000ff00f000ff00f000ff00f000ffffffff00000000ffffffff00000000ff00ff00ff00ff00f000f000f000f000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 0, 6 => 0xffffffff00000000ff00ff0000000000ffffececa0a0a0a0ffffececa0a0a0a0f0f0c0c000000000f0f0c0c000000000ffff0000ffff0000f0f00000f0f00000f0a0e0a0a0a0a0a0f0a0e0a0a0a0a0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffffccff00ff000000000000000000f0f0e0e0a0a0a0a0f0f0c0c000000000
  | 0, 7 => 0xfff00000fff00000fff00000fff00000ff00aa0000000000ff00aa0000000000ffffffffff00aa000000000000000000ff00ff00ff00ff00ff00ff0000000000ffffccccffffccccffffccccffffccccf0f0f0c0f000f000f0f0f0c0f000f00000ff55ff00ff55ff00ff55ff00ff55ffffffffffff00ff000000000000000000
  | 0, 8 => 0xffffaaaaffffaaaaffffaaaaffffaaaa0fff0fff0fff0fff0fff0fff0fff0fffffffffff00000000f0f0f0f000000000ff00ee00aa00aa00ff00ee00aa00aa00f0f0a0a0f0f0a0a0f0f00000f0f00000ffffccccffffcccc0000000000000000ff00ff0000000000ff00ff000000000000ffffff00ffffff00ffffff00ffffff
  | 0, 9 => 0xff00cc0000000000ff00cc0000000000ffffcccc00000000f0f0c0c000000000aaaaaa88aa00aa00aaaaaa88aa00aa000f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fffffeeccaa00aa00ffffeeccaa00aa00ffffcccc00000000ff00cc0000000000ffffaa00ffffaa00ffffaa00ffffaa00ff00a000ff00a000f000a000f000a000
  | 0, 10 => 0xffff000000000000ffff000000000000ffffffffffff0000000000000000000000000000ffffffff00000000ffffffffffff0000ffff0000ffff000000000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffffcccc00000000fcfccccc00000000ff00aa00ff00aa00ff00aa0000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 0, 11 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000f0fff0fff0fff0fff0fff0fff0fff0ffffffcccc00000000ffffffff00000000ffffffffffffffffff00ff00ff00ff00f000f000ff00ff00f000f000ff00ff00ffff0000ff000000ff000000ff000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0fffffcfcfffffcfc0000000000000000
  | 0, 12 => 0xccccccccccccccccfffffffffffffffff0f0f0f0f0f0f0f0f0f0c0c000000000ffffaaaa00000000ffffaaaa00000000ffffffffffffaaaa00000000000000005f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0fffff0000ffff0000ff000000ff000000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ff00aa00ff00aa00ff00ff00ff00ff00
  | 0, 13 => 0xffff00ffffff00ffffff00ffffff00fff0f0f0f0f0f0f0f0f0f0f0f000000000ffffffffffff0000ffffffffffff0000ff00af00ff00af00ff00af00ff00af00f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0aaaaaaaaaa00aa00aaaaaaaaaa00aa00f0f0f0f0f0f0f0f00000000000000000ff00ff00ff00ff00f000a000f000a000
  | 0, 14 => 0xa0a0a0a0a0a0a0a000000000000000000000ff000000ff000000ff000000ff0000005555000055550000555500005555f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffffffff00aa00ffffffffff00aa000ff00ff00ff00ff00ff00ff00ff00ff0f0f0a0a0f0f0a0a0f0f0a0a000000000f0f0a0a0a0a0a0a0f0f0000000000000
  | 0, 15 => 0xaaffaaffaaffaaffaaffaaffaaffaaffff00ff00ff00ff00ff00aa00ff00aa00ff00ff0000ff00ffff00ff0000ff00ffff00ff55ff00ff55ff00ff55ff00ff55f000f000ff00f000f000f000ff00f000ffffffffff00ff00ffffffffff00ff00f0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0
  | 1, 0 => 0xffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000ff00ff00ff00ff00ff00cc00ff00cc00f000f00000000000f000f00000000000f0f0a0a0f0f0a0a0f0f0a0a0a0a0a0a000ff00ff00ff00ff0fff0fff0fff0fff55005500550055005500550055005500ffffa000ffffa000ffffa000ffffa000
  | 1, 1 => 0xfafaeaeaaaaaaaaafafaeaeaaaaaaaaa5050505050505050505050505050505000000000ffffffffffffffffffffffffffffff00ffffff00ffffff00ffffff0000ff00aa00ff00aa00ff00aa00ff00aafcccecccfcccecccfcccecccfccceccca0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f0fcfcccccfcfcccccfcfcccccfcfccccc
  | 1, 2 => 0xffffa000ffffa000ffff0000ffff0000ffffffff00000000ffffaaaa00000000f0f0a0a0f0f0a0a0f0a0a0a0f0a0a0a0ffffaaaaffffaaaaffff0000ffff0000f0f0f0f0f000a000f0f0f0f0f000a000f0f0000000000000f0f00000000000000fff5fff0fff5fff0fff5fff0fff5ffffffffffffffffffff0f0f0f0f0f0f0f0
  | 1, 3 => 0xffffa0a0ffffa0a0000000000000000000003333000033330000333300003333fffffffffffffffff0f00000f0f00000ffffffffffffffffff00aa00ff00aa00fffff0f0fffff0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff000000ff000000f000a000a000a000f000a000a000a000ffffccccffffccccff00cc00ff00cc00
  | 1, 4 => 0xffffcccc00000000ffff000000000000ffff0000ffff0000f0f0000000000000aaaaa8a8a0a0a0a0aaaaa8a8a0a0a0a0ffff0000ff000000ffff000000000000a000a000a000a000f000f000f000f000ffffa0a0ffffa0a0a0a0a0a0a0a0a0a0ffffffffffff0000ffff0000ffff0000ff00aa00ff00aa00ff00aa00aa00aa00
  | 1, 5 => 0xa000a000a000a000f0f0f0f0f0f0f0f0ffff0000ffff00000000ffff0000fffff000a000f000a000f0000000f0000000f0ffa0aaf0ffa0aaf0ffa0aaf0ffa0aa0f005f000f005f000f005f000f005f00fff0aaa0fff0aaa0fff0aaa0fff0aaa0a0a0a0a0a0a0a0a0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0
  | 1, 6 => 0xf0f0f0f0f000f000f0f0f0f0f000f000afafafafafafafafafafafafafafafaffffffffffffffffff000f000f000f0000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffffccccffffccccf0f0c0c0f0f0c0c0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffffff00000000f0f0a0a000000000aaaaaaaaaa00aa000000000000000000
  | 1, 7 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffaaaaffaaaaaaffffaaaaffaaaaaaffffffccff00ff00ffffffccff00ff00aaaaaaaaaaaaaaaaaaaa8888aaaa8888fffffffffff0fff00000000000000000ffffffffff00ff00ffffffff00000000ffccccccffccccccffccccccffcccccca0a0a0a0a0a0a0a0f0f0a0a0f0f0a0a0
  | 1, 8 => 0xff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0f0f0f0f0f000f000f000f000f0ffa0fff0ffa0fff0ffa0fff0ffa0fff0f0f0f0f0f0f0f0f0f00000f0f00000ffaaeeaaaaaaaaaaffaaeeaaaaaaaaaa0f0fffff0f0fffff0f0fffff0f0fffffffffccccffffccccfcfcccccfcfccccc
  | 1, 9 => 0xffffccccffffccccccccccccccccccccaaaaaaaaaaaaaaaaffffffffffffffffa0a0a0a0a0a0a0a0f0f0f0f0a0a0a0a0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000f0f0a0a0f0f0a0a0f000a000f000a000fff0ffa0fff0ffa0fff0ffa0fff0ffa0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 1, 10 => 0xfff0faf0fff0faf0fff0faf0fff0faf0ffff0000ffff0000f0000000f000000000ff55ff00ff55ff00ffffff00ffffffffffaa00ffffaa00aa00aa00aa00aa00ff00ff00ff00ff00f0000000f0000000ffffccccccccccccffffccccccccccccffffffff00000000ffff000000000000ffffaaaaffffaaaa0000000000000000
  | 1, 11 => 0xffffffff0f0f0f0fffffffffff00aa00ff00aa00fa00aa00fa00aa00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0f0a0f0a0f0a0f0a0f0fff5fff0fff5fff0fff5fff0fff5ff00000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fffffa000ffffa0000000000000000000
  | 1, 12 => 0xaa00a000aa00a000a000a000a000a000fffff0f0fffff0f0fffff0f0fffff0f0ffffffffff000000ffffffff0000000055555555555555550000000000000000ccccccccffffffffccccccccfffffffffffffffff0f0a0a0fffffffff0f0a0a0f0f0a0a000000000f0f0a0a000000000f0f0a0a0f0a0a0a0f0f0a0a0f0a0a0a0
  | 1, 13 => 0xffffffff00ff00ffffffffffaf00af00af00af00af00af00af00af000f5f5f5f0f5f5f5f0f5f5f5f0f5f5f5fffffffff00000000ff00000000000000fafaaaaafafaaaaafafaaaaafafaaaaaf0000000f0000000f0000000f0000000f000f000f000f000f000f000000000000000ffffffff00000000ffffffff0000
  | 1, 14 => 0xffffffffffffffffffffcccc00000000f0a0a0a0a0a0a0a0f0a0a0a0a0a0a0a00f000f000f000f000f000f000f000f000f0f5f5f5f5f5f5f0f0f5f5f5f5f5f5fffffffffff000000ffffffffff000000ff00ff00ff00aa00ff00ff00ff00aa00ff00cc00ff00cc00ff00cc00ff00cc00ffffffccffffffcc0000000000000000
  | 1, 15 => 0xfffff000fffff000f000f000f000f000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffccccff00cc00ffffccccff00cc000f0f5fff0f0f5fff0f0f5fff0f0f5fffffffffffffffffffffffffff00000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaa88aaaaaa88aaaaaa88aaaaaa88ffff0000ffff0000aaaa0000aaaa0000
  | 2, 0 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffffaa00ffffaa000000000000000000ffaa0000ffaa0000ffaa0000ffaa0000ffff0000aaaa0000ffff0000aaaa0000ff00aa00ff00aa00aa00aa00aa00aa00aaaaaaaaaaaaaaaaaaaa888800000000aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0
  | 2, 1 => 0xffffeeeeaaaaaaaaaaaaaaaaaaaaaaaa00005f5f00005f5f00005f5f00005f5f00ff00ff00ff00ff00ff00ffffffffffffffeeeeffffeeee0000000000000000aa00aa00aa00aa00aa00aa0000000000ffffcccc00000000ffcccccc000000000000aaaa0000aaaa0000aaaa0000aaaaf0f0a0a0f000a000f0f0a0a0f000a000
  | 2, 2 => 0xffffffff00000000f0f0000000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffeeeeaaaaaaaaffffcccc00000000ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a000ff5fff00ff5fff00ff5fff00ff5ffffffffcfcf0f0f0f0fffffcfcf0f0f0f00000000000ff00fffffffffffffffffff0f0f0f0f0f0f0f0f000a000f000a000
  | 2, 3 => 0xffffccccffccccccffffccccffccccccff00aa00ff00aa00f000a000f000a000ff00ff00ff00ff0000ff00ff00ff00fffffff0f0fffff0f00000000000000000ff00ee00ff00ee00ff00ee00ff00ee000f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f000ff00ffffffffff00ff00ffffffffffff00ff00ff00ff00ff00000000000000
  | 2, 4 => 0xffff0000ffff0000ffff0000ffff00fffffffffffffffff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a000000000000000000000ffff00ffffff0000ffff00ffffff0f000a000f000a000f000a000f000a00ffffeeeeaaaaaaaa00000000000000000000ffff0000ffff0f0fffff0f0fffffaaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 2, 5 => 0xffffaaaaff00aa00ffffaaaaff00aa00aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffffffffffffffffff0f0f0f000000000ff00fc00ff00fc00ff00fc00ff00fc00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c000001111555555550000111155555555
  | 2, 6 => 0x55ff000055ff000055ff000055ffffffffff0000000000000000ffffffffffccecccffccecccffccecccffccecccffffa0a0ffffa0a0f0f0a0a0f0f0a0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a000002222aaaaaaaa00002222aaaaaaaaffffffccff00ff00ff00ff00ff00ff000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
  | 2, 7 => 0xffffaa00aa00aa00ffffaa00aa00aa00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ff00fa00ff00fa00ff00fa00ff00fa0000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ff0f0ff0f00f0ff0f00f0ff0f00f0ff0f000ff0fff00ff0fff0fff0fff0fff0fffffffaaaaffffaaaaffffaaaa00000000
  | 2, 8 => 0xffff0000ffffffff0000ffff000000ff00ff00ff00fffffffffffffffffff0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0fff0fff0fff0fff0fff0fff0fff0fff0f0f0a000a000a000f0f0a000a000a000fffffcfcf0f0f0f0f0f0f0f0f0f0f0f0f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffff0000fff00000ffff0000fff00000
  | 2, 9 => 0x5500550055005500000000000000000000ff000000ff000000ff000000ff00000000333300003333ffffffffffffffffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff0f0f5f5f0f0f5f5f0f0fffff0f0fffffffffa0a0ffffa0a0ffff0000ffff0000f0a0a0a0f0a0a0a0f0000000f0000000fcfcecccfcfcecccfcfcecccfcfceccc
  | 2, 10 => 0xaa00aa00aa00aa00ffffffffffffffffa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffffffff00000000ffffffff0000ffff0000f0f00000f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaa000a000a000a000ffffaaaaaaaaaaaaffffaaaaaaaaaaaafffffffff000f000fffffffff000f000afaaafaaafaaafaaafaaafaaafaaafaa
  | 2, 11 => 0xccccccccccccccccccccccccfffffffffcfcccccfcfccccc0000000000000000ccccccccccccccccffffffffccccccccf0f0f0f0f0f0f000f0f0f0f0f0f0f000fafafafafafafafafafafafafafafafafcfcccccfcfcccccccccccccccccccccaaaaaaaaafafafafaaaaaaaaafafafafffffffccffffffccffffffccffffffcc
  | 2, 12 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffffffffffff00ff00ff00ff00ff00ff00ffffffaaffffffaaffffffaaffffffaa55505550555055505550555055505550ccccccccffffccccccccccccffffccccffffffffffffffffffffaaaaffffaaaaffffffffffffaaaaffffffffffffaaaa
  | 2, 13 => 0xafafafafafafafaf0000000000000000f0f0f000f000f000f0f0f000f000f000aa00aa00aa00aa00a000a000a000a000ff0fff0fff00ff00ff0fff0fff00ff00ffffafafffffafafffffafafffffafafafffafffafffafffafffafffafffafffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaa000a000aaaaaaaaa000a000
  | 2, 14 => 0xffaaffaaffaaffaaffaaffaaffaaffaa00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000fafaaaaafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaa000000000000000050505050505050500000000000000000ffff5050ffff5050ffff5050ffff505000f000f000f000f000f000f000f000f0
  | 2, 15 => 0xff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f00000000000000000ffffccccffffcccceeeecccceeeeccccfa00aa00fa00aa00fa00aa00fa00aa00ffffccccffffccccffffccccccccccccf0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0f
  | 3, 0 => 0xffffffffaaaaaaaaffffffffaaaaaaaaaa00a000aa00a000aa00a000aa00a000ffffaaaaffffaaaaffaaaaaaffaaaaaaffff0000ffff00ffffff0000ffff00ffffffffff00000000ffffcccc00000000ffffaaaaffffaaaafafaaaaafafaaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0aaffaaffaaffaaffaaaaaaaaaaaaaaaa
  | 3, 1 => 0xf0f00000f0f00000f0f00000f0f0ffffaaaaaaaaaaaa0000000000000000ff00ffffff00ffffff00ffffff00ffffffffffff00000000ffffff0000000000ffffccccfcfcccccffffccccfcfcccccffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff5500ffff5500ffff5500ffff5500aaffaaffaaffaaff00ff00ff00ff00ff
  | 3, 2 => 0xf000f0f0f000f0f0f000f0f0f000f0f0ffff0000ffff0000ff00000000000000f0f0f0f0f0f0f0f0ffffffffffffffffaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0af0f0fffff0f0fffff0f0fffff0f0ffff
  | 3, 3 => 0xffff0000ffff0000fff00000fff00000ccccccccddddddddccccccccddddddddffffffffffffffffff000000ff000000aa00aa00aa00aa00aaaaaaaaaaaaaaaa0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fffffa0a0a0a0a0a0ffffa0a0a0a0a0a0ffffccccffffccccaaaa8888aaaa88880000ffff0000ff000000ffff0000ff00
  | 3, 4 => 0xccccccccffccffccccccccccffccffccf0f0f0f0f0f0f0f0f000f0000000000055555555505050505555555550505050fcccccccfcccccccfcccccccfcccccccf0fff0fff0fff0fff0f0f0f0f0f0f0f0aaaaa000aaaaa000aaaaa000aaaaa0000f0f0f0f0f0f0f0f0f0f00000f0f0000a0a0a0a0a0a0a0a0a000a000a000a000
  | 3, 5 => 0xfffffafafffffafafffffafafffffafa00000000ffffffff0000ffffffffffff0000000000ff00ff0000000000ff00ffaaffaaaaaaffaaaaaaffaaaaaaffaaaafafaaaaafafaaaaaf0f00000f0f00000ccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ffcccccccc00000000ffffffff00000000
  | 3, 6 => 0xaaaaaaaaaaaaaaaa0000aaaa0000aaaaa0a0a0a0a0a0a0a0a0a00000a0a0000000333333003333330033333300333333fffff0f0fffff0f0ffff0000ffff000055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500faaaaaaafaaaaaaafaaaaaaafaaaaaaa
  | 3, 7 => 0xffffffff00000000ffff000000ff00f000ff00f000ff00f000ff00f000005555000055555555555555555555faf0aa00faf0aa00faf0aa00faf0aa00ccccccccccccccccccccffffccccffffffffffff00ff00ffffffffff00ff00ffccccccccccccccccfcfcfcfcfcfcfcfcffffcccc00000000cccccccc00000000
  | 3, 8 => 0xf0f0f0f0f000f000f0f0f0f000000000ccccccccccccccccffccffccffccffccaaaaaaaaaaaaaaaaaaffaaffaaffaafffff0fff0fff0fff00000000000000000ffffffff00003333ffffffff00003333ffffaaaaffffaaaaffffffffffffffffffffccccaaaa8888ffffccccaaaa8888ffff0000ffaa0000ffff0000ffaa0000
  | 3, 9 => 0xaaffaaffaaffaaff0000000000000000ffff0000ffff0000ffff0000aaaa0000a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0aaffaaffaaffaafffffffffffffffffff0f0f0f0f0f00000f0f0f0f0f0f00000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000fffffffff0f0f0f00000000000000000
  | 3, 10 => 0xaaaaaaaaaaaaaaaaffaaffaaffaaffaaf0f0f0f00000f0f0f0f0f0f00000f0f0ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccfffafa0000fafa0000fafa0000fafa0000a0a0a000a0a0a000a0a0a000a0a0a000ffffffffffaaffaa0000000000000000
  | 3, 11 => 0xf5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fffcccccfffcccccfffcccccfffccccca0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa00555555005555550055555500555555ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000f0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0
  | 3, 12 => 0xaaaaaaaaaaaaaaaaffffaaaaffffaaaacfcfcccccfcfcccccfcfcccccfcfccccccccccccffffffffffffffffffffffffffffff00ff00ff00ffffff00ff00ff00ff00ff00ff000000ff00ff00ff000000ff00ff00ff00ff00ffffffffffffffffafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaf
  | 3, 13 => 0xaa00aa00aa00aa00ff00ff00ff00ff00a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaffffccccffffccccffffcccc00000000ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0ccccccccffffffff0000000000000000fff0fff0ff00ff00fff0fff0ff00ff00a0a0a0a0a000a000a0a0a0a0a000a000f000f000f000f0000000000000000000
  | 3, 14 => 0xaaaaaaaa0000aaaaaaaaaaaa0000aaaaf0f0f0f0f0f0f0f0f0f0f000f0f0f000afafafafaaaaaaaaafafafafaaaaaaaaffffcccccccccccc0000000000000000f000f000f0f0f0f0f000f000f0f0f0f0ffeeccccffeeccccffeeccccffeeccccfffff000fffff000fffff000fffff00000003333000033330000000000000000
  | 3, 15 => 0xffffffffaaaaaaaaaaaaaaaa00aa00aa00aa00aaf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccff0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af000f000f000f000f0000000f000000000000000ff00ff0000000000ff00ff00
  | 4, 0 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00fffffffff0f0f0f0ffffffff000000000f0f0f0f0f0f0f0f0f000f000f000f00fffffcfcfffffcfcfffffcfcfffffcfc0000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 4, 1 => 0xaa00aa00aa00aa00aa000000aa0000000f0f0fff0f0f0fff0f0f0fff0f0f0fffa000a000a000a0000000000000000000f0f0f000f0f0f000f000f000f000f00000000f0f00000f0f00000f0f00000f0fffffaaaaaaaaaaaaffff000000000000f0f0f000f0f0f000f0f00000f0f00000ffffccccffffccccffffffffffffffff
  | 4, 2 => 0xff00f000ff00f000ff000000ff00000000005500000055000000550000005500f0f0f0f0f0fff0fff0f0f0f0f0fff0ff00003333333333330000333333333333ffffffcc00000000ffffffcc00000000ffffffffffffffff0000000000ff00fff0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0af0faf0faf0faf0faf0faf0faf0faf0f
  | 4, 3 => 0xf000f000a000a000f000f000a000a000f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0fffffffff0f0f0f0fffffffff0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffffffffffffffff00ff0000000000ffffaaaaffffaaaaffffaaaaaaaaaaaaafafafafafafafafffffffffffffffff00003333000033333333333333333333
  | 4, 4 => 0xffff0000ffff0000ffffaaaafafaaaaaffffaaaafafaaaaaffffffffffffffffffffccccffffccccffffccccffffffffffffccccffffffffff00aa00aa00aa00ff00aa00aa00aa00ccccccccfcfcfcfcccccccccfcfcfcfc0000555500005555ffffffffffffffffffcccccc00000000ffcccccc00000000
  | 4, 5 => 0xfcfcccccccccccccfcfcccccccccccccaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf0f0f0fff0f0f0fff0f0f0fff0f0f0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0ffffaaffffffaaffffffaaffffffaaffffff0000ffff0000ffffffffffffffff
  | 4, 6 => 0xffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0fffff0f0f0f0f0f0fffff0f0ccffccccccffccccccffccccccffccccffff5555ffff5555ffff0000ffff0000fffaaaaafffaaaaafffaaaaafffaaaaaffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ff
  | 4, 7 => 0xfff0ff00fff0ff00fff0ff00fff0ff000f0f0f0f0f0f0f0f0f0f0f0fffffffffffffccccffffccccffccccccffccccccffff0000ffff0000ffff0000ffffffff00005555000055550000000000000000000000000f0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa0f0f0f0fffffffff0f0f0f0fffffffff
  | 4, 8 => 0xafafafafafafafaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff000050500000505000005050000050500f0f0f0f0f0f0f0f0fff0fff0fff0fff00000f0f00000f0f0f0f0f0f0f0f0f0fffffaaaaffffaaaaff00aa00ff00aa00f000f000f000f000f0f0f0f0f0f0f0f00000ffff0000ffff0000ffffffffffff
  | 4, 9 => 0xffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000ffffffff00000000fffff0f00000000000000000ffffffff00000000f0f0f0f0fffffcfc00000000fffffcfc00000000aaaaaaaaffffaaaaaaaaaaaaffffaaaaffffffffffffccccffffffffffffcccc00000000ffffffff00000000ff00ff00
  | 4, 10 => 0xffffffffffffffff00000000ffffffff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0ffffcccceeeeccccffffcccceeeeccccaafaaafaaafaaafaaafaaafaaafaaafacccccccccfcfcfcfcccccccccfcfcfcfffffff00ffffff00ff00ff00ff00ff000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a
  | 4, 11 => 0xffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000000000ffffcccc00000000ffffccccccccccccccccccccddddddddddddddddfff0f0f0fff0f0f0f0f0f0f0f0f0f0f0fefeccccfefeccccfefeccccfefecccc55555555555555555050505050505050000000ff000000ff000000ff000000ff
  | 4, 12 => 0xa0a0a0a0a0a0a0a0a0a0a0a0000000000000000000000000ff00ff00ff00ff00ccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f00003033333030333330303333303033333cccccccccccccccccfcfcfcfcfcfcfcf
  | 4, 13 => 0xf000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00ffffffffffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000ffaaaaaaffaaaaaaff000000ff00000050005000500050005000500050005000ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffff00ffffff000000000000000000
  | 4, 14 => 0xf0f0f0f000000000f0f0f0f0000000005055555050555550505555505055555ffffffff00000000fff0fff000000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccccccccccccccffcccccccccccccc00005555555555550000555555555555fafaaaaaaaaaaaaafafaaaaaaaaaaaaaf0f0f0f0f000f000f000f000f000f000
  | 4, 15 => 0xffffffff00000000ffffffff0f0f0f0fffccccccffcccccc0000000000000000ff0fff0fff0fff0fff0fff0fff0fff0ff0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000ffccccccffccccccccccccccccccccccffffffff0f0f0f0fffffffff0f0f0f0f
  | 5, 0 => 0xffffffffffffff000000000000000000ffffccccf0f0c0c0ffffccccf0f0c0c00000ffff0000ffffffffffffffffffffffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccfffffcfccccc00000000fcfccccc00000000ff000000ff0000000000000000000000
  | 5, 1 => 0x55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffffaa00aaaaaa00aaaaaa00aaaaaa00aaaaff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00ff00ff00aa00aa00ffffff00ffffff00ffff0000ffff0000ffffffffffffffff0f0f0f0f0f0f0f0f00005555000055550000ffff0000ffff
  | 5, 2 => 0xfff0fff0fff0fff0ff00ff00ff00ff000f0f0f0f0fff0fff0f0f0f0f0fff0fff0000ffff0000ffff00ffffff00ffffff00000000f0f0f0f000000000f0f0f0f0ffffffffffff0000ffffffff00000000f0f0f0f0f0f0f0f0f0f0000000000000aaaaaaaaaaaaaaaaaaaaaaaaffffffffff00ff00ff00ff00aa00aa00aa00aa00
  | 5, 3 => 0x3333000000000000333300000000f0f0f0f0f0f0f0f0f0000000f00000000f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f0000ffffffffffff0000ffffffffffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaffffffffffff0fff0fffffffffff0fff0ff00ff00ff00ff00fa00fa00fa00fa00
  | 5, 4 => 0xff00ff0000000000ff00ff00000000aa00aa00aaaaaaaaaa00aa00aaaaaaaaffff0000ffff0000fafa0000fafa00000000000000000000ffffffffff00ff000000ffff0000ffff0000ffff00000000fff0f0f0fff0f0f0fff0f0f0fff0f0f000ff00ff00ff00ff00ff00ff00000000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a
  | 5, 5 => 0xf0f0f0f0f0f0f0f0000000000000000ff00ff00ffffffffff00ff00ffffffffffffccccccccccccccccccccccccccccf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ffffff00ff00ff00ff00ff00ff00ff00ffaaaaaaffaaaaaa0000000000000000ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaa
  | 5, 6 => 0xffffffff00000000000000000000ffff000000000000fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a055555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f555555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 5, 7 => 0xaaaaffffaaaaffffaaaaffffaaaafffffafafafaaaaaaaaafafafafaaaaaaaaaffffeeeeffffeeeeffffeeeeffffeeee00ff00ff00ff00ff00f000f000f000f0ffffeeee00000000ffffeeee00000000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff
  | 5, 8 => 0xffffff00ffff0000ffffff00ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f0aaaaaaaaffffffffaaaaaaaafffffffffaaafaaafaaafaaafaaafaaafaaafaaaffaaffaaffaaffaa00000000000000000000000055555555000000005555555500000000000000005555555555555555ffffffffaaaaaaaa0000000000000000
  | 5, 9 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaafffff0f0ffff0000fffff0f0ffff0000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0005050505050505050505050505050505ff00000000000000ff00000000000000fffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 5, 10 => 0xffffffffffffffffffffffffaaaaaaaa00550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa00fff0fff000000000fff0fff000000000fafafafa00000000fafafafa00000000
  | 5, 11 => 0xffff0000000000000000000000000000fafafafafafafafaaaaaaaaaaaaaaaaafffffff0fffffff0fffffff0fffffff0fa00fa00fa00fa00fa00fa00fa00fa00fffffffff0f00000fffffffff0f00000ffffffffffffff00ffffffffffffff00fafafafafafafafa0000000000000000fffff0f000000000fffff0f000000000
  | 5, 12 => 0xffff0000f0f00000ffff0000f0f00000ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000f0f0f0f0000000000000000000000000fffffffffffffffffffff0f0fffff0f0ff00ff00f000f000ff00ff00f000f000
  | 5, 13 => 0xfffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000f0f00000f0f000000000000000000000fffafffafffafffafffafffafffafffafffff0f0f0f0f0f0fffff0f0f0f0f0f0ff00ff00000000000000000000000000ffffffff00000000aaaaaaaa00000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 5, 14 => 0xffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0202000400c0701800400c0201400400c0201000400c02004004
  | 5, 0, 0 => 0xc0d03c050014030342108000500c0d03c0400140d03c1a07c00500c0d0781d0014030081c04c00500c0d06c1300140303c0206800500c0f008190014030340f0040050341802817059403008110540050341402c130494030081100010500c0d03c0e00140d0300b028095
  | 5, 0, 1 => 0x342e028280b54030340702c00500c020442c0014030ac0604c00500c0d03c1a0014030780202c00500c0d03c1900142a0940102800509c030080b055403034290a000509c030340f0854030080b00026500c25044130014030342402c00500c0d03c230014030780b088005
  | 5, 0, 2 => 0xc0d0780b00142a0ec0200400509c030081104d4030083a04c00500c0d02c390014030341104c385034370680a05940303c340a00050d80d03c3500142a01c3402800500c0d03c330014030c80f01800500c0202c130c54030340f0c00050341e02c1f00142f00c02044005
  | 5, 0, 3 => 0xc0d068200014031100202c00509c030340f08d40d0600a0a01650a80d03c4310940d1041a0283850a83b0080400140302c1510000500c020541d0014030fc1104c00500c020442800140303c210880050343e02c0a0f54030340f0200050343c0680a0b542a03401028385
  | 5, 0, 4 => 0xc490080b00142a008111081050a8341200a00140311c0204400500c0d044130c540202c1507c00500c1104c4000142a034010283d500c0204c4600142700c0d03c1a50340f0841f00142a0ec0701800500c0d078010014030341e044005034071140a00140303c02084005
  | 5, 0, 5 => 0xc0f0682200142a0342402c42500c50008110014030081105c0050344f02c130c54020441307c0050340f1382800142700c0d0780b500c0202c4d0014030341e06800500c0d03c4c0014030340f10c00500c0d03c2100144b00c0202c0050344a02c1305942a03448028005
  | 5, 0, 6 => 0x30080b14c00503c520d02800140d1440b0282d5
  | 6, 0, 0 => 0x2a03c0b088420418000343702c0a0b01660002700c0d03c0b05580000c0d03c1a04c0060002a0340f164131618000a83b0340f1300060000f0d00a0a0550018000a83b0340f10c0060002a0341e02c001098000343c0440a04c2d60005703c0b028560418000ec0204413154006000540f00b028130b580009c030340f02c1060002a09411028130018000a80d00801028006
  | 6, 0, 1 => 0x2a03c620680a00180000c0d03c6104c006000270a80d1800b0298000a82503c1a0280060002a0ec0d0781a00180000c0d03c0b17c006000030345e04c2000180000c0d03c110b0006000271740d03c0b04d8000a80d1701a0281660002a0d029028280018000345b028281540060002a1680b0281500180000c0d03c1e02c0060000d02c0a0e4550018000341102813154386
  | 6, 0, 2 => 0x2a0340f1ac0a00180009c2a03c230282260002a0340f0640a00180009c2a0ec0d0780b60002a034110286a0e1800034450a40a04c6960002a0341a1a00a00180019c270a80d03c1a60002f00c0d03c1100180000c0d03c6604c006000650340f02c0a19180009c2a0340f028636000270a80d03c0a1318000a80d0a40a0a00060002a03c1a0d00a00180009c2a0340f10c0a6
  | 6, 0, 3 => 0x2a00c0d03c1a0018000a80d028131c80060002a0340f1c40a001800034410440a04c386000030341104c000598000a80d03c700280060002a0680a0802200180000c6f02c130800060000d0f06e028130b580009c2a0341e0680a60006d15c1e02c0a0018000a80d1b00a0740060000d0780b0285500180000c0d0ac0b04c0060002a0340f0680a001800000030081104c005
  | 6, 0, 4 => 0x2a0347b028130018001e8030341104c0060002a0340f1e40a0018000a80d03c780280060002a034020100a0018000a80d0780a1180060000d03c45028001dd80000c0f02c131000060000d03c0b138130018000343c02c0a0b02d60000303c0b04c7600180000c0d03c0b1d40060002a0340702c0a0018000a80d078740280060000303c0204c1d0018001cc2a03401028006
  | 6, 0, 5 => 0x321c0f02c132198000a80d2140b04c4260002a0ec020441700182a2000d03c840280070002a0341b0282c0018000a85403c830280060002a0340a0a08200180000c0d03c0b2040060002a2000f0180a00180000c0d03c0b1fc0060002a0347e0680a00180000c0d03c0b04c3160a8570081102817001c000340f0600a0a00060000d1f40b028130018000a80d1f01a028006
  | 6, 0, 6 => 0x2a034072400a00180000c0d03c8f02c006000030340f02c8e0018000a80d0440a05c386000030341104c200018002340d0f00b0281360002a07801028220018000a81e0440a0880060002a230020680a0018000a83b140020440060002a230020640a0018000a80d0680a22c0060000311c0f0080b0018000a80d03c8a0680060002a0340f2240a0018000a83203c88018006
  | 6, 0, 7 => 0x2a25c0f0440a001800034370780b0280060002a03c0202c420418002580d03c1a0280060002a0c80d0a40a0018000a80f18895028006000032500d03c0b00180000c0d03c900a00060000d0dc0b028160998000a80d078930280060002a0c80f2480a0018000a80d03c0a2440060000f1140a0a0220018000a80d0040a000166000030341402c130018000a83b03c1a088006
  | 6, 0, 8 => 0x2a0341e26c0a0018000a80d2680b04c426000270a80f0680a0898000ec0d0dc0b04c1660000f1480b0d0130018000a80d03c950280060002a0342e028280018000a80d03c990280060000d1040b0282c0e18000a80d2600b04c1660000d03c130741f0018000a8800080b0280060002a0ec0202c530018001e82a034010280060000d03c0b154420418001500f02c0a17c2d6
  | 6, 0, 9 => 0x2a0ec020440004180011c0d03c0b07c006000030c80d03c0b0018000a83203c060280060000d03c5202c1300182a15c020440a0001070002a03c06028a20018000a80d0040a0800060000f02c130881f00180000ca103c0b04c0060002a034a002c0a00182a0340f0440a0009f70002a0080b0549e0018000a80f2740a0a08660002a0349c02c0a0258000a80d09011028006
  | 6, 0, 10 => 0x2a03411028150e18000a80d01c060280060000d29c0f02c130018000a80d03c1a0286460002a03ca60282800180000c0d03c3a04c0060002a09411028130e18000341a028201540060002a034110283804180000c0d02c2c0800060002a0ac34028130018000a83b00811054006000270340f08c0a15580000c0d03c0b2940060002a290110281300180009c2a0340f28c0a6
  | 6, 0, 11 => 0x270a80d03caf02980000c0d0780b04c0060007a034410680a0018000a83b0340f0040060002a03c0b028132b98000a80d03cad0280060002f00c0d02c200018000a85a0440a04c0060002a034ac0282000180000c0d03c590a00060002a0340f028ab00180000c0d03c060a00060002a034aa0440a0018002a42a0340f2a00a60002700c0d03c1104d8000a80d0788802c006
  | 6, 0, 12 => 0x2a0341e0284c00180000c0d03c0b04c5860002a03c43028002198000a80d16c0a0a00060002a034b5028280598000a80d02c0a0e40060002a1240b028400018000a80d0440a04c3860000d03c0a04cb40018000a80d03cb304c6960002a03429028b20018000340f068b10280060000d1040b028382c18000a8490080a0740060000f11434028131a58000ec0d0f00b04c2d6
  | 6, 0, 13 => 0xba03411028130b58000a8250440a0b00060002a124b90080b0018000343702c0a0a01660002a0ec0d06c130018000ec0d03c1a1540060002a0941e02c0a0018000a83b03c020680060002a0ec0f008190018000341e0040a1540060000d078110285500180009c2a0340f2e00a6000030340f2dc130018000a80f0180a0009f60002a1500f0680a00180000c0d03cb6074006
  | 6, 0, 14 => 0x30340f0541d001800034450a40a0a00060006709c2a0341e02d80000c0d03c110a0006000bd00c0d044130018000a80d0100a080006000030340f02cbc00180009c2a0340f0040a6000030340f074000418000343c02c0a17c2d60002a0340f0680a0e18000a81e02c340280060002a0786202c0a0018000a80d01c010280060002a034070440a0018000a80d0440a04cbb6
  | 6, 0, 15 => 0xf0080b04c1f0018000a8030341e02c0060000d03c450680a00180009c2a0341b0281360002a034c40282000180009c0d03c1a0285560002700c0d03c0b0b18000a80d078c30280060000303c0b0880004180000c0d3080f02c0060002a0c80f028c10018000a80d0780b0280060002a03cc00d0280018000a80d078bf0280060002a2f8250440a00180000c0d03c0b2c8006
  | 6, 1, 0 => 0x2a0340f3280a0018000a83b0340f0100060002a0ec0d0781d0018000a80d32401028006000270bc030340f02d800000030340f0680050002a03423028200018000a83203c340280060002a0ec020701300180000c0d03c0b3200060000d03c4a02c130018000a80d31c0b0281360000d03cc6028130018000ec0d1040b04c3860000303c0b054220018000a80d078c5028006
  | 6, 1, 1 => 0x31400f0080b0018000a83b0780b0880060003b00c0d03c210018000a80d34c0a0a00060a8800341102800059c000a8d20080b0540060002a03c0a13022001800034d103c0b028d060002a0341e2280b0018000a80202ccf0540060002a03c43028220018000a88000811028006000ce00c0d03c0b00180009c2a0340f3340a6000cc0341e32c0a0018000343c02c0a0a02d6
  | 6, 1, 2 => 0x2a0ec0d03c230018000a88706c0a04c8660a80d03c1102800361c000a80d0f01a028006000030340f1100b0018000a80d35c010280060002a03cd6028280018000a80d01ccb028006000270a80d03c040298000a80d02c0a3540060002a0781a028220018002580d0780b028006000270a80d0780a0758000a8542800b0280060002a0080b028d40018000a80d06c0a0a0006
  | 6, 1, 3 => 0x2a034110280002580009c030340b04c2060000d03c0a0a0df00180000c0d2140b04c006000490080b028550018000a8de02c34028006000270a81e02c0a08980000c0d03cdd04c006000270a80d03cdc0298000ec030080b054006000030340f32c280018000a80d36c0a0e40060002a0081104c9e0018000a80d0785e028006000da0340f02c0a04d8000a80d3640a04c006
  | 6, 1, 4 => 0x2a034110283900180000c0f0080b0001060002a0346b028200018000a80d0640a0800060002a03c34028b20018000340f068e3154006000270a80d03c230298000a80202c150004260002a0ec25044130018000a80d3780b028006000e20340f3840a0018000a80d03cc304c4260002a0ec0d0900b0018000344102c0a0a03860002a03401028000258000a82503ce0028006
  | 6, 1, 5 => 0xd0ac450281300180009c2a09411028136000030340b0a0200018000a80d1e00a0800060002a3981e0180a00180000c0d2680b04c0060002a0346c02c0a00180009c2a0342402c0a6000e503411028130018000a80d0780b0286460000303c0202c150018000a80d03ce00280060002a0341e36c0a00180000c0d03c0b000e460002a0341a028200018000a80d0040a0e4006
  | 6, 1, 6 => 0x2a0ec0d03c1a0018000a83b0780202c0060002a0ec0d03c1900180003c0b028133a00060000d0dc0a04c1d0598000340f0284c1540060002a0341e0040a0018000a80d078110280060002a1501e02c0a0018000340f10c0a154006000270a83b0080b0558000a80d06c0a39c006000030340b1fc200018000a80d03cb30a00060002a0ec0d0a42800180003c450d00a0a0006
  | 6, 1, 7 => 0xbd0344f02c130018000341e0680a1540060003702c0a04c2205980009c2a034290282860000d03c0b07c000418000a83b0340702c0060002a0341e02c0a0e18000a88003cea0280060002a0080b04c420598000a83b008110b00060003b0341e02c550018000343c3a40a04c2d6000030340f04c460018000340f1140a0a0006000030340b0a4130018000a83b0ac0604c006
  | 6, 1, 8 => 0xd02c0a04cef05980009c2a0340f0680a60002a0340a3b84600180009c2a0340f0640a6000030340f02c2100180000c0f044130880060002a09411028280018000a80d01c1a028006000470343702c0a0598000340f02c1507c0060002a0ec0d03c780018000a80d03c0a3b40060000d3b00b028130598000a80d0440a0b0386000030340f02c6a00180000c0d03ceb02c006
  | 6, 1, 9 => 0x2a0341e1b80a0018000a80f0680a3e0006000f70340f02c130498000a80d03cf6028006000270a80d01c0b0298000a80d0780a3d40060000d03c0b04c1f0018000340b0b80a04c2d60002a0340f028f40018000341e02c45028006000f315c110281300180000c470340f044006000270341e02c0a1558000a80d0788a0040060002a034f20680a0018000a80d3c40b04cf06
  | 6, 1, 10 => 0xd104b7028130e180000c0d03c9b04c006000fb0340f0680a0b580000c0d03c0b3e80060002a0342b0680a0018000a80d03c111081060002a348020441300180000c0d03c0b3e40060000000c0d0780b0014000a8320180a0800060002700c0d03c0b0a180009c2a0340f1e40a60002a0081133c130018000343c028130742d6000270a80d03c7802985703c0b0282d218107
  | 6, 1, 11 => 0x2a008ff0281300180011c0d0f00b0282d60002a0340f02cfe10980000c0d1400f02c0060002a0340f02c423418000c80d03c450280060000d03c18028170018000a8fd0341104c0060002a0340f028fc0018000a80d0781c0280060a88015c0f0440a001c000f00b028130882d6000030340f0b01d00180000c490340f02c0060002a03c01028220018000a80d07804028006
  | 6, 1, 12 => 0x2a06c0a04c220018000a80202c0a0010560002f00c0d03c1d00180003c1a028221540060000303c0b0b02200180000d0403c0b04c0060003b00c02044130018000a9030780b0280060002a034110290200180000c0d03c0b4040060002a034242b40a0018000a83402828080006000d12680b028132198000a80d06ccf04c0060002a03c34029000018000a80d0440a0e0b06
  | 6, 1, 13 => 0x30340f02cb60018000a802044130004260002a0341e2400a1a58000a80d03d080280060002f00c0f02c2200180003441028130743860002a15c0702c0a00180000c0d03c2104c0060002a1240202c0a0018000a8470341b0280060004b00c0d03c0b0018000a80f41c0a04c0060002a0ec3203c060018004180f02c0a04c006000670a80d03c230018000a88703c1a028866
  | 6, 1, 14 => 0x2a0ec0d02c390018000a83b0341104c386000470344102c0a0e180000c2503c0b04c0060002a0900b02800219800034d103c1a0280060004102c0a04c220e180000c0d1700b04c1660000303c02044130018000341e02ce31540060002a0ec0f0d0280018000a80d03c1a278006000270a83203c060298000a80d03c1a38c0060002a0c8070180a00180000c0f02c22424006
  | 6, 1, 15 => 0xd4280f02c1300180000c0d03cbf04c006000270a80f0d00a0a180000c0d03c0b134006000270a83b0081104d8001740d03c0b04c006000030340f02c134318000340f1140a2c80060002a0341a0283900180000c0d04c1d0800060000d0f00b0290b0b58000a80f0100a0880060002a0780a0742200180000c0f02c3404c0060000303c6202c130018004280f1880b04c006
  | 6, 2, 0 => 0x670a80d03c1a0018004440d1040b0281360000d03c010285500180000c470340b080006000030340f314130018000a80d079100280060002a0340f0286300180009c2a0340b0283960002a0340f0284c00180000c0d03c0b43c0060000302c13080220018000a80f0180a438006000030340f30c130018000340b028134342d60002a0346002c0a0018000a8030340f084006
  | 6, 2, 1 => 0xd06c0a04c550018000a80d02c2010810600003034f102c1500180000c0f0080b0b00060002a034b5028170598000a80d078190280060002a0940a04c460018000a8030080b0540060002a034240281d0018000a80d06c0a4000060002a035140440a0018000340f0441307c0060002a03c23028220018000a80d02c0a44c0060002a0ec0d0780b0018004480d03c3504c006
  | 6, 2, 2 => 0x30340f044170018000a80d0440a0a03860002f00c0f0080b0018000a83b02c151000060a80d0088402817001c0000c0d03c0b458006000270a80d0780b0298000a83b008150740060002a0900b028220018000a83b0fc1104c0060008c00c0202c130018000a80d0780b0283d60002a0ec020442800180000c0d03c0b1081060011500c0d03c0b00180000c0d03c350a0006
  | 6, 2, 3 => 0x30351b02c1300180009c0303c0b04c226000fb0341e02c0a0b580009c2a03423028206000030340f1781300180000c470340f068006000030080b04c000598000a80d03d1a0281360002a0780b028f80018001500f02c0a0b41060002a11c250440a00180009c030340f04c1d60000d02c0a04d190e18000351802c0a04c2d6000030080b044130018000340f45c0a0a0006
  | 6, 2, 4 => 0x2a0340f068cf00180000c0d03c0b4800060002a47c25044130018000340f0100a1540060002a124020440a00180000c0d03c0b14c0060002a0340b4780a0018000341e0281d1540060002a0a40a0a02200180009c0311c0d03c0b60000d03c0b0b01f0018000a80d02c0a04d1d60000d03c45028134718003382700c0d03c0b60002a0341e028910018003440f02c0a218106
  | 6, 2, 5 => 0x2f0340f02c1f0018000780b028221540060000d0dc0b0281604180000c0202c13080006000030340f0a01d0018000a80d2e40f0680060002a034b903c190018000a80f0680a088006000031bc0f02c130018000a80d0780a48c0060002a03c19028220018000344102c0a1a8386000030340f02c004898000a8d20340f0680060002a03c0a0a1210018000a80d01c0a074006
  | 6, 2, 6 => 0xd1140a0a0200018000a80f1e00a0880060002a0ec0d068200018000a80d03ca30280060002a0440a04d2400180000c0d0080b0540060002a3480d03c7800180000c0d03c11000106000270a83b0340f08d8000a80702c0a088006000371880b028130598000343702c0a054166000d103cc3028132198000a8870780b0288660002a0341b028fa00180000c0d03c0b04cf06
  | 6, 2, 7 => 0x30340f4a4130018000a80d03c6104c426000030340f02d2800180000c0d03c0b3f80060002a02c0a04d270018000a80d0780b38c006000030340f02c003418000a80d03d260292560000d0dc0b028130598000340b0600a04c1660002a03cd6028170018000ec030340f0680060000d03c230285500180000c0d03c11054006000e600c0f0181300180000c0f02c28088006
  | 6, 2, 8 => 0x30340f02c130e18000a83b0341e0440060000d0f00b0282d0418000a80d1440b0280060002a0340f2bc0a00180009411028131540060002a0340f0680010980009c2a0341a0282060000d0900b028550018000340f4b00a0a02d60000d3441e02c0a001800034373140a04c166000031500f02c130018000a80d0780b278006000030352b02c1300180000c0d03d2a04c006
  | 6, 2, 9 => 0x2700c0f0080b04d8000341e0300b0280060002a0341e029300018000a92f03411028006000030340f02d2e0018000bc030340f0840060002a03411028ee0018000a80d03cb80280060000d0f00b028150b58000ec0202c151540060003b0340f114280018000a80d03c0a04d2d60002a0341104c420598000a849008040280060000d02c130801f0018000a83b0341e004006
  | 6, 2, 10 => 0x3034f104413001800000030340f0840050000d0a40a0a05500180009c2a0341e0040a6000270a80d0781102980019c2a0341e02c0060002a0d01b028130018000a80d06c0a054006000030340f04cf50018000a8030081104c0060000d0f00b028130b58000a80d03c010280060002a094110286a0018000340f02c1f4c8006000030353102c130018000a80d06c0a000106
  | 6, 2, 11 => 0x2a0340a04c460e18000a83b044131000060002a0353501c0b0018001b45703c1a0280060002a0341b028130018000340f0680a1540060000d03c19028550018000a80f4d034028006000960340f02c0a3418000a83b008131180060a80d03ccb0a000109c000a80d07933028006000270340f1140a0a180009c2a0ec0d03c1a6000030340f1b8130018000a80d2681a028006
  | 6, 2, 12 => 0x2a0340f2b00a0018002f4030080b04c0060002a0340a074390018000a80d06829028006000730343e02c0a00180000c0d03c1c04c0060000d01c0b028550018000a80d03d34028006000251040b028130e18000344102c0a0e01060000000c0202c150014004e00d03c0b0282d60002a2500d03c0b1098000a80d078b70280060002a0080b029370018000340f02c0a04d366
  | 6, 2, 13 => 0x2a09411028170018000a81102813088386000270340f02c1307d8000a83b11c02044006000030340f02d090018000a80d03ccd0280060002a03c0a04d3a0018000a80d028134e40060000d1ec0a04c5500180000c3f03c0b04c0060006d15c0f1e00a0018000340f1e00a1540060000d0dc0b029200598000344102c0a0543860002a0340f2280100180000c0f0080b0a0006
  | 6, 2, 14 => 0x30340f240131a58000a9400440a04c0060002a0341e0281d0018000a93f0080b028006000030340f02c1a00180000c0d02c20000106000030340f02d3e0018000a84703411028386000d103c0b028fe2198000a80d4f41a0280060000311c0d0780b0018000344102c0a04c3860000d02c0a04d3c00180000c0d0f00b04c0060002a02c0a0e4220018000a93b02c0a04c006
  | 6, 2, 15 => 0x2a0340f3100a0018000a80d079450280060002a0780b0282200180000c0d5101104c0060002a0340f50c0a001800034370440a04c166000030340f50813001800034110600a04c1660002a0340f3700a0018000a8d20341e02c0060002a0340f20c0a0018000a80d0780b33c0060002a0ec490080b0018000340f0dc1a028006000030340b054200018000a80d07941028006
  | 6, 3, 0 => 0x2a0340f0294b0018000a94a03c060280060002a0340f5240a00180000c0f04c1d0880060002a0340f520040018000a80d0284c0800060002a51c0f02c0a04d80019c270a80d03c2360002a03443028200018004442a034110281360005403c6e028130b58000a80d090430280060000d03c0b0a01f0018000a80d2e41e02c0060000303402044130018005180d0dc0b028136
  | 6, 3, 1 => 0x2a035440040a0018000a80d078dd0280060002a0340f02cbc1098000a80d03c1d1081060000311c0f02c220018000a83b0340f0840060002a034110294c0018000a8250440a0540060003b00c0d0780b00180000c0d03c0b4c80060002a09411028000418000c80f0180a1540060003600c0d03c0b00180009c2a1240202c0a60000311c0d03c1d0018000a80d03c23028006
  | 6, 3, 2 => 0x14d0a80d03c0b0418000a80d03c88068006
  | 7, 0, 0 => 0x2a0340f02c0a0014f70002a0345c02813074167001460a80d0440a04c0070002a0340f0440a1d40070002a0340b0293e0800070002a0351403c0b028007000270a80d03c0b08c0a70007a0344102c0a0a00070000d03c0a04c461540070000d02c29028131540070002a1bc0b028135380070002a03c8802c13088007000000a8250440a04c006000fb0340f0440a04c2d7000fb1500f02c0a04c2d70002a03c0a07422424007
  | 7, 0, 1 => 0x1510340f2100a04c0070002a1500f02c0a0a0007000270a80d03c0a04cf57000000a83b0080b0540060002a21c0d03c0b04c4270002a0940f028130740070002a0340f02c0a5400070a80d03c0b32c130004280002a03490028130806970002a03c0b028b60880070002a0340b0680a080007000270340f02c450281370002a0341e0f80b0280070002a15c0202c0a0540070002a11c0d03c8802c0070002a0341e02c06028007
  | 7, 0, 2 => 0x2a0340f02ccf0001070002a0bc3b0340f02c0070002a0340f1b80a17c0070002a03c34028130740070002a03c0b029560880070002a0ec0f0080b0a0007000730a80d0780b0280070002a03c6202813074007001550340f02c0a04c0070002a0340f5500a04c0070000d03c0b0286a1540070000d03ceb02c0a1540070002a0340f0440a54c0070002a0ed520340f02c0070a85703c0202c0a0a00080002a0ec0d03c1c04c007
  | 7, 0, 3 => 0x9c030340f02c1360000d02ce304c201540070002a21c0f02c0a3f88670002a0340f0440a2040070002a0340f56c1a0280070002a0340f02d5a04c0070002a0340f0440a1fc0070002a0340f02c0a5640070002a3480d03c0b0001070002a1700b028130881670003b0340f02c281540070002a0ec3f03c0b04c0070002a5600d3c40b04c0070015709c2a0340f02c0a7000270a80d03c6e0281370000311c0d03c0b04c007
  | 7, 0, 4 => 0x2a3480d03c0b0540070002a11c0d1700b0281670002a0340f02c130015e70002a034b903c0b0001070002a0340f02c0a0a03870002a03c0b0d00a3200070002a11c0d03c0a1300070015d0a80d03c0b04c0070002a21c0f0440a04c8670002a0ec0d03c0b4240070002a0340f02ccf0540070002a0345e0282c0800070006709c2a0340f04c1d70000f0440a04c221540070002a0340f5700a04c0070002a2000d03c11028007
  | 7, 0, 5 => 0xd03ccb028280002d7001510340f32c0a04c007000270a80d03ca80282870002a0356502c0a04c1670002a5900d0780b0280070002a034c903c1a0280070002a0ec0d0f00b04c0070002a0340f02c0a58c007000470340f0440a154007000000a80d0a40a0a00060000d03c0b588131540070002a5840d0780b0280070007a0a80d0440a04c387001600a80d03c1a0280070002a0340f02d5f04c0070002a2300d0780b028007
  | 7, 0, 6 => 0x2a11c0f1880b028007000270a9520340f02c0a70002a0340f0440a5a8007000030340f02d6904c0070002a0340f02c0a350007000270a80d03c1c0281370002a0340f0440a5a00070002a02813074200880070002a0340f0282859c0070002a0341102813538007001660a80d03c900281370002a034b903c0b0540070002a0340f5040a04c0070002a11c2503c0b0280070002a0ec470341e02c0070002a0340f0440a238007
  | 7, 0, 7 => 0xa80d03c1a0280060002a0340b0a40a5b40070002a11c0d0781a0280070002a0ec0d02c200001070002a0356c02c0a04c0070002a2500d03c11028007000000a80d03c190280060002a5ac0d03c0a0740070002a0ec0d03c0b4f80070002a11c0f02c340280070002a0341e02c010280070002a00c0d03c130740070002a0341e02c110280070002a0c80d03c060280070006709c2a03c0b04c2270002a5480d03c78028007
  | 7, 0, 8 => 0x2a0342b02c0a0b00070002a0340f2400a2c80070003b00c0d03c0b0001070002a0340b028200002670002a0ec0d03c9004c6970006709c2a11c0d03c0b70002a03cbf02813088007000000341e02c0a1540060000d03c0b1140a0a00070002a0340f26c0a400007000030345c03c0b04c0070002a0ec0d03c0b068007000270340f02c0a0a0557000fb0340f1b80a04c2d700067338270a80d03c0b70002a11c0d0281d080007
  | 7, 0, 9 => 0x2a0340f02c0a0016f70002a0340f044132780070000d3440f02c0a3f80070002a03cc3028130880070002a034110282c0001670002a0340f5b80a04c0070000d03c0b028fa154007000fb0340f02c0a0b02d70002a0340f044e304c007000270a80d03c0b0290970002a0340f028283d4007000ba0a80d0440a04c0070002a0ec0d02c150800070002a0341e02c0a0001670002a0340f5140a04c0070002a0340f02828304007
  | 7, 0, 10 => 0x2a1940d03c1a0280070002a0340f02c0a0017370002a0340f1b80a0a00070002a1240f0080b0280070002a0340f02c0a0017270002a00c0f02c130880070002a5c40d03c0b0280070000d3440f0440a04c007000270a80d0f00b0281370002a0343c02c0a17c0070002a0345e028135c00070003b00c0d03c0b0540070000d03c9b028131540070002a0340f02c13000127000000a80d01c0b0280060002a11c0d03cbf028007
  | 7, 0, 11 => 0x2a0357703c1a0280070000000c0d03c0b0a00060002a0340f2100a0a00070000d03c0b028171540070000d03c0a0b01d154007000000a80d03c78028006000490340f02c0a1540070002a11c0b028200880070002a11c0d03cc30280070002a0340f0680a0006970002a47c2503c0b04c0070002a0340b028135d80070002a0340f028135d40070002a03cc502813088007000270a8470341e02c0a70002a0340f02c0a5d0007
  | 7, 0, 12 => 0x270a80d03c230281370002a0340f5e80a04c007000270a80d02c0a0801070002a23002028130740070007a0a80d0440a0b00070000d1400f02c0a154007000270a80d03c0b0293e70002a0340f0d00a0a00070002a0342b32c0a04c0070002a11c0d03cc50280070002a5e40f02c0a04c8670002a0357802c0a04c0070002a0ec0d0081104c0070002a00c470340f02c0070007a0a80d0780b0280070002a0ec0d5101104c007
  | 7, 0, 13 => 0x2a0c80d03c11028007000270a80d02c0a0542070002a0341a02813080007000030340f13c0b04c0070002a0ec0f04c1d0880070002a0340b028135fc0070002a0340f02817118007000030340f02c130008670002a0340f029160740070002a0340f02c0a04d7e70002a0340f02d7d04c0070002a0340f5f00b028007000270a80d03c0b0680a70002a2300b028131000070002a5ec0d03c0b04c0070002a0340f02c00108107
  | 7, 0, 14 => 0x2a47c0d03c0b04c0070002a6140f1880b0280070002a0ec470340f0740070002a21c0f02c0a0b08670002a6100f02c0a04c0070008d3ec0d03c0b0281370003b60c0d03c0b04c0070000f02c0a0b0221540070000d03c901140a0a00070002a0340f0700a0a0007000cc03ccb028130880070002a0340f02c150004270002a03d8202c340280070002a11c0d1f00b0280070002a0340f6040a0a00070002a0340b02980080007
  | 7, 0, 15 => 0xd03c8802c131540070002a62c0d03c0b04c0070002a0080b028150008670002a0340f028136280070002a230b90080b04c0070002a034110282c0800070002a6240d03c0b028007000270340f02ce304c5570002a03c0b028134900070002a0340b02988080007001870a80d0780b028007000cc11c0d03ccb0280070002a0342b02c0a618007000fb0343c02c0a04c2d70002a0341e02c0a0800070002a11c0d1f80b028007
  | 7, 1, 0 => 0x2a0340f02c0a0018e70002a0358503c0b0280070002a0343c02c0a0a0007000670a80d03c1104c0070002a03c11028170880070002a230470080b0280070002a0340f6080b0280070002a03c06028130011c7000270a80d008110281370002a0340f2740a04c6970002a0340b0285f0800070002a03c0b029160880070002a11c0d02c0a22c0070002a0358d0440a04c007000270a80d510110281370018c0340f02c0a04c007
  | 7, 1, 1 => 0x2a0340f02ce30b00070002a0340f0180a2c80070002a0340f6500b028007000ce09c2a0340f0281d70002a0341e02c0a000d07000270a80d03c230280070000f02c0a08909154007001930a80d03c0b0280070002a0340f029920740070002a0340f02991074007000270a80f028130742270002a03c9b0180a04c0070002a03d900281363c0070002a0ec4703c0b0880070000d03c0b028b61540070002a0340f2d40a05c007
  | 7, 1, 2 => 0x2a03c0b028136600070000d1700b028131541670002a03c5e028130880070002a0340f65c0a04c0070002a0340f028530740070002a0340f02c2c2780070002a0341e0040a04c0070007a034412dc0a04c0070002a11c0f0680a0880070002a0341e0440a04c0070002a03d9602c0a04c007001950a80d03ca8028137000472580d03c0b028007000270a8470340f0281d7000270a83b0340f02c1070002a0349a02c0a000107
  | 7, 1, 3 => 0x2503c0b028131540070006d15c0f02c0a000107000270a80d03c0b0299c70002a0340f220eb02c0070345703c0b028280002d80002a0340f0281366c0070002a0340f029200740070006d0a80d03c1a028007000270a83b0340f02c1570002a0ec0d03c1a04c0070002a0349a02c0a0540070002a0340f2400a0a06970002a0341e02ccb0280070002a6680d03c0b0280070000d3440f02c0a0b00070002a0340f02c13664007
  | 7, 1, 4 => 0x270a84703c0b0282270000f02c34028131540070002a0340b028201d40070006d15c0f02c0a0540070002a0340f0440a6880070002a0340f028136840070000f1880b028131540070002a0340f3140a6800070002a67c0f02c0a04c007000ce09c2a03c0b0282270002a0ec0d03c1e02c0070002a0340f02d9e04c0070002a03d9d02c0a04c8670002a0340f26c0a3e8007000fb0340b028130802d70002a11c0d03c5e028007
  | 7, 1, 5 => 0x2a0349a02c0a04c0070002a0340f028460001070002a0ec0d03c0b17c0070002a0340b0a40a0001070002a0ec0d178130800070002a0340f2400a04d1c70002a0340f6900b04c0070000d02813074201540070002a3980f0180a2c8007000000a83203c060280060000d03c0b38c281540070002a035a3028130800070002a03c0b028530880070002a0340f02c131081670002a0ec0d03c110b00070002a035650440a04c007
  | 7, 1, 6 => 0x2a0349a30c0a04c0070002a0343f0440a04c0070002a0340f2dc0a04c3870002a4bc0d03c0b028007000a90a80d03c0b0280070002a0340f6980a04c0070002a034020440a0a00070002a3980d0780b0280070002a03c0b029200880070002a0340f0781a0280070002a0340f02c0a3b80070006709c0d03c0b04c5570002a0340f02c0a6940070011200c0d03c0b04c0070002a035440440a0a0007000cc00c0d03c0b04c007
  | 7, 1, 7 => 0x270a9aa0340f02c1370002a03c0a0a01d088007000270a80d03c1a0281370002a0341102800058267000030340f02c130880070002a0340b028136a41670002a0340b028151000070002a6a00d03c0b04c0070000d03cbf028131540070002a02c340a40a04c0070002a0340f028151180070002a03402028150740070000d02c5b028131540070002a0340b0a40a0540070002a0340f02da704c0070002a0ec0d03c6104c007
  | 7, 1, 8 => 0xd03cc5028131540070002a0c80d03ccb028007000030340f02c13154007000270a80d03c1e02c0a70007a03441028130740070002a15c020440a04c0070002a0340f1d00a04c0070002a0340f02c0a6b00070002a21c0b028130808670002a00c0f0080b04c0070000b02813080221540070000d03cc3028131540070002a0940f02c0a1a80070002a0340f02dab0280070002a0340b028810800070002a0340f0440a2c8007
  | 7, 1, 9 => 0xa80d15c11028130001680002a6bc0d03c1a028007000000a80f0d00a0a00060002a0080b028150880070002a0340f0281d000d070002a0ec0d0ac0b04c0070002a0340f028131180070000d03c0b028136b8007000030340f3c40b04c007000270a80d03c110282c70002a0340b0a40a04c007000670a80d03c0b0b0007000000a83b0081104c0060002a03411028136b4007000470340b028201540070002a03c1102822000107
  | 7, 1, 10 => 0x2a03c11028150880070002a6d00f0180a04c0070002a0ec0d04413000167000fb0ec0d03c0b04c2d70002a1500f028130740070002a0ec6f02c130800070002a0340f02c0a6cc0070002a0340f02c0a6c8007000270a80d03c0b0285f70002a0340f02c0a6c40070002a11c0d03c0b0286470002a0340f6c00b0280070002a034b90080b054007000270a80d1780a04c2070002a0340b0288e0800070002a0340f028fe074007
  | 7, 1, 11 => 0x2a0340f02db804c0070007a1040b02813088007000000a80d02c0a0e40060002a03c0b028226dc0070002a0340f30c0a6d80070002a0ec0f02c131d80070002a2500d02c0a0800070002a03490028280800070002a0340f02c0a5a4d070002a0ec0d03c0b1d40070002a0ec0f00813074007000000a80d0440a04c3860000d1703702c0a04c1670002a0340f02c136d40070002a0340f1140a0a00070002a2500d0900b028007
  | 7, 1, 12 => 0x2a0353d02c0a04c0070007a11c0d1040b0280070002a03c0b028fe0880070002a0340f6f00b0280070002a03c0b02822000d070002a0340f02dbb04c0070002a3480d03c1104c007001ba0a80d0440a04c0070000d03c3702c0a0001070002a0340f044cf04c007000270a80d03db902c1370002a0340f0440a3200070003b0340f04c1d1540070002a0340f3ac0b0280070002a3984703c060280070002a0ec0f02c13100007
  | 7, 1, 13 => 0xce0a80d03c110280070008c0080b028131540070002a034b903c1104c0070002a0341e56c0b0280070002a0340b04c20278007000270a80d03c1a0280070002a0340f029503d40070002a0340b028136f80070002a0340f02c0a6f40070000f0dc6202c0a04c0070000d03c3702c0a0540070002a0340f2dc0a0b00070002a0340b38c130800070002a0340f028130743870007a0a83b0341104c0070002a0340f0680a1d4007
  | 7, 1, 14 => 0xd03c0b028136fc0070002a0ec8703c0b04c867000270a80d0440a04c1670002a0340f26c0a000107001600a80d0780b0280070003b03c0b04c22154007000fb0340f02c0a17c2d70000d03c0b029161540070002a11c0d03c010280070002a0ec0d03c0b2040070002a11c5403c0b0280070002a0340f02d6204c007000030340f02c132780070002a0ec0d03c0b1fc007000270a80d0ac0b0281370000d3440b02813080007
  | 7, 1, 15 => 0x2a0340f6400a0a00070002a0340f3fc0a04c0070002a0340f26c0a0540070002a0340f02c43028007001c30ec0d03c0b04c0070002a03c0b028130883870000d03c3702c0a04c007001c20a80d03c0b0280070003b11c0d03c0b1540070000d03c0b0600a04c0070002a7040d03c0b04c007000270a80d03c0b028757000030340f1040b04c0070000d03c11028171540070002a0ec4703c0202c0070002a7000f02c0a04c007
  | 7, 2, 0 => 0xa80d0780b0280060002a5ec5403c0b04c0070003b00c0d03c1104c0070002a11c0d03c0b0283870002a035c603c0b04c0070002a0340b028132080070002a0345e028280800070002a0340f02c1307c0070002a0340f02c0a7140070002a0341102813001c470000d03c45028130740070002a0ec0d03c0b2380070002a0340f02c0a130007000270340f028130745570002a0ec0d044130800070002a03c9b0d00a04c007
  | 7, 2, 1 => 0x2a0340f02c0a3e80070002a0340f72c0a0a00070000321c0d03c0b04c0070000d03c5e028131540070002a0ec940340f02c0070002a0ec0d03c900a00070000d03c0b1140a3200070000d03c373140a04c0070002a0343c3a40a04c0070002a0340f02c0a001057001ca03c0b028137240070000d03ccb02813001c870002a0340f71c0a04c007000470340f0680a154007000271e82a034110281370002a0c80d02c0a080007
  | 7, 2, 2 => 0x2a11c0f7480b0280070002a0340f0700a7440070002a0340f02c0a04dd070000f02c45028130880070002a0341e02c1a0280070002a0340b02820001cf70002a7380f02c0a04c0070002703c0b028130885570002a5000f02c0a04c0070000000c0d03c130740060002a0340f02c0a734007000270a80d03c0b028817001cc0a80d03c0b028007000270a80d03c0b0287f70002a0340f26c0a04c0070002a0345e0287f080007
  | 7, 2, 3 => 0x2a035770780b0280070002a0340f2200b0001070002a034d70780b028007000470340f02c450280070000d03c0b028531540070003b034d103c0b04c007000030340f2400b04c0070002711c0d03c0b0285570002a0340f32c0a2c80070002a0341e02c0a0006970002a03c0a04cf5088007001d503c0b0281375000715c0f02c0a04c000b48680002a1940d0780b028007000ce09c0d03c0b0285570002a0340f02dd304c007
  | 7, 2, 4 => 0xd03c0b029201540070002a0340f02c0a1581070000d03c3702c0a04c1670002a03406028280800070002a0340f02ccf0b00070002a03c6e028130880070002a11c0d03c0a3d40070002a0340f02c0a7600070002a035d703c0b0280070002a0340f044130004270002a0340f7580a04c0070002a0342b02c0a0a00070002a0345003c0b028007000270a80d03c0b0288e7000270a80d0440a04c207000670a80d02c13080007
  | 7, 2, 5 => 0x2a00811028130008670002a11c0d03c6e0280070002a0eca103c0b04c007000270a8940340f02c0a7000270a80d03c90028287000030340f0080b04c0070002a7680f02c0a04c0070000000c0f02c130880060002a035d902c0a04c0070015800c0d03c0b04c007000030354403c0b04c0070002a5480d03c0a0740070002a0340f2200b0540070002a3480d03c0b0b00070002a0341102828000167000fb0340f02c0a0a02d7
  | 7, 2, 6 => 0x7a0a80d0440a0a00070002a0340a2d81d0800070002a035dd03c0b04c0070002a0340f0281d424007000270a80d03c0b38c1370002a0341e02c0a0000970002a349520340f02c0070002a0ec320340f02c0070002a0340f3a80a0a00070000d03c0b029dc1540070000000c470340f02c0060002a0340f02c0a76c0070000d03c0a0a01d1540070002a0340b0b80a04c007001110a80d03c0b0281370002a034b903c0b0b0007
  | 7, 2, 7 => 0x2a0940f02c0a0001070007a0340b028134640070000d0080b028151540070002a0343c028130740070002a0340f77c0a000e4700027034d103c0b0281370000d03c11028550001070002a5480f02c0a0880070002a03c1c028130880070a85703c0b028002181080002a03c0b2740a04c8670002a0340f0440a000e470002a034b702813080007000270a80d03c0b04c9e70002a035de0440a04c0070002a0345c02c0a058107
  | 7, 2, 8 => 0x1e209c2a03411028137000000a80d03c0b1081060002a21c0f02c0a0a08670002a0340f029e10740070000d03c1102815154007000e603c06028131540070000f02c0a0a022154007000030340f02c130002d70002a11c0d03c1c0280070002a0340f02c0a7800070002a0ec0d02c2c0800070002a1706202c0a04c1670002a0345c02c0a0541670002a11c0d0780a0740070002a0c80d03c1a0280070002a0340f2740a0a0007
  | 7, 2, 9 => 0x270a83b0340f0441370002a0341b028130008670002a0340a074200001070002a0349a0440a04c0070002a7900d0440a04c0070002a0340f02c0a5300070002a0340f0293e0740070002a0340f6901104c0070002a03c0b0d00a0001070002a0349a02c0a3f8007000fb0a80d03c1a0280070002a0341e02c0a0e40070002a0940f02c0a0540070003b00c0d03c0b0b00070002a03c6202c0a0001070002a035e302c0a054007
  | 7, 2, 10 => 0x2a0ec0d03c590a00070002a0f00b028130880070002a0340f028131300070002a11d0303c0b0280070002a0ec0d03c060a00070002a03c0b0d00a0540070002a0340f2d40a04de870006709c2a0340f02c107000270a9e70340f02c0a70002a03c6202c0a0540070002a0340f0680a0740070002a0340f798130740070002a0341102828080007001e50a80d03c0b04c0070002a0c80d01c0b0280070002a230500080b028007
  | 7, 2, 11 => 0x2a0940f02c0a04c0070002a0ec0d0780b04c0070002a034110287f0800070002a11c0d0f00b0280070006709c2a0340f02c1570006d15c0f0440a04c0070002a035ea0440a04c0070005403c0b028131540070002a0340f2dc0a7a40070002a0340b028b20800070002a03c0b2980a04c0070002a11c1e02c0a0880070002a0340a0541d080007000270a8320340f02c0a70000d03c0b028fe1540070000d03c0b02855000d07
  | 7, 2, 12 => 0x30340f02c0604c0070002a0345c3140a04c1670002a0340202813118007000270a80d02c0a0b02070000d03c3702c0a4800070000d03ce304c1d1540070002a02c0a080220001070002a0340f30c0a0001070000d03c0b04c55001eb70002a03544028131180070002a03c0b0293e0880070000d03c3c02c0a04c2d70003b03c0202c131540070002f0ec030340f02c0070006d0a80d0780b0280070002a0340f2400a320697
  | 7, 2, 13 => 0x2a034290440a04c0070002a0340f02ce30a00070002a03c9002813088697000ce0a80d03c230280070002a0340f1780a7b80070002a00c0d03c0b0001070002a0ec0d03cb60740070002a03c0b0d00a04c0070002a7b40d03c0b04c0070002a03c0b0680a0880070002a3980f3ac060280070002a0ec0d03c0b04c587000030340f02c5904c0070002a7b00d03c0b0280070002a03c6202c0a04c0070002a0340f02c2c000427
  | 7, 2, 14 => 0x2a11c0d03c900286970002a0340f02c13001f070002a00c0d03c0b0540070000d3440f02c0a0a00070002a0349b06c0a04c0070007a0344102c0a1a80070002a03411028131000070002a0340f6c0110280070000d03c0b028131543870002a02c0a054200880070002a0340f02c282780070002a0340f30c0a054007000270a80d03def02c0a70002a0340f3140a0001070002a0341e0680a04c0070002a0ec0d03cb704c007
  | 7, 2, 15 => 0xa80d0680a0800060002a3480d02c130800070002a0340f02c131086970000f02ce304c221540070000d03df3028131540070002a035f203c0b04c0070002a0340f06c0a04c0070002a0340b33c130800070002a0340b028c80800070002a0340b16c0a04c0070002a0340b2d40a04c167000270a80d03c060282870002a03c623140a04c0070002a0340f3140a0540070000009c2a0340f08c0a60002a7c40f0180a04c007
  | 7, 3, 0 => 0xcc0340f32c0a0001070002a034b90081104c007000470340f02ce3154007000873440f02c0a04c8670002a0ec0d03c110a00070002a0340f30c0a04c0070002a00811028130880070002a0340f029f5074007000270a80d0780b0281370002a0ec0d03c0b2f00070002a0340f02c13001f470002a0ec0d03c1d0001070002a51011028130880070a80d15c0f0440a0a00080002a0340f0440a1a80070002a0340f3ac11028007
  | 7, 3, 1 => 0xd0440a04c557e0007000270a80d03c0a2d81d70002a0340f0180a05c0070002a11c0d008110280070002a0ec0d03c0b2c80070002a03c0b029f70880070002a0340f7d80a04c0070002a0340f3140a04c0070002a0ec0d03c150740070002a11c0d510110280070002a5ac0d03c0b028007000ce0a80d02c0a080007001c30340f02c132780070008c00c0d03c0b04c0070002a034b902c130800070002a0340f02c0a438007
  | 7, 3, 2 => 0x2a0340f02dfb04c0070002a11c0f0281d088007000270a83b0340f02c2c70002a0ec0f02c220001070002a0349a02c0a0b0007000030340f02c1104c0070002a6340b028131d80070002a6bc0d0780b0280070002a0340f02c0a1a8387000030340f02c130001270002a2300202c0a0001070000d03c0a04cf51540070002a0340f028137e8007000270a80d03cb7028137000cc0340f32c0a0540070002a0349a7e40a04c007
  | 7, 3, 3 => 0x2a0c85703c0b0280070002a0ec0f02c150880070002a0347e02c0a04c0070000d03c0b028137fc2d70000d03c370440a04c0070000d03c110600a04c0070002a7c40202c0a04c0070002a0340b028207f80070002a0340f7f40a04c0070002a0340f4b00a04c6970000d02c450a40a04c0070000000c0f0080b04c0060002a7f00f02c0a04c0070002a0347c02c0a04c0070000d03c6e028131540070002a2300202c0a054007
  | 7, 3, 4 => 0x2a0ec0d03c0b3200070002a0345703c1a028007000000a80d07801028006000000a80d078110280060002a03c0b028138080070000d5e40f02c0a04c2d7000270a80d03c11028287000670a80d03c0b0a00070002a0340f02c0a8040070006d15c0f02c0a0b00070000d03c4102c0a04c387000270a80d03c0a0741070002a0340f8000a04c007000030340f02c130001670002a03cc002c3404c0070003b00c0d02c13080007
  | 7, 3, 5 => 0x2a0340f1780a0001070002a0340f02c0a81c0070002a0340f0440a3e8007000000340f1140a0a0006000270a80d0780b028007000000a83b0340f068006000270a80d03c0b028b270002a21c0d03c0b028d070002a0340f02813818007002050340f32c0a04c007000270a80d03c0a0541d70002a0340f028138100070002a0341e02c0a1d40070002a0343c02c0a42c0070002a0340b0281322c0070002a80c0d03c5904c007
  | 7, 3, 6 => 0x2a0340f0780a0740070007a00c0d03c0b04c0070002a0340f3000b04c0070002a0340f0282c1180070002a0340202c0a05c0070002a034dd028130800070006d5485703c0b0280070002a1240d0080b0280070002a0340b0a40a0b0007001520340f02c0a1540070000d03c1c028131540070002a0360a03c0b0280070002a034cb028280800070002a0340f8240a04c0070002a0340f02c0a001257002080a80d03c0b04c007
  | 7, 3, 7 => 0x2a03c1a02813088007000960340f02c0a04c0070002a0345703c780280070002a0340f0285f0740070002a0340b04c200004270002a0340b028134340070002a0349a02c0a83c0070002a1240d03c110280070002a0340f028138380070002a0340f0440a0020d7000ce0a83b0340f02c0070002a0340f1780a054007000270a80f02c0a088107000275742a0340f02c1370002a0340f8300a04c0070002a03c060281382c007
  | 7, 3, 8 => 0x2a03c1e02c0a0880070000d0f00b02813154007002130ec0d03c0b04c0070002a0342b02c0a2c80070002a3980f2200604c0070002a0ec5003c0202c0070002a0340f02c0a04e1270002a0340f02c010280070002a0340f8440a04c007000030340f02c130004270002a0345c02c0a4801670002a0340f02a100740070000d03c0b029091540070002a0345003c110280070002a0340f2dc0a0a0007000270a80f02c0a054227
  | 7, 3, 9 => 0x2a0340f02c0a8580070002a03c0b0285f0880070002a1780a04c200880070002a03c6202c0a4800070002a03c110282c0880070000009c2a0340f0680a6000270a8d20340f02c1370018700c0d03c0b04c0070002a0340f8540a04c007000470341e02c0a1540070000d1040b028130b4167000030340f02c130800070002a0340f1780a04c007000270a80d03c0b33c137000270a80d03c0b028c870002a0340f02c13850007
  | 7, 3, 10 => 0x2a0340a04c460001670002a0342b028130740070002a11c0d1780a0800070005403c0b028130002d70002a8680d03c0b028007002190a80d03c0b028007000ce09c2a0340f02c0a70000d02c0a08055000107000000340f02c1307c0060002a0340f02c138600070000d03c0b0293e154007000270a80d2e40f02c1370002a0340f02c0a6480070002a0340b02820000e470002a0361702c0a04c0070002a0340b34c0a04c007
  | 7, 3, 11 => 0xd03c0b88813154007002210a80d03c0b0280070002a0362003c0b04c0070002a0ec0d03ccb0a00070002a3980d0a40a04c0070002a11c0d3c80b0280070002a0340f87c0a04c0070002a0340f8780a04c0070000d03c90028131546970000d03e1d028281540070002a0340f8700a04c0070002a0340b06c0a04c0070002a0340f2201104c0070000d03c0b0680a1540070000d03e1b02c0a04c2d70002a2500f02c0a000867
  | 7, 3, 12 => 0x2a3980f0180a0001070002a03c0b3580a04c0070002a0ec0d2140b04c0070002a8940d03c0b04c4270002a0340f0440a2d80070002a0340f0281d1d40070a80d15c0f02c130004280002a0340f02c0a0b4d070002a0340f2d40a04c697002240340f02c131540070002a0340f88c0b0280070002a0ec0d03cdd04c0070002a0340f0680a5a40070000d03c3702c0a0b00070000d02c0a05420154007000fb0340f028130742d7
  | 7, 3, 13 => 0x2a3980f0180a0540070000d51011028131540070007a0344102c0a000107000030340f02ccb04c0070002a0ac0b02813088007000270ec030340f02c1370002a11c0f02c0a3e0007000d103c0b02813000867002280aa2703c0b0281370007a0a80d028131180070002a034900a40a04c6970002a03c11028224240070002a8980d03c0b0280070002a0345c03c1a0280070002a0340f5040a1d4007000270a83b0340b04c207
  | 7, 3, 14 => 0x2a0340f02c0a04c6470002a0351802c0a04c0070002a11c0d0ac0b0280070002a0340f2100a05c0070002a0345c0440a04c1670002a0340f0900b0280070002a0440a04c220001670002a0340f26c0a0b00070002a0340f7780a0a00070006d15c0b02813080007000fb03c0b028130882d70000d00811028131540070002a0340f8a80a04c0070002a0340f3140a4800070007a0944102c0a04c0070002a8a40d03c0b028007
  | 7, 3, 15 => 0x2a3480d03c0b0a00070002a11c0d0440a0001670a85703c0202c0a0001080002a0940f0440a04c0070002a0340b029ac0800070002a0340f02881074007000fb11c0d03c0b0282d7001460a80d1700b0281370002a0340f0287f0740070002a1500f02c0a0001070002a035e30440a04c0070002a03c0b028221d40070002a0340f02ccf0a0007000a115c0f02c0a04c0070007a0344102c0a0540070000d03c0b0281337c007
  | 7, 4, 0 => 0x2a1500f02c0a0540070002a8c00f02c0a04c0070002a0340a04c460800070002a2900f02c0a04c0070002a0ec0d03c0b000e470002a0340f8bc0b04c0070002a0ec0f0080b0001070002a0340f02c0a8b8007000270a80d03cdd0281370002a0340f8b40a04c0070002a21c0f028130748670002a0340f02c0a8b00070002a0340a04c463d4007000270a80d03ccb0282870002a0340f8ac0a04c0070000f0281307422154007
  | 7, 4, 1 => 0x2a2300202c0a14c0070002a0ec0f0080b0540070002a0340f0288e074007000270a80d03c0b04c4270002a0363203c0b0280070002a1240d03c040280070000d0dc0b028130001670002a0340b029b2080007000470340f0281d1540070007a0a811028130880070002a034b903c0b0a00070003b0340f02c550001070002a8c40f02c0a04c0070002a03c340440a04c007000e600c0d03c0b04c0070002a03c620440a04c007
  | 7, 4, 2 => 0xd03c6e028130002d70002a0340f028138d80070002a0340f02c0a000d070002a03c0b028810880070002a03c0b0287f0880070002a0940f02c0a04c3870000d03e35028131540070007a0a847034110280070002a0340f02c0a0e01070003b0340f02c151540070002a0340f02e3404c0070006709c2a0340f0441370002a0340f0680a0008670002a8cc0d03c0b028007000fb0a80d0780b0280070002a21c0f02ccf04c867
  | 7, 4, 3 => 0x270a80d03d9402c0a70002a0340f0040a04c0070002a0340f0440a04c0070002a1500f02c0a04c0070002a0340f02c0a0543870002a0340f028b63d40070002a0343702c0a04c1670002a0ec0d2680b04c0070002a2500d03c0a0740070002764c2a0340f02c0a70002a0340f02c040280070002a0340b0286a0800070002a8dc0f02c0a04c0070002a034eb02c0a0800070002a0341e02c0a0740070002a034b50440a04c167
  | 7, 4, 4 => 0x2a0340f38c130740070002a5840d03c0b028d070000d03ccb028138e80070002a0340f02c13001eb7000270a80d03c0b02a3970003b00c0d03c0b0a00070002a03c0b0288e0880070002a0440a04c200880070002a0340f2200b0b00070002a034aa03c0b0280070002a11c8703c0b028867000000a8490080b0280060004703c0b028221540070002a0340f30c0a3f80070002a0340f028288e00070002a0ec0d02c28080007
  | 7, 4, 5 => 0xd3440f028130740070000d03c0b1140a0001070002a0340f028138f80070002a11c0d0440a080007000270340f02c0a1541070002a0ec0d02c7f0800070002a8f40f1880b04c0070002a8f00f02c0a04c0070002a0340f04c1d278007000270a80d03c0b028e470002a00c0d03c1104c0070006d0ec5703c0b04c0070002a03c5a02c0a04c0070002a0340f0a40a0a00070002a0340f02c0a0023b70002a03c0602828000867
  | 7, 4, 6 => 0x2a0ec0d02c2904c0070000f02c450d00a04c0070000d0dc0b028130800070000d03c0b1140a054007000270340f02c0a054557000f700c0d03c0b04c0070000d03c1a028131540070002a0340f028f50001070002a0340f9080b0280070002a0340f9040a04c0070002a0340f02c0a04c3870002a2500f02c0a0880070002a03c90028280880070002a03c0b028139000070002a0363f0440a04c0070a80d008112100a04c008
  | 7, 4, 7 => 0xc0d03c0b000106000270a80d02c0a0a02070002a0345c02c0a0b01670002a0363d03c0b04c0070002a0340f028139100070000d03c1e02c0a1540070002a0340f0281390c007000270a80d2680b0281370002a7c4020440a04c0070002a03c0b38c130880070002a0340f7cc0a04c0070002a0340f1b80a0001070002a0340f028153d40070002a0340f02cb304c0070002a0340f068e10280070002a0ec0d03c13118007
  | 7, 4, 8 => 0x2a0340f02c0a04cbb7000ba0340f02c0a04c2d70002a0340f02c0a4dc0070002a0940f02c0a0b00070002a0340f02c0a9140070000d1780a04c201540070002a0c80d03c0a0740070002a11c0d03c0b38c0070002a0340f1b80a054007000030340f02c1307c0070002a0340f02c23028007000d103c0b028130880070000d03c110282c154007000030340f56c0b04c0070002a0340f02c28000427000a909c2a0340f02c0a7
  | 7, 4, 9 => 0x2a0349b0281308000700047034d103c0b0280070a80d008cb0440a04c0080000d03c0b1140a04c0070002a03429028130006970002f00c0d03c0b04c0070000000c0d03c0b0540060000d0f00b028130002d7000271b45703c0b0281370002a0340b028fa0800070002a0ec0d03c0b1a80070002a0ec0d03ceb02c0070002a11c0d03c0b278007000270a9a80340f02c1370000d03c0b0285f1540070002a0340f01c0b028007
  | 7, 4, 10 => 0x2a1240d02c0a0800070002a034020440a05c0070024900c0d03c0b04c0070002a0340f0440a4580070000d03c0b028139200070002a035440440a05c0070002a0340f02a47074007000bd00c0d03c0b04c0070002a03c0b0d00a0b00070002a0340f028133d40070002a03c6202c0a0b00070002a03411028137e00070002a0340f028139180070002a0340b029cd0800070002a230020440a04c007000270a80d02c0a1fc207
  | 7, 4, 11 => 0x270a80d03c0a04c4670002a0343c02c0a04c2d70002a6340b02815088007001570a80d03c0b028007000270a80d02c290281370002a0340f1b80a04c0070006709c2a0340f02c2c7000cc0a80d03c1a0280070024b0ec0d03c0b04c0070000d03c0b02a4a1540070002a0340b029ee0800070002a0340f3ac1a0280070002a0340f0180a0007770002a0340f0700a0001070002a0ec0f044130880070002a0340a0b01d080007
  | 7, 4, 12 => 0x24d0340f02c0a04c007000000a80d03c430280060002a0340f0680a0880070002a0940b0440a04c0070002a11c0d02c0a0e40070002a0340f2600b04c007000670a80d03c130740070002a0340f4b00a0a00070002a0340f0700a0540070002a0ec470340f0440070002a0345002c0a0800070002a2f82503c0b0280070000d03c0b028139300070002a0c80f02c0a0880070002a03450008110280070002a0340f7e40a04c007
  | 7, 4, 13 => 0x2a00c0d03c0b0b00070002a0343c02c0a0001070002a11c0d03c0a4c00070002a034570780b0280070000d0440a04c550001670002a0340f2a00a0a0007000270a80d03c0b0286a7000270a80d03ceb02c0a70002a02c0a0b0200880070002a0340f30c0a0b00070003b0340f0dc0b04c007000000a80d03c0a1300060002a3980f028133040070002a0340f028289380070002a0340f044010280070000d0ac0b02813154007
  | 7, 4, 14 => 0x670a80f02c130880070002a0340f02e5204c007000030340f02c130006970002a5480d03c0b0280070002a0ec0d03c0b3e40070002a0340f0700a04c0070000d03c0b02875154007000000a83b0341e02c0060002a9440202c0a04c0070002a0340f3140a0b0007000270a83b0340f02c2870002a0349a02c0a0a00070002a0340f0680a1540070002a0340f028139400070002a93c0f028139380070002a0341e02813074007
  | 7, 4, 15 => 0x2a03c0602828088007000ce09c2a0340f0440a7000673382a0340f02c0070002a0ec0d03c0b3e80070002a0340202c0a14c0070002a2f80d03c0b0280070002a4fc0d03c0b0280070002a1880b028130001670002a0348802c130800070020300c0d03c0b04c007000030357703c0b04c0070002a0340f0680a1300070002a0343c02c0a054007000e20a80d03c1a0280070002a0340f02c0a94c007000270a80f0440a04c227
  | 7, 5, 0 => 0x2a0780b028130880070345703c0b028000b41080002a0ec0d03c2c0740070002a0ec490340f02c0070002a0340b028b60800070002a0340f2400a1a41070002a21c9a02c0a04c8670002a0340f0440a14c0070007a0341102813154007000000a80d0781a028006000270a8470340f0440a70002a3980f0d00a04c007000670a8470340f02c0070002a0ec0d03c9b04c0070006d15c0f02c0a0a00070002a8685403c0b028007
  | 7, 5, 1 => 0x2a0340b0a40a0a00070002a0340f2400a0546970002a03c113580a04c0070002a0343c02c0a04c0070002a0340b0294c0800070002a9500d03c0b04c0070002a02c0a080224240070000d03c0b02881154007000270340f0dc0b0281370000d1040b02813000387001c209c2a0340f02c0a7000cc0340f32c0a0b00070000d03c0b0287f1540070002a0340f0440a4800070002a11c0d03d330280070002a0bc030340f02c007
  | 7, 5, 2 => 0xd0440a04c201540070000009c2a0341e02c0a60002a2300202c0a0b00070002a0340f02c0a7840070000d03c0b38c550001070002a03cb702813088007000270a80d7180f02c1370002a0340f029500740070002a03c0a2d81d0880070002a0080b028139600070000d03c0b0281395e5670008703c0b028131548670002a03c0b028139540070002a0ec0d1400f02c0070002a03c900d00a04c6970002a0340f02828118007
  | 7, 5, 3 => 0xd03c0b38c15154007000270a80d03c0b028fa70002a0940b028130800070002a0340f08c0a04c0070002a0340f028b20740070002a034c5028130001670002a0ec0f02c2c0880070002a11c0d03cb70280070002a0340f9680b04c0070002a0ed0403c0b04c0070002a034020440a0001070002a0340f02c0a9640070002a0344102c0a04c3870000d03c0b0288e1540070002a0345003c190280070002a035440440a000107
  | 7, 5, 4 => 0x2a0340f02e5c04c007000940340f02c0a1540070000d03c90028281540070002a1880b028130800070002a034020440a0540070002a0340f02e2204c0070002a0340f1041a0280070002a230020700a04c0070007a0a80d0440a1a80070002a035440440a0540070002a0340f8740a0a0007000270a80d03c9b0281370002a0340f02c1a0280070002a0340f02de604c0070002a0340f96c0a04c0070002a0340f02c19028007
  | 7, 5, 5 => 0x2a03c0a0541d088007000270a80d1400f02c0a70006709c2a0340b04c2070003b0340f02c139740070002a0345c02c0a0582670002a4e00d03c0b0280070002a0340f2d40a0a00070000d3449a02c0a04c0070002a03c11028280880070002a0341e02c0a5a40070002a8900d03c0b04c0070002a0345e029ee080007000270a80d03c0a0b01d7000270a8490340f02c0a70002a03c0a074220001070002a02c3402813080007
  | 7, 5, 6 => 0x2a034bf028130800070002a21c0d03c1a0280070002a0340f02c139840070002a0ec0d03c0b2d80070002a0340f02e6004c0070002a0340f02c780280070002a034900a40a0a00070002a0340f1780a0b00070000d03c0b04c9e1540070002a0345c0780b0280070007a034410440a04c0070002a0340b0281397e5e70002a03c0b028b20880070002a0340f0296a118007000270a80d75c0f02c0a70002a03c0202c13278007
  | 7, 5, 7 => 0x2a0366402c0a04c0070002a034c302813080007000cc0340f32c0a4f80070002a1500f0440a04c0070002a3480d03c130740070000d03c3702c0a0a0007000270a80f02c0a0b02270002a0356c02813074007002630340f02c0a04c0070002a0ec0f02c224240070002a0340f0440a3f80070002a0340f33c130740070006d00c0d03c0b04c0070002a0340f028c80740070002a0340f0440a000d070002a0366202c0a04c007
  | 7, 5, 8 => 0x2a0080b028130026870002a03411028170001670003b0340f04413154007000ce0a80d03c0a0740070002a0340f1b80a99c0070002a0340f2401a0280070002a034c5028130800070002a034b903c130740070007a0344102c0a04c3870002a0ec0d1700b04c167001e20a80d9980b0281370002a0ec0f0081104c0070000d03c0b994131540070002a00c0d02c130800070002a0340f02c0a0000970002a7c40f3a80a04c007
  | 7, 5, 9 => 0x2a0340f00819028007000000a80f0680a0880060002a3480f02c130880070002a0354403c1a0280070002a0340f26c0a0a00070002a0340f0440a04c3870002a0345e0440a04c007000320340f02c0a1540070002a11c0d03d410280070002a03c0b33c130880070002a03c0b028c80880070002a0340f02c0a7d40070002a0ec2503c0b04c0070002a0340f02e690280070002a0340f0281d0016f7000270a80d03c8802c137
  | 7, 5, 10 => 0x2a2e40f02c130880070002a0ec0d04c1d0800070002a11c0d03c0b33c0070002a0340f3a80a05c0070000d03e6d02c0a04c0070000d9b00f02c0a04c007000270a80d03c0b028b670002a0341e02c0a0008670002a0ec0f02c3404c0070002a0340f0700a14c0070002a0340f9ac0b0280070002a0340f8d40a04c0070002a0340f02c0a9a80070002a0340f0081a0280070002a0340f02c0a0e40070002a0ec0f1880b04c007
  | 7, 5, 11 => 0x22500c0d03c0b04c0070002a0340f9c00a04c007000ba0344102c0a04c0070002a21c0f02c0a3e88670002a0ec0d03c0b04d0c70003b00c0d03c130740070002a03411028139bc007000e50340f02c0a04c0070000d02c0a0b020154007000ce0a80f02c0a088007000cc034cb028130800070000d03d8132c0a04c0070007a0a80d0440a05c007000270a80f02c0a0890970002a348470340f02c0070002a0366e02c0a04c007
  | 7, 5, 12 => 0x2a0340f02c0a9d00070002a035440440a4580070000d03c450440a04c0070002a0345e02820000107000270340f0440a04c5570002a0367303c0b04c007000670340f02c131540070002a0340f02c0a9c8007001871940d03c0b0280070002a03c34028130006970002a0ec0d03cbf04c0070002a11c0d2e40f02c0070002a21c0f26c0a04c8670002a0340f9c40b0280070002a11c0d03d450280070002a11c0f02c0a088007
  | 7, 5, 13 => 0x3b00c0f02c13088007000270a80f1880b0281370002a03411028170800070002a0340f0640a04c0070002a0345e02815080007000000343702c0a04c1660002a0340f0680a0002d70002a3980f0180a0b00070002a0ec0b04c200880070002a0ec0d03cc304c0070000d03c0602828154007000f30a80d0440a04c0070002a0340b02916080007000270a82503c0b0281370002a2680b028130008670000d9d40f02c0a04c007
  | 7, 5, 14 => 0x2a0340f2200b0a00070002a0340f04c1d0004270002a0340f02e7904c0070002a03411028130b4167002780340f028139dc007000270a80d028130742070002a0340f02c0a9d80070002a1500f1b80a04c0070000d0780b02813154007000ce09c2a0340f08c0a70002a0ec470340b0800070007a0344102c0a0b0007000270a80f02c340281370002a6a80d03c0b04c0070002a0ec0d03cc504c0070002a0340f02c0a600007
  | 7, 5, 15 => 0x2a0367b02c0a04c0070002a0340f02c0a9e80070002a0340f2400a1a47770002a03ccb028280880070002700c0d03c0b04c0070000d03cb7028131540070002a11c0d0680a0800070002a1500f02c0a0b00070000d03c0a2d81d1540070002a0340f02c0a6200070002a0340f4981a0280070014d0a80d03c0b04c0070000000c0d03c1104c0060002a0340f0780b0280070003b00c470340f02c0070a80d03c0b0282d218108
  | 7, 6, 0 => 0x2a6341102813088007000cc0ec0d03ccb04c0070002a0340f02c0a8400070002a034020700a04c0070002a034f202c0a04c0070002a0340f1e00a04c0070002a0367d028133d40070002a0ec0f0080b0b00070002a0340f9f00a04c0070002a0342b02c0a0001070002a03cdd02813088007000270a80d03cbf0281370002a0c80f02c060280070005703c0b028130005670a80d03c0232c0a0a00080002a0345e02813080007
  | 7, 6, 1 => 0x270a8030340f02c137000ce09c2a0340b0282070002a03411028130028070002a5480d03c110280070002a0342b02c0a0540070002a03c0b04c220004270002a11c0d03cdd0280070027f0340f02c0a04c007000270a80b02813080227000270a80d03cc30281370002a0340f068060280070002a03411028000581070002a0340f02c130027e7000fb0340f02c0a0b41070002a0ec0d3c40b0540070003b0340f02c2c154007
  | 7, 6, 2 => 0x2a0340b028530800070a80d0080b028280001680000d03c0a07455000107000270a8470340b0282070002a0345c02c0a0a01670002a0361c028130800070002a0340f02c0a9280070002a03411028150001670002a2303b0080b04c007000270a80d03cc5028137000fb0340f02c0a0542d70002a0340f02c0a0b03870002a0340fa040b04c0070002a0340f0281d000e470002a0340f6e40b04c0070002a0ec0d03c0b108107
  | 7, 6, 3 => 0xd03c0a0541d1540070a8570080b0440a04c0080007a0a80d0440a000107000030340f02c3504c007002850a88703c0b0281370002a0340b029200800070002a0940f02c0a0a00070a80d15c0f0440a05c0080002a0368403c0b0280070002a0340b028200007770002a0ec0d03c0b4580070002a0340b02813a0c007000cc0a80d0780b0280070002a0340f02e8204c0070000d03c11028281540070002a11c0d03c0b000427
  | 7, 6, 4 => 0x2a03c0b0d00a0a00070002a0340f02828a240070002a0341e02c0a0880070002a0340f0680a0012570002a03c6202c0a0a00070002a0ec0202c1104c0070002a0340f2dc0a1a80070002a0342b02c0a04c0070002a03d97028130880070002a0340f02c0aa200070002a0ec0d03c1105c0070002a0340f02c0a04e8770000d03c0b028b21540070002aa180d03c0b04c0070002a0340f0440a4240070007a0a8250440a04c007
  | 7, 6, 5 => 0xa80d03c01028006000273300d03ccb0281370000f02c0a088550001070002a2300d03c1a0280070002a11c0d078010280070002a11c0d078110280070002a0340a0a01d0800070002a0361b02c0a04c1670002a0340f028ee0740070002a03c0b02822000e47000f315c0f02c0a04c007000270a83b0340f04c1d70007a0a80d0440a0540070002a0343c0440a04c0070002a0349a028130740070002a1503c02c0a04c007
  | 7, 6, 6 => 0x2a0ec470340f0680070002a0340b0440a04c3870002a0340f68c0a04c0070002a0341e02c0a1540070002a0ec0202c130001670002a0340f02c0a1d40070006709c2a0340f02c2870002a5900d03c1a0280070002a0362a028130800070002a21c0f02c0a2181070000d03c0b1140a0b00070002a5840d03c1a028007000000343c02c0a04c2d6000270340f02c0a0b05570002a8a40d02c0a0800070002aa280202c0a04c007
  | 7, 6, 7 => 0x2a03c0202ccf04c0070020809c2a0340f02c1370002a2500d03c430280070002a0359d02c0a04c1670002a03411028200001070002a0340a1fc1d0800070002a21c0f02c0a054867000270a88c0080b0281370002a0340f0281359c6970000d03c0b45c0a04c0070002a0340f0440a4f80070002a0ec0d03c5e04c0070000f02c0a054221540070006d15c0f028130740070002a0340f0282c3d40070002a0368b02c0a04c007
  | 7, 6, 8 => 0x2a39806028130800070002a02c0a0a0200880070002a0340f30c0a0a00070000d03c0b33c131540070002a3480f0080b04c0070000d03c0b028c81540070002a0ec0d46c0b04c007000270a83b03c0b04c2270002a2680b028130880070000d5944102c0a04c007000270a80d03c0b0291670002a0340f1b80a0b00070007a0a80d0440a04c0070002a0368c02c0a04c0070002a0340f068010280070002a0340f06811028007
  | 7, 6, 9 => 0x2a0340f02c0a1fc0070002a11c0d2680b0280070002a00c0d03c0b0a00070002a0340b028155380070006d3485703c0b04c007000270a80d03c110281770002a0340f02c0aa3c0070002a0342902813074007000000a80d06c0a04c0060002a0340fa380a04c007000000340f0680a154006000d20340f02c13154007000ce09c2a0ec0d03c0b70002a03c0b02a8d0880070000000c0d03c0b0b00060002a0341102815080007
  | 7, 6, 10 => 0xd03c1138c131540070002a02c0a1fc200880070000d03e1d02813a500070002a0347c02c0a1d40070002a0342b2400a04c0070000d2e40f02c131540070002a0340b8d0130800070029315c0f02c0a04c007000cc0340f028138e00070002a0ec0d03c0b14c0070002a0340f3140a0a00070002a0340fa480a04c0070002a0340f02c0aa440070002a0340f0680a000167000270a83b11c0d03c0b70002a0341102813a40007
  | 7, 6, 11 => 0x2a03411028130800070002a1500b028130800070002a3f40d03c0b04c007000270a8470340f0680a70002a0340f02c9e0001070006d11c5703c0b0280070002a1240d0780b0280070002a21c0f30c0a04c8670002a0340b028fe0800070002a03411028133d40070002a0340f02ce30001070002a0340b02820000d070002a0ec0d03c0b4800070002a03c900d00a0a00070002a0340b0a40a320007000ce0340f02c0a154007
  | 7, 6, 12 => 0x2a034500780b0280070002a0340f02c0a0e0b070002a03c0a04c460880070002a03411028130025e70007a0a80d03c1a0280070002a0340f02ce30540070002a02c29028130880070002a0ec6f03c0b04c007000000bc030340f02c0060002a0340f02813a580070002a03c0b02813a540070000d3440f02c0a000107000270a80d03c5e0281370002a0340f0700a0b00070002a0340f0286a0740070002a0340f3ac0a074007
  | 7, 6, 13 => 0x1601940d03c0b0280070002a0369802c0a04c0070002a0340f02c0a4080070000d3440f02c0a0540070003b0340b04c20154007000cc0340f32c0a0a00070000d1040b028136b40070002a0ec0d03c0b04cf070002a036970440a04c0070002a034250440a04c0070002a0340f02c0a5a80070002a0340f02c152780070002a11c0d03c74028007000e60340f1140a04c0070002a0ec0202c130800070002a0ec0d03c28074007
  | 7, 6, 14 => 0x2a2300202c0a0a0007000270a80d03c0b0285370002a0340b028130803870002a0ec0d03c110001070006d03c0b02813a70007000fb00c0d03c0b04c0070002a03c0b028134840070002a0343c1b80a04c0070002a034410780b0280070002a03c0b02813a6c8670a80d15c0f0440a0001080002a11c0d03c0a1180070002a0340f02c0aa680070002a11c0d02c29028007002990a80d0440a04c0070003b00c0f0080b04c007
  | 7, 6, 15 => 0x2a0340f0440a9a80070002a0ec0d03c110540070002a3983b03c0604c0070002a0340f02c13a7c0070002a0ec0f02c28088007000270a80d03c0b0292070002a0340fa780a04c0070002a0343c02c0a0b0007000030340f02c130740070002a0340f220060a00070002a0340f02813a74007000000344102c0a04c3860002a03c0b0286a0880070002a0ec0d0080b0540070002a03ceb02c0a0880070000d03c901140a04c697
  | 7, 7, 0 => 0xa80d15c0f02c0a000d080000d3440f30c0a04c0070002a03ea502c0a04c0070007a0ec0d1040b04c0070000d03cdd02813154007002a40a80d03c0b0281370002a03c0b02813a8c0070002a21c0d0780b0280070002a036a20440a04c0070000d03ccb028281540070002a0340b02813a840070002a0340f0281da800070000d3440f02c0a04c007001870a80d03c1a0280070000d03c37028130740070002a0340f0680a080007
  | 7, 7, 1 => 0x1ba0340b02813a9c0070000d03c0b04c550004270000d02c45028130800070002a0ec0d03c0b3f80070002a0340f02e6504c007000270340b028130805570002a0ec0d03c0b000d07000000a80d03c040280060002a11c0f0440a088007001e20a80d0440a04c0070002a03c0202c130004270000d03c0b02aa61540070002a0340f2480a0a0007000000a80d0780a074006000270a80d03c0a0a01d70002a11c0d4f40b028007
  | 7, 7, 2 => 0x270a80d03c11028107000670a80d03c0b0001070002a0340f1780a0a00070002a0340f02c0a2880070002a79c0d03c0b0280070002a0340a04cf50800070002a0341e2400b0280070002a0340f02c0a002aa70002a0340f028fa0740070002a0ec5403c0b04c0070002a036a902c0a04c0070002a0ec0d4ac0b04c0070002a0ec0d03d2a04c0070002a0ec0d03d2904c0070000d03c0b02855aa00070002a0340f2400a0b0697
  | 7, 7, 3 => 0x2a0340f32c0a4f80070002a0340f02ead04c0070002a0340fab00a04c007000270a80f02c0a0a02270002a036ab02c0a04c0070002a0340f02ccf3e80070002a0340f028170740070002a0346e028130800070002a1240d03c0a0740070002a0340f0680a000d070000d03cec02c0a04c007000270a80d0080b0281570002a0340b028130e40070002a03d90028280880070002a0358d02c0a0540070000f0dc0b02813088007
  | 7, 7, 4 => 0x2a035440440a0b00070002a0340f32c1a0280070002a0340f02c0a91c0070000000c0d02c130800060002a0340f1780a1fc0070002a0342b0180a04c0070002a0340f028134c00070002a0341e0080b0280070002a0340f26ccf04c007000000a81e02c0a0880060000d03c0b38c2c1540070002a035440780b028007000270a80d03c11028157000270a8e603c06028137000470340f0dc0b028007000670a80d03c0b054007
  | 7, 7, 5 => 0x2a0340f7bc0b028007000270a80d03c0b028d070003b0340f02c1307c0070002a0340f028289dc0070002a03c9b028130880070000d03c0b4b00a04c2d70000d03c0b02855000e470002a0340f078010280070002a0340f078110280070002a03c0b028fa0880070002a0340f02c0a001cf70000d03c0b028133bc007000271e80d1040b0281370002a034020440a0b00070002a0ec0d03c0b04c3870002a0345003c0a074007
  | 7, 7, 6 => 0x2a0340f02813a26af70002a5480d02c0a0800070002a0341c02813080007000000a80d03c230280060000dab80b028137e00070002a0ec0d03c0b4b80070002a11c0d03c9b0280070002a03c0b028170880070002a03c0a0b01d088007000270a85403c0b0281370002a0940f2dc0a04c0070002a1240f02c0a0880070002a0340f0440a17c0070002a1500f02c0a17c0070002a0340f2dc0a000107000270a80d03c0b028fe7
  | 7, 7, 7 => 0x2a0340f02c0aac40070003b0340f02c4504c007000270ec0d03c0b04c5570002a0341e02c0a0002d70000d2680b028131540070002a034b91400f02c0070002a3982b0180a04c0070002a3980d03c1a0280070002a03dd6028130880070002a0340f4cc0a04c0070002a1400f02c0a0880070002a0340f2dc0a0540070002a0340b02a53080007000270a83b03c0202c1370002a0340f02c0aac00070002a7900202c0a04c007
  | 7, 7, 8 => 0x270a80d03e410281370002a0349c0780b0280070002a0340b02820424007002b8adc0d03c0b0281370000d03c0b69c131540070005703c0b02813ad80070002a0ec0d03c133d40070002a0356502c0a0540070002a0340fad40a04c0070002a0340f02c0aad00070002a0c80d03c900280070002a03411028130003870002a0340facc0a04c0070002a0340fac80a04c0070002a0340f220130740070000d02c0a0a020154007
  | 7, 7, 9 => 0x2a3980f0180a0a00070000d03c45028130006970002a11d0403c0b0280070002a0342b0440a04c0070002a0340f02c0a0009f7002bd00c0d03c0b04c0070002a0340f2dc0a04c0070002a0340b02813af0007000000a80d0900b0280060002a0ec0d03c6e04c0070000d02c0a1fc201540070002a0ec0d3c41104c007002bb0ec0d03c0b04c0070002a0340f3a40a04c0070002a03cc3028130008670002a03c0b02813aeab97
  | 8, 0, 0 => 0x2a21c0d03c0b028150020000a80d03d5b02813074008000000a80d03c0a07400041c000a9520345703c0b0280080002a0340f02cbf028130020001e80d03c0b028131540080002a0340f02c0a04c00b020000a80d1400f02c0a04c0080002a21c0d03c0b028000420000a80f02c0aafc13088008000000a83b0340f02c2c001c000a80d03ebe02c0a04c0080002a0340f02c0a04e570020000a80d15c0f02c0a0b00080002a0340b02813074200020000a80d03c1102813118008
  | 8, 0, 1 => 0x9c2a0340f02c0a0b1c000002a03c0b028220001070002a0354403c0b028000420000340f02c0a04c201540080002a03c9002c34028130020000a80d03c11028130008680002a0340f2400b028150020000a80d03c0b02813a9c0080002a0340f0dc0b028130020000a80d03cb50440a04c0080002a0340f02cc50281300200009c2a0340f02c0a0a00080002a0340f2400b028000420000002a0340f028150740070002a0340f02cc3028130020000002a0340f0440a0a0007
  | 8, 0, 2 => 0xa80d03c0b33c13001c005802a11c0d03c0b028008000cc0340f02ccb028130020000a80d03c0b028b604c0080002a0340f0080b028150020000a83b0340f02c130740080002a11c0d03d5b02c0a0020000002a03c0b028150880070007a0a80d03c0b0286a0020000a80d5100f02c0a0540080002a21c0d03cc3028130020000a80f02c0a04c22750008000fb0a83b0340f02c130020000a80d03c0202c0a000108001870340f02c0a04c550020000a80f56c0b02813088008
  | 8, 0, 3 => 0xd03c0b32c0a04c5500200009cfb0a80d03c0b0281380006d0345703c0b028130020000a80d03c0b02813b04008000fb0a80d03c0b0285f002000000ce0a80d03c0b0280070002a0357703c0a04c1d0020000002a034b903c0b04c0070002a0345c03c0b0282c0020000a80d03c0b028000b41080002a0340f02813074001a60000a80d03c8802c0604c0080007a0340f1040b028130020000a80d03c0b02813a6c008000000002a0340f0680a0018000002a3480d03c0b04c007
  | 8, 0, 4 => 0xec030340f02c13001c000a80d03c0b02813b080080002a11c650340f02c0a0020000a80d03c5e02c0a04c0080002a0340f02c0a04eba0020000a97703c0b028130880080002a11c0d03c0b0680a0020000002a0ec0d02c130800070002a03c0b02813088001a60000a80d03c0b028130005680002a0345702c0a04c200020000a80d03c0b2480a04c008000270a80d03c0b028130760000a80d03c0b028138e80080002a0340f02c0a054000b60000a80d03c0b0440a05c008
  | 8, 0, 5 => 0xa80d03cdd02813001c000002a0340f32c0a0a0007002780a80d03c0a04c1d0020000a80d1700b028130001680002a0340f02c0a04e6f0020000a80d03c0b0180a0540080002a0340fb100b028130020003302a0340f0440a04c0080002a0340f02c0a0b00021a0000a80d9f40f02c0a04c0080002a11c0d5dc0f02c0a0020000a80d03c0b0180a0001080002a0340f02c0a04c00b0e0003980d03c0b028131540080002a11c0d03c0b028001a60000a80f6400b02813088008
  | 8, 0, 6 => 0x2a0340f02c0a04e5f0020000a80d03c0b028280740080002a0ec0d15c0f02c130020000a88c0340f02c0a0001080002a0340f0440a04c550020003ec2a0340f02c0a0a0008000000a80d03c0b04c00109c003cc2a0340f02c0a04c008001950a80d03c0b02813002000000270a80d02c0a04c2070002a0354403c0b029160020000a80d03c11028130880080002a0340f02c0ab14130020000a8470340b028130800080002a0340f9980b028130020000a80d03c0b028139dc008
  | 8, 0, 7 => 0x2a0340f02c11028150020000a8e603c0b0180a04c0080000d03d5b02c0a04c550020000000d03c0b028550001070002a0345c02c0a04c200020000002a0340f02c0a000e470002a0340f02c11028000420000a9f10340f02c0a04c0080002a0340b0296904c2000200009c2aadc0d03c0b0281380002a0357703cdd028130020000a88c0340f02c0a0540080002a0340f02c0a04c2d05a0001b42a0340f028130740080006709c2a0340f02c130020000aabd0ec0d03c0b04c008
  | 8, 0, 8 => 0x2b80a80d03c0b02813002000000270a83b0340f02c137000000a80d2680b02813001c001b42a11c0d03c0b0280080002a0340f02c0a0540005a00009c2a0345703c0b0281380002a0ec470340f02c130020000a9640340f02c0a04c0080002a0340f02c0a04c00a020008a0270a80d03c0b028138000000340f02c0a05455001c000a9610340f02c0a04c008002930a80d03c0b028130020001b42a03c0b028130880080002a0340f02c0a000160420000a98d03c0b02813088008
  | 8, 0, 9 => 0x270a80d89c0f02c0a04e0000a83b0340f02d6904c0080002a0340b028130800021a0000a8470340f0780b0280080002a0340f02c0a0b0220020000a80d4100f02c0a04c008000000a80d02c0a1fc20001c001e82a0340f02c0a0540080002a0340f0f00b028130020000006d15c0f02c0a04c0070002a0340f10411028130020000a8470340f0680a04c0080007a0a82503c0b028130020001e82a0340f02c0a000108000cc0a80d03c0b0282c0020000002a0340b02828080007
  | 8, 0, 10 => 0x2a0340f02c0a04e0b0020000357703c0b028131540080002a0340f02c0a04d670020000340f02c0a04c550006980000d03c0b32c0a04c000b600009c2a0340f02ca80281380002a0ec0d1700f02c130020000a80d03c0b02820000108000000a80d03c0a04c46001c0009c2a11c0d03c0b0281380002a0340f02c0a0b0550020000a8870340f0440a04c008000000a80d02c2902813001c003302a0340f32c0a04c008000ce09c2a0340f02c0a04e0000a8870340f02c0a3f8008
  | 8, 0, 11 => 0x2a0354403c11028130020000a80d03c0b028133d4008000270a80d03c0b0296904e0000a80d03c0b028133040080002ab1c0d03c0b028130020000002a0ec0d03c0b0a00070002a0340f02c0a089090020000a80d15c0f02c0a0a00080002a6bc470340f02c0a0020000002a0340f3ac0b0280070002a0340f02c0a04e900020000340f02c0a04c557240080002a0340f24011028130020000a80db180f02c0a04c008000270a80d03c0a04c1d0020000a80d03c0b02815080008
  | 8, 0, 12 => 0x2a11c0d03c0b028750020000a80d03c0b2100a04c008000ce09c2a0340f02c0a0020000a80d03c0b32c0a0001080002a0369703c0b028130020000a83b0340f02c130008680002a0342503c0b028130020000002a11c0d03c11028007000270a80d1700f02c0a04e0000a80d03c0b1b80a04c0080002a0340f02c0a04c0097a00009c2a03c0b02813088008001870a80d03cbf028130020000a80d03c020440a04c008000cc0a80d03c0b0293e0020000002a03c1102813088007
  | 8, 0, 13 => 0x2a0340f02c0a04ec80020000a88c0340f02c0a14c008000000002a0341e02c0a0018000a80d03c11028130002d80002a0340f02c0a04c00342000000270a80d03c0b0282870002a0357903c0b028130020000a80d03c0b02813001e880002a0340f1040b0282c0020000a80d03c0b32c0a054008000000340f0dc0b02813001c000a80d03c0b0d00a04c0080002a0340f1880b028130020000a80d03c0b028137fc008000270a8470340f02c0a002000a642a0340f02c0a04c008
  | 8, 0, 14 => 0x2a0340b02813080220020007882a0340f02c0a04c008000270a80d03c0b0281321a0000a8e60340f02c0a0540080002a21c0d03c0b0282c0020000002a0340f26c0a04c0070002a0340f02c0a04eb60020000a80d03ec40440a04c008000000a80d03c0b028fa001c000a80da880f02c0a04c0080002a0340fb240b028130020000a8e60340f02c0a0001080000d03c9002c45028130020000a80d03c0b0700a04c008000cc0a80d02c0a04c200020000a80d03d8102c0a04c008
  | 8, 0, 15 => 0x2a0340f0080b0282c0020000002a03c0b0282c0880070002a0354403c0b0282c002000b302a0340f02c0a04c0080002a0340f02c0a04ecb0020000a80d03eca02c0a04c0080002a0344102c0a04c0005a0000a80d03c060440a04c0080002a03c0b028130898f0020000a80d1700f02c0a0a00080002a0340f2400b0282c0020000002a0345003c0b0280070002a0340b02813080550020000002a0340f0282c074007000000a8490340f02c0a001c001b40d03c0b02813154008
  | 8, 1, 0 => 0xa80d03c0b028b6001c000a80d03c0b028280008680002a0ec0d03c0b04c220020000a80d03d9d02c0a04c0080002a2300d03c11028130020000a80d03c0b02abf04c0080002a2300d0080b028130020000002a0340f2200b04c007000fb0a80d03c0a04c1d0020000a80d03c5e028130800080007a0a80d1040b028130020003302a0ec0d03c0b04c0080002a0340f86c0b028130020000a80d03c9002c0a04c6980002a7c40d03c1102813002000b342a0340f02c0a04c008
  | 8, 1, 1 => 0xfb0a8470340f02c0a0020000a85703c0b028130008680002a03c0b02813074220020000a80d03c2b02c0a04c0080002a0340202c0a04c0005a0000002a0345c02c0a04c1670002a0ec0d03cf102c130020000a80d1040b02813080008000fb0a80f02c0a04c220020000a83b0340f02c131540080002a3980d03c90028130020000002a03c0b028224240070002a0340202c11028130020000a80d03c0b0282c0002d80002a0354402c11028130020000a80d03c0b02813000388
  | 8, 1, 2 => 0xa80f02c3402813001c000a80d9440f02c0a04c008001600a80d03c0b028130020000002a03c6202c0a04c007000270a80d03c0b0281308a0000a8870340b02813080008001460a80d03c0b0281300200009c0d03c0b028131540080002a11c0d03c0b0281d0020000a80d03c0b028137500080002a0340b02813082a70020000a9520340f02c0a04c008000000a82503c0b02813001c000a80d03c1102813000168000000340f0440a04c55001c0009ccc0a80d03c0b028138
  | 8, 1, 3 => 0x2a0354402c0a04c200020000a86f0340f02c0a04c0080002ab380d03c0b028130020000a80d03c0b028150006980002a11c0d0780b028130020000002a0340f2fc0a04c0070002a0ec0d03c0b04c9e0020000a80d2400b028130800080002a0340f02c0a000690420000a80d03c0b1140a04c0080007a0a80d03c110281300200009c2a0340f02c0a04c5580000019c270a80d03c0b04dc002342a0340f02c0a04c008000000a80d0281307420001c000a80d03c0b0180a0b0008
  | 8, 1, 4 => 0xcc0a80d03c0b028280020000aa4f0340f02813074008001870a80d03c11028130020000002a11c0d02c0a0800070002a0340f02c1a028130020000a80d03c11028130800080002a2300d03c0b0282c0020000002a0340f3140a04c007000000a8030340f02c13001c000a80d03c0b028139600080007a0a80d03c0b028130e20000340f02c0a04c550025680002a0340202c0a04c200020000a83b0340f1040b04c008000000a80b0281308022001c000002a0340f30c0a04c007
  | 8, 1, 5 => 0x2a0345e02c0a04c200020000002a0ec0d03c130740070002a0340f02c0a04dc90020000a80db3c0f02c0a04c0080002a3980d03c06028130020000a80d03c0b0440a0b00080002a0340f02c0a0a0220020000a88c0340f0700a04c0080002a0340f6400b028130020000a80d15c0f028130740080002a0ec870340f02c130020000a80d03c112100a04c0080002a03c0b02813088760020000a80d03c0a04c1d002af80002a1940d03c0b028130020000a80d03c0b02813538008
  | 8, 1, 6 => 0x2a0345403c0b028130020000a85703c0b02813088008000000a88c0080b02813001c000a80db440f02c0a04c0080002a0340f02dcb028130020000a8d20345703c0b04c0080002a0ec0d03c9002c130020000a80d03c0b0282c0001680002a0340f02c0a0a0550020000a80d03ed002c0a04c008000270a80d03c4102c0a04e0000000d03c0b0282c154007000ba0a80d03c0b02813002000000cc0340f32c0a04c0070002a0340f0440a04c007a20000a80d02c0a04c200002d8
  | 8, 1, 7 => 0x2780a80d03c0b028130020000a80d03ed202c0a04c008000000a83b11c0d03c0b001c000a8470340f028130740080002a0340f2400a04c001a60001b42a0340f02c0a000108000000a80d03c1102817001c001e82a0340f02c0a0b0008000270a8870340f02c0a04e0000a80d03c0a04c1d9380080002a11c0d15c0f02c0a0020000a83b0340f0080b04c008000000a83b03c0b04c22001c000a9580ec0d03c0b04c0080002a0ec0d5100f02c130020000a80d03ccb0440a04c008
  | 8, 1, 8 => 0x2d50a80d03c0b028130020000340f02c0a04c1d154008000000a80d03c5e02813001c000a80d03c0b02813a70008000000a8470340f0680a001c0009c2a0340f2400b0281380002a3980d03c11028130020003ec0d03c0b028131540080002a0340b0281397c20002000b502a0340f02c0a04c0080002a0340b0440a04c0005a0001b42a0340f02c0a0540080002a0340f02c0a04c009a20000a80d02c06028130800080000009c2a0340f02813075c000a80db4c0f02c0a04c008
  | 8, 1, 9 => 0x2a0345c03c0a04c1d002000000ce09c2a0340f02c0a70002a0340f02ce304c550020000a80d03c4102c0a0a0008000270a80d03c0202c0a04e0000a80d03c0b02813b580080007a0a80d02c11028130020000a80d03dd202c0a04c0080002a0358d03c0b02813002000000270a80f02c0a04c227000270a80d5100f02c0a04e0000a80d03c0a5a4130740080002a0340f02cea028130020000a80d03c0b0282c0800080002a0ec0d03c0b04c000b60000a84703c0b02813088008
  | 8, 1, 10 => 0x2a0340f02ccb0282c0020000000d02c0a04c201540070002a1700f02c0a04c220020000002a0340f02828074007000270a80d03c0b028130b60000a83b0340f02c5904c0080002a11c0d03c0b029690020000a83b0340f02c0604c0080002a0340b0440a04c200020000a80d03c1e02c0a04c0080002a21c0d03c0b028280020000a80f02c0a5a4130880080000dab80f02c0a04c550020000a88c0340b028130800080002a0340f02c9d02813002000000270a8470340f02c0a7
  | 8, 1, 11 => 0xa80f02c0a0a022001c000a80d5100f02c0a0a0008000270a80d03e6602c0a04e00009c2a0340f02c0a0001080002a0340f0180a04c001a6000b5c2a0340f02c0a04c008000000a80d0080b02815001c000a80d03c0a04c1d0008680002a0356503c0b028130020000a80d03d5b0440a04c008000000a80d03c1102800041c000a8470345c03c0b0280080002a0340f2400b028280020000a80d02c0a04c200001680002a0340f02c0a04d700020000a80d03c0b028001a4778
  | 8, 1, 12 => 0x2ab600d03c0b028130020000a80d03c0b028000582680002a0350303c0b0281300200009c2a0340f02c06028138000001e80d1040b02813001c000a88c0ec0d03c0b04c008000270a80d03c0b028150020000a8e60340f02c0a0b00080002a0343f03c0b028130020001e82a0340b028130800080002a0340f02ccf04c0021a000654270a80d03c0b0281380002a0340f0080b028280020000a9af0340f02c0a04c008000000a80d03c1102815001c000002a3980f0180a04c007
  | 8, 1, 13 => 0x87034d103c0b0281300202a0345703c0b028130001690002a3980d03ccb028130020000a80d03c0b028280002d8001510a80d03c0b028130020000002a0ec0f0080b04c0070002a0340f02c0a04dad0020000345703c0b028131540080002a0340f02c0a04c750020000a8470340f02c0a0008680002a0ec0d03c0b044130020000a85703c0202c0a04c008000000a85403c0b02813001c2a0345703c0b0440a04c009000000a80d03c0b02800341c000a80f02c0a04c22000868
  | 8, 1, 14 => 0x2b809c2a0340f02c0a04e0001e82a0ec0d03c0b04c008002da0a80d03c0b028130020006e82a0340f02c0a04c0080002a0340f02c0a1fc130020000a80d5dc0f0440a04c0080a80d03c0b028130002d21a4000a80d03c1102813000698000270a88c0340f02c0a04e0000002a0340f02c0a04c3870002a0ec0d03c0b04c0005a0000a80d03c0b02813002d980002a0340b028130800097a00061c2a0340b028130800080002aa280d03c0b028130020000003b0340f02c13154007
  | 8, 1, 15 => 0xfb0a80d03c0b028130b60000a80d03c0a04c1d0880080002a03c0b0281308800ae60000002a0340f028133d40070002a0ec0d03c0b04c0010a00009c2a0340f02c0a04c1680002a0340b32c0a04c20002000b6c2a0340f02c0a04c008000000340f02c4502813001c003302a0340f028130740080000009c0d03c0b02813155c000a80d03c0b0180a0a00080002a0340f02c0a04c0095a0003ec0d03c0b028130002d8000470340f02c0a04c5500200009c2a0340f02c11028138
  | 8, 2, 0 => 0x2a2300d03c0b028280020000a8e60340b028130800080002a0340f02813074550020000a80d03edc02c0a04c008000271e82a0340f02c0a04e0003302a03c0b0281308800800000000030340f02c130018000340f02c0a5a4131540080002a0340f02cb7028130020000a80d03c0b028b60740080002a0340f02c0a04c007120000a80d03c0b0281363c008000000a80d03c6e02813001c0061c2a0ec0d03c0b04c0080002a0ec0d03c0b04c200020000340f02c0a04c55a50008
  | 8, 2, 1 => 0x270a80d03c0b028130820001b42a0340f0440a04c0080002a0340f02c0ab78130020000a80f02c0a04c221540080002a0340f02c11028280020000a8470340f02c0a088008000000a9520340f02c0a001c003ec2a0340f02c0a054008000000a80d03c1c02813001c000a80d03c113a80a04c0080002a0340f02c0a074000420000aadd0340f02c0a04c008000fb0a80d03c0b028000420000a88703c0b02813000868000cc0a8470340f02c0a0020000345c03c0b02813154008
  | 8, 2, 2 => 0x2a0340f02c0a04da90020000340f02c0a04c55000868000000a80d0f00b02813001c000a80d03ee002c0a04c0080002a03c0202c0a04c0021a0000a80d03c0b02813002df8001d50a80f02c0a04c220020000a80d03c0b028280001680002a11c0d03c0b028550020000a83b0340f02ccb04c008000000340f02c0a0a055001c000a80d03c0a04e890740080000d03e1d02c0a04c5500200009d870a80d03c0b0281380002a0340f02c0a0541d0020000a80d03c0b0282c000698
  | 8, 2, 3 => 0x2a036ae03c0b028130020000002a0340b028150800070000d15c0f02c0a04c000b6000788270a80d03c0b0281380002a034d103c0b028130020000002a0340f2400a04c697000270a80d03c0b32c0a04e0000002a0340f02c1a0280070002a0355b02c0a04c200020000002a0340b028200001070002a3983b0340f02c130020000a80d03dde02c0a04c0080002a0340f1040a04c1d0020001e82a0340f02c0a0a00080002a0340f32c0a04c001a60000002a11c0d0780b028007
  | 8, 2, 4 => 0xa80d0081102813001c000a80d03c9002813074008000270a8e60340f02c0a04e0000002a035440440a04c0070002a035ea03c0b028130020000a80d03c0a2d8130740080002a11c0d03c4102c0a0020000000d03c0b38c131540070002a0340f02c0a04cf80020000a80d03c0b02828080008001ca0340f02c0a04c550020000a80f1040b028130880080002a0340f2680b028130020000345c03c3702c0a04c0080002a7900d03c0b028130020000a8870340f02813074008
  | 8, 2, 5 => 0x1510a80d03c11028130020000a80d15c0f02c0a0001080002a11c870340f02c0a0020000a80d03c0202813074008000270a80d03c11028130020000a80d03c0b0a40a04c0080002a03c0b0180a04c0021a0000002a03c0a04c1d0880070002a0354403c0a04c1d0020000a80d03c9002c0a3200080006d0a80d03c0b0282c0020000a86f0340b028130800080002a21c0f02c0a04c220020000a80d03c0b028138e00080002ab840d03c0b028130020000a80d03c0b0287f080008
  | 8, 2, 6 => 0xa83b0340f02c15001c000a8e60342b02c0a04c008000cc0340f02c0a04c550020000a80d03c0b32c0a0a00080002a0357702c0a04c200020000a80d15c0f02c0a0540080002a0340b02813080001a60000a80f2400b02813088008000000a8470340f0281d001c000a83b0340f56c0b04c0080002aadc0d03c0b028130020000002a0ec0d03c0b0001070002a0340b028130814e0020000a80d03c0b02813002e280002a0340f02c0a04c400020000a80d03c0b028131d8008
  | 8, 2, 7 => 0xa84703c0b02822001c000a8470354403c0b0280080002a21c0d03c0b0281321a0000a80d03c9b028130008680002a0340f02813074000b60008a02a0340f02c0a04c0080000d03c0b02813088550020000a80d03c0b028fa000868002490a83b0340f02c130020000a80d2e40f0080b04c0080002a0340f02c0a04c00abe0000a80f0080b028130880080002a5100f02c0a04c220020000aa4f0340f02c0a04c0080002a11c0d03c9002c0a0020000a80d03c0b3740a04c008
  | 8, 2, 8 => 0x2a0340f02d2c028130020000a80d03c0b02813001c880002a03c0b02813088000b6000000270a80d03c0b028157000000a80d03c1a02813001c000a80d03c0a04c1d9dc0080002ab900d03c0b028130020000a80f02c0a04eba088008001660a80d03c0b0281300200009c2a0340f56c0b0281380000009c2a0340f02c0a041c00b8c2a0340f02c0a04c0080002a3980d03c0b028280020000a80d9f40f028130740080000d03c0b02813155f80020000a8470340f0080b028008
  | 8, 2, 9 => 0x2a0345c03c0b0280004200009c2a0340f02c0a0b00080002a0340f02ca8028130020000002a0345e02813080007000000a80d03c110282c001c000a80d03c0b028139380080002a80c3b0340f02c130020000a83b0357703c0b04c0080002a0340f02c0ab98130020000a80d03c0602813074008000ce0a80d03c0b028130020000a80db940f02c0a04c0080002a11c0d03c0b028000b60000002a0340f0780b0280070002a0362703c0b028130020000a83b0340f02c13000698
  | 8, 2, 10 => 0x2a0340f02c0aba0130020000a88c0340f028130740080002a11c0d03c0b0180a00200009c2a0340f02c0a04c698002850a80d03c0b028130020000340f1040b028131540080007a0a80d03cb7028130020000a80db9c0f02c0a04c0080002a2840d03c0b028130020000a80f02c06028130880080002a0340f02c0a04e940020000a85c03c6202c0a04c0080002a0345c03c0b028150020001b42a0340b028130800080002a0340f02c0a04d190020000340f02c0a04e57154008
  | 8, 2, 11 => 0x340f0281307455001c000a80d1700f3140a04c0080002a2300f02c0a04c220020000a80d02c0a04c205c0008000000a80d03c0b02875001c0021c0d03c0b028131540080002a0340f0440a04c1d0020000a80d03c0b02800218108000000a80d0440a04c00059c00000fb0340f02c0a04c2d70002a0340f02c0a04c460020003ec2a0340f0440a04c008000fb0a85403c0b028130020000002a0342b02c0a04c0070002a21c0d2680b0281300200009c2a0357703c0b028138
  | 8, 2, 12 => 0x3c0b0281308855001c000354403c0b02813154008000000a80d03c0b02881001c000a80d03c0b02813ba4008000000a80d03c0b0287f001c000a80d03c0b2d40a04c0080002a03c0b0440a04c220020001b42a0ec0d03c0b04c0080002a590470340f02c0a0020000340f2400b02813154008000001e82a0341102813001c000a96111c0d03c0b0280080002a230470340f02c0a0020000a80d03e1d02c0a04c0080002a0340f028130740005a0000a80d03c0b02815000868
  | 8, 2, 13 => 0x270a80d02c0a04c200020000a8470340f02c0a000168000000a80d03c0b0288e001c000002a03411028130800070002a0340f78c0b02813002000000470340f02c0a1540070002a0ec030340f02c130020000a80d03c0b028280006980002a0345c03c0b0281305a0000a80f02c0a04c220001680002a0340f02c0a04c00baa0000a80d2400b0a40a04c008000000a88703c0b02813219c000340f0080b028131540080002a11c0d03c0b0440a0020001e82a0340f02813074008
  | 8, 2, 14 => 0xfb0a80d03c0b0282c0020000a80d03c9b02c0a04c0080007a0a8470340f02c0a0020000aa250ec0d03c0b04c0080002a7280d03c0b028130020000340f02c0a04c550002d8001870a80d03c0a04c1d0020000aaeb0340f02c0a04c0080002a0340f02813074200020000002a2500d03c0b028007000000a80d03c9002828001c000a80d03c0b028130011c8000271b42a0340f02c0a04e0003ec2a0340f1b80a04c0080007a0a80f02c0a04c220020000a80d03c0a04c1d3d4008
  | 8, 2, 15 => 0x2a0340f02c0a04c00ae60000a8470340f02c0a0800080002a0345703c11028130020000a80d03c0b02822000108000cc0a80d03c0b028150020000340f02c0ab1413154008001870a80f02c0a04c220020000a80f02c0a04c2008800800000034d103c0b02813001c003302a0340f02c0a0001080002a0340f02c0a0b01d0020006e82a0340b02813080008000000a80d03c0b04c9e001c000a80dbb00f02c0a04c0080002a0340b0287f04c200020000002a0340f02ce304c007
  | 8, 3, 0 => 0x2a0340f02c0a054550020003ec2a0343c02c0a04c0080002a0345c03c0b029200020000a80dbb80f02c0a04c0080002a0340f3ac0b028130020000a8e60340f02c0a2c8008000000a8320340f02c0a001c000a80d03c0b02813002ed8000270a83b0340f02c130020000a80d03c0b028550001080002a0340f32c0a04c1d0020000a80d03c0b028150880080000d03c0b0180a04c550020000002a0ec0d03c1104c0070002a0363f03c0b0281300200061c2a11c0d03c0b028008
  | 8, 3, 1 => 0x9c2a0340f0440a04dc00000670a80d03c0b04c0070008c0340f02c0a04c550020000a80d03c0b028137e00080002a2300f0080b028130020000a8470340f0440a04c0080a80d03c0202ccb028130024000a8e60340f028130740080002abc00d03c0b028130020000a80f02ccb028130880080002a11c0d03c0b028003420000002a0340b0282c080007002050a80d03c0b028130020000340f1040b028130002d8002ef0a80d03c0b028130020001b42a0340f02c0a0a0008
  | 8, 3, 2 => 0xa80d03c0a2d81d001c003ec2a0340b028130800080002a398470340f02c0a0020000a80d03c0b028fa04c0080002a0340f1040b028000420000a80d03c110296904c008000000a80d0780b02813001c000a8e603c0b028130880080002a6d00d03c0b028130020000340f02c1102813154008001d50a80d03c0b028130020000a80d1400f0080b028008000000a80d03c0602828001c000a80d03ceb02c060280080006d0a85703c0b028130020000a8470340f02ccb028008
  | 8, 3, 3 => 0xa80d1700f0440a04c0080002a0340f1040b028150020000002a0340f2dc0a04c0070002a0340f02c0a04e890020000340f02c0a04c55000168
  | 9, 0, 0 => 0xa80d03c0b028130800081e82a0340f02c0a04c0080a80d03c0b028130001680000d03c0b028131540070a80d03c0b0440a04c0080a88c0340f02c0a04c0080a80d03c0b0180a04c0080a80d03c0b028130002d80002a11c0d03c0b0280070a80d03c0202c0a04c0080002a03c0b028130880070a80d5100f02c0a04c0080a80d03c9002c0a04c0080002a0340f028130740070a8870340f02c0a04c0080a80d03c4102c0a04c008
  | 9, 0, 1 => 0xa80d15c0f02c0a04c0080002a0340b028130800070a80d03c0b028130740083ec2a0340f02c0a04c0080002a0340f02c0a0b000709c2a0340f02c0a04c0080002a0340f0440a04c0071b42a0340f02c0a04c0080a80d5dc0f02c0a04c0080a80d03c0b028130006980002a0340f02c0a0540070a80d03d5b02c0a04c0080002a0340f02c0a0001070a8e60340f02c0a04c0080a80d03c0b32c0a04c00861c2a0340f02c0a04c008
  | 9, 0, 2 => 0xa80d03c0b028131540080a80d03c0b028130880083302a0340f02c0a04c0080a80d03c0b028130008680002a0340f02c0a0a00070a80d1700f02c0a04c0080a80d03c0b0296904c008000270a80d03c0b0281370a8470340f02c0a04c0080002a0ec0d03c0b04c007
  | 10, 0, 0 => 0x2a0340f02c0a04c007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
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
  | 0, 0 => 0xff000cc07ffe0000ff000000001fe0000ff00000000000000003fc3f1998180003fc000000007f86603fc30000000000000ffffff1f80000000000000001fe000000fff0000000000000000003301fe1fffffffffffff800000000000
  | 0, 1 => 0xff0000007ffc0ff000ff87ffffe3f33fffff97fe01e07333f00001fffe00003ffffc001ffe7fffc000000007f8006680000e0f87f807c03c00ff0fe67f860000f0f0e7c77e1e19e3ff0c8700000000e600000000000000000000000000000007e03303
  | 0, 2 => 0xcc06607fe000000fff80000000000000700000000e60330003341995ff8000003ffe07f80078c00001ce66666039b6ccccacd56656000000000000000000000000380000001f000000003f81fe18e73333301cdb000000000000
  | 0, 3 => 0xfffffffffffff000000e07ffe3800000007301fe0019a0fffc7c1e01fe0ff0ffc03c06601e70003fc03e000007f87f03fc3e00000007c00000000fe07f8601c0ff000006801fe1988ff0c03819800000d003303311fe1ffffc00000000000007f00000
  | 0, 4 => 0xfffffffffffe38000000073000000000000000000000000003ffffc001ffe0e00000001cc07f8000003ffc00e066000003400ff0fe67f87ffff0000ffffe00001fff000c03819800000d003fc3f19981807fffffc001f807ff803c000
  | 0, 5 => 0x1ce66666039b6ffffffdfe657fe000000fff8000001fc00003fffe00000000000000000000718cccccfe3249999a9954cd4e00000007c000ff000fe07fffffff000000001ffffffff0003fc000001fff0000003f81fe1807033000001a006606623303
  | 0, 6 => 0xffff800000000ff000ff8000001c0cc0000069ffffffbfcc0c000000000000003fc3c1800000003fffc0000007f80003fc000e066000003400cc0fc4660601c0ffff00069fffff988fffffc000001fff0000000000000007033000001a007f87830000
  | 0, 7 => 0x7f8000000ffff00007ff83800000000001fe0019a00003fffe00000e600000000000007f8000003ffe07f8007fc000000007ffff3e3bffffff1ffffdc0000000f800001fe1fccff0f8ffffffff19fc03ffccbe0007fffc0003ffe0000000000000
  | 0, 8 => 0x1ce67fff839b6fffffcd57ffe3fffffff07fffffffe03f00f3fffe00000000003fc3f980000e00000001cc07f8007ec332b00e07f800003400ff00007f800000ffffe7c76000000000003fc00000000003fc003fe00007ffffffffffff807fffffc003
  | 0, 9 => 0xff000f180000000000000000001fe1e0c0000700000000e6033332b355995ff8fc03ffffe5ff80799dc03c1c00000003980ffffffdfe6560000000000001fe001e3000007001fffe0e603fffff341fff8000000000000000006603fc3
  | 0, 10 => 0xfffff0000001ffffffff000000000000000000001ffffffffc00000001fff80003fffc00007ffff80000001c00666603980ccccacd066560000000000001e1ff9e3f0000700000000e603fc0033400000e73333301cdb7fe6566abfff
  | 0, 11 => 0x1ce66666039b6ccccacd50001c1fffffff807e01ffffcfff0c0000000000003fffffffe0007ffffffffffffff8007fc3fffe00000007ffc000000fe07ffe0000000000001fe000000fff00001fe01c00e003fc3c19fe1707c3ffffff1f800000000000
  | 0, 12 => 0x787873e3bffffffffffffc1f0ff00f807801fe1e0c00007398000000003fffff3540007fffffffc1cdb000000000000ff1f99fffffcbff00f01980780000ffff00001fe000000fff383e1fe01f00f003fc3c19fe10e00000001cc07f8007fc3fff
  | 0, 13 => 0xffffff8003ffffff007fff9c1f0ff00f807801fe1fcc0003fffffffe00003ffffffffffe0f80000001fe07f80066c3fff00f87f800003c00ff0cc67f8639cc000007301999959aaccaf83e1fe01f00f0000000000007f8000003ffe0000006603fc3
  | 0, 14 => 0xe0660000034000000000001fe000000fff8000001ff0000f8c660001f192400000caa00070703fc03e01a007f87f23fc3ffff800003980fffffffffffe3ff0ff0007ff9fffe003c00f00381fe00000d003fc3310000007033000001a007f80000000
  | 0, 15 => 0x1cffffff839bfccfffcd7e657fe000000fff81fe0019a0fffffc01fffe000fffc003fe00007f8cc0003ffe4ff8007fd7fffe00000007c00000000fe07fffffff0000fff81fffffffffffc0381fe00000d003fc3f99fe1807033000001a007f86623303
  | 1, 0 => 0xffffffffffffffffff0007ff80000ffff00000000000000003fc000001fff03fc003c61fff7000000000000000007f0000000e07f800003400ff0cc4660601ffffff0007fffffe03f00f38c000001f1900cc000ca066a00003fffc00007ffffe603fff
  | 1, 1 => 0x1ce66666039b6ccffafd76657c0303300f80100066064433000001ffffffffffffffffffffff803ffffffe07ffffffc3fff00e67fff8003600fff00500000000f0f0e7c77e1e19fbfffcc03e1fe00000f003fc3f99fe180003ffc39f1df87fe78ffff2
  | 1, 2 => 0x7fff80000fffff0007ff9ffff000000001fffff9aa00000381fe00000d003303311fe18e733fffc1cdb7ffff8003ffce0f800000000000ff0fe67f86000000000000001fe00000003fffffffffffffffffccfe01e7ffffffffffff807f87f33fc3
  | 1, 3 => 0xe07fff80034000000000001ffff000018388000001c00007ffffffffffffc03fc0001fe07ffffffffffffff8006683fffe0f87ffffc03c00ff0fe67f87fe000000fff81fe000000fff000000000000000000330198180003ffff9f1dff80078c3ffe
  | 1, 4 => 0xfffff00000000000ffff0000001fe0000000003819800000d33332b35598180000000000007ffff8000000000000000000000000fe07f8601c0ffff0006801981988cc0ffffffffe00003ffffc001ffe0e00000001cc07f800668332b
  | 1, 5 => 0xff0fe67f860000ffff0000000001fff000c000000000000000000001fe000733fffc001b007ffe62bfc3ff0000007ffc0ff000338007839c0ff0007369fffe19a8fffc03819800000d3fffffffffff8000000000000007f87f33fc3
  | 1, 6 => 0xe0f800007c00000ff0fe67f863fcfccff07fefff99f9bbccffffffffffffffc00003f81fe18f83ffc03e01e7f80780cffc300007ffff3e3b00ff0f067f8401c0cccc0006999995988ccaffffe00000000003fc33100000e73000001cc0000000000000
  | 1, 7 => 0xe0f866000003400ff0fe6660639cccccc0736dfffff9aafffffc000001fff03fffffffffff8e73333301cdb6666560ab32affffff807fffc000000000001ffff0000fff81ffffffff00000001e1e1cf8efffc33c7ffff007033000001a007f86623fc3
  | 1, 8 => 0xffffff8003fff000ff87fffc1f000ff07f8601fe1fcc00f383e1fe01f00f000003f81fe1807fffffc001f807ffe63ffc3e0f87f807c03c00ff00007f8039cccccc0736dff995fbaccaffffe01ffffffffc03fffe01f80003ffff9f1df87fe78ffff2
  | 1, 9 => 0x7ffff3e3bf0f0cf1ff86439cccccc0736dfffffffffffc03819800000d003fc3f99981ffffffc03e01e7fffffffffc3e0f800000000000ff0fe6000001c0ff000006800001980ff0fff81fe01fffd3fffc3ff1fff8e73333301cdb006606623303
  | 1, 10 => 0xfcf87f807f9bcffff0ff67ffe0000ffff0000000000000ff038ffffffff19fc03fffffe0018e003fffc1cc066000668332bff0000007ffc0000000007f800000f0f0e7c77fffffe3ff0cbfffe000000003ffffc0000000e733fffc1cdb000000000000
  | 1, 11 => 0x7ffffffffff00f019fffe3800000007301980019a0ffaf83819801f00d003303f91fe1807033000001a006607f23fc3e3fffffffc67f00ffffefff860000fffffffffffffffff0003801e01fff000c0003ff87fe180003fffc0000000000000000
  | 1, 12 => 0xcc06607c1f0fffff8079ffffffccfffffffe000000003fffffffe000718cccccfe32480000000000000007fffffffff0f0cf1fffffffffff0000069ffffffffff0c038000000000003fc3310000007033000001a007f86623fc3
  | 1, 13 => 0x7ffffffff00fff007fffe3e00000007f81fe0019b0ccfffc7e67fffff2ffccfccee01e7fffc000000007f80000000001ce67fe6039b6ccffacd57fd6000000000000000000000ff0380000001f000000003f800007fffffffc0000000007fffffc
  | 1, 14 => 0xfffffffffffffffffff1f800001c0cc000006801981988cc0c7c0000000ff03fc00006001e7f8fccfffffe5ff80799dccfcffff800000000fffffffffff9fe00000007301fe001ff0fffc00000001cf803fc003c61fff7f803fffffffd800000000000
  | 1, 15 => 0xe0007ffffc00000000fe07f8639cccccc0736d99994000cca000000001cf803fffffc7ffff7fffc03ffffffff80799fc03cfffffffffffffffffffff800039ccffff0736d999959aaccac700199980e6cb3332b35599580003fffc0000666650003328
  | 2, 0 => 0x1f07ff8003fc300ff0019ff8000000000fffffffffe000000c7001fffe0e6000000000000000003333000007fe650003ffc0000666600000fffff00066503800000007301980019a0ccac739999980e6db3332b054000007033330001a006606623303
  | 2, 1 => 0x1ce66666039b6ccccacd56657fe3f0000fff9600000677000003fffffe000fc03ffc01ffff8e733ffff9fdf8000000000001c00000003980cc000cd000000000000000001ffe19e3f0000739800000e6d8000033540018070000000000007f86623fc3
  | 2, 2 => 0xffff80000000000ff0000000039c0cc0007369999819a8ccac739999980e6dbfffffc7e000007033000001a7fe606623ffffffffffffffff00fff33f8001c1f0ff00f8079ffffffffff0c0001fffe000ffffffffffffff07c3fc03e01e000006603fc3
  | 2, 3 => 0x787873e3bffffff1ffffc380000000730000001980ff0ffc000001fff0003ffc01e000707c3ffffe01e0000000000001c00000073f80ff000fd87ffe3e0f00ff07f8601fe1fccff0c03ffffffffffc03ffc01ffffff8000003ffe07f8000000000
  | 2, 4 => 0xff007ffffffc000fffff80007ffffffffffffe01fe1988ff0c0381fe00000d0000000000007ffffffffffff800007ffc0031c00000003980ff000010007839cccccc0736c000000000003fffe0001ffffffc03fffe01f8e73333301cdb66000668332b
  | 2, 5 => 0x1ce6000003980fffffcd57ffe01c0cccc0706d999959aaccaf83e1fe01f00f3fc03c06601e7ffffffffffff807f87f30000e00000007fe00ff000ff87ffe01c0ff00e007801fe1f8cff0f8001fe01f00e003fc3f99fe1f18cccccfe324800000100cd4
  | 2, 6 => 0xe3ff80007c67f0000032f8001ffff00000000000000000fffc0001e1e1cf8efffc33f7ffff80703fffc001a007f86623fc3e0f87f800003400ff0fe67f8639cccccc0736c00000180ccaffc000001fff03fc003fe1fff8e03003fc1cc17f807808803c
  | 2, 7 => 0x1c00000003980fffffcd0665639cccc0000069999959aacc0ff0000001fe603fc003fc1fff807fc0003ffe0007ff803ffff00ff80000003fff000007fff9c1f000fff8079fe01ffcc00fc7ffffffe0ffffffffc07e01e0e733fffc1cdb7ffffe6a8000
  | 2, 8 => 0xffff80007fffffffff0007ff801ffffff0007fffffffffffff83e1fe01f00f003fc3311fe1fffc3fc03fffe7fff87ff3fff000000000000000ff0cc06607c1f0ff00f807801fe1fccff0f8fe7fe01f19f403fc3fbbfe180003fc0000007ffff8003ffc
  | 2, 9 => 0xe30000007c6400000000000000000ffff0000001ffe0000003fffe000030713fffffffffff807fffffc001f807ffe63f303ff1f807ffffcbff00ffff807e01c0ffff00069ffffe000fff003819800000d000000001fe000003ffc39f1df87fe7effff3
  | 2, 10 => 0x1c00000003980fffffffffffe39cccc000736c019819aacc0ffffe000000003fffffffe001f07c00003e01e007f87f33fc31ce66666039b600000cc0660639cccccc0736dfffff9aaccaffffe0001f0003fffffffffe18ff3333301ffb7fe6566eb33f
  | 2, 11 => 0x787873e3bf0f0cf1ffffe0000fff0e7c760000000000000001e1e1cf8efffffffffe19707c3fc03e000007f87f33fc3fcfe7fe67f9beccffaff77fd60000fff0e7c77e1e19e3ff0c8739999fe0ffdf3332b35599fff803fffffffdffffffffffff
  | 2, 12 => 0xff00f01980783e0f00ff07f87fffffffffffffffe0001fff03fc003fe1ffffff33fffffffb7ffffffebfffe31819807c6483333032a19a80000ffffe7c77e1e19e3ffffbffffffffffffffffff355fffffffffffc1cdb7fffffffffff
  | 2, 13 => 0x1fe7e67f83ff7000000000001c0000000f800001fe1fc0ff0c700000000e60000003301981ff83c0003ffe07f807ffcffff1fe7ffff83ff7fffffcddfffe3fffffff07ffffffff9bfccfffffffffffffff3332b3559958e730000000006666566ab303
  | 2, 14 => 0xffe666667fff6ffccaffd7ffe01ffffff0007e01ffffff000c7c1e01fe0ff0ffc03c0660000e733ff301cdb6666566ab32b1ce67fe6039b6000000000001c0303300f80100000000000038061fffff0023ffffcc89ffe007c3fc00001e007f80030000
  | 2, 15 => 0x1fffffff83fff00fff01f8001fffffffff80780000000000000001ffffcf8eff3f3bc7ff9d0e00000001cc0660006683feb00007ffff3e3bffffff1ff865c1f0ff00f807801fe1fccff03fffffffffffffffffc0000007f83c0003ffe1ff8007fcffff
  | 3, 0 => 0xffffe666039b6ffffffffe656000000000000198001980ccac7399fffe0e6dbff32b355fff80003fffc001ffffff8003ffcffff800000000ffffff1f800039ccffff0736d99ff59aaffaffffffe01f00f003fc3f99fe18e7fffffc1cdfe666566ab32b
  | 3, 1 => 0xe0f800007c03c00000fe6000639cccccc0736c000000000003fffe0001ffffffc003ffffffffffc000000007ffffffc000000007ff873e3bffffff1fffe43e0fffff07f87fe01e03300f38c01fffff1903ffffcca1ffe0e7fffffc1cdf807ff803c000
  | 3, 2 => 0xe0f800007c03c00000fe67f860000ffff00001fe000000000383e1fe01f00f3fffffffffff8e73333301cdb667fd7fbbfeb1ce66666039b6ffffffffe65639ccccff0736dff99f9aaccfc701801980e60b3002b345995ffffffc03ffff807f87ffffc3
  | 3, 3 => 0x7fff80000ffff00007ff80000f3f3ffcf7e1e19e3ff3dbffffffffffffffc000001ffe0e00000001cc06666566ab32b1f1f99ff83fcbff33f01b807801c0cc0000069fffff988cc0c0001ffffcf8ef3332b0559957fffc0003ffe0000007ffc003
  | 3, 4 => 0x78787fffbf0f0cf1fffffc1f0ff00f807800001fc000038c666601f0020cccd4caa66000003c3c39f1df878678ffff2e0fffffffc03f00ff0fe67f860000cccc0000199995980ccac7c1e01fe0ff0ffc03c00001e007033000001a000006603303
  | 3, 5 => 0xfcfe7fffff9befffffff77ffe0000ffffffffe00001ffffffc0001fffe000fc000000000000e733fffc1cdb667ffe6ab32b1ce67fe6039b600ff00007f800000f0f0e7c77fffffe3ffff8000000000000003ffc01e00000000000000007fffffffc000
  | 3, 6 => 0x1ce66666039b600000cd5000601c0cc000006801980000cc03fffe1e1e30710003cc380000f07c3ffffe01e7ffff8003ffce3199999fc6493300032819a839ffcccc0736d99fff9afccaf8c660001f1900cccd4caa66a0e73333301cdb6666566abfeb
  | 3, 7 => 0x7ffffffff000000007ff801f0ffff0007801ffe00c00038c660001f1924cccd4caa66a0e003fc001cc0667f86683feb0000787873e3bf0f0cffff867ffffffff0007fffffffff00000001e1e1cf8efc3ff3fffff980000000000007878678fc000
  | 3, 8 => 0xe0f800007c00000ff0fe600000000f0f0e7c77ffe19ffffffc739999980e6db33fff35f995fffc3fc03fffe000000000000ffff80000c1c4ffffffff800239ccffff0736dfffffffffffc000199980e0cbfffffc7f99500003333000007ffff8003ffc
  | 3, 9 => 0x1cffffff839bf0000000000000000ffff00001ffffe000cca003e1fe00000f003fc33199818e7fffffc1cdfffffffffffffe0f87f800000000ff0fe67f800000fffffffffffffe000fffc0001fffe0000000000001ffe7fffffc03e01e000000000000
  | 3, 10 => 0x1ce66666039b6ffccaffd7fffc1f00000f807801fe1fcc000ffffe0001ffffffffffffe001ffffc00000000000007ffc00000007ffff3e3ff0f0cf1ff8640000ffcc0000199ff4000ffa0000198000000003303301981fffff3333fffb000000000000
  | 3, 11 => 0xe3f9ff99fc67d00ff0fe67f87fff0ff00ffff801fe1fccff0c0001ffe1cf8efffff3c7ffff0070333301cdb00660662332be3199999fc6490033532a80000000ffff00001ffffe000ff03fc000001f0003fc003fe1fff80703fc00001a006606623303
  | 3, 12 => 0x1ce66666039b6fffffcd57ffe0000f0ffe7c77ffe1fe3ff0f80001ffffffffffffffffffffff8000003ffe07ffffffc3fffff00000000000ff000ff87ff9fe000000fff81fffffffffffc7f9f99fe0ffdf3332b3559958ff3f33301ffbe666566ef32b
  | 3, 13 => 0x1c00000003980ff000ff87ffe01cccccc0006c0199598acc0c0001ffffcf8effffffc7e0000e733fc00001a7ffffe6abfc300007ffffffff000000000001fff00000fff81fffe1ffcfffc038000000000003303311981f00000003e000000000000000
  | 3, 14 => 0x1ce60000039b6ccccacd50007c1f0ff00f807801fe1fc0ff0c7f9f99980e6dbff33f37799580003c3c39f1d800000000000e0007f807c03c00000fe07f860000fcfce7c77fff9de3ffffb8001fffff0003ffffff81fffffffc000060e2000000000000
  | 3, 15 => 0x7ffe39cccccc0736c0199400a000383e19801f00d003fc3f99fe180003fffc00007ffff8003ffc0000787873e3bf0ffff1ff8643e0c00cc07f85fe01403200f380000001f000000000001fe0000000003ffe0000000003fff
  | 4, 0 => 0x1cffe666039bfccccacd7e6563e0000ff07f81fe01e03000f3fffffe01f00f3fffffffe0000f83c03fc1fe1ff80000c003ce0f87fffffe3fffffffffffffffff0000ffffe00001ff0000c739999980e6db3332bfff995f07c3fc03e01e007f87f33fc3
  | 4, 1 => 0x1c00000003980cc00000066503fff00ff07ffffe01e03f00f000000000000000000000000070003fc03e000000007f03fc31f07800003fc300000019800039cccccc0736dffffe00000038001fe01f000003fc0001fe000003ffff9f1dffffffffffff
  | 4, 2 => 0xe00000007c000ff0000007ff9c6000000f8c8000000650000383e1fffff00fc03fc3f99fe1ffffc3c3c60e20000007003cdff00000000000ffffffff8001ffffffffffffe00000000000383819800000d003303f919818f83c03fc1fe1ff807e6cf33f
  | 4, 3 => 0xe00000000000000000fe06607c1f0ff00f807801fe1fccff0f83e1ffffffffc03fc3f99ffff07fffc03e01e007ffff3ffc3fffffffffffffff000ff8000039ccffff0736dfffff9aaccac7f9f99fe0ffdffffffffffffffffc000060e20787987003cd
  | 4, 4 => 0xfffff0007ff839ccffcc0736dfffff9aaffafffffffffffffffffffc7ffff00003ffffffffffffff8fffff1c00000003980ff000cd066560000fff0ffc7fe1e19e3fffcf8c660001f1927fffffffffff80000000000007ff8678fc000
  | 4, 5 => 0x787873e3bf0ffcf1ff86439cfccff0736f9999f9abccaf83e1fe01f00f003ffff9ffe18e73333301cdb6666566ab32be0ffff807c03f00ff0fe7ff87c1f0fffff807801ffffccff0c73fffffe0e6fffffff35ffff80003fffc00007fffffffffff
  | 4, 6 => 0x7fff80000ffcca0007ff83e0f000007f81fe01e03300f383e1fffff00f003fc3f99fff80003ffff9f1df87fff8ffc32e319fffffc649fffff0007ff839ccffcc0736dffff59aafffc0001fffe00003ffffc067ffe00003fffc00007ffff803fffc
  | 4, 7 => 0xff007f807ffc0ffff0ff87ffe3e0f00ff07f87fe01e033fffc0001ffffcf8efffc33c7ffff00003fffc00007ffff8003fffe31980007c649000000000000000000ff07f860000000000f003819800000d33332b3559958f83fffffffffff80780cffff
  | 4, 8 => 0x1fe7e67f83ff7ff00f01980783e0f00ff07f87fe01ffff00ff80600001f002000000c880000f83c03fc1fe1fffff80fc03c1f07800003fc3ff00f019807839ccffff0736dfe0019a0ffff80000001f000003fc3f99fe1ffffc0003ffff800007ffffff
  | 4, 9 => 0x1f07ffff83fc3fffff019fff8000000ff00001fe01e00000f3fffe000000003ffffff9800000003ffffffff800000003fc3e0f8000000000ffffffff800039ccffff0736d999959aaffffffffffffcf8effffffffffff00003ffffffff800000003fff
  | 4, 10 => 0xfffffffffffff000000007ffe0000ffffffffe000000000003fffe0001ffffc00003f9800180003f3f39f1dffffff8fff3a1cfe7fe6039beccffacd766560000f0ffe7ff7e1e19e3ff0fbfc01fffffff03fc003fe1fff8f83c03301cc17f80780cc028
  | 4, 11 => 0xfffffffffffff00fff007800001ffffff0007e0000000000000001ffffcf8ec00000001fff00003c3c39f1df9f9ef9ffcf6e0f87f807c03c00ff0fe67f860000fffce7c77f9ffde3fffeb8c666667f192400cc0c88660007fc0000001f80000003c000
  | 4, 12 => 0xe066000003400cc0cc400000000000000001fe001ff0fffc0001fffffffffc3c33c7fe197f8000003ffe07f8007ffffffffff800000000ffffffff8001fe000000fff81fe001fc0fffffffe001e307103c00c38000680003c3c39f1dfff87f8ffc3e
  | 4, 13 => 0x7807f800030000f0018001fe000000fff81fe001ff0fffffffe00000000333febfdc0007fffc000000007fe657fe80001ce66666039b6ff0000007ff9c0000000f80000000064033007399fffe0e6d803fc3311fe1ff803ffffffe0000000000000
  | 4, 14 => 0x1f07800000000ff00f0198001c6330033f8c926600a6550053fffe000000003fffc3ff80000e73333301cdb6666566ab32b0000787873e3bfff0cf1ff865c6333333f8c92000006553350739999980e6db33feb355995f07c00003e000000007f03fc3
  | 4, 15 => 0xffff800000000ffffffff80780000f0f0e7c76000000000003fc1e01fffff0ffc03ffe7ffff07c3fc03e01e007f87f33fffff0000007ffc0ff00fff9ffffc6333333f8c926666a65500000001e1e1cf8efc3c33c7fe197fffc03fc1fe1ffffffffc03c
  | 5, 0 => 0xfffffffffffc00000000000000000ff00e0071fffffe3fff0bfffe0001ffffffffffffffff8e73333301cdb7fe6566ab32b00ffffff8003f00fff00000000000f0f0fffffe1e19e3ff0cc0000000000003c3ff3c7e0000000000000000000000000000
  | 5, 1 => 0xe0181999fc0083333532219a9c1f0ff00f807801fe1fffff0c739800000e6db30003355995ff8000003ffe07f8007fc3ffcff0000007ffc0ff000ff86657fe00fffffff81ffffe000fff3ffffffffffffffc03c06601e718cc0003e324800007ffc003
  | 5, 2 => 0xfff87f807fffcff000ff87ffe3e0fffff07ffffe01e03300f3fffe0001ffffc03fffffe00180003fc03e01e000000003fc3ffffffff80000ffffffff8001c1f0ff00f807801fe00000000739999980e6db3332b355fffff8000003ffe066000668332b
  | 5, 3 => 0xffff800000000000000e00001c1f0ff00f807800000000ff007c1e67fffff2ffc03c06667e7ffffffffffff800007ffffff000000000000000000fff800639cccccc0736dff99f9bbccfffffffe01ffff3fffffffffffff8000003ffe0660007f83feb
  | 5, 4 => 0xff80000000000fff00780003800cccc0736d980019a0ccac0001fffe0000333fe8001ff400000000000007fffffffffffffff80007ffff00000fff8001c1f0ff00f8079fffe1fccfffc03fffffe000fc03ffc01e0000e73333301cdb660050088028
  | 5, 5 => 0x1f07807f83fc3000000000001fe00ffffffffffe001ff0fffc0001e1e1cf8efc3c33c7fe19707c3fccfe33e807f87f33fd7ff0000007ffc0ff000ff87ffe39cccccc0736c000000000003fc000001fff03fc003fe1fe18e73333301cdb00000000332b
  | 5, 6 => 0xffffffff800000000000ffffe00000000000f83e1fe01f00f003303f91fe1f18cccccfe3249999a8000cd4e0f87f807c03c00ff0fe66607c1f3ff33f807a01febfcdff0f8c006667f1900cccd4ca066a0e733fffc1cdfe666566ab32b
  | 5, 7 => 0xffffe6667ffffccccafffe657f9fccccc0736d99ff5feeccac7399ffffcfeffffffff7ffff807fffffc001f807f800300001ce6000000000ffffffdf8001ffffffffffffe00001fff000ffffe0001ffffc000000000007fffc000000007fffffffffff
  | 5, 8 => 0xff007fff80000fffffff87ff9fff0ff00f8079fffe1ffcff0c7399fffffffff3332b355ffffe7333333fcdb666657fabfebffe666667fff600000000000000003333f8c920000000033500000000000000cccd4caa66a7ffff33301cdb000000000000
  | 5, 9 => 0xffe66666039b6ffccaffd6657c1f0ffff00001ffffffccfff3ffffffffffffffffffffffe1fffffffffffffffffffffffff03018019806413300500880280000000000001fe0000000003fffffffffffff33febfddff5f07c3fc03e01e006606623303
  | 5, 10 => 0xfffffffffffffffffffffe65600333333000120066a0050003ffff9999fffdbffffffffffffffffff33fcdf7fffffffffebfffffffffffffffccaffd7ffffe00000007301fe001ff0ccafffe0000000003fffc3ff80007e7f000000000667fd7fb8000
  | 5, 11 => 0x1f9fcffccff37d999959aaccafffe1ffffffff3fffffff9ffffe0000003fcc0660007f83febffffff8000000ffffffffff81fffffffffff81fffffffffffff3f9ff99fe6f800000000000707c0000000007ffffff30000
  | 5, 12 => 0x7f8000000fffff0007f81ffffcccc0736d999959aaccafffffffffffffffffc3ff9fffff800000000007ffffffc0000ffffffffffffffffffffffff9c1f0000000000000000000003fffffffffffffffffff99fffff8000003e0007f8007fc3fc3
  | 5, 13 => 0xfffffffffc03cffffffffffffffcc000000001ff995ffa00000001fe0000000000000000007fff3ff33ffff7fffd7ffbfffe0f87f807c03cffffffe67f87fe00000000000000000000003fffe0000000033332b3540007ff333333fffb6666566ab32b
  | 5, 14 => 0x7fffffffffffffffffffc3fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xba402aaabdbd4ff550de07fff0120ff0050000abfe0ac0ff03a3e1dc01522f157fc3f99ba1d4683fc01e44a2aff86f03fc3d7bfd5554242bffffff7faa812400555552681feaa0ac0fff2a100aa00f225155543781fe1fffffffffffffd5557d4feabf
  | 0, 1 => 0xff402aaafffd4ff550ff87ffe2e0f11ff56e875401e03322f24a55fffea4d03ffffd581ffe7fffeaaaa1215ffffffffd540e8f87f807c8bc55ff0fe67f868a55f0f0e7c77e1e19e3ff0caf900aaaafef52a800224155ff42011002a44a2aaa87f03743
  | 0, 2 => 0x284022001489444440cc06607fe805555fffa954001530aafcf10088885e65331103341995ffa015557ffea7faa87fc3fff3ce66666179b6ccccacd56657af7faaaa848575555f43f0003a100aa01f225155543f81fe19e7333330bcdb4444544aa22b
  | 0, 3 => 0x28402aaabdbd400000080557f7c8055557f7a9feaa1be0fffc5c1e01fe0dd0ea803c06601e74683fc03e44a2aff87f03fc3fa402aaafdbd4ff550fe07fff51e0ff0079168abfe1bc8ff0ea381ba00f22d157743791fe1ffffeaaaa1215ffffffffd540
  | 0, 4 => 0x555505602a80788044442f3291000112088ae4a55fffea4d03ffffd581ffe5f2015555fdea7faa86f83fff28e06600148b455dd0de46e86dad50000ad97e0000153f000fa3e1dc01522f157fc3f99ba1805feaaa8001580557803c000
  | 0, 5 => 0xfffff77757dbfffffffffeed7fe805555fffa9feaa1ff0ffffffff5555090aeaaabea7e000618cccccf43249999a9954cd4fa402aaafdbd4ff550fe07fffffffaaaa84857ffffffff5503fd00aaabfff53fd543fe1fff947033000a45a226606623303
  | 0, 6 => 0xffffd5554242bffffffffaa81ffffeeaaad97fffffffffdd0f02e15401000a157fc3d98aa0494abfffd49a07ffffab03ffce8e06600548b455dd0fe46e8775eaffff7b7e9fffffbc8ffffffffffffffffeaaabea7f55ff47c3b802a45e2aff87f33743
  | 0, 7 => 0x92907faaa9340ffff05607ff97c80000004001feaa1be05503ffffffffffffeaaabea7f55fffa015557ffea7faa87fc3fffd7bffffffbf7bffffff7ffffdd1f0ff00f9178abfe1fccff0d06ff5555010ac02abc83e0007ffffffffffffd5557d4feabf
  | 0, 8 => 0xbef77fffbfbf6fffffdf57ffe2f7faaff06ed75555e03f00f3ffff5555090affffffffeaa07fa011112beca7faa87fc376ba8f07f803c8b455ff0de47f87af7ffffff7ef75555f43faafbfd00000109003fd543fe0aa036ffeaaaab65f80557d4fc003
  | 0, 9 => 0xd700000042400ff550f782a81af7faaaa84857fffffeff5500f39999985e6db3332b355995ab87c03fe1ba5d500790dc03cfffff77757dbfffffffffeed7af7faaaa84857fffffeff5502fb55fffefef53fffff7c1fffdd2015555edea7faa86f03fff
  | 0, 10 => 0x9295555500000fffff5602a81ffffffffd6ed75555f53faaf00000aaaaf6f500000000155fc94abfffd49a07ffffab03ffc3cc4666617994ccccacd06657af7faaaa84857fffffeff5502f900aaaafef53fd5437c1fffdf7337775fdfb7feed6fabfff
  | 0, 11 => 0x3ce66666179b6ccccacd56657d1ffffaaf917eabffffcfff0f5eff5555090affffffdfeaa07ffffffffffffffffffffffffe8402aaafdbd455550fe07fff252affff52681ffffeac0fff302e1fe01e20e157fc3d99fe17ffffffffffffd5557d4feabf
  | 0, 12 => 0x452af87873e3bf5f5cf7ffae5d1f0ff00f9178abfe1fccff0efbdd55540808bfffff7d4aa07ffffffffffffd5557d4feabfd71f99ffeb74baa22f21b9179252affff52681ffffeac0fff3a3e1fe01f22f157fc3f99fe1df2015555fdea7faa86f83fff
  | 0, 13 => 0x92bfffffa936bfffff567fff9d1f0ff00f9178abfe1fccff0fffffffffaddafffffffffffe5fa015555ffea7faa86fc3fffa8f87f803c8bc55ff0de67f8679cccccc2f36d999959aaccafa3e1fe01f22f002a82a19541ffa015557ffea7faa87fc3fff
  | 0, 14 => 0x28e06600148b4008808844406da800000ad92800001530000d04220001010240000082a00074783fc03e45a2aff87f23fc3ffffffffffffffffffffffffe2f70aa5506ed15554003c00f2a3c1fe00f22d157fc3791fe1d4783b800a45a2aff86f23743
  | 0, 15 => 0x3cfff777179bfcceefcd7e657fe805555fffa9feaa1ff0fffffd00000109003fd543fe0aa07fa455557ffeeffaa87fd7fffe8402aaafdbd455550fe07fffffffffffffffffffffffffffea3c1fe00f22d157fc3791fe1d4783b800a45a2aff86f23743
  | 1, 0 => 0xfffffffffffffffffffffffff252affff526815555e000aaf3fd00aaabfff53fd543fe1ffff4200000200002aaa87f01540a8f07f803c8b455ff0de47f86017faaaa000560155e00f00030c002223a1900cc440ca066a5d6abfffdedea7ffffef03fff
  | 1, 1 => 0xfcfe7766579beddffaff76ed780303300d00102266064433000000aaaaf6f5155541581fffffeabffffffea7ffffffc3fff00b755550002200aaf0050001dad5f5f0ffd7febeb9fffffcca3e1dc00522f157fc3799ba1e2dd7ffc3df1dfaffe7bffff2
  | 1, 2 => 0xbad57fffbdbd4fffffde07fffffffaaaa84857ffffffff5502a3c1fe00f22d157fc3791fe1df7bbfffdfdfb7ffffefabfffe8f87f807c8bc55ff0fe67f870120aa0000000abfe0ac055015eff55ff0ddaeaaabc87e01e7ffffffffffffffffffffffff
  | 1, 3 => 0xbaf57fffbdbf4aaaaf884557e5080000008108000001000007ffffffffffffffffffffffffffffffffffffffffffffffffffafd7ffffdbfcffffffe67ffffe805555fffa9feaa1ff0fffea10088005225155543781ba1ebdffffffdfbdffffffbffffe
  | 1, 4 => 0xd7bfd5554242bffffff7faa81252affff52681ffffeac0fff0f39999105a2db3332b355981c94abfffd49a07ffffab03ffc284022001489455550de06e8775eaffff7b7e9ddddf988eeffffffffffaddafffffffffffe5f2015555fdea7faa86f83fff
  | 1, 5 => 0x284022001489455550de06e87252affff526815555e000aaf2a100aa00f225155543781fe1d47bbfea9e45b2afffef2bfc35700002ac3740aa00021800797de0ff557f7e9fffe1be8fffca3819800522d157743791ba180000000000002aaa82b01540
  | 1, 6 => 0xe8f87f807c8bc55ff0fe67f867fcfccff2ffefdd99f9bbccffffffffffffffffffffffffff8b83d56a9f64bd500780cea83d7bffffffbf7bffffff7ffffc71c8cccc2b36999995988ccafffff5555090affffffffeaa01e7333330bcdb4444544aa22b
  | 1, 7 => 0xe8f87700548bc55ff0fe66e877deeffff7f7edfffffbeaffffffffffffffffffffffffffff9e7333330bcdb6666566ab32bfffffffffffffaaaafa9fd57ffffffffffffffffffffffffff5cabebebefdefffd73dfffff147033000a45a2aee86f23743
  | 1, 8 => 0xbfd5550002b55fff567aa81d1f0aa55826d0abfe1fcc55f3a3e1fe01f22f157fc3f99fe1d47fffea9e45faafffef3ffc3e8f87f807c8bc55ff0fe67f87ffccccccafb6dffbb5ffaddadfdbe01ff5fffea803ea7e01febdffffffdfbdffffffbffffe
  | 1, 9 => 0xd7bffffffbf7bfafaff1ffd7c79cccccc2f36dbbbb5beaddaca3819800522d157743791ba1ffffffeabf65fffffffffffc3e8f855004002855ff0fe62a8151e0ff0079168abfe1bc8ff0fffc1feabfffd3fffc3ff1fff9e7333330bcdb6666566ab32b
  | 1, 10 => 0xfef87faaffbfcffff0ff67fff252affff52681ffffeac0fff106ff5555010ac02abc83e0005f6abfffdfdea77777e683bbfff402aaafffd4ff550ff87fffaf7ffafae7c77fffffefff5cbffff5555090affffffffeaa05f7bbfffdfdfb55557c4aaabf
  | 1, 11 => 0x2aaabdbd400000000557f7c8055557f7a9feaa1be0ffffa381ba01f22d157743f91fe1947033000a45a2aee86f23743e9ffffd57ccbf55ffffefff86000055557b7a8aaaa0ac0ffffa11eab55f225d5557ff87fe1dd6abfffdedea55557c402abf
  | 1, 12 => 0x3840222215994cc440cc06657f5fafffffb7f9ffffffccffffffffffffaddafffffffffffe618cccccf4324911129054894452afafaffffff0f0cf1ffd7fffffffaafd97fffffffffff0ea3c154000008157fc3790aa054783fc01e45a2aff86f23fc3
  | 1, 13 => 0x2aaabdbd400000000557e7e8044552ffa9dc8819b0ccfd5c7e45ff0dd2ea88bc86e01e7fffeaaaa1215ffffffffd540bcf67fe63f9b6ddffadf57fd70000550050000aaaa0ac0ff03a100aa01f225155543f81fe1b6b5555575bb58000054feabc
  | 1, 14 => 0xfffffffffffffffffffffffff51c0cc0029168abba1bc8dd0c5c0000aa0dd02a800006001e2b87c47ff5ba5d500790dc8bcffffffffeb76bfffffffffff9fe805555fffa9feaa1ff0ffff5c00aaabefd43fd543de1fff7ffffffffffffd5557d4feabf
  | 1, 15 => 0xfad57ffffdbd4ffffffe07ffe79cccccc2f36d999959aaccaf5effffffefdeffffffdfffff2b97c03fe1bb5d500790fc03cfffffffffffffffffffffffff7deeffff7f7edddddf9aaeefcf39999985e6db3332b355995c94abfffd49a077777a203bbc
  | 2, 0 => 0x8592ff802a40355ff0579ff81252aaaaa29129ffffeac0550efb55fffefef52aaabe24155fc9423777549a07feed2b03ffc9295777701100fffff5606ed17c8055557f7a9dc8819a0eefcf39999985e6db3332b3559959c7233330acda66665662332b
  | 2, 1 => 0xfffff77757dbfeeeefedfe6568a1500008481600000437000002ff5554000ac02abc01e0007ffffffffffffd5557d4feabf3c40222217994cc440cd06657af7faaaa84857fffffeff5500b18800005a2d800002254001d4783fc01e45a2aff86f23fc3
  | 2, 2 => 0xffffd5554242bffffffffaa8079c0cc442f369999819a8ccafffffdddd5f6ffffffffffbb5dd7037555edfa7fee86f23fff45bfd5554242b00aaf21f8001ffffffaafd97fffffffffff0c000000000000155541580aa0747c3fc03e45e2aff87f33fc3
  | 2, 3 => 0xd7bffffffbf7bffffff7ffffd7c8055557f7a9feaa1be0fffffd00aaabfff52a8002a6155ffd7ebffffedfe55557d432abfff402aaafffd4ff550ff87ffe2e0f00ff06e87feabeaf355f002fffffef6ffc02abc01f55fffa015557ffea7faa87fc3fff
  | 2, 4 => 0x6dd5555556c9400aafa980007ffffffffffffffffffffffffea3c1fe00f22d002a82211541b6b540002b65f8000054fc0031600002a83340aa0000100079ffffeeeeafb7f5555f53f88adb5aa00015b2fc00002a7e0019e7333330bcdb6666566ab32b
  | 2, 5 => 0xbef77fffbfbf6fffffdf57ffe79cccccc2f36d999959aaccafa3e1fe01f22f002a82a19541fffffffffffffffffffffffffff402aaafffd4ff550ff87fffd1f0ff00f9178abfe1fccff0fa3e1fe01f22f157fc3f99fe18000044454120000000000894
  | 2, 6 => 0x412a80004042b0000020f8001ffffaaaa848575555f53f0003fdabebebfffffffd73ffffffdd7abfffdedfa7ffffef23fffe8f87f807c8bc55ff0fe67f86508044442b3280000010088afffffffffffffffffffffffff8b03803fc19a155007808803c
  | 2, 7 => 0xbed5777717994fffffdf06ed679cccc882d16d999959aacc0ff900aaabfef53fd543fc1fff805fffffdedff80557803eabf922aaaaaa936bff550567fff8f4da00ffab7f95401f50c00fc16ff5554090ac02abc07e0005f7bbfffdfdfb7ffffefabfff
  | 2, 8 => 0x6d6a800056cbf55550fffaa86017faaaa00056abffeacf5503a3e1fe01f22f157fc3f99fe1fffc3fd57fffe7fff87ff3fffa8d077001489455ff0de06e87ffffffaafd97fffffffffff0fa7e3fe01f32f557fc3fbbfe1c94abfffd49a07ffffab03ffc
  | 2, 9 => 0xc3000888e8640220002081128012aaaaa000000155e0000000a10000001021155541780aa0947ffbaa8a45fa2777e63f303570f807fc374baa00f21b807975eaffff7b7e9fffffbc8fffea381ba00f22d157743791fe1f6fd7ffc3ff5ffaffe7fffff3
  | 2, 10 => 0x3c40222217994dd550df06ed659c4cc002d16c899819aacc0fffff5555090affffffffeaa0343400002a45e2aaa87f315433ce66666179b6ccccacd566577deeeeee2f36dfffffbeaddafffffff55fb2fffffffffffe19ff333374bffb7766566eb33f
  | 2, 11 => 0x452af87873e3bf0f0cf1ff8658b75fff0f7c774155943faac914abe1e1cf8efd7d73dffeb9747c3fc03e45e2aff87f33fc3fcfe7fe67f9beddffaff77fd78b75fff0f7c77e1f59e3ffac8f39999ba5efdb3332b35599ffffffffffffffffffffffffff
  | 2, 12 => 0x2e0f00ff06e87feabeaf355f3fffffffffffffffffffffffffffbbfffffffb7ffffffebfffc3181988e86483333032a19a88a55f5f5f7ef7e1e19e3ffafbfffffffffffffffffffffffffffffffffffffffffffffffff
  | 2, 13 => 0x3fe7e67f97ff7aa88f89dc47fd1a0ff00f9128abfe1fc0ff0cf10088885e65331103341995ffa3d57ffffebffaafffcffffbff7ffffbfff7fffffdfdfffe7fffeeff2ffffddddf9bfccfffffffffffffffbbbbfb7fddf9e7333220b45b6666566ab303
  | 2, 14 => 0xffe66eeeffff6ffddaffd7ffe017faaaa000560155e00f00005c1e01fe0dd0ea803c06601e5e7b3ff31fcdb6677566abbabbcf67fe63f9b688aaa895555780303300d00100044040422034a75ffffa4d23ffffdd89ffe005c2a8000014005500030000
  | 2, 15 => 0x5bfd5550242b00aaf01f8001fffffffffffff5555f53faaff5effffffefdeffbfbfd7ffdf5e2015511fcca6eaa86f83febd7bffffffbf7bffffff7ffffdd1f0ff00f9178abfe1fccff0fffffffffffffffffffffffffffa155557ffebffaa87fcffff
  | 3, 0 => 0xfffff77757dbfffffffffeed6708044442b32998881980ccaefbddfffefefdbfffff7d5fffc94abfffd49a07ffffab03ffcffffd5554242bffffffffaa817deeffff7f7edfffffbeaffffffffff55fb2fffffffffffe19e7ffbbb8bcdfe6777e6bf32b
  | 3, 1 => 0x68680000548bc00000a8600077deeeeee2f36d5555f12a88affdaaaaabffffffd543ffffffffffeaaaa1215ffffffffd540d7bffffd7be3bffffff7fffe52f2fffff56e875555e033aaf34e55ffffa5d03ffffdda1ffe1e7ffbbb8bcdfc4557c4be22b
  | 3, 2 => 0xe8682a807c8bc55550fe67f87252affff52681ffffeac0fff3a3e1fe01f22f157fc3f99fe19e7333330bcdb6eeed6fab76b3ce66666179b6ddddadf56ed67dceccff2f7eddd99f9aaccfcf11889985e65b3112b345995f6fd7fc03f65faaff87ffffc3
  | 3, 3 => 0x92957fffa9340fffff5607ff88a55f1f1f7cf7e1e19e3ff2dbffffffffffffffffffffffff9e2011110bcca66220668332b171f917f8374baa22f01b807975eaeeaa29169fffffbc8dd0f5effffffefdefbbbbf97fddf36b540002b65f8000054fc003
  | 3, 4 => 0x452afafaffffff0f0cf1ffd7fd1f0ff00f9178abfe1fccff0f0c666645a1024cccd4caa66062957d7c3df1dfafae7bffff2e8ffffd57c8bf55ffffe7ff867188cccc2b32999995980ccac5c1e01fe0dd0ea803c06601e147033000a45a226606623303
  | 3, 5 => 0xfeff7fffffbfefffffff77ffe000055557b7a800000000aafc0000000000000000000000001e7bbbbb8bcdb66777e6ab32bbcf67fe63f9b6ddffadf57fd68a55f0f0e7c77ebeb9efff5c80000000000000000000000002295682821215fafae7bfd540
  | 3, 6 => 0x3ce66666179b68888a895445651c0cc002916889981988cc0ca3541414102100028c200000fd7ebffffedfe7ffffff33fffc3199999e86493333532a99a879ffeeee2f37f99ddf9afccaf0c666667a1924cccd4caa66a5e7337731fcdb6eeed6fabfeb
  | 3, 7 => 0x2aaabdbd400000000557e017aaaaa000500155e00c0001042200010102444440caa2205e683fd11fcca6eff86f83feb452af87873e3bf0f0cf1ff865ffffaaaa84857ffffffff550114abe1e1cf8efd7d73dffeb96bdfeaaaa1215fd7d7f8fd400
  | 3, 8 => 0xe8f87f807c8bc55ff0fe67f868a55f0f0e7c77ebeb9efff5c8f39999985e6db3332b355995fffc3fd57fffe5555054f2abfffffd555464afffffffffaa837deeffff7f7edfffffbeaffff5effdddd4f4effffffdffbb5494abfffd49a07ffffab03ffc
  | 3, 9 => 0x3cfff777179bf88aaf897c457252affff52681ffffeac0fff0a3e1dc00522f113b833199819e7ffbbb8bcdfeefffefbf76be8f87f806802855ff0fe67f81252affff7b7a9ffffeac0fffc0000aaaaa4d000000000155e7fffffeabf65fd5557d4fea83
  | 3, 10 => 0x3ce66666179b6ddddadf56ed7d1f0aa00a9178abfe1fcc550fffff55555b2fffffffffeaa1b6b54000212158000054fc000452af87873e3bf0f0cf1ff8652128ffcc52201bbff4ac0ffa0a30198005225113303301981fffffffffffffd5557d4feabf
  | 3, 11 => 0xebf9ff99fcefd77ff5feeffaffff0ff55ffff9fffe1ffcffff5eebffebefdefffff3dfffff147033110acda22660662332b41199111404090022520a8001252affff52681ffffeac0fff3fd00aaabfff53fd543fe1fffd4783fc01e45a227706623b83
  | 3, 12 => 0x3ce66666179b6ddddadf56ed6ae5ff0ffe7ef7f5e1fe3ff0f914abebebfffffd7d73dfffffffeabffffffea7ffffffc3fffff402aaaeb740ff550ff87ff9fe805555fffa9feaa1ff0fffcff9f99fe5ffdfbb33f37799f9ef373330bedbe666566ef32b
  | 3, 13 => 0x3c40222217994dd550df06ed651cccc882916c8999598acc0f5effffffefdeffffffdfffff5f7bbfea9f45b7ffffefabfc3452afafafffffa0a0ca1fd57ffff0ff55ffff9fffe1ffcfffca3819800522d113303311981f42015403e44a000005402a83
  | 3, 14 => 0x3ce64444168b6ccccacd52207d1f0ff00f9178abfe1fccff0cff9f99dc5f6dfbb33f377995ebdffebeb9f1dd5557d0fe832e8402a807c89455550fe07f87af5dfdfdf7ef7fffbdefffffbeb55fffff6f53ffffff81fff9420000002042000000400001
  | 3, 15 => 0x79cccccc2f36d1111512a88afa3e1fe01f22f157fc3f99fe1c94abfffd49a07ffffab03ffc452af87873e3bf0f0cf1ff8642e0c00dd06e855401403200f3a100aa01f225155543f81fe1800015555edea000000002abf
  | 4, 0 => 0x3ceee666179bfccccacd7e6562e0a00ff06e815401e03000f3ffffff55fb2fffffffffffe18b83c03fc1ba1d500780cc03cffffffffffffffffffffffffedad50000ad97e0000153f000cf39999985e6db3332b355995fd7ebfeabe45e7ffffff33fc3
  | 4, 1 => 0x3c40222217994cc440cd066562e5f00ff06ed75401e03f00f0a10088005225000002201101f4683fc03e44a2aff87f03fc305028000024030000001980017deeeeee2f36dfffffbeaddafa341fe01f225157fc3f81fe1ebdffffffdfbdffffffbffffe
  | 4, 2 => 0xfa402aaafdbd4ff550fe07ffe8200000080800000004100003a3e1fe01f22f157fc3f99fe194200141460e200000040028dffffd5554242bffffffffaa81fffffffffffff5555f53faaffa3819801522d157743f91ba19fa3d13fcbfebf7227e6cf33f
  | 4, 3 => 0xe84022005489455550fe06e87d1f0ff00f9178abfe1fccff0fa3e1feabf6ff157fc3f99ffff47fffeabe45faafffff3ffc3fffffffffffffffffffffffff7deeffff7f7edfffffbeafffcff9f99fe5ffdfff77f7f7bbf9420000002042028280700141
  | 4, 4 => 0x555505602a817deeffee7f36dfffffbeaffafffffffffffffffffffffffffebdffffffffffffffffbfffffbe40222217994ff550df06ed68a55f5f0ffd7fe1e19e3ffacd042200010102555541daaaa06b95682821215fffae7bfd540
  | 4, 5 => 0xc5bafd7873e3bf5ffcf7ffae479cfccee2f36f9999f9abccafa3e1fe01f22f157fc3f99fe1df7337775fdfb7766566abbbfe8faff807c8bf55ff0fe7ff87d1faffaaf9178abffffccff0efbfffffefeffffffff7dffffc94abfffd49a07ffffab03ffc
  | 4, 6 => 0x92957fffa9340fffff5607ff82e0f00ff06e875401e03300f3a3e1feabf6ff157fc3f99fffa2dffebeb9f1df87d7f8ffc32d39dffffe9749fffff76afff97decffdd7f7edffff5beafffe4a55fffea4d03ffffd581ffe494abfffd49a07ffffab03ffc
  | 4, 7 => 0xffd07faafffd4ffff0ff87ffe2e0f00ff06e875401e03300f35effffffefdeffffffdfffff494abfffd49a07ffffab03ffc41088000404090000020a800000000055026800000000000f0a3819800522d1133033119818b83d57fdffebd500780ceabf
  | 4, 8 => 0x3fe7e67f97ff7aa88f89dc47e2e0f00ff06e875401e03300f10020000100020000008080000b83c03fc1ba1d500780cc03c05028000024030000001980017deeffff7f7edfffffbeaffffa100aa01f225155543f81fe1b6b540002b65f8000054fc003
  | 4, 9 => 0x9797ffffab743fffff579fff8240a00ff026815401e00000f3ffff5555090affffffffeaa0000015555edea000000002abfffffd5554242bffffffffaa8079ccdddd7f7ed999959aaeeffffffffffefdeffffffffffff000015555edea000000002abf
  | 4, 10 => 0xfffffffffffffaaaafa9fd57e000055557b7a800000000aafdb5aa00015b2fc00002a7e001ebdfffbfb9f9dffffffbfff7a3cfe7766179becceeacd766568a55f0f5e7ef7e1e19e3ff0fbff55fffffff53ffffffe1fff8b83c03b81a81d500780cc028
  | 4, 11 => 0xfffffffffffffaaaafa9fd57e017faaaa000560155e00f00000000aaaae6d400000000155f22957c3c39f1df8f8e79ffc72faf87faafdbfcffff0fe67fffab7dfffcf7e77fbffdeffffeb0c666667a1924cccd4caa66a001540000001580000003c000
  | 4, 12 => 0x28e06600148b444cc0cc466060000000000000aaaa0ac0550114abebebfffffc3c33c7ff5fffa015557ffea7faa87fc3fffffffd5554242bffffffffaa81fe805555fffa9feaa1ff0fffce914001e107102800c200006a2957c3c39f1df878678ffc32
  | 4, 13 => 0x78055000030000f0018001fe805555fffa9feaa1ff0ffffffff5555090affffffffeaa07fffeaaaa1215ffffffffd540bee66eeebfbf6ffddadf57fff80001100d0000222206403302fbddfffefefdbfffff7d5fffffeabffffffea55557d4c2abf
  | 4, 14 => 0x1707805502403aa00f01980008613003380c924400a4150053ffff5555090affffffffeaa05f7bbbbb8bcdb77777e6ab32bd72af87873e3bfff5cf7ffae482111111d0c92000004152252f3d9dd985e6db77feb7d5bb5f47c3fc03e45e2aff87f33fc3
  | 4, 15 => 0xffffd5554242bffffffffaa81ae55f5f5f7ef75541943faafbfd1eabfffff5ffd57ffe7ffff47c3fc03e45e2aff87f33fc3ff402aaafffd4ff550ff87fff86333333d0c926666a65533535cabebebefdefebc33c7ff5f7fffeabfe1bb5ffffffffd57c
  | 5, 0 => 0xfffffffffffffaaaafa9fd57faf7fffaaf5877fffffeffff09b5aa00015b2fd55543ffeaa1df7333330bcdb7feed6fab76b00bfd5550002b00aaf00780008a55f0f0efd7fe1e19e3ff0cf16eb5541090afd7ff3dfeaa049001555549a0550000002abc
  | 5, 1 => 0xc2191999e82483333532219a9d1f0ff00f9178abfe1fccff0cf18888885e6db31103355995ffa015557ffea7faa87fc3fffff402aaafffd4ff550ff87fffffaafffffffa9fffffff0ffffffffffffffffeaaabea7f55fa084400020204800001054000
  | 5, 2 => 0xfff87faaffffcffff0ffe7ffe2e0f00ff06e875401e03300f1b5aa00015b2fc00002a7e001800015401e44a000000002a83ffffffffeb76bfffffffffff9d1f0ff00f9178abfe1fccff0cf39999985e6db3332b355995ffa015557ffea7722076c3bbf
  | 5, 3 => 0x2840000000000000000800001d1f0ff00f9178abfe1fccff0c5c1e23feadd0ea803c06645e36b555557ffff8000054feabf000000000000000000000000079cccccc2f36d999959aaccafffffffffffffffffffffffffffa015557ffea7faa87fc3fff
  | 5, 4 => 0xbfd5550002b00aaf0078000788044442f329988819a0ccae4a55fffea4d03ffffd581ffe00000000000002aaa82b015406d6a800056cbf00000a9f8007f5f0ff55fb7f9fffe1fccfffc02ff5554000ac02abc01e0001e7333330bcdb4444544aa22b
  | 5, 5 => 0x1707807f83743aa00f0198079fe805555fffa9feaa1ff0ffff5efff5f5cf8efebebfc7fe19747c3fc47e57e2aff87f33fd7ffd57ffffffd4fffffff87fff7dccdddd7f7ed5511512aaafffd00aaabfff53fd543fe1fff9e7333330bcdb4444544aa22b
  | 5, 6 => 0x555505602a80000000002912800000000000fa3e1fe01f22f157fc3f99fe1e18cccccf43249999a9954cd4e8f87f807c8bc55ff0fe67f87d1f3ff22f917aabfebfcdff0f0c446667a1900cccd4ca066a1e7333330bcdb6666566ab32b
  | 5, 7 => 0x7deee66657dbfccccaedfe657f9fceeccaf37dbbff5feeddafffffffffffffffffffffffff805feaaa8001580557803c000ffffd5554242bffffffffaa81fffffffffffff5555f53faafdb5aa00015b2fc00002a7e001ffffeaaaa1215ffffffffd540
  | 5, 8 => 0xffd57fffeb740fffffff87ff9fff0ff00fd979fffe1ffcff0cf399bbbafefdb3332b355ddffe7337733fcdb6eeed7fabfebffe66eeeffff6aa88aa9d557e00001111504800000000022500000000000000444404802207ffffbbbabedfd5557d4fe22b
  | 5, 9 => 0xffe6666657db6ffddaffd6ed7f5faffffd26d1ffffffccfff3fffffffffffffffffffffffffffffffffffffffffffffffff03018019806412200500880292400000000001feaa0ac05503fffffffffffffffffffffffff47c3fc03e45e227707633b83
  | 5, 10 => 0xffffffffffffffffffffffffe00332222000120044a0050003fffffffffffffffffffffffffffffffbbfedfffffffffffebffffffffffffffffffffffffffe804444afb29feaa1ff0ddafffe15401090a3fffc3ff8aa07e7f2aa2210156effd7fb9540
  | 5, 11 => 0x9295555500000aaaaf0000001f9fcffccff37d99dd5daeeeaffff5ffffffff3fffffff9ffffe2015513fcca6eaa87f83febffffffd56a42bffffffffff81ffffffffffffffffffffffffff3f9ff99fe6fa22aaaa5d555fd7eaaaaa00147ffffff31540
  | 5, 12 => 0x92957fd528000fffff5607f81ffffeeeeafb7fddddfdbfccafffffffffffffffffffffffffffeaaaaaa12007ffffffc1540fffffffffffffffffffffffffd1f0aa00800500154150c0003ffffffffffffffffffffffffffa015403f64a7faa87fc3fc3
  | 5, 13 => 0xfffffffffffffffffffffffffffcc888884845ffbb5ffa55020241fe00a000002a800015407fff3ff77ffff7fffd7ffbffffafd7fd57c8bcffffffe67f87fe80000084801540015300003ffff5555090afbbbbfb7e8807ff337777fffb7766576ebbbf
  | 5, 14 => 0x7ffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 99 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 99 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 753 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 753 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 753 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 753 then wireAt i else 0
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
  | 5 => 14
  | 6 => 247
  | 7 => 946
  | 8 => 539
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xffba2fe7fe86630be28fcf68e05b0ce9dcc40062cb6a0abaa976b8eb95d2679a8a3ef6465240cb2c454d90ba39b0c73e3881b16b10516d25
  | 6, 0 => 0x504ae19a4eb5e7be4df097a0483f27024835794b482b6c2f477516ce46f2ed0e4441ba77442f1a9043a879dd432c53cb4267b6d23dca5a8c3d0938d53cac987d3b90288f3ac778d139fe346c37dbcef537537f84358a094734ea99c73443161732ecdc4830f51abe30e3552e2f40d9a02d70f4f92d1031822cf927352c0b55da2a83635b2a82de742a17ad1029ffdfb928b9055a270d9af626dedee625ca8d7524997b68248a046924535c8923d0370323b3b0ee223e1caa21b7d722202af72b1f8e1c2a1e8f0bc81de4d7221b58b26318aa20c116acae3816ab2569140b889b0e47d33e0ba9051f0920e84b065386dd04f4398b047e0c7b047958ca015d2d04
  | 6, 1 => 0x8d9e0afb8d98b05c8c9b44368c2bacff8bd1ffd189f7d1be88f4729688c4b2de883222bd87dd490a856cceeb8541c412805fd7e47d5c0e697d5803057cfb40037c4178027c29caec7ba217f97b358d517a67922e7995f4ac797a653977672ddd76e0827274becc95706183316fb00c236ef35e2c6ee75c656edb2e886b8bf8496a31da7b6988de68692c3e106614fd9565df540064a1f8e0645b748864276adb63bc59fd637d363563797d1c6360bd34619946db61190ac960cce5f6601b9ea35fac076c5f0bc4395cd8e8ee5c8ff9e15b5da3775ac5dacf598fd7155978ccc858af886358a9e7fd567b12935466ff0f538d4089535e84795141643250dc68d6
  | 6, 2 => 0xc7b37996c736d63ac463debec35ce37bc31dc0d4c2f46d7cc289b0abc276134ec1bdee8fc0d4d7a2c0cdec64c0bb27cabedd1618becb5088bbd88afcbb1c93a7bafcce6cba572ba8b9cd5992b96faa80b89da518b889273cb661ce22b5741829b4b1c850b47fbb78b3b288cfb1c169a5b19bac48aff791afaf607babaf2a9c3caf213d7baec49d23adb5d840aca7922eaaa909efa9f3d39ba8a9707fa69a6feea5627e44a48166c5a44bb2c9a1ad76c49fc463059f2836289f2052209f112bdb9aee75b49a5dd11a99ff379499259f9c98f6e38c97fd7bc697b657529647a358943b8237932ba7cd9294a328903bff908ffa129f8fe938f78fe11c538ee5be63
  | 6, 3 => 0xfefe2cf3feb7aa46fe33e23ffd98077dfc74ac1afb0c773cfa9a7e07fa4a2763fa0b906ff917c315f819d5d5f77cc70ff759c8b8f5f7c97cf5606d22f35b4d31f20f6635f165318ff003375cefb0536fee41cf92ed547d35ed517e0aeb5cbbabeb4af61beab639b8e8940554e7b56429e3805f3fe302c866e12d79b7e121e5a9e0322e62dfdec659df68e9fddf295f8cdec8ed83de1b51dbdcf51a56d9dbb24ad82d023bd5d45ea3d34035b4d3310f6fd233a349d1c40c12d0597536ce89fa20ce0fe58dcd75a81dcd37e670ca97c6b2ca543156c97823e9c7bd81a5
  | 7, 0 => 0x120d0f3e110d860010cb24df10215d4f1012983e0ffd77280ff995ac0fec53740f9d2ef00dd65cfc0d9fcfca0d8014360d3721ed0cf334f70c902a490c51f0e90baad0170b5267ab0b4428630ae507220ac65b250a8910280a448bfe0a35e04f0a04f8520940c2920933948308c240fe0877477e080ed280080d9ecc077c03980777873807689f950702ce9706702c4b065386dd0650a42c061fa53005f4b6be05f3e1be05417767053fd13905315133052b320004f27c6e04efe5920469870f0444882203ac647f039d8bc8038c13ee02e1221302dd72760285c8da01d9bbc601c8edaf0195f83c010f314d00fe0bba00e3454100c6e6fa008cadbf005a07ef
  | 7, 1 => 0x220049b521b89a8621aab8b82182218f21811b9d2180fbc12175bda5214a7dcd21491ba620cdd00120b16fa020ae554020a9d5a32078c91f2078117a204a2fe5202c095d1fc36eba1f53d4e01ec5cdd51ea4bd111e6fda161e6421681e4bb9171e2ef8a01e14bd7d1db0efb71d9db5ae1d2d173c1d1df0f71cd38c101cb7cc3f1c5b2ca51c355ec21c0f84c21be5404a1b591b101b06643c1a8ed1bd1a05dbac19edad7f19832d15195f3bea1935201218780cfb181305c3180efdfb17f731ec179f56e0178e88c91776e90c17756428175808f016fee69616d9da4616ac241d165248d9152e337514e04d83146759381424bc5813525e14124b489e12344f22
  | 7, 2 => 0x2e51cea52e4893422e1b1a982e17c79a2dd1e7c02dc2b55f2d7716ed2d62ead42d457aa52d3c4e342d3aff422d0d3d162cd9ad822cbc7aba2cb24ee02be875e42be83dee2b9b32122b6264c42b3f4dca2b2ee6b12a9d14172a6230c029ce02d529a144a8296ceded28e7344628b5cf0b289cf0c8288d79c928786740283e128928370b7228181b2a27daf61927c49a3a2795f4ba278a8ea8278a5c5027848d532773b8db277030e427658a0526cf67d32690bff92647d3f226332fcf2616ccf42604191425b09a14259602d1254d36b025490c78252993fe24a7126b249ed59223dc85f723cbd7ca23bd7fd622f80cc922ee04ba22e324e622b8d0112271615e
  | 7, 3 => 0x42281bed41f4c3ec41af5a8141add90841665d3f40ace5ed4062af313ff1df053f939def3f8a892c3f341a963ecaee313ea5f0a53e7ea2cb3e06d4c33da1925e3d3953f53b56b80b3adc471f3ac53c603a156c473a1361173a12801f39c3ebeb3926d0fb390fcfdc390fc9263782deef377e35a03757743e36e9b4de36b585e2366f70bd3649fda235e8d44b3524f826351f4d2534b1ebf2347febe2346607f83382742a33444f00330fd5ca32efd1de326cc3e332607e9c325fc7243254bfcc3204fa4d31bf4deb31b1172130fdb59830fc9c9530ea050630cc821c30be633530430d2f2fce003c2fbed9f72f996bda2f3605002eecde952ea2529b2e8bd2fe
  | 7, 4 => 0x52c779855283bea75249aa2d5225c30b51bceae651b91b8351b27c0b511fbe8b511e7b2550f773b750a69b4550705f92506bb8a350216f3b4f9dc3754f9b58fd4f794c924f58c62f4f29e0d14f10b6a24edfaee24ed921a54e663a524e5a81a44e50438c4d5727714d3d5fe44d00fea84bf6ce9c4bf172314b96cca04ad9d67a4ad8304c4ac391134a77870c4a1cc89e49894689497468f2495d7fa1495b22a5494dc8ea49247301491384b748eba98648dad23848d96bda48d1af474879812647d8c0a34784e9054685813f4634331746250cd245f0c4dc45744023450872be446036eb440e2e5c43f68e9f43ce907843c02be143865724432d4a3a4238d4a8
  | 7, 5 => 0x61f528b461cd611161a49db9619ef2b8612176f46107235260b4ef9f602730d0601b9ea35fc444005fc198275f76212f5f739b2f5f0aed525ec9502f5e849fe05e7a48b85e3ef37e5e253fc65e12bb1c5dab64d65d9fa41b5d7c42285c75eba05c6f06355c5e381e5c4483305c37febe5c19f3645bf9ce315bf685265beaa7ec5bd7019d5bcd3a2f5bb5aa935bb265c85b5bdba75b2597be5b21f82e5af9d14a5ab41cee5a9ac02b5a518d535a25d20559fde2ca58ff5b215801c42a57bef35d57b36da456b3e7e056a319c9569aa0ae5627727b5584b2875566d9d9550f26235506e3675498acb3545d04a7545a9bac5442c47554293bdc53da855c53877f18
  | 7, 6 => 0x76d780d676cf6a3a76186542758401bd7559116d751f57d8750cc31e746f14e67464f891741914da74048e9873e0f25572fb49e772c5d43972a0694972720c9572226be5720aae9771f18ee771809d0170dfdc7e708c04e0704013f56fdf303b6e7d88a06e354fdb6dbdcfcb6d5cf94d6d2c8b806ce793366cd6c8606c543ca86c4f90426b606f4e6a9685666a77f3216a7398016a44014769e2c96069aae2a569840b4f6974e50a6889e0736841a67f67887f66678286006770f194670e1cb866ecf7c466e2dce066dbb40166991e53669225b2668ca77765b31ead65a550f963e0daa363794d07630f3999630a18df62ccf2c46221ed7b6220231a620cfb82
  | 7, 7 => 0x89a8159289a68d6f899abba3898eedb2898c180c8959ec9e88ddddb18812a9be87e640478746381b86a6bff686a57798868e9052867d885d8639d35d85325e8684f1a8d884b54a5f84634d448422344c83f37ebe83d55b4e83bda7098338b34d8322bf5c818ecbb68168d1ec8114bdd580c26a0880b062337f7740317f6643967f34ac6f7f19460a7f16c98d7ea82eef7e1641fe7dbea5f77d996a0c7d65015a7d573e807d475ee27c7c8b577c5e952b7c4de4f57bad60697b5f54757b3f20127b3c6fc47b2cdee67b205a2c7b0f8c157af6e92c7acfe91f798b8680791ad33d78af36c1788830f17845acd67816723377f5cd5477dab3ce776d562d76e2be9a
  | 7, 8 => 0x9c6c5b109c542b6c9b6fb6219b680f909b53d81d9b0e5f319aff38ec9afd2e339abd2e659a9a9c9d9a5a1d339a3d755e99f2fabf99f07409993a6305992c23bd985fd898981c1dba97826af9971b8fdd96dbb83896b6da38965f42d8960ed42695ac903995060f15945064bf943b823793dbdd18939604c3938c8ace93745b2a92184db791e15be491a1805b91945fd9915e549190f27a0090bc028e902524eb8f89be728f4736618f0d1f5a8eaee2548e73314b8de4625f8da15e9c8d711fb68d32f1478cc7be828c9b44368c54985a8c1de0528bd1ffd18b4205528b41cc588b05909f8afb01f28af0edc38aba84428a6c67b38a5080b98a11c34589b93b5d
  | 7, 9 => 0xad2eddccacf5c393ac65906aac52b293ac523555ac2a84c5ac16f3faac013418ab05ec51aa95e791aa66fef0aa5056b2aa1d5a1caa05fb8da9c70475a9a9145ba9873909a9430d46a8dc3fafa84c7657a8338574a7d3d57ba78f31a8a76b286fa73cfccca73751cba6daaecca6c5ca76a6b3d68ea6971700a67bea5ba611727ba60b2c13a5df2d46a541e7aea52edc54a4b936b7a47572e7a41cfef3a3ff13cfa3d75291a323c780a314a13ba296c985a249654ba1b94fa8a14e09a6a11191f4a0c97d86a0ba5741a0b572eaa0aa0458a0331f3ea00a0aa49fe9ec669fc463059f73db939ef5815a9ee8402f9eb668fa9d693aad9d5752709d2030b59d0baa73
  | 7, 10 => 0xbdaed146bda6d551bd816734bd343ab3bd0f724abc4f83f4bc1792bdbb2e87e7bb1f6992baf17080ba28122bba1050b3b99cedabb98de3f4b966b376b9647dd8b95c4acbb951b987b9113bbdb8d43dedb7b5fe2fb7789a57b777c4cfb754e947b71603e4b678c9cab6783b91b5f12616b5d99231b5c738d6b574d8fab55bb435b5582c3eb537b285b44b4698b3f5b8e0b3e0c6e7b3a760c3b363f10bb34a013ab33107d2b2e5cbcfb2de4f3db2d3af00b2c4ea93b2a1d77eb21132e4b195638cb1714e6bb134eff2b03607c1aff90b2bafa095e0aeac7f4fae996afaae88d311ae322b3fadf88a58ade8777fadab6a14ada54cd5ad4d9ebcad3c9579ad3007c6
  | 7, 11 => 0xd0070b00cfcce651ce9b3c12ce763cc4ce066fd2cd7b9949cd3d5fe9ccab5ddbcc669e25cc478247cc3dd6abcc15e770cb9de560cb7526edcb214f4fcb03894cc8c44279c8bb1e6fc871f6cbc8677298c839d281c7fd67a1c7e7b523c7bf2e41c7a5d554c76058dbc7272ac9c65ac91bc5ba0898c5abc950c57678aac56630fac53386e3c45d8fa7c45af3f8c412c2bac3f6374ac3d239f0c3d0cfa5c39b3570c3013315c2dee86bc2589c56c257be03c11c134cc0f7b388c0f303c6c0bb27cac0684832c05b82abc047c27ec03691f8bff84702bfee87bcbf9f569dbf9eb5febf87a256bf7ad17dbf16cc31be77e811be70644dbe28080dbe14056cbe0edd4d
  | 7, 12 => 0xde6f41cade635fcdde096a95dd188955dcc11cffdc536908dc3ecb7bdc2f9540dc203b73dc1e7956dbb49797dbb46fdbdb80ec10db7d4b5cdb640746db19108ddb126aabdb125583dae8fa02dac79d07dab1d0d2da600f6bda2b0fa7da208f12d9c766add9541a87d8d29febd8c1d1d4d8c02ba6d8b3a6c1d8ab8c6dd896998dd7d4ee3dd7c9d0fdd79fc674d78591e4d70c6e5bd6dc6f81d69e9c4fd69cffafd6617c80d654ba97d5cb5d14d5c22955d5221d85d4f9c91cd4a27a0dd4a25d6ad45cea96d4550fcad40fa247d40d082cd3eace02d3885ee8d2f06e18d29b90dad263a3ccd25ed2d9d233a349d202a09cd140bed0d10f5981d0e504acd008803e
  | 7, 13 => 0xf0b3f493f0af8180f0507538f02e46a4efabf436ef5f6388eeedbd98ee6e484dee0f2c2aed853575ed438186ed36b700ed2790bbece553b0ecc76811ec3446d8ec1a55b1eba38b26eb936030eb7388ebeb5b6847eb1ba777ead661aceac73b67eab87239ea72a264ea2c7e8aea267ae4ea0dd1faea010cc7e9d2a346e8b96856e8b7d65ee8975068e875cb50e7c40904e734cc23e70272e5e592816be56d3d5be567925ae4d7559fe435a3c2e42b15fce411372be3ec191ce3d48edae3d1af63e36cade1e2a40986e24d3f82e1db59c8e1d7d1d1e163807ae13c0a65e123dac1e0c069efe0958d46e0183b01dfd5d471dfcc4edcdfb0ad65df95fb0edefe42a2
  | 7, 14 => 0xffed5e5cffdf9f6affd52eb8ffa51c9eff7013abff68985bff02a931fedbb7f7fe9888c1fe6c9d00fd3b8b21fc1d4b35fbdf11d5fba17b77fb762a92fb71f144fb48ea22fb44f4a7f9fb3edcf9a492cff8e643b8f8bf6ecff7c4f1aef7a2b9c8f7a0f4e2f75ce064f709ad7ef6cd4f05f6bc8ae0f68d021cf6787feaf65f197bf5ef30d3f55246cef543e80cf4f61812f4cad83af47d0d34f4737d4cf473714bf4628877f4182a96f3b3c8cff380d692f35e7998f323f456f31cbe89f2c866d9f1e5d68df0f52b22
  | 8, 0 => 0x2417f12f2406283b23d66c01224ab559213adaef20fe59dd209f67772073dbac204a08291f3737ef1e1f0c7f1de9b2d51d48f2521cf51ab41cca14431c4f9d401b7a5e6c1afe2ed51aea0a4d19056fde1795e8971583786213741cbf12afea6012034bf411aa665d1134d98b11337061100673930fd78a7a0fc3b1df0f5b4b4d0f3fa5900f3ad1d20f0eb80d0c7be21b0c773f860c5d09e50c0d30c80bfe0a830aa809520a39349c09de22d109cffd82092d7b5908f35af2089092cb085d45d507c4f17b074f5184072f7f9a069910f8068a0226060e483704d9263803976f44029f3d0302364b0c0225911702073845011ae94c00e490f200e34df100ddf2a3
  | 8, 1 => 0x3eaffdf93e050c1e3dc259163db6d5af3d4653de3d421e443cecc7523c5548163b6203c23ac240543a93fdb639b9f00639b5888338e13390386f3fd6378e462f375cae6737599ab236b8da2f367490733670394336650291360eea8235758c3a351a71ab346df1223415ef4933af252d330fd5ca32f7a62631cd2cc2316461b02ed6cecf2ecb0af82eada9342e8161812e5ad0f42e4d59812dbc729b2d9c2f0a2c76797b2c75d4d22c1b908a2c07c3d52b745f432b6276682a7f57d22a709c152a4383fa29cf964b29c146902993b03c298a64c928d33cda28c7ba93281f54352795f4ba2770017727335ae826bb185826404a90254a64ef25050bbd247c3e7f
  | 8, 2 => 0x611f4c9560e2837260de9ed760b4fdac606bdc575f42f66a5f0aed525f0070025efc72495ecd2f0b5e76f40d5d9313835c09abb45b642e405b0107145a9e160e5a3189ca598a1078586cdc5d5843cc14582c6ced56fefd6556e8bb2354faa4b654b439e8548865cf547a381d53a138d552d9dbb352c743405288adbf528778155214412e51e8ca485184b1505146eedb504068654f47666b4eca5aec4d1f0d0a4c197ce34b8bd0864a65ae6f498946894979bcf24974c04748729a8747fa03ff479eb2bf4729fcca4719203d46710d2044bce07c44a1f91243ef3faf42a966054210a9cf416b83fa41082a1640fbaa5140656172404f1c0b3f2f8ff33ef80327
  | 8, 3 => 0x7c5139427c35fc257b34b1e67b0689127a915ed17a4a86af79d6d6de79478440789c2ad67806fb3477cb535676f5200b769239d87652482575f504477583527675799391741e585273f5bfea73f1f2d173e2a59b739aba4d72973ea3723112c2722f1a60716e180b71219ea570c409cc706ee542701cc08b6ff842d26fdeeb236e99fac66e6019a66deb298d6ddf9bf86dbc6b376db8b9526c6fb5386c53776b6c3fb0cc6c2af9786aad1ab569b050426990f250696c7d4d687be4eb6820446d67887f66670c27f9668492776673a3f3653f8376650d018564fe0ced641f140363e0daa36379968f62e4a82462e1516562df2e22623d59bb61c4ca0961aab76f
  | 8, 4 => 0x9980045f988a940b9856c76d971d1063971576b396d0746a96bfd52d9676bde9961097e395a5e4029501a0859462b9ff943c37c0936e5d7d92b76c1d924c0e449176e311909eb996904481bd8f0d1f5a8ebcff4e8e6174548e53f6198e446f9c8e2a5d028d9263128d8d8c8c8d6196138d4cfa1f8cf9d90f8bf9ac1f8bf8ef468af699a08af104c38889514787d44ae6878bfb7786ca8c4986b12f5d869920c38679d8ee863e8dca84c7ef0684515c6282fcaaae82bdd06b82912c5381825f16817a4a4980f86743808328c380761e008059a252800163fe7fd0a08c7f3218677f19460a7e66cd0b7e439ce07e22d36f7e1a41d17df89e587d8efbe07cd1c313
  | 8, 5 => 0xba0d321fb9b6b765b9797ea2b95c4acbb94a71c2b8e99161b8d96746b893fc46b6b9fdb8b6074455b4bc9425b38388a0b2f97e81b288bb04b1c03c6db07cfb78b07988ffaf18598aaec60e88ae42d19aae320383ae0204a9ad5b52d7ad2b887facf5c393ac905a35ac857047ac36fad4ac0707d9ac03c689abd1ae2fab24231eaae6729eaaab0016aa0ea173a9dcb0daa9950cc8a9873909a87d0737a854886da7d86a90a7d6ccb2a7b45779a707e295a6ca2c42a624e046a5e1048ba4b1058ea4219285a3bc95ada250b03aa1f93924a09966279eb0b8559ea809f79e2ebeaa9ddc40279d99e6009d4346a79cc2dcc39c975c789c2db84899f3538199e605dd
  | 8, 6 => 0xd744e4e4d70629ebd6d9413cd63718a9d6069045d56e1b5dd5615f69d4a765cad4555e61d3dcceafd3c2bc15d33ae6d7d3360f72d2ef6187d2cc32a8d20732cdd12c9509d08ef8b3cf2bfc21cee4c0d7ce21b05acdaa8891cd2c68a3cd12eb77ccf611f9cc498e70cbf8a2e1cb9ed109cb644391cacc134fca6f605dc9c2ec3ac88e04d1c7b2b977c7a1eb60c712a95cc6961c3bc665ab70c65c11b6c57e8c6bc57106b6c541960cc401c7bcc3fbbc62c3de79fcc3951c46c35c2706c31a71ffc28895cfc2838668c1c961a3c1a17268c007f3c7bf932072bf203be4beaa9bedbe46a967be28080dbda79e73bd343ab3bcb2b5c1bbe65413ba5dd02cba0fad65
  | 8, 7 => 0xf3e99500f3af6996f39a63bcf29f9c74f29d48ebf28e22a6f2721ab8f1c13b9ff1551f9cf110d2ecf0c94cbff07ed1b1effe5403efa70086ef463ff4ed4cb68cecd2ff23ec628b55eb9a0147ea52f08fe8a34a82e79942e3e7919837e7484ecae6dd75bfe6c5ad87e682d354e5ca1755e5b9d19ce4f1973be4c3df4fe4491768e3693597e2b31bb3e2a438f4e2699555e18cd7c5e11b01c6e0ad28e6e052c65fdffc3c88df80c0bcdf752a01df3041e7de2863bfdd82e64bdd4e61d9dd2676c2dcae7700dc11c6f9dbe4cf51dba8f6f6db22e5a3dab1a916da3e4308d9ce1a0cd98aad38d980a4dad8a178c2d886ad6cd866e599d85ec19bd85153c2d76b586d
  | 8, 8 => 0xffa59132ff4ee851ff42f187ff11ddb5fe2600bafdae81a5fcfd74c7fcd07d12fc481500fbd7cab9fb7f6cb6fb7dff07fb692170fad91c3efa8ae9a3fa3b72c5f891dd94f81e769cf7e6f7f4f7984b9cf6b1a46cf649ea54f4ea3e47f4e5aef1f4d53b27f42190f3f3f7ad9d
  | 9, 0 => 0xfbb07c3ff98822dee0183b01ddcd7784cd087d4bc56e85b2be137c31b398956eb2f317faaa179779a31aba409222e77085e9baae7b9511f563e0daa3586cdc5d4328eb013f2081f1343d60ba2efa422725b09a1415d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x6423060980000c8650c1300e61088c9288020043080320c04006423060980000c8460c13000023064182601c8350d905100590ea1b240200801c46050c301863906c880802c4750d9101005a8e21b20a200800c843084301
  | 6, 0 => 0x388c0a186020010098154c04000b31060980801d4305143010021ac21826020062114454c0400e2310609808000a610c130100308c41826020043184304c0400001826410000194620c130100388c082c6020037440430c0400c42288a9808005436055301003a8629886020007984304c0400e21b20a18080000460c1200003a86082a6020025118254c040000080861008000e610c13010001cc218260200320d9200c04000002c86100801c8604c830100000401904020000194430804006ab106098080000304c8200
  | 6, 1 => 0x60a1840200720d9050c04000001c86100801c46041630100000032184020003988304c04000018286100800004350c201003a86c9006020047095250c040000230609000011c254943010001cc41826020073119250c0400e21b24018080006620c13010002cc21826020003984304c0400ea182071808019442109301003108a22a60200000d8154800000010864100801d430406301000808c0aa6020071188304c04004231060980801c43045530100000ca1824000027059350c0400e2182091808011d620c1301
  | 6, 2 => 0x308c418260200710d9200c04000331060980801c46050c301003886081c60200000c830480000ca210849808001e610c1301003906c88060200710d9050c0400002306090000055620c1301000808c0aa6020004988304c04006e12a4a180801c4604c430100388c099060200710c1054c040086b106098080000650c1200001382a8806020045584304c04004e0b26a18080012610c1301003a8608246020043188304c0400001a80a100800dc1544030100228c422a6020071188304c0400641b240180801cc42484301
  | 6, 3 => 0x12ac21826020004988304c0400e230262180801c4604c8301003a80c9a86020035594304c04000f310609808011c2549430100108ca2126020027055100c0400002306090000040360553010001cc21826020073109210c04000f3286098080194654c1301001a86c82860200364c4100c0400eab1060980801c836414301000004c0aa40000710c1404c04000032860900001944210930100328842126020071181058c04008a3086098080016620c1301000008c1824000003988304c04000023060900000003210c201
  | 6, 4 => 0x3886c9006020001988304c0400e41828098080000460c12000038860a0a6020042194424c04006c988201808009446095301001b84a9286020045188304c0400001b02a90000000000c410000000032184020027059350c040084b0860980801c430412301000008c182400000008043080400e418207180801884511530100388c41826020000014430804006423060980000004605520000390c09906020005588304c0400e230286180801c836440301000808c0aa602000009815480000423188498080115620c1301
  | 6, 5 => 0x1088c9286020075109210c0400c41a86a98080195610c1301001b82a8a86020073109210c04006a3106a98080000360552000012ac41826020010118154c0400e41b20a180801c8604c830100388c41826020021188304c0400001302a900001d4324c8301000008c1824000071181058c0400001b02a90000000650c1200001006421860200001943048000042328609808001e620c130100108ca2126020003988304c04000530860980800403605530100388c082c6020000098154800008cb08609808000000000001
  | 6, 6 => 0x388c41826020021188304c04004a10886180800843210c301000008c1824000046588304c04000030286100801d5610c130100000c0a184020002984304c0400002302a9000000a650c1301001906c9006020041588304c0400e23020b180800000090c201000006c0aa4000071181430c0400e41b22018080109620c130100024c41826020071181310c0400e230264180800d5610c13010023ac218260200000c8304800004e0aa2018080000460c1200003088c1826020000084430804000b308609808008465109301
  | 6, 7 => 0x32040000c423060980801d4364403010002cc418260200610d4354c04000f3106098080184350d530100108ca212602000011830480000002306090000184620c13010032ac418260200100d8154c04000b30860980800004605520000000052184020007984304c0400e21b20a18080000304c820000328c218260200364c4100c04008e0aa2018080000000c4100
  | 7, 0 => 0x20000108424804000010864100800002108520100000c4182402000018440480400000140a900800000000e100000002002c4020000084200804000018a621008000000084100000002001c40200000000000000000000620800000000000000000002a880402000011825480400000000000080000320802010000042028402000000000000400000000000080000029152010000005100402000000021040000000048a1008000000000000000002a8a840200000c121080400000140910080000610c1201
  | 7, 1 => 0x101c4020000002038804000000005080000000000e100000006a2184020000000058404000001c03100800006510920100000c4182402000019430480000002300710080000604c8201000000001c200000000a0388040000182031008000005806201000004a908402000000201880400001b24010080000000000010000000000002000018c45480400000000508000000038062010000000108200000019430480400000b26a10080000000c8100000000c9a840200001054108040000000000000000000006100
  | 7, 2 => 0x2c814402000009525080400000286a90080000054162010000042004402000000030440000003088a90080000620c1201000008421240200000180388040000000420800000000006100000000000000000000980188040000182071008000006406201000008a82c4020000016200804000030860900800000291420100000c022a40200000002104000000000000008000046055201000000b024402000001405880400003106090080000000000000000086a1840200001810588040000182071008000000000000
  | 7, 3 => 0xa0188040000000000000000046095201000000000000000000d804880400003028610080000610c920100000001a8202000000000000000001b02a900800004511520100000052024020000184304804000000c86100800003609520100000000000000000188304804000023203100800000008410000000001822000000080354804000019040100800002540220100000c6212402000011830480400000006088000000610c12010000084908402000001221080400001a8861008000000055100
  | 7, 4 => 0x3104000000034609008000062115201000000000000000000000000000000000030800000000016100000000501c40200001843548040000000000000000000000000000000002c2000000084250804000001c861008000000000001000008a22a402000000000000400003086a900800000000610000000c22024020000040454804000021a0310080000620c5201000002002440200001883048040000000000000000065109201000008c9284020000000000004000002c071008000065109201
  | 7, 5 => 0xa2008040000130011008000060055201000000c81440200000000000000000034861008000015454201000000001c200000000000000400002280b100800000000000100000c218240200000c143480400000000000080000000121000000005028402000000000000400000000b080000004248420100000030aa4020000000028400000021a07100800003040a20100000000000000000184254804000002403100800004148420100000c418240200000c143080400002302a9000000000000000
  | 7, 6 => 0xb20240200001144548040000300421008000036414201000002a8804020000095028804000000007080000000480e201000004219040200000c1154804000000000000000002108520100000c218240200000000000040000192641008000000084100000002c00440200000840288040000032051008000000000001000006082440200000550388040000000000008000004816201000002001c40200001090088040000024011008000041504201000006a1aa40200000000000000000024071008000000000000
  | 7, 7 => 0x230629008000005016201000000019020000000d910080400000000b08000000000c1100000006082c4020000194038804000000000000000003040e201000000018820000001810588040000000000008000000012100000000702c402000010500880400000b205100800001011420100000c2182402000000000000000002306a90080000460d5201000000000000000000c101880400000006408000000000c1100000000302c40200000000000000000000000000000003806201
  | 7, 8 => 0x629884020000040038804000012a0b10080000000000000000000000000000000000000000003008290080000000000000000086a1840200000c8200804000021a091008000000016100000002c81440200000c410080400000000b080000002101420100000420044020000084058804000031060900800004240a20100000090144020000094430804000000082080000000184020100000050044020000016200804000030860900800003210c201000000000000200000000000040000328609008000000000000
  | 7, 9 => 0x421284020000114454804000000062080000000008410000000828144020000118304800000000000000800000000000100000c418a402000018830480400002324210080000000c81000000000000002000018c454804000000062080000000485520100000000000020000118304800000000000000800000000000100000c2212402000019430480400001086a90080000210c8201000000c80c40200001803548040000000420800000042109201000000002420000000000000040000310609008000021080201
  | 7, 10 => 0x2000011443080400001a86a900800000010410000000000142000000000000004000001c09100800000181520100000001882000000098008804000003205100800000081620100000070284020000000000000000012a201008000042484201000000001c200000011501880400001000310080000610c1201000000c80c4020000194424804000000c091008000021040201000008c81c402000018830480400000000000080000068c12010000003028402000000015440000001302a9008000000000001
  | 7, 11 => 0xe01880400001b20a1008000015440201000000002c2020000002354804000001c0a900800006111520100000c21824020000000000000000001c0a10080000610c12010000000000002000000000000000001828a9008000016002201000000910040200000840288040000232071008000000104100000004c00c40200000002104000000182091008000000000001000000722a402000000e20080400002302a90080000000c8100000000a02c40200001090588040000000420800000004816201
  | 7, 12 => 0x8a00c402000000003840000003086090080000000000010000000000002000010921080400001820710080000000551000000084880402000001210080400000000000000000000c1100000000001c2020000105058804000000000000800006050c201000000021820200001843248040000000000008000000006100000008c1aa402000018830480400000008608080000000061000000000000002000000041040000001820a90080000604162010000000000000000000e200804000000042080000002640e201
  | 7, 13 => 0x108200000010d200804000000007080800004040620100000620804020000194324804000020a2010080000434142010000060a28402000000021040000001080b1008000002880201000002a8a8402000000032040000001008610080000610c1201000000001c200000011403880400003086090080000028142010000005004402000000a05880400000288610080000610c120100000c210240200001883048040000208201008000062115201000006c8804020000195048804000000000000000000000e100
  | 7, 14 => 0x200000000000000000000000008000030406201000000508040200000d815480400001828090080000000c4100000002a900402000018835480400000000000080000460c9201000000700c4020000000000000000030884900800004040e20100000000000000000000028400000022a091008000004880201000002a828402000001901880400003086090080000210c82010000009028402000008421480400003086090080000620c120100000ca004402000000032040000000146a9008000000000001
  | 7, 15 => 0x8005880400000004208000000610c1201000004a80c4020000181310804000001c4010080000000c1100000000000c200000001405880400000000508000000008162010000000014200000000e050804000002407100800000000e100000000d1084020000098154804000018207100800000000000000000c418240200000000184000000000640800000000006100000004000c402000008410080400000320510080000000000000000003028402000010d4308040000000030800000004815201
  | 7, 16 => 0x4201c402000000000000400001824a90080000460952010000000000002000000005840000002280910080000000c810100000c082c402000009503880400000000b0808000030484201000002c81440200001844248040000000070800000021002201000006a82c4020000000410400000030860900800002100e20100000c4182402000019430480400000000000000000000000000000000024200000000000000000002302a90080000620c1201000000000000000001843048040000000090800000000055100
  | 7, 17 => 0x2c200000000005840000000000708000000604c820100000001082000000109018804000002403100800006108120100000201aa40200000000484000000000420800000041040201000000d182402000010104880400000040310080000364802010000042128402000011445480400000000708080000164d42010000000000002000018831480400000326a10080000644162010000000108200000000021040000002306090000000620c1201000002002c402000018830480400000006088000000000c1100
  | 7, 18 => 0xc218240200000190188040000328609008000005012201000000101c402000019400880400000b00110080000620c1201000004201440200000c1424804000018209100800002110c2010000000208200000000000000000001a86a900800000080e201000008481c40200000120388040000000000000000000104100000004c0044020000000000004000003205100800000010c101000006a1aa402000000203880400000000000000000620c1201000000000000000001092108040000000050800000002816201
  | 7, 19 => 0xc01c40200000000484040000310609008000000012100000008281c402000011835480400003188490080000000000010000009108402000000a10080400000000000000000460d5201000004a928402000000030440000003106a9008000000084100000000c01c402000000000000400001008a900800000000000100000c21824020000000000004000010009100800000600e201000006c8284020000055100804000000000000800002110d20100000001902000000006414804000022a0a10080000620c1201
  | 7, 20 => 0xc21aa4020000002430804000000000000800000388020100000000000020000000000000000023260900800000000000100000c220240200000000584000000000090800000000000001000006c88040200000000284000000000050800000003814201000000d1084020000098154804000000003080000004640e201000000500c40200000c141480400001b02a9008000000000001000006c12a402000001225480400000320510080000620c120100000000000020000084154804000000000000000004350c201
  | 7, 21 => 0xc41824020000012008804000020a821008000000000000000000000000000000c830480000002280a1008000030484201000000501c40200000c41008040000000000000000000000001000004202c4020000000000000000000486900800006050c20100000000000020000118154804000032a07100800002100e20100000608144020000118304800000001407100800006109520100000000242020000000038400000001401100800000000e10000000c09884020000000000004000000009080800000280e201
  | 7, 22 => 0x2c202000000000000400000000508000000000000000000000000000000000041040000003004210080000164d4201000004c0aa400000001935080400000006208000000001041000000000000002000018442480400002306090000000620c1201000000c80c402000004005880400001926410080000000000000000000188200000005500880400000000000000000000000000000000182200000010904880400002304a900800004508020100000c4182402000000000000000002304a900800006540a201
  | 7, 23 => 0xc200000000a4348040000230609008000003880201000008c18240000000c1058804000002c03100800006110120100000c082c402000000635480400000040b100800000381420100000052184020000002038804000002c071008000041412201000002c81440200000800188040000300849008000000016100000008c182400000018430480400003026410080000000c4100000000018820000001953048040000108201008000001814201000000100c40200000d920080400000000b0800000005806201
  | 7, 24 => 0x2082000000000000000000012a4a10080000210122010000064100402000009432080400000008208000000254942010000042028402000005502880400001a80a100800000000e10000000c082c402000000000000000000000908000000000c410000000609aa4020000000048404000000000000000000480a201000000c01c4020000000000004000000c2010080000610c120100000ca908402000001901880400003086090080000038d520100000001822000000059038804000002c071008000015454201
  | 7, 25 => 0x2001c402000000000000000003188a900800002101520100000ca18240200001883048040000000000000000000000001000000500c402000000000000000001b04a9008000025480201000000000c20000001843048040000000000000000036055201000000000000000000004104000000210849008000004840201000006c12a40200000004104000000310609008000000016100000000c81c402000009505080400001088a90080000210802010000062988402000018c4548040000080071008000063109201
  | 7, 26 => 0x108200000000004840400000000b080000000008410000000002182020000000320400000002c86900800000000000000000000aa2000000184254804000018205100800000000610000000ca18a402000008403880400003084a900800000000000000000ca212402000000a058804000000000000000000280e20100000c21aa4020000016430804000000007080000000000e10000000c2182402000018420480400000000000080000410402010000000000000000018440480400000006088000000460c1200
  | 7, 27 => 0x91aa4020000000028400000030042100800000284020100000c21824020000188354804000008086100800002111420100000c222a40200001883548040000000000000000042480201000000910040200000d81548000000192641008000000000000000002a82c402000018430480400001300310080000009152010000000000000000018c42480400002120a10080000048142010000000000002000011902880400002302a900800000081220100000ca004402000010541080400000240b1008000061115201
  | 7, 28 => 0x6082c402000005510080400003020b1008000041480201000000002c2020000084404804000002c071008000004840201000000d1084020000098154804000000000000800000080e2010000000190200000010505080400003108a900800000000a100000002c814402000018143080400003086490080000610c120100000000242000000000000000000032a0310080000000c810000000ca18240200000190288040000000420800000000000001000002021a402000010d430804000002c031008000000000000
  | 7, 29 => 0x9080000000001610000000000242000000000000000000000c201008000002814201000000c01c4020000000430404000003203100800002100e20100000c012a40200001883048040000000640800000000000001000000000000000001813108040000000000000000062115201
  | 8, 0 => 0x200000000000000000000070800000000016101000000002c2000000000214404000000000000800000001210100000001082020000000008404000000042080800000004010100000002082020000000000000000000000000800000008410100000000000000000000000000000000005080800000000e1000000000014202000000005040400000000000080000000c1100000000000420200000000000040000000400808000000012101000000002420200000000000000000000000000000000006100
  | 8, 1 => 0x10820200000000184000000000000008000000015101000000002a2020000000100404000000005080800000011410100000001002020000000000000000000020880800000001410100000000042020000000058404000000000000000000001610100000001822020000000008404000000000000000000000a1010000000000002000000000000000000000b080800000010c1010000000192202000000002840400000000b08080000000000010000000024202000000040440400000000000000000000c5101
  | 8, 2 => 0x100202000000005840400000000000000000000d4101000000000c202000000000840400000000000000000000551010000000028202000000020440400000000000000000000c8101000000010820000000001504040000000200808000000012100000000002a202000000043040400000000708000000000801010000000000000000000035040400000000308080000000000000000000000000000000005840400000000a08080000001151010000000108202000000004840000000004a88080000000c1101
  | 8, 3 => 0x1902000000000210400000000040080800000010d10100000000000020000000028404000000000000800000004010100000000282020000000204404000000003080000000008010100000000000000000000008404000000000000000000000000100000000000000000000050404000000001080800000000000000000001822020000000058404000000000000000000000000000000000802020000000210404000000007080800000000a10100000000000000000000000000000000000000000000000a101
  | 8, 4 => 0x2c202000000003840400000004a880800000000e1000000000108202000000002840400000000a880800000000a1010000000082202000000001840000000000708080000000000000000000000000000000005840400000000908000000000c1101000000002420200000000584040000000030808000000000001000000000000000000000384040000000200808000000000000000000021220200000004144040000000000000000000006101000000010820000000000384000000000860808000000000000
  | 8, 5 => 0x1c202000000000000000000008688080000000000000000000000000000000041040400000000000000000000121000000000000000000000021040400000002a8808000000000000000000000c202000000001840400000006a08080000000c110100000001aa2020000000210404000000001080800000000e101000000000000000000001004040000000000000000000108101000000008020200000000000000000000050800000000000000000000001420200000000484040000000030808000000095101
  | 8, 6 => 0x18220200000000184040000000828808000000006101000000000000000000002104040000000620808000000115101000000001c20200000000084040000000628808000000084101000000022820200000000284000000000000000000000000000000000001c202000000002840000000000308080000000000000000000000000000000005840400000000000000000000c11010000000000002000000030440400000000b0808000000002101000000000000000000003204040000000070808000000085101
  | 8, 7 => 0x420200000000000040000000070808000000000000000000002c202000000032440400000008a080800000000a101000000002c20200000004304040000000000000000000012101000000000000200000003044000000000608808000000000000000000000c202000000004840400000000000080000000c11000000000182202000000003840400000002008080000000c4101000000000000000000000084040000000070808000000000000000000008020200000000000000000000090800000000000000
  | 8, 8 => 0xaa2020000000048404000000003080800000000a1010000000000002000000000840400000006a88080000000d51010000000212202000000001840400000008608080000000000000000000108200000000000000400000000508080000000941010000000210202000000003840400000004008080000000121010000000004202000000000000000000000908080000000161000000000000000000000021040400000002a8808000000014101000000000000000000000000000000000608808000000016100
  | 8, 9 => 0x1840400000000b0808000000095101000000020820200000000000000000000050808000000000000000000022820200000000000040000000000000000000015101000000021a202000000025040400000000508080000000121010000000218202000000030440400000000b080800000001610100000001902020000000000000000000060880800000000e101000000010a20200000003044040000000808808000000000000000000000000000000000284040000000070808000000105101
  | 8, 10 => 0x1082020000000048404000000060880800000000e1010000000190202000000000000000000000b0808000000016100000000000000000000000000000000000070808000000101101000000019220200000002104000000000200808000000080101000000000c202000000003840400000000a080800000000610100000001a82020000000310404000000000000800000000000000000000a8202000000005840400000006288080000000551000000000080202000000000000400000004a8808000000012101
  | 8, 11 => 0x2022020000000048404000000005080800000000000100000000a820200000003044000000000000008000000000000000000001c202000000010040400000000000000000001051010000000212202000000000000400000000000000000000c41000000000108202000000000000000000000000000000000000010000000100202000000025040400000000000000000000000000000000024202000000001840400000000b08080000000c11010000000082202000000002840000000000a0808000000040101
  | 8, 12 => 0x24202000000000000400000004008080000001081010000000000000000000004840400000000000000000001091010000000100202000000005040400000000708000000000000000000000000002000000041040400000006088080000000021010000000000002000000000000000000000b080000000000e100000000010020200000000000040000000000000000000000000000000000c200000000000000000000000a0808000000000000000000010820000000000184000000000408808000000040101
  | 8, 13 => 0x20a202000000000000000000000000000000000c1101000000002820200000000484040000000820800000000084101000000019020200000000384040000000428808000000000000000000000000000000000000000000000000008000000000000000000000000200000001544040000000050800000000012101000000000c2020000000210400000000000000000000000000100000000000000000000354404000000000000800000010d1010000000000000000000000000000000006a88080000000c5101
  | 8, 14 => 0x1082020000000048400000000000000000000000e101000000000000000000000000040000000808808000000012100000000002c2020000000304404000000000000000000010810100000001082020000000210404000000000000800000000e101000000000c202000000030440000000000000000000001141010000000014202000000020040400000000308000000000000000000000000000000000002840400000000000000000000411010000000100202000000000000400000000a0808000000006101
  | 8, 15 => 0x28202000000030440400000004a08080000000c1100000000000000200000000484040000000000000000000014101000000001c202000000000000000000000108080000000841010000000108202000000030440400000000b080800000000e1010000000182200000000032440400000000308080000000000000000000108202000000005040400000000308080000000021010000000102202000000000000000000000000080000000541010000000014200000000005840000000006088080000000c4101
  | 8, 16 => 0x404404000000000000800000000a101000000001420200000000000040000000050808000000115101000000008020200000000184040000000090808000000016100000000000000000000000000000000000000008000000000001000000022a2020000000424404000000086880800000001210100000001082020000000028400000000040080800000000e101000000022a20200000000000000000000400808000000000000
  | 9, 0 => 0x40000000000008000000000001000000000000200000000000040000000000008000000000001000000000000200000000000040000000000008000000000000000000000000000000000000040000000000000000000000001000000000000000000000000040000000000008000000000001000000000000200000000000040000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 99 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 99 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_800 : ∀ i, 800 ≤ i → i < 802 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 800 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 802 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))))) (range_split (range_split (range_split (range_split z6_400 (range_split z6_416 z6_432)) (range_split z6_448 (range_split z6_464 z6_480))) (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split (range_split z6_544 z6_560) (range_split z6_576 z6_592)))) (range_split (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688))) (range_split (range_split z6_704 (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 z6_800))))))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 1952 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464))))) (range_split (range_split (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576))) (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)))) (range_split (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832))) (range_split (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896)) (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960)))))) (range_split (range_split (range_split (range_split (range_split z7_976 (range_split z7_992 z7_1008)) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 z7_1072))) (range_split (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 z7_1136)) (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 z7_1200)))) (range_split (range_split (range_split z7_1216 (range_split z7_1232 z7_1248)) (range_split (range_split z7_1264 z7_1280) (range_split z7_1296 z7_1312))) (range_split (range_split (range_split z7_1328 z7_1344) (range_split z7_1360 z7_1376)) (range_split (range_split z7_1392 z7_1408) (range_split z7_1424 z7_1440))))) (range_split (range_split (range_split (range_split z7_1456 (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 z7_1552))) (range_split (range_split (range_split z7_1568 z7_1584) (range_split z7_1600 z7_1616)) (range_split (range_split z7_1632 z7_1648) (range_split z7_1664 z7_1680)))) (range_split (range_split (range_split (range_split z7_1696 z7_1712) (range_split z7_1728 z7_1744)) (range_split (range_split z7_1760 z7_1776) (range_split z7_1792 z7_1808))) (range_split (range_split (range_split z7_1824 z7_1840) (range_split z7_1856 z7_1872)) (range_split (range_split z7_1888 z7_1904) (range_split z7_1920 z7_1936)))))))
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
private theorem z8_816 : ∀ i, 816 ≤ i → i < 821 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 816 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 821 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400))))) (range_split (range_split (range_split (range_split z8_416 (range_split z8_432 z8_448)) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 (range_split z8_528 z8_544)) (range_split (range_split z8_560 z8_576) (range_split z8_592 z8_608)))) (range_split (range_split (range_split z8_624 (range_split z8_640 z8_656)) (range_split z8_672 (range_split z8_688 z8_704))) (range_split (range_split z8_720 (range_split z8_736 z8_752)) (range_split (range_split z8_768 z8_784) (range_split z8_800 z8_816))))))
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

def target (x : Fin 7 → Bool) : Bool := (340281977514210976440265071806864424960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101349__k11_aux

theorem PEqualNP.Outside.V_meta_101349__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281977514210976440265071806864424960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281977514210976440265071806864424960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101349__k11_aux.upper, PEqualNP.Outside.V_meta_101349__k11_aux.lower⟩
