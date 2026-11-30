import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105105__k11_aux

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
def goal_124 : Nat := 0xffffff00f0000000f000000000000000ffffff00f0000000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffa0f0000000f000000000000000ffffffa0f0000000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffccf0000000f000000000000000ffffffccf0000000f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffecf0000000f000000000000000ffffffecf0000000f000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_124
def pairsG : List (Nat × Nat) := [(28, 60), (28, 92), (40, 104), (44, 60), (44, 108), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (72, 104), (76, 92), (76, 108), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120), (96, 104), (96, 112), (100, 108), (100, 116)]
def r1sG : List Nat := [28, 28, 40, 44, 44, 48, 52, 52, 56, 56, 72, 76, 76, 80, 84, 84, 88, 88, 96, 96, 100, 100]
def r2sG : List Nat := [60, 92, 104, 60, 108, 112, 60, 116, 60, 120, 104, 92, 108, 112, 92, 116, 92, 120, 104, 112, 108, 116]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [83752338078824]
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
  | 0, 0 => 0x3c03fc0f8f8c31f1fc3636fffc00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3eb7fdafafad75f5fc7676fffeb6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
def pairsG : List (Nat × Nat) := [(28, 60), (28, 92), (29, 61), (29, 93), (37, 101), (40, 104), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (69, 101), (72, 104), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 112), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (100, 101), (100, 108), (100, 116)]
def r1sG : List Nat := [28, 28, 29, 29, 37, 40, 41, 44, 44, 45, 45, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 69, 72, 73, 76, 76, 77, 77, 80, 81, 84, 84, 85, 85, 88, 88, 89, 89, 96, 96, 97, 97, 97, 100, 100, 100]
def r2sG : List Nat := [60, 92, 61, 93, 101, 104, 105, 60, 108, 61, 109, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 101, 104, 105, 92, 108, 93, 109, 112, 113, 92, 116, 93, 117, 92, 120, 93, 121, 104, 112, 101, 105, 113, 101, 108, 116]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [106881020094576, 62798216063036, 106984773082216, 58469024557116, 83752354921832, 106881022770288, 97982049183836, 107018998602864, 106846797249640, 96998033996904]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 14
  | 6 => 55
  | 7 => 24
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xadafd49481e3472a7f73c3866b67b747552a98c254199e145319f99e4df7316e32eac24725967a0f14491f3c121787ad0bc63bec020dc463
  | 6, 0 => 0xf56a379ce269e89ccc8fa5d9c57e3c9cb67c685db5cae217b59ad30ab16677a1ae2f43c7ab927ca7a58da79f9d952cbd9245cfde8b6345507d9a8d1278a78b397451403e73bf584e731587a7721698876fc6b7e66ea831c66b67b747668cf6835b719aa55a72ab85488d192b47966a0c458b199e45881f9e44bcb20b4406d36a3b42634e34ca3c1f3312b0313178ef1d2c07dfb328894ab427d1060b23d79c1322abcf352253daa81b4021d01a3d0cf5159f1e9e0c33af110a89ffb008930b1b062260c704bc618504b6b3e704958a0f03ba8b1f026af8bf00cc62f9
  | 7, 0 => 0xf2c48082cdd223a0c3e03a50bdf27411ab927ca7aa938d8790b8d5e98b6345508b1f343273bf584e7225d74b68cbee9b66f7d17c62c57de85d899d495c5491135588ceb150560ced328aca9e3012a4f71a9e14f319fc30e9159f1e9e13fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c22222222222222222222222222222222cccccccccccc000000000000000000033333333000000003333333300000000cccc0000cccc0000cccc0000cccc000330033003300330033003300330033000c4c0c4c0c4c0c4c0c4c0c4c0c4c0c4f3333333333333330000000000000000
  | 0, 1 => 0xcccccc8800000000cccccc8800000003020302030203020302030203020302000cc00cc00cc00cc00cc00cc00cc00cf0302020303000003030202030300000c0c0c080c0c0c080c0c0c080c0c0c0833203320332033203320332033203320c000c000c000c000c000c000c000c0033330000000000003333000000000000
  | 0, 2 => 0xc0c0c0c000000000c0c0c0c0000000033333333303030300000000000000000cc00cc00cc00cc00cc00cc00000000030202020302020203020202030202020c0c08080c0c08080c0c08080c0c080830303030303030303030303000000000cccccccc0000000000000000000000000000000000000003333333333333333
  | 0, 3 => 0x88888888cccccccc88888888cccccccc0000000333333330000000033333333cc88cc88cc00cc00cc88cc88cc00cc030303030303000003030303030300000ccccccccc0c0c0c0ccccccccc0c0c0c11111111000000001111111100000000cc88cc8800000000cc88cc88000000033330000333300003333000000000000
  | 0, 4 => 0xcccccccccccccccccc00cc00cc00cc0330033003300330000000000000000004444444444444444444444444444444733322223333222233332222333322220c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0e22222222222222200000000000000008888888888888888cccccccccccccccf3223322332233223322332233223322
  | 0, 5 => 0x808080808080808080808080808080823232323232323232323232323232323c8c88888c8c88888c8c88888c8c8888b3003300330033003300000033000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc333333333333333333333333000000000000cccc0000cccc0000cccc0000cccf3003300300030003300330030003000
  | 0, 6 => 0xcccccc00cccccc00cccccc00cccccc033000000330000003300000033000000cccccc88cccccc88cccccc88cccccc8901010101010101010101010101010100000444400004444000044440000444732222223322222233222222332222220088008800880088008800880088008b3332222333322222222222222222222
  | 0, 7 => 0xcccccccc88888888cccccccc8888888b3003300000000003300330000000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cb3333333330033003333333333003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc25c65943547191510309401440c238051034cd014309219154040c2394f0c21c0510338d01440c2300510308b01440ca24052021c615440c20405
  | 6, 0, 0 => 0x1031cd0226103a0718061039c71a6610308719664040c21e561240c21c061030a302268440c21c064040e008760c21df78061037421c0610309c18066c3097180610308768061036421c061180871806
  | 6, 0, 1 => 0xc21de02264040c21a361030af8c0610308e18061032821c06103087b8061030ad1c061021e5a4064040c21e261031a33406103b071806120087a406103ac91806a8308719161030871856124087a406
  | 6, 0, 2 => 0x1350c21c06103087d0064040c21c66103802380610718da4064040c21ef61031c634061030921806103087cc06103c821c061030868c064040c718d61031ef34061031cdc406103087c0060040c23805
  | 6, 0, 3 => 0x1030ae8c061030a58c06137d8718061240c28c06103089bc0640308719e61030873806
  | 7, 0, 0 => 0x10308719e01c01030868c066c40c21c601c40c21c60117103ac21c601c40c21c6a4071030875c601c01030870226a840c21c601fb10308718070040c21e501840c2e8718071030b91c601c40c21c9180700490308701b81030871807
  | 7, 0, 1 => 0x1240c21c601c4dc308718070040c21c601840c21c68c070101030871980103087bc061030b61c601c01031c63406
  | 8, 0, 0 => 0x1030871806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe00f3c879e7c7332cb9965cffffc0000003fc0001ffff000ffc07fe03c03c0fde07effff3c379e183fffffe00000
  | 0, 1 => 0x1c00007fffc00030f21879fff0fc087e040003c001e61f000f3c879e7c03f0fff87ff00003c001e3c000001ff800
  | 0, 2 => 0xe00000079e43fc3cf20000000f03f781f800030c21861f000f3087987f803cf21e790ff0000000000000001fffff
  | 0, 3 => 0x1cffffe6597c03fffe0000f1cf03f7e5fff803c001e79fff0f3cffffff8c0000669a01c00007e5fc003ff01ff800
  | 0, 4 => 0xfffffff81fbc03c0fc00000e3334d19a68c73ffcbffe5f1ff0c37861807332ca000001cccb2fffffc73f2fff97ff
  | 0, 5 => 0xc308618707ff3cff9e7c1ccfb2e7d97c03c0fde000fe0ff3fff9fffffffffffff0ff003f801fc00000f1e07ef
  | 0, 6 => 0xffff7fffbc03c001e000f1cffffffffff800c3006183e3000d00068073f2cbf965f1c0c8086404073ffcb9965c
  | 0, 7 => 0xffccb2fffff0000001e07e0fccfbee7df7fffc0fdfffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe45f3caf9e7cf332cb9965cffffffd575ebfeabafffff592ffd47fea3d27d4fdea7ef9ba2c3516183ffffff55d7a
  | 0, 1 => 0xffaaebffffd59174f2ba79fb60ac0856042917cd2be69fe45f3caf9e7db7f4fffa7ff40553c2a9e3e4aab01ffa85
  | 0, 2 => 0xe40a28af9e57ffffff55d7a49f53f7a9fbc9174d2ba69fa45f34af9a7f917cf2be79fffaaebd575c0000000aa285
  | 0, 3 => 0x3cddb6e659780154500000a7dfdbffedfff917cf2be79fffffffffffff0c8924669a17da8abfedfd64bff51ffa8f
  | 0, 4 => 0xfffffffffffd27d4fd4056ac3334d19a68efbffdbffedf1ba0c3506180f332cb114583cccb2eedb75f7f6fffb7ff
  | 0, 5 => 0x244c30a61870ffb3cfd9e7cbcdfb6efdb7d27d4fdea7efedff3fff9ffffffffffffff6d002b8015c127d4fdea7ef
  | 0, 6 => 0xdbffff7fffbc03d451ea28fffffffffffff004c3026183410009000480f3f6dbfb6df340880844042fbffdbdde5e
  | 0, 7 => 0xffeefbfffff52680adea7e5fcdfbeefdf7ffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 60 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 60 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 60 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 60 then wireAt i else 0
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
  | 6 => 17
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf11d51c2c3e03a50b71e4c67aa938d87a843ace6a07f801a96a7afdc954d41445c54911346e10234328aca9e23fd6e6c1c61309212a98a230b3484ef083565f40656eec8
  | 7, 0 => 0x9041d7e287b8ef6b3979f2f70fb02c82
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 55 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 55 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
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
def pairsG : List (Nat × Nat) := [(28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (38, 102), (40, 104), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (66, 98), (70, 102), (72, 104), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 112), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 92), (88, 120), (90, 94), (90, 122), (96, 98), (96, 104), (96, 112), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [28, 28, 30, 30, 34, 38, 40, 42, 44, 44, 46, 46, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 66, 70, 72, 74, 76, 76, 78, 78, 80, 82, 84, 84, 86, 86, 88, 88, 90, 90, 96, 96, 96, 100, 100, 100]
def r2sG : List Nat := [60, 92, 62, 94, 98, 102, 104, 106, 60, 108, 62, 110, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 98, 102, 104, 106, 92, 108, 94, 110, 112, 114, 92, 116, 94, 118, 92, 120, 94, 122, 98, 104, 112, 102, 108, 116]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [94790437583984, 110149641200232, 63902039433788, 110321844642416, 99085872554588, 59572881483836, 110183866720880, 85959984954978, 48714028432488, 110287619121768, 50708068983356, 94688533570140, 85892441072220, 59504161481276]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 22
  | 6 => 69
  | 7 => 24
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7df5e004
  | 4, 0 => 0x587d536e57e86d97344aac18
  | 5, 0 => 0xd804597fcec36a16a4dad1299ebdf9f17e48c8ce6813f2a950a142be4bebb97d3b0374f13ad6ed7134382ca733f39d022c37fbd42bd967e828668725258e0c7e21a5e9bc1d2308b31259be7e11b1269b103d8c380a5cef3c
  | 6, 0 => 0xc12f648fadb1ba19abe7c392a5fb77a3a44baa91a419e321989b570190c14e0790015a5789e759d38870eb768329b9df7ebd19ab7bbcf7f872d87951721a0e6b712ef397712011f869bb4c4a6806fd8b67de397b67b02c5966e4770a653b719e63a15aab609abe92572f81a6567c29554b190a204900c2cb4233ab163ffaa2fb3e29456d37c11af035b99190355bd1d233f39d02336b24153238b51c31349e7b2cc3c1982a39445f25e0acf825ce1c62253abf8524ddc689233de51b20b6c2f51f376cbd1ef183e11d503e85199158641640bcab10878fbf0eb9392b0e5f896b0bd32a630b71c0cb0794ed70055a1b150466d66f01e0ab3201993be90114de3f
  | 6, 1 => 0xf696dadaef1d8f74e90c0443d53f521ec9dcc0d1
  | 7, 0 => 0xffa47019ef1d8f74d37497c9c9dcc0d1c4b9451aafb03a38a6db6515a17fd5a8989b57017d9312506b3ea21163fab46e635d6ed14900c2cb45cf79b544996c483b20f4e134e3af232cdfff6127880699183a16db17d70c3014e06d2401993be9
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a00000a0a00000a0a00000a0a0000155555554000000015555555400000002a8000002a8000002a8000002a80000050505050505050505050505050505050aaaaaa88aaaaaa88000000000000000155555510000000015555551000000002800000028000000280000002800000055555555555555550000000000000000
  | 0, 1 => 0xa000a000a000a000a000a000a000a00000015554000155540001555400015556aaa80002aaa80002aaa80002aaa8000550055000000000055005500000000008888888888888888888888888888888955555555540154000000000000000002aaaaaa22aaaaaa22aaaaaa22aaaaaa255005500550055005500550055005500
  | 0, 2 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0154015511540155115401551154015512aa22aa22a802a802aa22aa22a802a8055445544554455444444444444444444a0aa0000a0aa0000a0aa0000a0aa000001540154015401540154015401540156aaaa2222aaaa222000000000000000055445544554455445544554455445544
  | 0, 3 => 0xaaaaaaaaaaaaaaab41414140000000014141414000000002aaaaaaaa82828280000000000000000000011110000111100001111000011110aaa0aaa0aaa0aaa0aaa0aaa0aaa0aab41414141414141414141414000000002aaaaaaa80000000000000000000000055554444555544445555444455554444
  | 0, 4 => 0x2222222222222222222222222222222311111111111111100000000000000002222222200000000222222220000000000000000555555550000000055555555a8a88888a8a88888a8a88888a8a8888955555555555555555555555400000002aaa80002aaa80002aaa80000000000055550000505000005050000050500000
  | 0, 5 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa000155540001555400000000000000000002aa82aa82aa82aa82aa82aa82aa82aa850504040505040405050404050504040aaaa8888aaaa8888aaaa0000aaaa000154015401540154000000000000000002aaa80002aaa8000282800002828000050505555505055555050555550505555
  | 0, 6 => 0xa0a0a0a0a0a00000a0a0a0a0a0a0000044444444444444440000000000000002aaaa222222222222aaaa2222222222244444444444444445555555555555555aa88aa8800000000aa88aa88000000001414141414141414141414141414141622222222aaaaaaaa22222222aaaaaaad5555555000000005555000000000000
  | 0, 7 => 0xaa888888aa888888aa888888aa888889555400015400000155540001540000028282800282828002828280028282800555555555050505050505050505050500a000a000a000a000a000a000a000a0155555555414141415555555541414142a222a222a222a222a222a222a222a2200004444000044440000444400004444
  | 0, 8 => 0x50505050505050500000000000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a151515151515151515151515151515152aaaaaaaa22222222aaaaaaaa222222255555555555555555050505050505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80803
  | 4, 0, 0 => 0xc2408040c2038340c142034
  | 5, 0, 0 => 0x3441e16754006101ce005001848d1e0140061a40d805003441a16654006302038050018413160140062e0458050018b041c0140061a20203500186951e0140061a3ca005001898b24014006101c0115001880f1c01400d181058a5
  | 5, 0, 1 => 0x8440416654318101c01960018690020140061214200500184201601401f0c604075
  | 6, 0, 0 => 0x186ad1e2c03000c6068858018006563440400c0030d1010e006001868f160153000c20229160180061a4040700c003171a3c58060019088082c03000c2140b1c01801f0c344044ec006880890026600344044a9003000c344230e018006303440400c0110d10105996
  | 6, 0, 1 => 0x19a8d1010030068186880801801f0c6068808c0030d662020060000318101c02861a2038b0065c0061a2160b00c0030d10a05806003440b649003001a202314801801f0c3440f16c186901010019700186880e9403001ac04041601801f0c2020b1cc0032f10105ae6
  | 6, 0, 2 => 0x18688721003000c3480424018006302020700c0030d106858060018690103c03000c2020e700180061a21b8b00c00310101070060018688082ceb000c34401160180061a203a700c0030d1095900600186880801b3003e18688082d8006302028400c0030d20219006
  | 6, 0, 3 => 0x18c080e2c03000c202271c01801f1a2020b48c0033e1010580600186887a2c03000c205b21c0180061a2038b00c0030d10f05806001848d101003000c3440b760180061a213b200c01d0d107858060018687164803000c202251c018006101c58e00c003170a105806
  | 6, 0, 4 => 0x30d102cd8060018404163803000c35f8808018006082c90e00c0030d102d9006
  | 7, 0, 0 => 0x186880e2c03061a2020b0111c30d101058054e1978d101058070c5c688082c03803e18688082d83431a2020b00e18688841058078218688082c03a20c344041601c30d101059200e18688083c58070c34808082c03861a220041601c0061a2020b00c003181a202006
  | 7, 0, 1 => 0xc3440416c803800c2020b1c0180061a2022700c0030d102d90063e18688082c03861a2020b0065c30d101420b00e0030d10112806
  | 8, 0, 0 => 0x30d10105806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c000f003ff00003ffff003c000f0003f80f3c83cf2f03ffff000000000003ffff000000000003ffffffc00000
  | 0, 1 => 0xf0003c3ff003fc00ff003ff00ffc03c000003c0fc00332cbccb2f3ff03f00000003fffffffffc0f03f3c0fcf
  | 0, 2 => 0x3fffcffff3c0f03ffc0fff03c0fcfcbffc0fcbff32cbc003f000fc03ff0fc0c3f03003ffcb0000000fcbfff2fff
  | 0, 3 => 0xffffff8000003cf20fc3cf2000003f000d000340ffff0fffc3c380f3c83cf20fc00000000000fff2fffcbf
  | 0, 4 => 0xfccd34334d0c0ccb2c00000000000ccb2c00ffffc0000f033ecbcfb2ffffffffffff003ff00ffc00000f0003c00f
  | 0, 5 => 0xffffffffc03c0ffc0000000e3fcfeff3fbc00f3083cc2f03ffcbffc03c0f03f00000003ff000f003ff0f3fc3cfff
  | 0, 6 => 0xe03c000f3cbff334d0000000332cbfff2f00ccb2ffffff000000fcbfc07f0c37c30d003ffffccb2fff00003ff000
  | 0, 7 => 0x3f2cbfcb2fc0f0003ff00f003cf00f3c3ff0f3c83cf2f03c00cf00303f0f3cbfffff0332fbccbefc00032c00cb0
  | 0, 8 => 0x380f3c800000e3fff2fffcbf8cfbef3efbfff32cbfffff3fffffc3cf2f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x817c505f143ffaaebfffff503d450f5143f85f3c97cf2fffffffaaebebfaaebfffff501545055143ffffffeabafa
  | 0, 1 => 0x4154f0553c3db002bc00af093ff50ffd43d2a02b3d4fc52732cbccb2f3fffffeabafafffffffffffd2f53f3d4fcf
  | 0, 2 => 0xdbfffcffff3dbf53ffd4fff6ff6fffdbffdbfdbffb2efe917f505fd43ed0ac0c2b030b7ffdbaae2e9bfdbfff6fff
  | 0, 3 => 0x55141780a2897cf25ffffffaaebe920009000240beab0faac3c385f3c97cf2ffeabafaaebc2dfff6fffdbf
  | 0, 4 => 0xd8cd34334d0c9ccb2e228b826228bccb2d00551400000aa77edbdfb6fffffffffffff93ff50ffd43e4ffd43ff50f
  | 0, 5 => 0xfffffffffffe4ffd42ab00aebfcfeff3fbe85f3497cd2fb7ffdbfff6fd2f53f280aca93ff50ffd43fb5f3fd7cfff
  | 0, 6 => 0xe17cf25f3cbf6334d089242b7bbcbfff6f49ccb2f76dbd6ea2affdbfd47a0c36830d02776dbccb2fbfaaebfffff5
  | 0, 7 => 0x27f6dbfdb6fe4ffd43ff50fc17cf05f3c3ffffffffffff0a800ca00303fffffffffff6776fbddbefc90022c008b0
  | 0, 8 => 0x385f3c828a2af3fff2fffcbf9dfbef7efbfffbbeffffff7fffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 69 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 69 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 69 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 69 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 13
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd37497c9cbfa0de6a17fd5a88d4c6ee478a8109f74da41bc556cd20e4b8d866229bc49471d37a65c1c041e2e14e06d240ab64e8b
  | 7, 0 => 0x60b05f565f4485972ebb9d35112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 69 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 69 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
def pairsG : List (Nat × Nat) := [(28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (37, 101), (38, 102), (39, 103), (40, 104), (41, 105), (42, 106), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 114), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (66, 98), (67, 99), (69, 101), (70, 102), (71, 103), (72, 104), (73, 105), (74, 106), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 112), (81, 113), (82, 114), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (96, 98), (96, 104), (96, 112), (97, 99), (97, 101), (97, 105), (97, 113), (100, 101), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 96, 96, 96, 97, 97, 97, 97, 100, 100, 100, 100]
def r2sG : List Nat := [60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 101, 102, 103, 104, 105, 106, 107, 60, 108, 61, 109, 62, 110, 63, 111, 112, 113, 114, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 98, 99, 101, 102, 103, 104, 105, 106, 107, 92, 108, 93, 109, 94, 110, 95, 111, 112, 113, 114, 115, 92, 116, 93, 117, 94, 118, 95, 119, 92, 120, 93, 121, 94, 122, 95, 123, 98, 104, 112, 99, 101, 105, 113, 101, 102, 108, 116]
def mpG : Nat := 0x1fffffffffffffffffffffff
def pool6G : List Nat := [95791582310492, 65074683539516, 51811522534460, 110291931454572, 100189695928412, 106881053778544, 100430854318172, 85960001666402, 65005862806076, 58469024557116, 100190336151644, 60607749186108, 64005236942140, 86995355066972, 65005964060732, 87098168065634, 100190336148060, 110153955621996, 60676688078908, 110188181142644, 87063808195688, 60607917549628, 110183883563888, 51811825248316, 100190336149596, 51811824529468, 95792289638492, 65005964062780, 60710157705826, 65005964059196, 87063808327266, 87063808261474, 86996196618300]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 3
  | 5 => 33
  | 6 => 243
  | 7 => 613
  | 8 => 264
  | 9 => 18
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa4cfdcf197c8453729b16c25
  | 5, 0 => 0xeb9d2f42eaa411e4d6cf44bec9c7ad04b8d2ab07b0fc238cabcb134d8d55855d87d2ca4e83d8e96083b808de790736a277836f596bff9ee86be249bf68f99d47669d5f4e668549836093347a5ed2a12256af12184eccdf8d4e6305c14644ef07421a48af3f2abd723ed0ae563ed005b831092975306b71b60d32aa720b4701c1060e7499
  | 6, 0 => 0x17f6bf5a174eb9ae1697420c165ee3c2162184c1154243b914d3eb39137000f9133958aa1322751e1308080713075f6912f62ab612ecfdc612d0ae6e12b26ad51227029f11cc76e710b1d64910459ded0fe430d20f08c7e70ec930df0db140450da480290d7be4830cf95e9b0cc293290c4eb0900bb430b00b9c63110b6e28780b64b9640b28196c0a380ef10a2f024c09ba9ab709a901a90998780c0984466e08e2426408a866bd08948e5a086cc88106e8a886068109280669dfa305bdb12c0540832605153a450504ba1d03f2e8b5037989fa02dcf56702d4606e02b93d740290a8910269382702438970023f6bd701c6b55201b1e652011a79b4003fdc58
  | 6, 1 => 0x40f402934037fc4b3e30c4b93dbe216e3ce114f33ca82e203c3896e93c2f4c703ad4b8ff3abca33439b0655c39168a433909b27a38d50c90386e5ce637fcf2a737d2952f3663b34d34da19d13309fad332cd53bd321729273143bdb630d85696307309c32fc403472e8809af2a9cccb22a99d0c72a3aba842a2b817029d2f68528362d35283512312771a87126bfd0802672e3cc26601a08245df2de2304393e22fc617822882e4322396908222addf12165b4d4212762271fdbf58e1f9cf31b1f7bf4f11f0ccd771db701da1d1310e81ca379b11bec1dbd1b7e229c1b51b0111b3fea811b10b4971abbb32e1a970b1d1a7c48b819ce11a5198a08031975e40f
  | 6, 2 => 0x7d881e697d0443237bff4cd57a712e6279a616a37950d1e778c4dbfb769b4f5c756cf263727f97f5714fc056707101a5700aef376fe364f86e3a438b6cc7807e6bbd44416afee7bd682fd3eb67d056d06757dd98638b36cd62cfada3628b6c5f626b58f861f622ef60373c28600c96b25fca10c35e16bb2e5def481a5dbf91fd5d905be45c26773b5c0e06da594311d4593e53a9591270ca5810431156e563c456897624547a4cce54220085522f30925083e005507c2b114eca80ef4e5d17a64d04f6b64cf331264ca49b6f4bbac90a4b1f708f4a722e714a219f004a03939148dcd5674758498e469df1b0459c3b7f4549d7364390117c41d7755641d58e7f
  | 6, 3 => 0xfed15c3df488fcc8f26e8c91f0f383ececdfdf27ec9cbcbee7f730bbe704dad0e701b62ce2fb8b59e0530d16df4548b4d4f6b8f2d1b92872cfda8442ca2017aec9439cb4c69217b8c4778308beab4df6be57dd98ba1a5619b28d764db169cf96ab069e6fa67eddbba59ff373a5166d4ca038174b9dff06b5991f8330962e1968951a599d93aecdb490d208ef8dfa903b8d0a04b88cb42d758c8664118a9ae1d2892e0057891fb5de88ae79e585337d3d84249f9f82cf677e80cc475a802c4cb780026cfe7fdd23b07e442ca6
  | 7, 0 => 0x9e8b8d709e815d909a901a909928d3a0975d7d209756338090bc32608cd452008cc92b408b86191089a90f10891d3ec088bcade085d631f081ffc5a08188a6807dca6b807b4cd8f07b3f6a5079bf5080752c67506e6a5af06da9beb06cb4f9006a7373d06a6b4b8067fba650630f1ee062261d505bb124b058c50fa0562d82e05429127054191a1051def1404dec94f04daee2e04c8ed3704c274a20489a5ac045ad5920453a716043937500409a9b203e2399003d71d2a03d149050397bbd803864bf00319ec9102d6b59702c3a51a02bf636002884e510247ab3102225ac901db182601c0a2e70187ef96012c01f600bfa29700bd337000957acb003959e7
  | 7, 1 => 0x133996d8130c3d471300b68013007f45127f79cf12733d50124f981e1248e20b12275c7911a83f7a118e29a211887d46116fd0db11333a97111f022810c2f50510b1f34d1092fa6510820ec21019c3b410048b0e0ff44ca10f9bb3750f682ec40f0cf9be0f050e7a0f03be340f00e8f20ef3b7fd0ebad8e80e9ae28d0e977a600e150fb00e0377c80dcbec5d0daff5f80d69f8b30d4de3f40d4d055b0ce5b7c40cd464e30cd142340ccacdd60ca0f5270c7fb08e0c703de10c52c6710c18f2de0c0c0fe80c09eee00ba052fb0b9faaee0b802fe30b5aefaf0b47ee570b37ca880af6d4f80aef37990aec1de60ad222a80ac438320a3974680a16031a0a15f3e7
  | 7, 2 => 0x1d73a4101d63285b1d62e04e1d5524821d3c2d0e1ce915e71c8e841f1c8bd1f21c71e4881c5bf2c51c4519d01c3db6211c0abd2f1bff9afc1b072cbb1afada881abfa9ea1aa9c63c1a8af6b41a6f990019fed26a19f6988819d173c1195744361931313f19011df9188ddd571823ad1118197f5f1815c0da17c2562e1773765917352684172df79216a5f85a163d2d17162a77ff1626f0081622a10b161ca6fe1615c02c160f47b915f2029c15e7beba15e1007b15c9631715bcb0921596b807158ea45c1588fb1315862665157da31b157ca56d152a4a5f15192c5f14eea7e714e9bf2214c0bcb2146ac20b143a56b4141078c913f3707213cca60e13870ab2
  | 7, 3 => 0x29e3487529018c1128ccdb7c28c747de28c1248b286a1f73282aaa3b2757fe68274f2814274327e32699e79226886495267858ab2671e17126668a4326653d7e265d76572634f4c4260300c025fe02b425b8ea7e25b64e9e2561558025347bef251ff9a02501d77b24b9d8b024b53e2e246cacb82457c97323e7ab3f23daaaca231042d72304fb0d22c9928a22853e74226f8be6225c1a862246f047223761b02224a68421c1e7cd21af3d4421aef5ac21833ea12174f911216dceef21168648210d71fb20dbf520203dc7d22039438d2014f6c6200418632003596b1fdd55ed1f72cf5a1f70f68e1f4709081f435fe11ed15e401e2d3a7e1dd8b0441d79596f
  | 7, 4 => 0x380140bd37235dc3371560233707075436c9134d36c2c61036b4acd836683034361b784d35a094a834d6c16c34480bfe3407e6ab338ad1503352c396328d461d328181fc327dfa0531db9e1631d1dc0f30c18748307aa7fa3073ff602ffe65202fa1bc442f8d19062f8cd8d72f8cbdb42f6347442f4f3ae72f1cdf502effaede2efc0c8a2edc79862e5488252e44bd4a2e2c747f2e1c74ad2de920fd2de73c532de1a7bd2dd66be52d9a62972d8fa4172d7556fd2d42abed2d23749a2cd197e92c2916912bf013192bd16bc02bba257a2bb31bf82b895bc02b7c21eb2b7899f42b57f9062b32fe982ae907422adb17f52a84f4352a77c53e2a71b0ff2a5c92ff
  | 7, 5 => 0x434e2aa44345d1d1433ac4fe42eea78f42e5da0542b13e16428bfec142870bdb427afdc5424d1e51422a4e4241dca50e41c196ce415def3f4141bd05413e9ec740f8443e40cbc70d40aba38040a42f69407c8821406732c93ff49df23fcdf0de3f674cd43f36416e3f1870c53ed82e5f3e909fe63e365d9a3e1dd5573dfd546b3df1af803d99e9723d97423f3d7378153d6d90453d0b30453cf674173ce114f33cc78af23c763adf3c2e3a943c26095c3c018eec3b3596cf3b0d46bc3af7f12a3a6769953a6728ad3a62e81e39f2e42d39f0b0df39c4b5a939b6d15139ac2e7f398bb5c039732b503913724938b37c9b389ff05238963b3138460891384526e5
  | 7, 6 => 0x5e46352d5dd449385d81b6995d2039a05cbea7345c1a795b5c13b8715b3fd6e459b96e7759b0721d5913636a58fc3f3e58bae348585f81d55706c12f563011c755eca327556ef3b3554d555f5503a10b548f67125476faa352e18ab5522f72ed51f3d5ae511534a5509f5c875025c54b500c4cd34fdc9dd44fd735c54f10191a4eddeff44ed3e7264e8201fd4e04f6154daf738d4cfc35ac4cbf4ce24c83a5fa4c2a4e434b1ddb444afb42544af6c6034ae021dc4aa1671049dd75b749dc933d498c6bec496f69e748e7f53b48a0f85a48471d164838dfec47fd546c47a1cc1a46b6f1a64567e38b45553f88444248e8441e1f68439c06ff439478474387f5ca
  | 7, 7 => 0x80c9e8bc80564e057ebd748f7e89b94e7e0913087d2177ed7c909a017c3625d37bff4cd57bf4613e7bbd82d77ba8933679945916792b006d7907e91678bfda4378804a3377f6ef02746f70fc737288607318b35072e1d643723db8eb721be5d97165625d714fc05670833a4e7036dcc06f6568216dd475796d9e203b6cf638bd6cf2899a6bc734426b9178b06b7f01cc6b04a4196a6573196a5e80fa6947f5496929db106825a1bc67f50e07675e6a28673ef015662ec6246602d47965a07173650962a064e4a61b642f99e062f2ad8e622700646201cc4d61efe95d61b0553761125dfa606b45c5604cec405ff310fc5f153dc55ed23b835ec9c80b5e84028c
  | 7, 8 => 0xb1d82ae6b1c5f320b08b28f8b032b5edaf1f112cae8bc0f9adec96a7adbefb81ac9d4b7eac65e7a8abf45c4dabbcdabea736751fa6746854a5ecd2b1a59c86faa58c3994a57dbc0da55672b6a454e127a3c54633a2d8e078a1047a5da0f4b9899f473ef19e9a6f8f9e5a14da9e57715f9cfe4f8a9c8253ef99dcb4f3998be16499364b5398df513a985f992395e2726694a1bc9893c53f1392b856d6928f37499227d87891d10b0191c74ca4913fc5b2910866ae90faa972901e67d39004c8ca8ebddac68e51afca8dc931fe8d2739828ce50b4e88de689b87bd0df286c4cffe8687d54985c8c27185c8c0fd84f1229682c4879382b097ff8266625e816145a2
  | 7, 9 => 0xfa67561af4216b0bf0ca90eaeab89a10e9c52779de50faa1d899d53fd87e4588d670a0d3d5fe0f03d16d7dc2cd2dcdf1ca2017aec952a32ec93799a9c8c84686c7e73870c628f1cdc5d78b1bc52add9dc4a55fa2c403ad38c25696b2c1322c55c0147bcdbe9910eebdb254bebd2f1e5dbb7fb36cbb08f23ebb016d98ba81abd1ba1a5619b8f1c043b8d4206eb732e50ab48a66c7
  | 8, 0 => 0x242898c82374e49921491ba6211ed87820d53b2f20d44a151f233dd11f1de2f31dedaf2f1d6cc1251d29cf891ca7503e1bcad3701b5837d81a69146e1a19358c19cec221198c7073194af0fa191da05118377b4417f479d317beeb92168f19c1165c071915ecdf7b14e4c638143b447a13e03d4013c77ffc1363b45d13525e141297dbf812621fea1203cd3d11984aaf10fb98ac10cf47f71063e3d80f6354fd0f4b63b70e6e27760e0815b50d35e4690d0d0f390c3965cf0b0609310b006cfe0a1fa6d609c00ece09362f25090539cd07e8d25007a8ecb806e1b524064e1a2f0630f1ee05dedabf0455b239039fa6b5033360f9031a46c501203cb500274461
  | 8, 1 => 0x493f1e6c48812873485d335648262bfc47e83f48462e36a14553225e455186bb454ab35b451c491b44542e9c41dca50e41cdcf1041bedf384129e34b411db98440cb005240bb73744005044c3fb6052e3f6bf1183f3c68383e95daab3e70b6583c82caf53c1a0eb13b7a38d33b6409d33accaced39fd135939a231d3392c4c5d38bf936638b5980336703f89362d840b360b263135ca05f634f2412834ee810e3380ffa732a3cb59322fe9df3157935130f8a768304d10ac30290db42f407caf2e1d54c32dba14ed2d8fa4172c54b4db2b6edaf12b61d0852a23fcd8299e18fb2946da2728e43b1e263c19f42603f20d25b8ea7e24bbdf5924b7414724582c84
  | 8, 2 => 0x73c806ee730253f47289c442728000f871e3484c7135a93b709007b36ffb47d66ebce14c6e2fbe2a6dc9ac696d7021b16ccea5ed6b6945db6af6840369a020e9698745fb694327da68cac957686b79bd66a00faf66963696661c891c65bf9eef65b7cff065a3f96a65a071736589e6d0657e3cb161ef8f45619d587e6176ff93615cecf9612176f45ffebdc45fe8db155e10b92b5dfdfb1f5d220a4f5d16d8ca5bbbe13e5b104e755b0a368f5ab1743c59e3bf5459ad0f6d59287c4758d9d41758afec955627727b561caa3e54acda40536d36bc535bbafb52ffcd5b52f4ce4052936dfc52307e334fd860234ef8d9b44d625a1e4c976bcf4bb054c54a46c813
  | 8, 3 => 0xd4f48d21d303e22accaea0ebcb29cfb9caea6e3dc95ae30ec87dfbd2c4852277c24a4dcbc13ca045bf455558bc493651bbec2fc5baf6b536ba6412eab873dd03ae0840e0acd12ef0aa8f5ebaa2dc573ea1227608a01ea3699ed6f20d9e57715f9dbed3489d5b548d9cf57c319a24df759a1ae87b99563c299953801d973ed5bb971b78fa93ef512a8f2bc7448e51afca8dc667328cac0e998bd5dd3d8b0f80e88a31c075890870db873a781285096e758335bccb82f60cfb8245fc6c802bb5fe7e29b6107e29734e7e1902957be224367adff66a7a73dcc57a55ec8979fcbc39781bbe88775fe21d7656ba3b7610422375ae762f757c98e974e40e3c741abbac
  | 8, 4 => 0xfe9888c1fa551912f8936417e8975068e4fa4eb6e08b28c6d871b4d9d64c5e49
  | 9, 0 => 0xac905a35aa83b7fa904481bd475dbbe83d421e4430be63352a92cbe429b90324227957f719d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000ff000000ff000000f0f0f0f0f0f0f0f0f0f0f0f000000000ffffffccffffffccffffffccffffffccffffffccffffffccffffffccffffccccff000000ff000000ff00000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000
  | 0, 1 => 0xffffffff00000000ffffffff00000000ff000033ff000033ff000033ff000033ffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0a0a000000000f0f0a0a000000000ccccccccccccccccccccccccccccccccfffffffff0f0a0a00000000000000000
  | 0, 2 => 0xffffccccffffccccffffccccccccccccf0f0a0a0f0f0a0a0f0f0a0a000000000ffffccccffffccccffffccccffffccccff00ff00ff00ff00ff00ff0000000000ffffffccffff0000ffccffcc00000000ffff000000000000ffff000000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffffffffffff00000000000000000000
  | 0, 3 => 0xffffcc00ffffcc00ffffcc00ffffccf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0fffcffecfffcffecfffcffecfffcffecf000f000f000f000f000f000f000f000ffff0000ffff0000ffff000000000000f0f0a0a0f0f0a0a0f0f0a0a0a0a0a0a0fffffcecfffffcecfffffcecfffffcecf0a00000f0a00000f0a00000f0a00000
  | 0, 4 => 0xffffffee00000000ffffffee00000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffff00ffffff00ffffff00ff00ff00ffffffff00000000ffff000000000000ffff0000ffff00000000000000000000f0f0f0e0f0f0f0e0f0f0f0e0f0f0f0e0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffffccffffffccffffffccffccffcc
  | 0, 5 => 0xfcfcfcecfcfcfcecfcfcfcecfcfcfcecff00ff00ff000000ff00ff00ff00000000000000ffffffffffffffffffffffffffffffccffffffccffffffcc00000000f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0ffffff00ffffff00ffffff00ffffff00ffffffffffffffffffffffff00000000ffccffccffccffccffccffccffccffcc
  | 0, 6 => 0xfcfcececfcfcececfcfcececfcfcecec0000ffff0000ffff0000ffff0000fffff0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e00f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fffffffff00000000f0f0f0f000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f000f000f000f000f000f000ffffffccffffffcccccccccccccccccc
  | 0, 7 => 0xff00ff00ff00ff000000000000000000f0a0f0a0f0a0a0a0f0a0f0a0f0a0a0a0f0f0f0a0f0a0f0a0f0f0f0a0f0a0f0a0f0a0f0a0f000f000f0a0f0a0f000f000ffff0055ffff0055ffff0055ffff0055ffccffcc00000000ffccffcc00000000ffffffffffccffcc000000000000000000000000ffffffff00000000ffffffff
  | 0, 8 => 0xfffffffff0f0f0f000000000000000000f1f0f1f0f1f0f1f0f1f0f1f0f1f0f1fffaaffaaffaaffaaffaaffaaffaaffaaffff0000ff000000ffff0000ff000000ff00ff0000000000ff00ff0000000000ffffccccffffcccc0000000000000000ffff0000f0a00000ffff0000f0a00000ffffffffffffffffff00ff00ff00ff00
  | 0, 9 => 0xffffaaaa00000000ffffaaaa00000000ffffffffffffaaaa00000000000000000000000000000000ffffffffffffffffffffffcc00000000ffffffcc00000000ffff0000ffff0000f0f00000f0f00000ffffff00ffffff00ffffff0000000000f0f0f0f0f0f0f0f0f0f000000000000000000000ffffffff0000ffffffffffff
  | 0, 10 => 0xf0f00000f0f00000f0f00000f0f00000ff00ff00f000f000ff00ff0000000000eeeeeeee00000000eeeeeeee00000000ccccccccffffffffccccccccffffffffccccccccccccccccffffffffffffffffffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f00000000000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 11 => 0xf0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f0ffffffff00000000ff00ff0000000000ffccccccffccccccffccccccffccccccf0e0e0e0f0e0e0e0f0e0e0e0f0e0e0e0f000f0f0f000f0f0f000f0f0f000f0f0ffffcccc00000000ffffcccc000000000ff00ff00ff00ff00ff00ff00ff00ff0ffffccccffffcccccccccccccccccccc
  | 0, 12 => 0xfcccecccfcccecccfcccecccfcccecccf000a000f000a000f000a000f000a000ffeefcecffeefcecffeefcecffeefcecfcfcececfcfcececccccccccccccccccf0f0f0a0f0f00000f0f0f0a0f0f00000ff00ff00ff00ff00ff00aa00ff00aa00ff00ff0000ff00ffff00ff0000ff00ffffccffccffccffcc0000000000000000
  | 0, 13 => 0xffffffff0f0f0f0ffffffffffcfcececfcfcecec0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffff00000000ffffaaaa00000000ffff0000ffff0000ff000000ff000000f0f0a0a0f0f0a0a0f0a0a0a0f0a0a0a0ffffffccffff0000ffff0000ffff00000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f
  | 0, 14 => 0xfffffcfcfffffcfcfffffcfcfffffcfcffffeeeeffffeeeeffffeeeeffffeeeeffffaaaaffffaaaaffffaaaaffffaaaafcfcececccccccccfcfcececccccccccffffffccffffccccffffffccffffccccffffccccffffccccffffcccc00000000ffffffffffff0000ffff0000ffff0000ffffffccffffffccffff0000ffff0000
  | 0, 15 => 0xfffcfffcfffcfffcfffcfffcfffcfffcfcccfcccfcccfcccfcccfcccfcccfcccffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffffffff00ff000000000000000000030313130303131303031313030313130f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffffffff00000000f0f0a0a000000000ffcceeccffcceeccffcceeccffcceecc
  | 1, 0 => 0xff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffccffccccccccccffccffccccccccccf0a0f0a0f0a0f0a0f0a00000f0a00000ececececececececfcfcfcfcfcfcfcfcf0a0f0a0f0f0f0f0f0a0f0a0f0f0f0f0ff00ffffff00ffffff00ffffff00ffff0000ffcc0000ffcc0000ffcc0000ffcc
  | 1, 1 => 0x330033003300330033003300330033fcfcccccfcfcccccfcfcccccfcfcccccf0f000f0f0f000f0f0f000f0f0f000f0ffff0000ffff0000ff00000000000000ffffaaaaffffaaaa0000000000000000ffffffaaffffffaaffffffaaffffffaaffffffffff0000000000000000000000fff0ffa0fff0ffa0fff0ffa0fff0ffa0
  | 1, 2 => 0xffeeffeeffeeffeeffeeffeeffeeffeeffffffeeffffffeeffffffeeffffffeeffaaffaaffaaffaa0000000000000000fcecfcecfcecfcececececececececec0000333300003333000033330000333300000000ffffffffffffffff00000000ececececfcfcfcfcececececfcfcfcfcf00ff00ff00ff00ff00ff00ff00ff00f
  | 1, 3 => 0xfcecfcecfcecfcecfcecfcecfcecfcecff00aa00ff00aa00ff00aa00ff00aa00fcecfcec00000000fcecfcec000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffccffffccccff00ff0000000000fffffffff0f0a0a0fffffffff0f0a0a0f0a0f0a0f0a0f0a0f0a0f0a0a0a0a0a0fffffffff000f0000000000000000000
  | 1, 4 => 0xfcecececfcecececfcecececfcecececff00ff00ff000000ff000000ff00000000ff00aa00ff00aa00ff00aa00ff00aaffccffccffccffccccccccccccccccccfffffffff0f0000000000000000000000f5f5f5f0f5f5f5f0f5f5f5f0f5f5f5ff0f0f0f0f0f00000f0f0f0f0f0f00000ffffff00ff00ff00ffff000000000000
  | 1, 5 => 0xffff0000ffff0000ffff0000ffff000f0f0f0f0f0f0f0f0f0f0f0fffffffffffaaffaaffaaffaaffaaffaaaaaaaaaa00ff00ffffffffff00ff00fffffffffff0000000f0000000f0000000f000000000ff00ff00ff00ff00ff00ffffffffff0f0f0f0f0f0f0f0fffffffffffffffffa0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0
  | 1, 6 => 0x55000000550000005500000055000000330000003300000033000000330f0f0f5f0f0f0f5f0f0f0f5f0f0f0f5f00ffffff00ffffff00ffffff00ffffffff0000ffff0000ffff0000ffff0000ffffffaaaaffffaaaaffffaaaa00000000ffffffff0000000000000000fffffffff0e0a0a0f0e0a0a0f0e0a0a0f0e0a0a0
  | 1, 7 => 0xfffcffccfffcffccfffcffccfffcffccffffffffffff0000ffffffffffff0000ffffffccffffffccffffccccffffcccca0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ff00ff00ff00ff00f000f000f000f000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000fffffffffffffffff0f0f0f0f0f0f0f0
  | 1, 8 => 0xfff0fff0fff0fff0fff0fff0fff0fff0ffffaaaaaaaaaaaaffffaaaaaaaaaaaa0f0f0f0f0f0fffff0f0f0f0f0f0fffffffffffffffffffffffff0000ffff0000afaaafaaafaaafaaafaaafaaafaaafaafaeafaeafaeafaeafaeafaeafaeafaeaafafafafafafafafafafafafafafafafff0fff0fff0fff0fff0fff0fff0fff0f
  | 1, 9 => 0xff00cc00ff00cc00ff00cc00ff00cc00ccccffccccccffccccccffccccccffccffffeeeeaaaaaaaaffffeeeeaaaaaaaaffffffff00000000ffffffff0000ffffffaaffaa00000000ffaaffaa00000000000000000000ffffffffffffffffffffffaaffaafaaafaaaffaaffaafaaafaaafafaaaaafafaaaaafafaaaaafafaaaaa
  | 1, 10 => 0xffffaaaa00000000aaaaaaaa00000000fcfcccccfcfccccc0000000000000000ccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaaf0f0f0f0f0f0f000f0f0f0f0f0f0f000fcfcccccfcfcccccccccccccccccccccaaaaaaaaafafafafaaaaaaaaafafafaffff00000fff00000fff00000fff00000
  | 1, 11 => 0xfffffffff000f000fffffffff000f000ffffaaaafafaaaaaffffaaaafafaaaaaf0a0f0a000000000f0a0f0a000000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffff00ff00ff00ff00ff00ff00ccccccccffffccccccccccccffffccccffffffffffffaaaaffffffffffffaaaaccccccccccccccccccccccccffffffff
  | 1, 12 => 0xffffffff00000000ffaaffaa00000000ffffffaaffffffaaffff0000ffff0000ffccffccffffffffffccffccfffffffff0f0fff0f0f0fff0f0f0fff0f0f0fff0faaafaaafaaafaaafaaafaaafaaafaaaffffeeee00000000ffffeeee00000000ffffff0000000000ffffff0000000000ffccfcccffccfcccffccfcccffccfccc
  | 1, 13 => 0xffffffaaffffffaa0000000000000000aaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaffffffffaaaaaaaafffffffffffffffff0f0f0f0fffffffff0f0f0f0ffffffaaffffffaaaaaaaaaaaaaaaaaaffffafafffffafafffffafafffffafaffefeeeeefefeeeeefefeeeeefefeeeeeffffffaaffffaaaaffffffaaffffaaaa
  | 1, 14 => 0xf000f000f000f000f000f000f000f0ffffcccc000000000000000000000000afafafafafafafaf0000000000000000f0f0f0f0f0f0f0f0f0f00000f0f000000000ffaa0000ffaa0000ffaa0000ffaafafafaaafafafaaafafafaaafafafaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaffff0000f0000000ffff0000f0000000
  | 1, 15 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0f000f000f000f000fafaaaaafafaaaaaaaaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaa0fff0fff0fff0fff0fff0fff0fff0ffffafaaaaafafaaaaa0000000000000000fff0fff000000000fff0fff000000000f0fff0fff0fff0fff0fff0fff0fff0ff
  | 2, 0 => 0xf0f0f0f0f000f000f0f0f0f0f000f000fffffffffffff0f00000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffffffffffffffff000000000000ffffeeeeeeeeeeeeffffeeeeeeeeeeeeffffccccccccccccffffccccccccccccffffccccffccccccffffccccffcccccc00ff00ff00ff00ff00ffffff00ffffff
  | 2, 1 => 0xfffffffff0f0f0f0ffffffff00000000ffffccccfcfcccccffffccccfcfcccccffccffccffccffccffcc0000ffcc0000ffffaaaaffffaaaaffaaaaaaffaaaaaa0000000000000000fffffffff0f0f0f0ffff0000ffff00ffffff0000ffff00ffffffffff00000000ffffcccc000000000000f0f00000f0f00000f0f00000f0f0
  | 2, 2 => 0x550055005500550055005500550055aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaa03330333033303330333033303330333ffaaeeaaffaaeeaaffaaeeaaffaaeeaaffaaffaaffffffffffaaffaafffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff00000000ffffff0000000000
  | 2, 3 => 0xffff0000ff000000ffff0000ff00ffffffffff00ff00ffffffffff00ff00aaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffaaffaaffaaffaaffffffffffffffffff00ff00f000f000ff00ff00f000f000aaaaaaaaaaaaaaaafafafafafafafafa
  | 2, 4 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffffffccffff0000ffffffccffff000000005555000055550000555500005555aaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff0000000110011001100110011001100110011ffffffffffffffffff000000ff000000
  | 2, 5 => 0xccccccccffccffccccccccccffccffccf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffffaaaaff00aa00ffffaaaaff00aa00f0f0f0f0f0f0f0f0f000f00000000000ffccffccffccffccffffffffffffffffffffffccffffffcc0000000000000000ff00ff00ff00ff00ff000000ff000000fcccccccfcccccccfcccccccfccccccc
  | 2, 6 => 0xffeeeeeeffeeeeeeffeeeeeeffeeeeeeaaffaaaaaaffaaaaaaffaaaaaaffaaaaffafffafffafffafffafffafffafffafffffff00ffff0000ffff0000ffff0000000000000000000000ff00ff00ff00ffcccccccc00000000ffffffff00000000ff00ff33ff00ff33ff00ff33ff00ff33fffffffffffffffff0a0f0a0f0a0f0a0
  | 2, 7 => 0xff00ff55ff00ff55ff00ff55ff00ff55ffffcccc00000000cccccccc000000000000ff000000ff000000ff000000ff00ffaafaaaffaafaaaffaafaaaffaafaaa00333333003333330033333300333333fffff0f0fffff0f0ffff0000ffff0000faaaaaaafaaaaaaafaaaaaaafaaaaaaafffffafafffffafafffffafafffffafa
  | 2, 8 => 0xff00ff00ff00cc00ff00ff00ff00cc0000ff00ff0fff0fff00ff00ff0fff0fff00000000ffffffff00000000ffff0000ff0fff00ff0fff00ff0fff00ff0fff00ffff0f0fffff0f0fffff0f0fffff0f0fccccccccccccccccccccffffccccffff00550055005500555555555555555555ccccccccccccccccfcfcfcfcfcfcfcfc
  | 2, 9 => 0xffff0f00ffff0f00ffff0f00ffff0f0000003333ffffffff00003333ffffffffaaaaaaaaaaaaaaaaaaffaaffaaffaaffeeeeeeeeffffffffeeeeeeeeffffffff00550055ffffffff00550055ffffffffffccffccccccccccccccccccccccccccffff0000ffff0f0fffff0000ffff0f0ff0f0f0f0f0000000f0f0f0f0f0000000
  | 2, 10 => 0xf0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000fffffff0fffffff0fffffff0fffffff0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000
  | 2, 11 => 0xfffff0f0fffff0f0fffff0f0fffff0f000555555005555550055555500555555fcfcfcccfcfcfcccfcfcfcccfcfcfcccff00ff00ff00ff00f000f00000000000fffffffff0f00000fffffffff0f0000000ff00cc00ff00cc00ff00cc00ff00ccffff0000ffff0000ffff0000f0f00000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0
  | 2, 12 => 0xffeeffeeaaaaaaaaffeeffeeaaaaaaaaccccccccffffffff0000000000000000f0f0f0f0f0f00000f0f00000f0f00000cfcfcccccfcfcccccfcfcccccfcfccccccccccccffffffffffffffffffffffffafafafafafafafafaaaaaaaaaaaaaaaaffffffffffff0000ffffffff00000000aaaaafafaaaaafafaaaaafafaaaaafaf
  | 2, 13 => 0xffff0000ffff0000ffff0000ff000000ffffff00ffffff000000000000000000eeeeeeeeeeeeeeeeffffffffffffffffffffaaaa000000000000000000000000ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaa00003333000033330000000000000000afafafafffffffffafafafafffffffffffffaaaaf0f0a0a0ffffaaaaf0f0a0a0
  | 2, 14 => 0xffff0000f0f00000ffff0000f0f00000333333333333000033333333333300000f0f00000f0f00000f0f00000f0fffffffffffffffffffccffccffccffccfffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffccccffffccccfcfcccccfcfccccc000000000000000000000000fffffffffffffffffffffffff0f0f0f000000000
  | 2, 15 => 0xffffffffffaaffaaffffffffffaaffaaffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffffffccccccccccffffffccccccccccffffff00ffff0000ffffff00ffff0000ffcccccc00000000ffcccccc00000000afafafaf00000000afafafaf00000000ffff0000f0f00000f0f00000f0f00000f0f0f0f0f0fff0fff0f0f0f0f0fff0ff
  | 3, 0 => 0xffccffccf0c0f0c0ffccffccf0c0f0c0ffffffffffffffff000000000f0f0f0ff000ff00f000ff00f000ff00f000ff00f0ff0000f0ff0000f0ff0000f0ff0000ffff0000ffff0000ffff0000ffffffff00005555000055550000000000000000000000000f0f0f0f000000000f0f0f0ffff0aaa0fff0aaa0fff0aaa0fff0aaa0
  | 3, 1 => 0xffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000cccccccccfcfcfcfcccccccccfcfcfcffffaffaafffaffaafffaffaafffaffaafffff0a0fffff0a0fffff0a0fffff0a00f0f00000f0f00000f0f00000f0f00000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a00005050000050500000505000005050
  | 3, 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000ffccccccccccccccffcccccccccccccc05550555055505550555055505550555fffffffff0f0f0f0f0f0f0f0f0f0f0f0ccccccccfcfcfcfcccccccccfcfcfcfc000000ff000000ff000000ff000000ff
  | 3, 3 => 0xf0f0000000000000f0f000000000000000000000000000000000ffff0000ffff00ff00ff0000000000ff00ff00000000ffffffffffccffccffffffffffccffccffffffff00000000ff0000000000000000ff00ff00ff00ff00ff00ff00000000aaaaaaaaaaaaaaaaaaaaaaaaffffffffffaaaaaa00000000ffaaaaaa00000000
  | 3, 4 => 0xffff0000ffff0000fffffffffffffffffffff000fffff000fffff000fffff0000000000000000000ffffffff00000000ffffffffff000000ffffffffff0000000000000000000000ff00ff00ff00ff00000f000f000f000f000f000f000f000ff0f0fffff0f0fffff0f0fffff0f0ffffffffffffffffffff0000ffff0000ffff
  | 3, 5 => 0xfffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f000f0fffff0f0fffff0f0fffff0f0ffffffff0fff0f0f0f0f0fff0fff0f0f0f0f0fffafffafffafffafffafffafffafffa0000000000000000ffff0000ffff0000ff000000ff0000000000000000000000
  | 3, 6 => 0xf0f0f0f0f0f0f0f000000000000000000ff00ff00ff00ffffffffffffffffffff00f000ff00f000ff00f000ff00f000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00ff00ff00ff00fffffffffffffffffff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f000f0f0f000f0f0f000f0f0f000
  | 3, 7 => 0xf0f0f0f00000000000000000000000000f0f0f0fffffffff0f0f0f0fffffffffffff0000000000000000000000000000ffffffff00000000ffffffffffffffffffffffffffffff00ffffffffffffff00fffffffffffffffff0f00000f0f00000ffffffffffffffff00ff00ff00ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x140e060080140a030100400a040180802005
  | 5, 0, 0 => 0x1006c1602008018000f010043e0d5028301606008018000f0281c3c0d50286c1602008018000f06074380d50006c161a048014000f0281c220d50003c320b0c03542e0b01808020060003016160480142a1401808020060784c0e02008358001205844121050003c1c02008354000c0582812085
  | 5, 0, 1 => 0x3c0a07158354540703024020061500c040900801818280381802006148140e02008018182801808020060009c0a07010354000f0281c4c0d50003028210480141e2001808020d6078140e060083584a030102402006078140602008358002405884122350003c0a07110354001b0588412005
  | 5, 0, 2 => 0x1e2c03808020d6
  | 6, 0, 0 => 0x78542803010041ae0007854760b010358000c1d02c04011cb0002a0c058d4700d60003c1637010d81ac000785416071a8358000f0a830163406b0001828058cc023261485416070100400e00078305031008358000f03808600106b0001e0c058bc040d60006c28020480400c00090b80409008418000f0602c42090830005a1b0580812016
  | 6, 0, 1 => 0x3c1621258241ac0f2501c040900835c000c059241201003000160204804902360003c180b088248ec000902c0409008418000f060a0164606b000364505808120060003c880b108241ac0f2181c040106909c000f2082c220906b0001e0c17084120d60003c1840108247ec0007830163e048358000f0602c7a0906b0001e0c058f0120d6
  | 6, 0, 2 => 0x3c4209280d81ac00060500c09008018000f02830161e06b0005a0c05818120160003016022a9501ac0007830740b10835800242282c040911b000360204804a00060014c9a0f0602c42c00078303a0b108358005205944120123b0001e0c1b884a00d60013c180b010249cc002683c180b048d18000f2601c040106b0000a0701004700d6
  | 6, 0, 3 => 0x30c202048041ac000602cbc02009818000f0602cbe0906b00018452f008123f60003c185d058441ac0007830ba0b2e0358000f1416c023606b0001e5a0602c420d60003c1809009641ac0013854180b0103581e170580c040106b8001e0c05858120d60009004090094046c000783016112c0358000f0a82c6a5706b00018560102402006
  | 6, 0, 4 => 0x3c1609340d81ac000785416211b0358000c0302402500030001e2a03884120d60003c5407158241ac00078301667108358000f0a830225006b0001e0c14084cc0d60003c1828108701ac0007830ca0b010358000f0602c426406b0002a1b05808020060003c360b0d0241ac00078301663048358000c2282c0c090030001e0c31084120d6
  | 6, 0, 5 => 0x3ce007010041ac000602c1201378c9800150617804011fb00018450a008120060003c180b10834dcc0007814da07010358004d07830220928303c0a1b05808020d70003c0a0c058881ac002683c180b1b8858006c0602c420906b000180b1b808700d60003c166b350241ac00078a016261b035800151202c040111b0001e6905808020d6
  | 6, 0, 6 => 0x5418140100400c0007830f00b108358000f3b9d8165706b03c0a0c05818020d7001d4180b288248ec00078301674010358004d07854180b08b000182104940700d60002ca209008d88ec00079cc0e020083584a1b0580812010038002a0c0581802006079c81607010041ae002d1c41602008358000f05878123606b0001e0c14084a00d6
  | 6, 0, 7 => 0x301682048e01ac00078301621049f18000f40808028006b0002a0c05884700d60003016330480464c00078541607108358000f0a82c0e2b06b0001e0c3f82c4c0d60003c360b108241ac0f1006c160200835c000f0602cfc2606b054180b288040032700030fa4301024f8c000783016213d8358000c05824027a06b000180b109e4120d6
  | 6, 0, 8 => 0x3c1888330241ac0007831101c048358242805808020011b83c4a0301024020d70003c180b1b8d01ac00078310e02048058000c05a18120106b000188521808027c600030161e048e01ac0013814180b010358004d0602c42091c30001e0c058981a6060003c180b420241ac00078301683010358000f060a0161e06b0001e050602c4c0d6
  | 6, 0, 9 => 0x3c180b011092ac000783016024a0358000f0602c6a9306b001240c0580812016000301602488e01ac00078312009008358000f06050420906b0001e0c058451e0d60003c180b470441ac0007854168d008358000f060a0162206b000168c01024020060003c16091a0d81ac0006090160204a2d8000f02a280e0206b00018430102402896
  | 6, 0, 10 => 0x602c06020480400e2902830160200801c000f060a0163406b000480b04805382360003c1637108d81ac00078305609280358181b1402c0401003800360b04805380060003c164b088241ac0f0602d360200835c009a0602c140906b0001e0c05a64120d60003086020480530c00078152e07010358000f0610022091fb0001e960281c040d6
  | 6, 0, 11 => 0x3c180b08a901ac0f0d8a00e0200835c000f0602c3c0906b0001e0c05a7d380d60003016510480546c002683c180b158258180b0381812010038001e0c05825440d60004816a10480420c0c5002c040900801c000f0602c126806b0001e150602c560d60005c360b0100400c0007830169f0c0358000f060a13c2106b0001e0c05a74040d6
  | 6, 0, 12 => 0x3c0a45038081ac0f060a00e0600835c1ea003808120106b8001e0c05aa0120d6001c8180b0100400c000783016a7010358000f0aa98040106b0001e2a03878120d61483c0a07010041ae0007864180b01035800290602c42090030a8360b01024020070003c169f010d81ac0f060a0060200835c000f0602c6e1c06b0001e0c140094a0d6
  | 6, 0, 13 => 0x3c185d058ac1ac000602c1201570018001b05808120100300018ad0a0081200600030040900ab0f8c0f1501c0c0900835c000f02809560106b03c580c05808020d70003c0a0c058841ac000600812015500181e2a01808120106b801520c058cc120160d82c06020480400e000783016212a0358000f0a82c0e1106b0a8180b0302402007
  | 6, 0, 14 => 0x2503016020480400e00078301611498358000f0602d4e2b06b0001e0501005680d60003d6602048041ac00078140e014e0358522a038081201003801640c05808120060003016020480562c000783016023d8358000f0602c5e1e06b0001e0c1402d600d60003016060480400c00078081201578358000f060a04c5006b0001e1506084a00d6
  | 6, 0, 15 => 0x781c04015b03581e0503808020d0038001e0c058256a0d6
  | 7, 0, 0 => 0x3cea0c05a38040d70003cea0c1401c040d70003c184004805383f70003c1602048046c10707894360b01024020d8002f89e0c05808120d70003d7a0c05808020d7001341e0c05809780970003004bb04804700d70003d740204805720d70003c160200a3c6c0d70003c168e010046c0d70003c5007010046c0d7000a4360b01024020070003c184505ae0123270003c180b010256e0d7
  | 7, 0, 1 => 0x3c0a2a03808020d70003c9e0c01024a00d70003cea0c0580812107000308a0b01150700d70003d880c05808024270003c180b01025860d70003c18b804804a03270003c182805b08040d70003c182e04805380d70003c160204b046c0d70003c180210824a00d70003c180b19824023270003cea0c058091e0d70003c182860005380d700134180b010cc120170003c18bf05808020d7
  | 7, 0, 2 => 0x3c1602670046c0d700030500b2f008020d7001341e0c05818120170003d9a150602c040d70003c164b04805380d700330180b01024020d700031960b01024700d7003281e0c05808120170003c18c905808120d70003cee150595c020d70003016c801024700d70003c180b01024024770003c18c722870120d70003c2ac60602c040d70003c2a0b2b8041a3270003c180b048058a0d7
  | 7, 0, 3 => 0x30160204b50700d70003c8a0b04a706c0d700000240b01024021060014c9a0f0602c029c70003c180b69824020d7001341e1505808ae01700030045400940700d70003c0a8a0602c040d70003c180b21844120d70003c180b01348020d70003c180b01025a20d70003c8002048046c3f7078305007010041a0080003c187d01024a00d70003c2ad005808020d70003c0a0c67808020d7
  | 7, 0, 4 => 0x3c188805884120d70003c2a0c0a008020d70003c180b04a701a9570003016026d004700d70003c18a601024020d70003c180b0102402987003641e0c05884120d70003c180b01360020d70003c183a05805380d70003c180b01025ae0d70003cea0c20008123f70003c180b010041ad670003c188501070020d70003cea0c05824680d7003541e0c05808020d70003c5c02048046c0d7
  | 7, 0, 5 => 0x3c12014e1406c0d70003d880c05844120d70003c180b71825380d70003dc4150602c040d7002a41e0c05ae01201707854180b288041a3280003dc20701024020d70003cea4405808120d70003c18e005808020d70037c180b28824020d70003dbc5205808120d70003c180b01374120d70003c182805809b80d70003cea0c17008120d70003c18db01024023f70003d140c4f008120d7
  | 7, 0, 6 => 0x3c740b010046c0d70014ddc4d07830160270003c180b04bb5380d7003b0180b28824024770003c180b01025d60d7000001e0c058ac120d60003dd40c05825380d70003cea0b0112c120d70003cec5a0602c040d70003c180b74a38040d70003dd00c05808120d7000308ae705808120d70003dcc0c05808120d700031ca0b01004700d7001341ec60602c040970003c16e4048046c0d7
  | 7, 0, 7 => 0x3c1828058084c0d70003cea0c1d02c040d70003c1602048d9e60d70003c180b79008120d70782c04ab048041a2380003c187f4b82c040d70003c184001025e23f70003c180b5c044120d70003c2a4f0602c040d70003c2a0c05ae0023270003c180b01024d00d70003c18283682c040d70003de00b01024020d70003c180b010241aef70003c2a0c05808420d7000a4180b0302402007
  | 7, 0, 8 => 0x3c160204bf06c0d70003c9e0c05884120d70003c182801005f60d70003c180b010241afa70003c18c705844120d70003c18852282c040d70003cb40b010046c0d70003cec150602d380d7001341e0c0a008120170003c18f90e024020d70003c18f804805ee0d70003c180b01004004270003c180b010041af670003c180b010241af570003c16f4048046c0d70003c16e3010246c0d7
  | 7, 0, 9 => 0x3c2a0c63870020d70003c18280e005380d70003c18853e82c040d70003c160204bb46c0d70003cea02049406c0d70003cea0c05bd0120d70003e07020602c040d7000312e2805808700d70003c180b108241a3270003c180b03844120d70003e024405808020d70003c180204806000d70003c180b04805fe0d70003c16fe048046c0d70003c180b01025fa0d7000001e0b088246c0d6
  | 7, 0, 10 => 0x3c184383824020d70003cec15058086c0d70003c180b01024030670003c18280580802107001341e0c05808420970003c540204805680d70003c2e0c05808020d70003c188501004a00d70003c180b82824020d70003c540704805380d700030da0b01024700d70003cea0c05bf8120d70003c0a0c4b82c040d70003e080b01024022370003d2c050602c040d70003cb4750602c040d7
  | 7, 0, 11 => 0x3e020c05808020d70003e180b35808120d70003c180b088241a0070003c2a750602d380d70042c1e0c05808120170003c50020e0046c0d70003e140b01024020d70003d140c05825380d7000b4520c05808120170003c8a0b088246c0d700056120c05808020d70003c180b01078120d70003c2a0b01006100d70003c182805809820d7001341e4f0602c040970003c2a0b00a706c0d7
  | 7, 0, 12 => 0x3cea0c058dc420d707848500b010041a2380003c182820008023f700030160200a3c700d7001341e0c638701201700440180b01024020d70043c180b010240200700030168e01004700d70003e1c0c05808020d700030500701004700d70003c545d03808020d70003cea0c14008380d700134180b01150023870003c190d05808020d70003c0a2803808020d70003cea0c31008120d7
  | 7, 0, 13 => 0x3c2a75058086c0d700030160204b04700d70003c190c05808120d700030160228824024770003c180b52005380d707830500b01004003280003d140b010246c0d70003c882805808020d70003c2a0c8982c040d70003c182817008020d7002f8240b010240210700032240b01024700d70003e220b2b824020d700030160204804701070003c0a0c03808020d70003c547503808120d7
  | 7, 0, 14 => 0x4701e0c05c6c12017001341e750602c129c70003c180b2b844120d7004681e0c05808120d70003c191901024020d7000a4184505808120070003c180b8c008120d70003c1807010041a607003b89a0f0602c129c70003c2a0c0580a2e0d70003c500b0112c020d70783050020e0041a008004581e0c05808120d70003c180b04c55380d70003c180b01006280d7001341e0b0480538367
  | 7, 0, 15 => 0xa4180204804a0007002f8242e01024020d700031960b010241a007000305c0204804700d70003c180b47320040d7002f81e0c05884120d70003c1602520046c0d70003c1602048063e0d70003c5045058086c0d700030800204804703f70003c180b2d824020d7078a80e02048041a00800478184383824020d70003cea0b108246c0d70003c168c01024020d7004741e0c05808120d7
  | 7, 1, 0 => 0x3c187f05c9c020d7001341e7505808123670003e4c0c05808020d70003c1802049424a0d7001341f240602c040970003c180b04806460d70003c5002009406c0d70003c182805bd0020d70002cd60204804700d70003c182805b8c040d70003e440b01024020d7003b89a0f05808123670003cea0c05809480d70003c18280580a420d70003c188d04804a00d70003c17200102402237
  | 7, 1, 1 => 0x3c180b83824027c70003e5a0c05808120d7001141602048d8700d70003c180b96024020d70003c180b4f084120d70003c540c05844120d70003c182805809da0d7004ac1e0c05808020d7001341e0c05808131770003cea0c14008a00d70003c180b010041b2a70003c192901024020d70003c182805bf8020d7000001e0c1402c220d60003c180b4f808220d70003c180b94008020d7
  | 7, 1, 2 => 0x81201280d8700d70003016f404804700d70003e680b01024020d70003ca40b28824020d70003c180204806663f70003e640c05808020d70003c193105808020d70003c044b5d824020d7003b0191928824020d70003c180b98044120d70003c180b014bc020d70003c2a0c05cb8020d700030740b01004700d70003c19297a024020d7001341e0c4282c040170003d140c05844120d7
  | 7, 1, 3 => 0x3c184505808a80d70003e740b2b824020d7000001e150602c6a0d607830362805808020d8000a42a0c05808020070003c360b04805380d70003c2aba01004a00d70003c542803808020d70003c180b9c808120d70003e700c05884120d707968180b010041a3f800000180b08824700d60003c18282282c220d70003c19372e82c040d70003c180b010266c0d70003c193505808120d7
  | 7, 1, 4 => 0x3c180b01026820d70003cea0c3c02c040d70003c18283681c040d70003d140c1402c040d7001341e0c05d000401700030484505808120d70003c193f05808120d700054180b00a70700d70003c2a0b01005680d70003c180b014f8020d70003c2a0b010067a0d70003c193c05808120d70003c2a0c0580a4a0d70003c2a0b03805380d70003c180b01006760d70003cec150581c040d7
  | 7, 1, 5 => 0x30480204804a00d70003c2b4305808020d70003c0a0c01070020d70003c1602008d9000d7000a80e0204804700d70003c180b01025a80d70786c160701024020d800000180b1982402326001341e0c05884120d70002cbc6b01024020d70003c18022a004a00d70003c180b04805387c70003c180b108264a0d70003c1602048d81a8b7000308a0b08824700d70003c180b01508020d7
  | 7, 1, 6 => 0x228180b01024700d70003c180b08824a00d70003c2a750581c040d70003c2a0ca3808020d70003c1802048068c0d7000301602048068a0d707830160301024020d80003c194401024020d7000541602008d8700d71483c0a0c05808020d80003c18ad05808120d70003cea1b05808120d7000001e0503808020d60003c180b010254a0d70003cea0c1402c420d70003ca44505808120d7
  | 7, 1, 7 => 0x3c180b010269a0d70003c18c73f070020d7000301602a6150700d70003c180b01026960d700030163304805380d70003c540c05878120d700134180b0480538387003b89a0f060a0160270003c180b01528020d70003e920b01024020d70003ca40204804a00d700030165e01024020d700054ea0c05808700d70003c18020e0041a607001341e2805808023670003c180ba4024020d7
  | 7, 1, 8 => 0x3b89a0c05808123870003c180b28824024770003d2c0c1402c040d70002c0433048046c0d7001341602048046c3870003cec1505808ae0d70003c0a0c2282c040d70003ea60c0e024020d707831400b01024020d80003c180b01026a40d700544160204806a00d70003c2e1b05808020d70003e9e0b04805380d7001341e75060a0160270003d140c05878120d70003c180b010069c0d7
  | 7, 1, 9 => 0x3cea0c05818120d70003c2a7105808020d70003c180b01006b40d70003eb20b01024020d70003d8c0c05825380d707830160703024020d800030165e01024023f70003c1606048046c0d70003c0a0c01004a00d70003c184505d60120d7001d4180b010cc120d70003c180b01026ae0d70003c184505d58120d700134ea0c058081238700554160204806a80d70003c18971402c4c0d7
  | 7, 1, 10 => 0x584180b01024020070003c180b01026c00d7000001e0c058dc040d6078a8360b01024020d80a8301643010041a00800478180204805580d70003c1828058081a8b70003c180960a70a00d7001341e0c05808a80170003ebe0c05844120d70003c2a7505808ae0d70003c180b01026bc0d70003c180bae808020d70003c1802ae024020d70056c240b01024020d70003c2a5205808020d7
  | 7, 1, 11 => 0x3c19671d02c040d7000301602008e01b6670003c18c704805f60d700030161401024020070003c180bb2824020d70003c180bab0262e0d70003cea0c0a008120d70003c180208824a00d70003c2802048046c0d70003c180b01338020d70003c180b10825380d70003c180bb2005380d70058c1e0c05808020d70003c546d03808120d7000a41e0c05884120d70003c180b04d89380d7
  | 7, 1, 12 => 0x78a8180b03024020d80003d8e1c048046c0d70003c182805818020d70003cfa0b010246c0d70003c180b01026d60d70003c185d2282c040d7001341e050602c040170003c180b010041b6a70003c180b01026d20d70003c180b72024020d700030500b010cc020d700134182805808023870003c2a0c05b05380d70003ce40c05808020d70003ebe0b6415c120d70003ed00c05808120d7
  | 7, 1, 13 => 0x30160204806e20070003c180bb8024023270003004335d824020d70003ede0b01024020d70003cea0b04a706c0d70786c160301024020d8000301602030240200707830160204804016e8005b4a60f0602c040d70003c2a0c05808220d7001341e0c05825829c70003c2a0c22808a00d70003cea0c63870120d70003c185d01004a00d70003c180b010241b6c70003c180b7a024020d7
  | 7, 1, 14 => 0x3c180b01006ec0d70003c884301024020d70003c180204805540d700135aa0f0602c040170003c165704806ea0d70003c1897058091e0d70003cea0c14278040d700318180b01024700d70003c18280a008020d7000001e0c05824d00d60003c184001290023f70003c182871808380d70003c197405808026070003c180bb9824020d70003c17720112c020d70003c180b04a722e0d7
  | 7, 1, 15 => 0x3d142a03808120d70003c500b00a706c0d7000a4180b04805380070003c197b05808020d70003016b804804703270006c1602048041a0070003c18c714070020d70003c1807010051e0d7000001e0c05878120d6001341e0c2e82c040170003c180b04de9380d70003c1602bc824020d70003c180bbc024020d700030860204804003f70003c160204806ee0d7001341e0c05808b0017
  | 7, 2, 0 => 0x1341e0c05c60040970003c360b01024020d7001362c0f0602c04097000301606048041a007000001e0c05a7c220d6005fc18cb05808120d70003c180b01026fc0d70003c18ad0a008120d70003c480b01024022370003efa0c05808020d700030160204804de0d714830160701024020080003c184505878120d70003cea0c1402d380d7000901602048041a2370003ef80701024020d7
  | 7, 2, 1 => 0x1483c182803808020d80003c180b3f005380d70003c18020e0051e0d70003c180b10828120d70003c198705808020d70003c180b01024038670003c0585048046c0d70003c180b048055c0d70003c178401024020d70003f060b01024020d70003c180b00a71260d70003c180b010241b8270003c180b2a005380d700030165104807020d70003c198005808120d70003ceac40580812237
  | 7, 2, 2 => 0x3c180b08860120d70003f160c05808120d70003d882805808022370003e860b04807140d70003cea0c05827120d70003c180701290020d70003c0a0c05805380d70003cea0c059f8040d70003c186d01024a00d70003c167e010046c0d7001341e0c012ec120170003c180b03024020d7148a8180b01024020080003016a104804700d70003cea0c05809260d70003c180b01027100d7
  | 7, 2, 3 => 0x3c180b01644020d70003c180b21884120d70003c180b01590020d70003c180b010ac120d70003c186d058ac120d707814180b010041a0080003c2ac70595c020d70003c180b01026c40d70003c0e0204807200d7000301602048071f8e70602c860204804002380003c2a4303808020d70014ddc0f0602c040d70003c180b10824680d70003c180b01634020d70003c198c05808120d7
  | 7, 2, 4 => 0x3c180b01027260d70003e480c05808120d700030179228824020d70003cec1506008a00d70003c180b038ac120d707830165155824020d80003cea0c058dc040d70003c182840808020d70003c185d05805380d7000001e0c08824a00d60003c1828012ac020d700000360b01024020060003c18e301024a00d70003c180b010056c0d71483c540701024020d80003d640c05808120d7
  | 7, 2, 5 => 0x3c180b01027320d700030165104804003270003c540255824020d70003c199805808120d70003c361401024020d7001341e0c0580812ed70003c180bcb824020d700000180b030240200600658180b048072a0d7000301602008e01a6070003c360b03024020d7000001e150602c220d60790c0e02048041a2380003c2a0c05b8c040d707928180b01024020d80003c199405808020d7
  | 7, 2, 6 => 0x3c185d3682c040d70003c186d05825380d700030179b01024020d70003c180204807340d70003c180b10824a00d7
  | 8, 0, 0 => 0x30160204804a03806c0001e0b5c0089609008360000f0602c040900e741b00007830165e01024020d8006701e0c1402c040106c000000f0602c041104835c0000078308a02049401ae00078a816022b824020d8000001e0c05808120123b8001e0c05809e809008360000f63030240b010241b0008f030160204804700d80003c18280580a4e0106c0001e0c1402c0401280360000f0602c040900e3c1b00007830040900a70a00d8
  | 8, 0, 1 => 0x1e0c2e82c040106b8001e0c091141602048360000f0602c12014e0346500007830168e0115c020d800478180b21808120106c0001e0c058081201cf036000000003c180b108241ac000003c180b01160020d7003641e750602c040906c0001e0c2282c041104836000ec0602c0451048041b00007830500b01144020d80003c2a0c05808029c06c0001ec40602de809008360000f0580812011b5501b0001483c2a0c05808020d8
  | 8, 0, 2 => 0x3c17a101024023606c0001e75278301602048360000f0602df002048041b00007830160204807400d807830160701024020d194800000f0a830040128035c000f0580812011b0346500007830240204804a00d80003c180b0167c120106c0009a0f0602c040900a720000f0602c040900e041b0000602c045104804700d800134520f0602c040900c000000f0a8308a0b01035c000faf830500b010041b000003b81e0c05808120d7
  | 8, 0, 3 => 0x14c9a0f0602c040106c0001e1506048160200836000000783016020083484e00d203c180b01024020d8004701e0c05808120106c000004d07830040900941c000f0602f4602048041b000078301602048072a0d8006581e0c05824029c06c0001e0c200081201068fe0000f0602c040900e881b000001341e0c2282c04097000001e0c0580812f106b8001e0c6002c0409008360015f0602c0409008e01b000079d4180b010241a328
  | 8, 0, 4 => 0x3c184303808120106c000004d07854180b01005c0000078325202048041ae002683c181205808120180003c180b01024020dd440034e4d0783016020480600161078301602048041b00007a041602048046c0d80003ebe0b0115c120106c0001e0c200081201280360000fd30301602048041b0002683f4a0c0580812018000001e0c8c808120106b8001e0c058081201000fe0000f06114800b010241b0005f03c180b04805380d8
  | 8, 0, 5 => 0x3c19aa2282c040906c0009a0f0602c12014e0360000c0580812011c034650000602c0451048041a008001341e0c0580a360900c0001e1506100160200836000ec078301651048041b00000030160204bb4700d7001341e0cd482c040900c0001e0c1402c0401478360000f3a830169e010241b00007830161401024020d8000017c1205808120106b8001e0c6382cae09008360000f0602dc6020e0241b0008f03c880b01024020d8
  | 8, 0, 6 => 0x1341e750602c040906c0035e0f0602c0409008360000f3a830160204c941b000771341e0c05808120d80003c19ae05808120106c0001e0c2202c0409008360000f0602c0406048041b0002683c1602048046c0d80003c18c705870120106c0001e0c058081201d68360000f0602c040900eb01b00007df0180b01024020d80003d142a0602c040906c000000f0632c160204835c00000783016c8010241ae0007833560b01024020d8
  | 8, 0, 7 => 0x1e0c4b8a0160206b8001e0c0102402501b036001b2078301602048041b0002683c180b01024022380003c180b01290020d1fc0001e0cd882c0409008360000c05ae00433048041b000078301602d8024020d8003b01e0c01024025006c0001e0c05e480409008360000f061141602048d81b00000030165e01024020d70003c18281d02c040106c0001e0c058089609008360000f0602c040900dc41b0007603c184505808120d8
  | 8, 0, 8 => 0xa41e0b01024023606c000000f0602c040960835c004d07830500b010041b000078308a0b21808120d80003c540c03808120106c000000f0602c040147835c000007830168e010041ae001483c180b04805380d8000001e0c1401c040106b801d80f0a830160200836001b4078301602048041b000d983c180b01024020d80003c184301024020d1fc0001e0b010240236840360000007830da0b010241ae000783086020e024020d8
  | 8, 0, 9 => 0x3c18c72282c040906c00000532683c180b01005c002d078301602048041b0000003c180900a70a00d70003d880c01024025006c0036c0f0602c0409008360004d0602c0409008e01b000079d4180b01025380d8000001e0c2282c129c06b8009aec0783016020480600029079d4180b010241b0000783017b501024020d80003d880c2282c040906c0001e150602d9e02008360520f0602c0e02048041b20007830860204804a00d8
  | 8, 0, 10 => 0x3c180b04805380ddbc0001e0c2282c0409068020000f0602c040900ae41b00007d0c180b04805380d80003c180b01024039006c0023c0f0602c0409009f20000f0601c0409009401b00007854180b21808020d80003c180b2895c120106c000000f0102402501b035c00000783016f4048041ae00078318e0204804a00d80003d740c05808120106c0001e0c2282c0e02048360000f0602c0433048041b0000003c8a0b010246c0d7
  | 8, 0, 11 => 0x3c180b04805398a06c0001e150602c0e020083600000078541602008d81ae00078142a0c05808020d80003c184505808ae0906c0a41e2a0602c04090083640000078a80e02048041ae0007831f20b01024020d8000001e0c14008380106b800000f06114161104835c0000760301651048041ae00078300409009401a008000001e150602c029c06b8001e0c0902c12014e0360000f0ab10180b010041b0000782c0409008da7a0d8
  | 8, 0, 12 => 0x3c540c01024025006c0001e0c0580b7209008360000f0611416020e0241b0002683c180b03808120180003d140c2282c040906c0001e0c058095609008360000f0a83016020083401000078a8184505808120d8001341e0c05ae0040900c0001e0c0102403b8280360000f0602c040900836dd00007830045704804a00d8000009a0f0602c12014e38032c0f0602c0409008360000007854ea0c058081ae000003d140c05808120d7
  | 8, 0, 13 => 0x6e81e0c05808120106c0009a0f150301602048060000f0a83016020e0041b0000003c360b01024020d707830240b01070120106c8001e0c2282c0409280360004d0783016022b82403000078a82a0c05808020d8004709a0f0602c040900c000000faf82cae0900835c000f0636c1602048041b00007830160204805ee0d8001341e0c0580812010040001e150602c0457008360000f060083809009401b00f0602c8602048041a239
  | 8, 0, 14 => 0x3ebe150602c040106c0001e0c059441201068ca0000f0602c0409008377900007d4c180b01024020d80003ebe0c01024025006c0009b1e078301602048060000f0602c040960a701b0000003c180b03024020d70003c2a0c05808025006c0001e0c05824029c1b0360000faf8308a0b010241b0007603c180b04805380d8000009a0c0580812011c38001e0c05808120106e3a000290602c04090083401000dd9341e0c0580812018
  | 8, 0, 15 => 0xa41e1b05808120106c0001e2a0602c12014e0360000f0602c051b048041b000079dc2a0c05808020d80003c180b2b824029c06c0001e0c0580ae0090083601e0c0581c040900834012000003c180b010262e0d70003c180b04805380d0040001e0c2e82c0e02008360000f028a8180b010041b000078301602048041bbe80003c180b0102402b406c0001e0c0581c12014e0360000f0631c160900a701b000078301602048077a0d8
  | 8, 1, 0 => 0x1e0c05825829c06b8001e0c3682c0e02048360000007814180b010041ae000003c180b01150020d7000a41e0c05818120106c03c540c0580812010680241e0c05808ae090083401200000a4180b0102402007
  | 9, 0, 0 => 0x2683c180b01024020d807830160228824020d807830160204804a00d800030160204804700d7078a8180b01024020d80003c182805808020d70783016022b824020d8078301602048041a0080003cea0c05808120d707830160701024020d80003c1602048046c0d7078318e0b01024020d80783016b801024020d80003c180b04805380d707b10180b01024020d807830164301024020d8
  | 9, 0, 1 => 0x7830160204805380d81483c180b01024020d8
  | 10, 0, 0 => 0x3c180b01024020d7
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
  | 0, 0 => 0x1fe0000000ff00000007ff8000ff0ff0e007f87f87000007fffffffefffffffff7fe003ffffffff7ffffffffbff001fe0000000ff00000000078000ff0ff0e007f87f873fc3c666656655b3332b32ad99ffc00000000000000000000
  | 0, 1 => 0xffe000000000fffffffff807ffff00000027f80000013fffffffffffffc00000000000003ffffc0001ffffe0000ff001fe001ffe0ff000fff07f800000000000007f8660500000787867866fc3c33c337e1ffc03fc3302800000000000
  | 0, 2 => 0x1fffffe19bffffff0cdf800000ff0cc0a007f86605000007fffff866ffffffc337fe003fc003ffc1fe001ffe000001ffffe0000fff0cfffd800000000000007ffff800000000006607f85003303fc29fffffffffc000000000000000
  | 0, 3 => 0x1ffffffb00ffffffd8000000ff0ff0a007f87f853fc007fffe7ffffffff3fffffe00000003fc0000001fe00ff001ffffe0000fffff00000000000ff0cc0a007f86605330007ffffffe7ffffffff3ffe000033000000019800000ff
  | 0, 4 => 0xf0000000000fffffffff8000000fc0ff0e007e07f873fc007fffffff83fffffffc1ffffc000000001ffffe000000001ffffe00000000000000000000ff0ff0e007f87f873fc00007f86605003fc33029fe003ffffffff7ffffffffbff
  | 0, 5 => 0x1e1ff9ff9ff0ffcffcfff800ff00000007f8007ff83fc007fffffffffffffffffffe003ffffffff7ffffffffb0000001981981400cc0cc0a7f800ffffffff07fffffff83ffffffffffffffffffffffe00003ffc33fff7ffe19fffbff
  | 0, 6 => 0x1e1ff9f99ff0ffcfccffffff00000ffff800007fffc0000007f87e07003fc3f039ffffffc03ccfd7fe01e67eb00ffe00000000000ff0ff0e0078000ff0ff0e000000000003c0000007f80000003fc01fe003ffffffff7e1e19e19bf0
  | 0, 7 => 0x1fe001ffe00000000000000000cc0cc0a006607f853fc00006607f85003fc3fc29fe00000003fc0001981fe14fff0fffffe0009fffff0004ff8000000000007ff867ffec03fffff867ffec00000000000003ffffffffe000000000ff
  | 0, 8 => 0xffe01fe1fe1c000000000007ffff03f00f1ff81f8078c003c7fe657ffdbff32bffedfe003fc0000001ffffe0000ff000000000000ff000fff000000ffffff0cd800000000000000066000003ffffc0001fffffffffffffffe001ffe0ff
  | 0, 9 => 0xf0000000000fffffccab007fffffffccab000000000000000000000003ffffffffffe000000000001ffffffffb00001ffffe000000ff000007f800ffffffff07fffffff8003c0007f87f87003fc0000000003ffffffffe00001ffffff
  | 0, 10 => 0x1fe0000000ff000007f80000000ff007f8007ff80003c0000000003f3f3bf3be00003fffffffffe1e19e19bff001e1e19e19bfffffffffff80000ff000007ffff80003ffc0000000000003fc3fc3801ffc03ffc003e01ffe001f00
  | 0, 11 => 0x1fe1981400ff0ff0e7ffff0000000007f8007ff8000007ff867866fffc33c337fe00003f03f03801f81f81cfff0000001fe1c00000ff0e7f8000000000007fffff866c03c07fff8007f3fffc003f800003fffffc337e1e19e19bf0
  | 0, 12 => 0x1e1e19f99bf0f0cfccdff80000000cc000000066003fc007ffe77fe7ffff3bff3ffe003c3ff3f33fe1e19e19bf000001fe0000000ff0ff0a7f800ff000fff07f80066503fc00007ff8007ffc003ffc000003ffc33fff600000000000
  | 0, 13 => 0x1fffffffffff00f00f1ff800f0ffcfccf8000000000003c7fe656655bff32b32adffffc000000001fffff995600001ffffe0000ff00000007f80000ff0cc0a0066066053fc007ffff80003ffffc0001ffffffccfc03d7fe67e01eb00
  | 0, 14 => 0xf01fffffff9ffffffffcfff878ffffffcefffffffe77ffc3c7ffffe655bfffff32adfe003c3c33c337e1ff9f99ff0001fffffe19bffffffffdff800ffffff0cdffffff866c03fffffff80003ffffc0001fe003ffffffff7ffffe0000ff
  | 0, 15 => 0xf01ffff9ffffffffcffffff800f0f0cffcdf87867fe6ffc3c666656655bff32bffed99ffffc003ffc000000000000ffe1e00606600f00303300007f00ff0ff0e7f8078078fffff800000000003fc3302800003ffc33f3b7ffe19f9dbff
  | 1, 0 => 0xffe01ffe001fff000fff07ff80ff00f00f1807f87f8700000787867866fffc33fff7e000003303fc28019800000ff001e1f99f99ff0ffcffcfff80000ff0ff0e006607f853ffffff8007fffffc003fffffe00000003fff600001fffb00
  | 1, 1 => 0xffe001e60004000f3000200000f0ffcf0cdf87fe7866fffc0007f80007003fc00039fe003ffffc0001fe0000000000f1fffff995600000000000078ffffffffb7fffffffdbffffff8000000000000000000003fffc3ffe9fffe1fff4ff
  | 1, 2 => 0xf1fff9dfffffffceffffff878ffffffffffffffffffffc3c7fe657ffd800000000000003c3f33ff3fe1f99f99ffcffe000001e64000000f3200000ffffffffffffffffffc0000787fe7fe7fc3f33f33ffe1fc0003ffc060001ffe03ff
  | 1, 3 => 0x1e1f99ff9ff0fccffcfff800ff000cca07f80066503fc000000000003c3f33ff3e001fffc03c03c7fe01e01e300001fffffe19bff000fff0007ff00ff0cc0a7ffffffffffc00006607f85003303fc2999ffc00003fc0000000000000
  | 1, 4 => 0x1e1f99f99ff0fccfccfff800ff00000007f80000003fc3c007ff8005803ffc002c00003ffc33fff7e1e19e19bf0ffe01fe00000000000000007ffff33f33f5ff99f99fac03c0007f80000003fc3fc39fe003fc003ffc1ffffe000000
  | 1, 5 => 0x1fffffe000ffffff00007fff00f00f1ff8078078ffc3c7fe657ffdbff32bffed99fffffffffffe01ffe001fff0000000000000000000007ffff00fff000f807ff8007ffc3fff8078078fffffffffffe00003fc3fc3801fe1fe1cff
  | 1, 6 => 0xf0e000000009000000004807ff000000002000000001003ffff807807affc03c03d601ffc03ffffffe01fffffff00ffffe000001fff000000fff878fffffccab7ffffe655803ff8000000000000000001fe00003f03302801f819814ff
  | 1, 7 => 0x1ffff9fffbffffcfffdffffffffff00007ffffffffffc007fffffffeffffffc337fe00003303302801fe1fe1cff001fe001ffe000000ff007fffffffff000ffffff8007ffc00007ff8000003ffc000001fffffffffffe01fe1fe1cff
  | 1, 8 => 0xf01fffe1fffcffff0fffe7f878ccccaccab7ffffe655b303fff807ffffffc03c03c601ffffffffffffffffe0000ff0f1ff99599f6ffccaccfb66078ccfcaffaf667e57fd7bfc3fffe67e67dfff33f33ef981fffc03fffc7fe01fffe3ff
  | 1, 9 => 0x1fe001e180ff000f0c07f800f0f0cfffdf87867ffefc03c666656655bffffff3bf99ffc000000001fffffffff000f0000000000ffccafffb0000000000fffffffffffffffc3c666657fd5bff32bffedfe1e333feb32ad99ff59956ff
  | 1, 10 => 0xf0000000000ccccaccab00000f0ffcf0cd80000000000000787867866ffffffffffe01e3ff32bffed999959956fff0001fe1fe0000ff0ff0e7f800f0ffcf0cdf87867866fc03c7fe67e67df3332b32ad98003fffc00001fffe00000ff
  | 1, 11 => 0xffe00001fe00fffffffffff878ccffaccab7ffffe655bfc00000000000003303fc28001e3fffff32ad999959956ccffffe001ffe0ff000fff07f800ffffff0cdf87867866ffffffffffe655bffffffffffe003c3c33c337e1e19e19bff
  | 1, 12 => 0xffe000000000ffccafffb00078ffffffffb7ffff80003fc007fffffffffffc33fff7ffe0003fc3fff801fe1fffcff0f199995ff56ccccaffab7f8780000000007fffffe77c00000000000003fffffffc000003ffc33ff37ffe19ff9bff
  | 1, 13 => 0xf1ffffffff600000000000078ccccaccab7ffffffffffc3c7fffffffff3332b32adffffc03fc3fc39fffffffffff0f1ffffffff6ccccaccab6607ffffffccfbfffffe67dffc3c7e7ff7e77ff3ffbf3bffe1e3fffff32adffffffff6ff
  | 1, 14 => 0xf0001fe0001c00ff0000e000000000000000000000000003fffe67e67dc00000000001e0003fc3fc3801fe00000ff0f000001fff600000fffb00078ccffaffab667fd7fd5bfc3c7fe657ffdb3332b32ad98000000000001ffffe0000ff
  | 1, 15 => 0xfffe01e01e3ff00f00f18078000ff0ff0e000007f803fc3c667fd6655b3332b32ad981e33332bffed99995fff6ccfffffffe01fffffff00ff80078ccffaccab000000000003c00000000003fffc3fff801ffc03ffffc3e01ffffe1fff
  | 2, 0 => 0xf0000001fe0000ff0ff0e7fffffffffff0e000000000003c0007f87f87003fc3fc39ffffffffffffffffffe0000000f1f9f9df9dfffffffceffe000f0f0cf0cdffffff866fc0007ff867866ffffffc337ffffc03ffc003e01fffffff00
  | 2, 1 => 0xffe01fe1fe1cfffffffff80000f0ffcf0cdffffff866ffc007ff867ffefffc300001fe1e3fffff32adff9959956ff000000000000fffffffffff800fffff000ffffff80003ffff8000000003fffffc33601e0000003fc3800001fe1c00
  | 2, 2 => 0xf0e0066a000900335000480078ccccaccab7fffffffff303c7fe67e655bff33f32ad99ffc3c3cc00c81e1e60064000f1ff995f9d6ffccafceb7f878fffffffffffe657ffdbffc0007f87f873ffffffc39ffffc000000001fffffffe000
  | 2, 3 => 0xffe00001ffe000000ffff807ffff000fff07ffffffffffc3c7ffffffffffffffffffffe0003fc3fc39fffffffffff00000000000000ff0ff0e7f878ffccafffb7ffffffffffc00000007f803fc003ffc1fe1e33332b32ad99ff5ff5eff
  | 2, 4 => 0x1e01fe1800f00ff0c7f800fffff00007fffffffefffc38000019aa400000cd52001e0000000001fffffffff000fffe01e01e3ff00f000000000fffff00007fff800003ffc38001880000000c4000001fffffffffffffe0000000ff
  | 2, 5 => 0x1ffe19fffbf0f0cf0cdfff8000ff0ff0e007f878063fc3c7f80066503fffff32adffe0003fc3fc3800001fe0000001ffe19fffbfffffffffff800ffffffffd800000000000007f8007ff83fc0000001fe003c3c33c337e1e19e19bff
  | 2, 6 => 0xf1fff9df9dffffcefcefff878ccfffccab667ffe655b303fffe67fffdfff33fffeffe003ffffc0001ffffe0000ff00000000000000fff000f800000000000007ffffffffc03ffff8007ff93fc003ffc9fffffffffffffe01981fe14ff
  | 2, 7 => 0xf0ffe001ffe9ff000fff4ff800000000000787867866c0000000007ff8000003ffc0001e3ff32bfeadff995ff56ffffe001e61e64000f30f3200780fffffff0e7ffff80003fc3c666656655b3332b32adfffe3ffffffebdfffffff5eff
  | 2, 8 => 0x1fe001e180ff000fff07fffffffff00ff807ff8007c00007ffffffffc000000001fe003fc03fffc1fe01fffe0ff0ffffffe01e3fffff00f1ff800f0f0cf0cdf87867ffffc3c38019a80024cccd4cd5266003c3c33c337e1ff9ff9fff
  | 2, 9 => 0x1ffffe01e0fffff00f07fffffffffffff8000007993fc3c666656655b33fff32bf981e3ffffffffff9f9df9dffff0ffffffffff003350004ff800f0f0cf0cdf87867866fc0007ffff8078fffffc0001ffe0000000000001fe1fe1cff
  | 2, 10 => 0x1981fe1400cc0cc0a6678700ff5ff0e807faff877ffff800007ffffffffffffe01ffc00000000000001ffff00f01ffffffffcffffffffe7f80000ff0ff0e0066066053fc007fffffffffffffc0001fe003ffffc0000000000000ff
  | 2, 11 => 0xf01ffffffe1cfffffff0e7ff870033533548019a99aa40000787fe7fe6fc3ff3ff37fe003fc003ffc000001fe0000ffe01fe00000fffffffffff80000fff000d807ff8006c00007ffff80003ffffc0001ffe0003fc3fc3801981fe14ff
  | 2, 12 => 0xf1999959956fffceffffe6000fffffffff800000000003c0007f80000003fc00001fe003ffc3fc337ffe1fe19bf0001ffffffffffffffffffff87fffccfccfbe66656655b33fffffff80003ffffffffe001ff3332b33ef9999599f7cc
  | 2, 13 => 0x1ffffe0000fffff00007f800ffffffff00000000000003c7e7e77e77fffffffffffe1e0000000000000000000000f1999959956ccccaccab667ff000000f320000000000003fffffffffffff33f33effe1e003fc33029fffff9956ff
  | 2, 14 => 0xffe00001fe1c00000ffff807ff0f0f30f3200000079903c3f800000078c0000003c601ffffffffffffffe19fffbfff0001fe1fe1c00ff0ff0e7f800ffffff0cdf87fe7866ffc000000000000000000001fffffffffffffe01fe1fe1c00
  | 2, 15 => 0xfffff995fff6fffffffffff878ffccaccab666656655b3000787867866fffffffff7e0003ffffc0001fffffffe0ff000000000000fff0cf0cd8007f0000000007fe67e67dc0000007f80000003fc00001ffe0003ffffc3e01fe1fe1cff
  | 3, 0 => 0x1e01fe18fff0cfffdffffffffffffff80000000000000000007ff8000003ffc1fe00003ffc000001ffe0000ff001ffffe0000fffff00007ff87000003354800000000000007f8078078c00000000000003fffc332a9fffe19954ff
  | 3, 1 => 0xffffffffffff0000000007f800fffffffff800000000000007ff87f87efc3c33c337e01e3fffebffedffff5fff6ff001ffffffe14fffffff0a7f800ff00f00007f80780000003c7f8078050bfc03c028401e0000000cc1000000660800
  | 3, 2 => 0xf0001fe1fe1c00ff0ff0e7ffffff00f00f1fffffffffc003f8000000003fc03c03c600003c3c33c337ffe19e19bf0f0e6666a00a9333350054807ff00ff0ff0e007f87f873fc00787fe7fe7fc3c33c337ffffc00000003e00000001f00
  | 3, 3 => 0xff0000000000000000000000007fffc03ff800000000003ffc003e01fffffc33fff7fffffffffffffe000000000ff0000000007ff00fff000f807ff8007c003c666656655b3332b32adfe1e0000000001ff995995600
  | 3, 4 => 0x1ffffe0000fffffffffff800fffffff007ffffff803fc000000000003ffffffffe01ffffc0000001fffffffffff000000000000ff000fff07f87f0000f0001800078000c03ff807f87fffc03fc3fffffffffffffffffe00001ffff00
  | 3, 5 => 0xffffffe1fffcffffffffffff80ffff0fffe7f8007ff83fc007f80000783fc00003c001ffffc03ffffffe01fffff00f0001fe1fe1cffff0fffe7fff8ffffaffff7fffd7fffbfc000000000003ffffc0001fe003fc000000000000000000
  | 3, 6 => 0xfffe01e01e3000000000007ff00fff000ffffffffffffc007f8007f803fc003fc01ffffffffffffffffffffffffffffffffffffffffffffffff800ff000fff07fffffffffffc07fff87f873fffc3fc39fe00003fc3fc0001fe1fe00ff
  | 3, 7 => 0x7800000000000000000000003ffffffffffffc03c03c7fe00000000000000000000000ffe000000000ffffffffffffffffffffff07ffffffffffffffffffffffc03fc00001fffffffffffffe01ffe001f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1feaa0aa00ff55055007ff9055ff0ff0e2aff87f873ffb7ffffffffefffffffff7ffdbfffffffff7ffffffffbff001feaa0aa00ff55055007ff9055ff0ff0e2aff87f873fc7c666656655b3332b32ad99ffeaaabeabff5555f55ff00
  | 0, 1 => 0xfff5555f55fffffffffffaa890ff55055027faa82a813fffffffffffffeaaabeabff55113ffffd5401ffffeaa00ff445feaa1ffe0ff550fff07fc9000aa0880a2aff86e8515484f87867866fc3c33c337e1ffffffffffff5555f55ffaa
  | 0, 2 => 0xa9bfffffeb9bffffff5cdffc9055ff0dd0a2aff86e853fea6ffffffae6ffffffd737fe88bfd543ffc1feaa1ffe0ffedfffffffffbffffffffdffc44aaaaf00007ffffaa80155482aee87f85157743fc29ffffffffffffff5555f55ffaa
  | 0, 3 => 0xede0155f55fb00aafaafd8069055ff0ff0a2aff87f853ffddffffe7ffffffff3fffffe80155543fc00aaaa1fe00ff889ffffeaa00fffff55007fc9055ff0dd0a2aff86e853ffeefffffffe7ffffffff3ffe001577415400abba0aa00ff
  | 0, 4 => 0xfff5555f55fffffffffffaab9055fd0ff0e2afe87f873ff337fffffff83fffffffc1ffffeaaabeabfffffffffff55889ffffeaa00aaaaf00005579055ff0ff0e2aff87f873fe482aff86e85157fc37429ffdbfffffffff7ffffffffbff
  | 0, 5 => 0xf33ebff9ff9ff5ffcffcfffa22ff550fff07faa87ff83fc002aaa82a801555415401ffdbfffffffff7ffffffffbff120abba1ba1455dd0dd0a7fe66ffffffff07fffffff83ffffffffffffffffffffffffecafffd73fff7ffeb9fffbff
  | 0, 6 => 0xb33ebff9fb9ff5ffcfdcfffbbb00000aaff80000557fc02c82aff87e87157fc3f439fedbea803c8bd75401e45eb00fff5555f55fffffffffffaaf9055ff0ff0e0055055072abc82aff87f87157fc3fc39ffdbfffffffff7f5f5ff5fbfa
  | 0, 7 => 0x445feaa1ffe0aa000aaf05529055dd0ff0a2aee87f853ff482aff87f85157fc3fc29fea4157743fc28abba1fe14ffa8bffffeaa09fffff5504ffb2baaa0caafdfffae7ffed57fffffffffffeaaabeabff54001555415400000000000aa
  | 0, 8 => 0xffffffffffffaaaafaaffd546faa02f00f1d50178078c017d7feed7ffdbff76bffedff113ffffd5401ffffeaa00ff4455400155e0ff550fff02ad4dffffff5cdd5557d066eaa227ffffaa803ffffd5401fffffffffffffffffffffffff
  | 0, 9 => 0x9f95555f1156fffffddab2affffffffffffd5557d57fea8000000000001555415400abdbeaaabeabf7ffffffffb55889ffffeaa00fffff55007fe66ffffffff07fffffff83ffc82aff87f87157fc3fc39fe001555415400000000000aa
  | 0, 10 => 0x800abfe0aa0055ff055007fa22ff550fff07faa87ff83fcfcd45475477ff3f3bf3bea8427d7d73d737e1e19e19bfa213e1e19e19bf5f5cf5cdfac44fffff55007ffffaa803ffc8005505507157fc3fc38ab77402abc003e0155e001f00
  | 0, 11 => 0x920abfe1ba1455ff0dd0a7ffffaaaafaafffffffffffd5484fffae7ae6fffd73d737fe64157f43f438abfa1fa1cff720aaaa1fe1c55550ff0e7fd4daaaafa0cdffffffae6d56d955550007f2aaa8003f801537fffffd737f5f5fe19bfa
  | 0, 12 => 0x213ebeb9fb9bf5f5cfdcdff80055550dd002aaa86e803fdecfffef7fe7ffff7bff3fff667d7ff3f73fe1f59f19ffad20abfe1fe1455ff0ff0a7fa22ff550fff07faa87ff83fd115500055783fd543ffc0aacafffd73fff75541955fbaa
  | 0, 13 => 0xaaaa0aa0000000000055599f5ffcfdcfd05565467ea87c7feed6ed5bff76b76adffffeaaabeabfffffffffff55889ffffeaa00fffff55007fc9055ff0dd0a2aff86e853ffb7ffffffffefffffffff7ff5bea88bc03d75445e01eb00
  | 0, 14 => 0xfbbfffffff9ffffffffcfffdfdffffffdefffffffef7ffe7e7ffffeed5bfffff76adff667c3eb3e33febff9fb9ff5edfffffffffbffffffffdffd4dffffff5cdffffffae6ffffffffffffffffffffffffffdbfffffffff7ffffffffbff
  | 0, 15 => 0xf77ffff9ffffffffcffffffb09f5f5cffcdfafae7fe6ffd7d77665777dbff76bffedbbffffffffffff5555f55ffaa4cc1400604600a00302300006fff55f55f1d50078078eabffd5557d57ffffffffffeaa4a7ffd73f7b7ffeb9fbdbff
  | 1, 0 => 0xbba0155e001f55fff550faaf9000aa0aa0e2aff87f8715595fd7867d7efffd73fff7eaa4157743fc28abba1fe14ff333e9f99f99ff5fdcfdcffea9055dd0ff0a2aee87f853fdddffaa87fffffd543fffffecac00002abf60000155fb00
  | 1, 1 => 0x9a8001460004000a3000200509f5ffcf5cdfaffe7ae6ffec82aff82a87157fc15439ff113ffffd5401ffffeaa00ff9f9fffffbb56aaaaf88ab556feffffffffb7fffffffdbfffffffffffffeaaabeabff55acbfffc3ffe9fffe1fff4ff
  | 1, 2 => 0x7f7fffbdfffffffdefffffffffffffffffffffffffffffd7d7feed7ffdaaa22aabed54e67d7f73ff3fe9f99fd9ffe564000001464000000a32000005555055002aaa82a803fcccfafee7ee7fd3f33f33ffc9355557ffc06aaabffe03ff
  | 1, 3 => 0x733ebfb9ff9ff5fdcffcfff820ff550dda07faa86ed03fdccd05465567fd7f73ff3eaa1bea803c03c75401e01e300edfffffffffbffffffffdfffffffffffffffffffffffffd482aee87f85157743fc29ffffffffffffff5555f55ffaa
  | 1, 4 => 0x333ebfb9fb9ff5fdcfdcfffa22ff550fff07faa87ff83fe6e005578005802abc002c00cafffd73fff7f5e19f5fbfaffffffffffffaaaafaaffd576faa22f22f5d5117917ac03c82aff87f87157fc3fc39ff99bfffffffc1fffffffe0ff
  | 1, 5 => 0xccc0155f55e000aafaaf00006faa00f00f1d50078078c017d7feed7ffdbff76bffedff77557ffd543e0155e001faa000aaaa0aa005555055007fddd00aaf000f805578007c0037d50078078ffd57d57c6aa241577437428abba1ba14ff
  | 1, 6 => 0x20200000000900000000480090000000002000000001000b7d5007807aea803c03d601ffc02abeabfe0155f55ff00333feaa0aa1fff550550fffcfcfffffddab7ffffeed5bffffd5557d57feaaabeabfe0024157f437428abfa1ba14ff
  | 1, 7 => 0xe57ffff9fffbffffcfffdffffffffffffffffffffffffffb7ffffffffefffffffff7fe241133033028abba1ba14dd445feaa1ffe0ff550fff07fdddfffff550ffffffaa87ffe22005578000002abc000001fffffffffffffffffffffff
  | 1, 8 => 0xf65fffe1fffcffff0fffe7fcfceeeefccab7ffffeed5b7437d50078078ea803c03c601fffffffffffffffffffffff1f5dd99599f6eeccaccfb663f8ddfdaffaf6efed7fd7bfc7ff7667e67dfbb33f33ef989bffd57fffc7feabfffe3ff
  | 1, 9 => 0x1feaa1eb80ff550f5c07fb2bf0f0cfafdf87867d7efc2fef7777f677fffffff7bfbbffeaaabeabfffffffffff555f55511555f6ffddafffb2a8000000000002aaa82a801557d7feed7ffdbff76bffedff3e377feb76adbbff5bb56ff
  | 1, 10 => 0x9f95555f1156eeeefccab22509f5ffcf5cdd05565066ea884f87867866fd7d73d737ea3e37776b76ad999959956eef20abfe1fe1c55ff0ff0e7fd09f5ffcf5cdf87d67866fe87c666656655b3332b32ad99003fffc15401fffe0aa00ff
  | 1, 11 => 0xfffffffffffffffffffffffcfcfffffddab7ffffeed5bfd48004405505157743fc28ab3f3fffff76adddddf9956eefffffffffffffffffffffff909f5f5cf5cdf87867866febffffffffffffffffffffffe427c3c33c337e1e19e19bf0
  | 1, 12 => 0xfff5555f55fffffffffffaaefeffffffffb7fffffffdbfd95fffae7ffefffd73fff7ffec957fc3fff8abfe1fffcff5f1bbbb5ff56ddddaffab7fdfdaaaafa8efffffffef7d573355557d5783fffffffc0aac27ffd73ff37ffeb9ff9bff
  | 1, 13 => 0xdfdffffffff6aaaafaafb550f8ccccaccab6eeed6ed5b747c6eeed6ed5b3332b32adddfffffffffffffffffffffffdfdffffffff6eeeefeefb774fffffffddfbfffffeefdffefcfefff7ef7ff7ffbf7bfffbfbfffffffedffffffff6ff
  | 1, 14 => 0xb2001540001c00aa0000e0054daaaafa0cdd5557d066c007ff7667e67deaa23e23ef11e4157fc3fc38abfe1fe1cff5740000155f600000aafb006f8ddffaffab6effd7fd5bfd7d7feed7ffdbbb32bbbeddd113ffffd5401ffffeaa00ff
  | 1, 15 => 0xdf5401e01e3aa00f00f18079055ff0ff0e2aff87f873fe7c6effd6ed5b33bab32addcbeb3332bbbed99995ddf6ccbff5555e01ffaaaaf00ff804f8ddffaddab445554455aabd955550557f3fffc3fff8abf7557ffffc3eabffffe1fff
  | 2, 0 => 0xf20abfe1fe1c55ff0ff0e7fffffffffffffd5557d57feabc82aff87f87157fc3fc39fffffffffffffffffffffffffbfbfdfdff9dfffffffdeffed4dfafaff0cdffffffae6fd6a6ffffffae6ffffffd737ff77402abc003e0155e001f00
  | 2, 1 => 0xfffffffffffffffffffffffd4dffffff5cdffffffae6ffd95fffae7ffefffd73fff7ff3f3fffff76adfffffbb56ff0000000000005555055002ac44fffff55007ffffaa803ffffd5557d57ffffffffffeaae4000002a83800001541c00
  | 2, 2 => 0xa0a0044a0009002250004800f8ccccaccab6eeed6ed5b747e77667e655bbb33f32ad993d82828c00c8141460064001f1ffbb5fbd6ffddafdeb7fafaffddafffb7feed7ffdbffea7ffffff873ffffffc39ffffeaaabeabfffffffffff55
  | 2, 3 => 0x7760000155ff00000aaff807ffffffffffffffffffffffc7c6eeed6ed5b7776b76adffe4157fc3fc38abfe1fe1cff0000000000005555055002aafaffddafffb7feed7ffdbfd117faa87ff83fd543ffc1fe3e33332b32adbbbb5bb56dd
  | 2, 4 => 0x600abea1fe1855f50ff0c7ff6fffffffffdffffffffeffd8180000112a4000008952003e22222a22adbbbb5bb56550df5401e01e3aa00f00f180444fffff55007ffffaa803fe02000108000000084000001fffffffffffffffffffffff
  | 2, 5 => 0x213ebeb9eb9bf0f0cf0cdfd79055ff0ff0e2aff87f873fe7e7ffffeed5bfffff76adffe4157fc3fc38abfe1fe1cff657ffeb9fffbfff5cfffdfff6fffffffffdd5557d57eea9117faa87ff83fd543ffc1fe427d7d73d737ebeb9eb9bff
  | 2, 6 => 0x3f3fffbdfbdffffdefdefffcfccceefccab66777e655b317fffeeffffdfff77fffefff99bfffffffc1fffffffe0ff00000000000000000000000109a0a0ca0cdfafae7ae6d55597faa87ff93fd543ffc9fffffffffffffffffffffffff
  | 2, 7 => 0x647feaa1ffe9ff550fff4ffd4daaaafa0cdfd7d7f866d4111000005578000002abc000be3ff76bfeadffbb5ff56ffdec001461464000a30a32007d4fffffff0e7ffffff873fc7c6eeed6ed5b7776b76adffff3ffffffebdfffffff5eff
  | 2, 8 => 0x445feaa1ffe0ff550fff07fddd00aaf000f805578007c00002aaa82a8000000000015499bfd57fffc1feabfffe0ff8dfffffeabe3fffff55f1ff909f0f0cf0cdf87867866fc282801128002444cd4441222427c3c33c337ebeb9eb9bf5
  | 2, 9 => 0x8cdffffeabe0fffff55f07fab2555505f320000005192a87c666656655b3332b32ad987e7f7f7bf7bff9f9df9dffea0aaaeeaaa09002250004d532bfaf0cfafdfd7867d7efc2227ffffaa803ffffd5401ffe4157fc3fc38abfe1fe1cff
  | 2, 10 => 0x520abba1fe1444cc0ee0a7779555ff5ff0eaaffaff877ffffd5557d57ffffffffffeaaeec00002abfe0000155ff00fedffffffffcffffffffe7f89055dd0dd0a2266066053ba227ffffaa803ffffd5401fe001555415400000000000aa
  | 2, 11 => 0xfa9ffffffe1cfffffff0e7ff0700225225480112912a40384faffe7fe6fd7ff3ff37fe88bfd543ffc1feaa1ffe0fffffffffffffffffffffffffd4d00aaf000d805578006c02227ffffaa803ffffd5401ffe4157fc3fc38abfe1fe1cff
  | 2, 12 => 0x7f7ddd9dddfffffdeffffee909f5f5cf5cdd05065066eabc82aff87f87157fc3fc39fe537ebc3fc337f5e1fe19bf0213ebeb9eb9bf5f5cf5cdff8ffeeccfccfbf7667e67df33ffffffffffffffffffffffe3ef3332b33ef9999599f7cc
  | 2, 13 => 0x889ffffeaa00fffff55007fe66ffffffff055557d5782a8fcfe7e77e77ff7f7bf7bffb3f2aaabe22ad5555f1156005f5dd995ddf6eeccaeefb662b2000000a320000005190007fffeefeefdfbb33f33efdd3f3fffff76adfffffbb56ff
  | 2, 14 => 0x7760000155ff00000aaff802b2050500f3200000051902815800000078c0000003c601ffffffffffffffffffffffffa9ffffffe1cfffffff0e7fd4dffffff5cdffffffae6ffc00000000000000000000001fffffffffffffffffffffff
  | 2, 15 => 0xfffffffffffffffffffffff8f8ffddaddab776656655bbbb7fd7d7fd7efffffffff7eb99bfffffffc1fffffffe0ff21355419419bfff5cf5cdaa8ffaa88f88fbf7667e67dd12227ffffaa803ffffd5401ffe4157fc3fc38abfe1fe1cff
  | 3, 0 => 0x657ffeb9fffbfff5cfffdffffffffffffffd5557d57fea9112aaa87ff8155543ffc1ff11157ffd5400abffeaa00ff889ffffeaa00fffff55007fb0300000225480000112a400000000000000000000000012c3fffc376a9fffe1bb54ff
  | 3, 1 => 0xffffffffffffaaaafaaffd50005555055000000000002a884f87867866fc3c33c337e1bebfffebffedffff5fff6ffda9ffffffe14fffffff0a7f844aa00f000055007800000036550078050aa803c028400c0000000881000000440800
  | 3, 2 => 0xf20abfe1fe1c55ff0ff0e7ffffaaaafaafffffffffffd5437d50078078ea803c03c600427ebc33c337ffeb9eb9bf5a0e4444a00a9222250054807ffffffffffffffffffffffc84fafae7ae6fc3c33c337f466400000003e00000001f00
  | 3, 3 => 0x80001540000055ff055002a800000000000000000000002ee805578007c02abc003e01ffffffffffffffffffffffffff5555f55fffffffffffaaddd00aaf000f805578007c007c666656655b3332b32ad983e2aa22a22adffbb5bb5655
  | 3, 4 => 0x889ffffeaa00fffff55007fe44fffffff007ffffff803fc000000000001555415400abfffffffffffffffffffffff0000000000005555055002a84d0000f0001800078000c03ddaaff87fffd57fc3ffffffffffffffffff5555f55ffaa
  | 3, 5 => 0xffffffffffffffffffffffffb2ffff0fffe7fff87fff3fc115500000782a800003c000ffea803eabff5401f55ff00f65fffe1fffcffff0fffe7fffaffffaffff7fffd7fffbfc000000000001555415400aa003fd5415401540000000aa
  | 3, 6 => 0xdf5401e01e3aa00f00f1805dd00aaf000faafffaa87d55007faa87f803fd543fc01ffffffffffffffffffffffffffffffffffffffffffffffffa22ff550fff07faa87ff83ffc87fff87f873fffc3fc39ff80157fc3fc00abfe1fe00ff
  | 3, 7 => 0x79000aa0aa0e00550550700037ffaafaaf8ea803c03c755112aaabc00015555e000000fff5555f55fffffffffffaafffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5555f55ffaa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 93 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 93 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 447 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 447 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 447 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 447 then wireAt i else 0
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
  | 5 => 3
  | 6 => 117
  | 7 => 489
  | 8 => 291
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa4ccbb3b7d4a47df7d2736d3
  | 6, 0 => 0x487d01134657780c4416949941cd62e04106da123e909fe63dcf0c463b96a0e83b90288f37ea9a4a3738cdf63715602336c9b8a73651b677364602ee351a2db434480bfe33a657b433354f043101187d2d5d3ef72d42abed2cb993ec2c7210212a7904972a1db70728b9055a276014ca25ca8d75251e2c4d232f8d6f21fe232b207ec37d1e8f0bc81c8bfb3f1b9ba1ba1b12e00d1a9f1ccf1a7343021a17f57219d7d27918064857175fd78d1596b807157247221486977c14820ea5143f9b57140b889b1242c2f61063e3d80ffbd8340ff44ca10f16fb550ec867210e28b4630ab9286309d210e4075a15f80750ceff047c4d100425aabe01e21a6a01afa983
  | 6, 1 => 0xfe7e3586f3f7e3bde753fae0cd7e540fcbb707a0ca582136c7e73870c1077b21bdf8c20abb016d98b5f3e79fb577624ab3c7d757af269ea0a5abb67ea348eb8795aaace0912a04e98fc217e68ce50b4e8c98cfbe8c2bacff7f6070447bc157377a7fede97a11cc4477612cc273a7696772ea2a77706183316f07f23b6cf76ed36be07dc56b12282f6986089d6960afee68d031906746128765df540065b0c13e654e72d2645b7488623697af5fac076c5ecf7f6c5cf1ad3e5ac5dacf5819805a5302f55b5250ec4e4e08d8df4cfe69104c9be727
  | 7, 0 => 0xe9bf3170d9fcfca0d8014360cf334f70cd582ae0c902a490c51f0e90c1a8ae60be626c50ae507220ad0f4b90ac65b250a9bb57a0a8910280a3ba75e0a35e04f0a05ad640a03ee0d0940c2920915a7cb08ff05a508c63b200898c72f087b508f0877c8980877477e0853a23f0821da9d080ed28007a8ecb8079c6dbe07778738076ca8b507689f95072b8fbc070be74f06931115067b72fa06702c4b05f4b6be053fd1390538722e0531292b04b784ae047e33be0469870f03ac647f039d8bc80352193f02f1115b02c0323a02af43b60285c8da0218019b01d9bbc601b90754016262400151c7990150beaa00e34541008cadbf0071cadb005a07ef002483ea
  | 7, 1 => 0x1db97ebd1d9db5ae1d8ba0af1d8b96251caf01861c1b4f211bf9dfd31bc4a2331ad7126d1aa030a61a8ed1bd1a82b8fc1a7d1fc819edad7f19823467190d62d6190055be1885cd5418780cfb1874ded0181c0ca317f731ec179f56e01775642817115e6916ffa05616ac241d168d29e016672ff0166030cc165248d915cdc5e3153e33c31515ef1014a2713214675938143cdd4213db80c4137d159a13675ed813525e1413486a5112e3be4f12c267c91268610c124b489e12344f22122291eb120d0f3e119d4f861184775f1170a814115b8623111cee1b1101aadf10a1038e1063e3d8102d92940ffd77280ff995ac0fd0eae90f950e8e0f5ad0bb0efe9d13
  | 7, 2 => 0x2cb24ee02c76e7bc2c5b9b5e2bdfc8002bd80c312bc41b672b46e2812b2ee6b12b0f830c2a6230c029e0b7ed29b90324293d672c293a42dd2931c02928e7344628727a44283e128928124cda278b7ca5278a8ea8278a5c502773b8db277030e427658a05272a958826cf67d32686edaf2616ccf42604191425f32dae25c8bcd825c807b925b09a1425a9658c259602d124fefc2624a7126b238c1e282346bf0422e324e622c02b9a22b8d0112271615e222cbc9921e0260021b89a8621aab8b82182218f21811b9d21491ba620ef212b20b16fa020ae5540208cfc252078c91f205b4efb204a2fe5203fc9491fe61bc21f5c86281f53d4e01e40eba91df2033f
  | 7, 3 => 0x3e4be91d3e4b1ee13d4c1ae43cf23fa03ca71c6e3b8dcaae3a15bdcf3a1361173a12801f39fd1359399a680e398ac868398866643927368d380742e137c70983377e35a036e9b4de36a54b32368c4a3b3652973f3649fda235ea7b1d35c41b6834ee810e33e68d3533c7430733444f003283eaf032830653326cc3e332607e9c325fc7243238bb093233e70f3229cf8a31df1fd531932a863164e7e8312906ef30fdb59830fc9c9530ea050630be63352fff7d9b2ffdb8462f3605002eecde952ea2529b2e8bd2fe2e51cea52e2d98992e1c81732e08965c2dc2b55f2d9f33e42d9ef2452d72c6fd2d62ead42d3c4e342d3aff422d36a8552cd9ad822cbc7aba
  | 7, 4 => 0x55d15a345506e36754d37ec05422d80d53da855c53877f18529eb81252936dfc5283bea751f84f4f517586c7512a4ed8511fbe8b511c35dd50ffbcde506bb8a350447e7d50163bdf4fc893494f9b58fd4f10b6a24ecbfa234e50438c4d3320ad4d00fea84cdeec904cb89b3b4bf172314b4b224f4b38e61c4b0b215c4acc86bd4ab3b23d4a386e6c4a1cc89e49af234749880388493f1e6c491384b74910dbce48f03d5146b293ca468b8dc1463f032446250cd245d98c7f45cebaee45653a64438a343e438657244361a93f42aa2aba424ae69e42281bed41f812fb41f4c3ec412ec88440bc82d53f939def3f61959f3f0ca2f23ecaee313ea2494b3e7ea2cb
  | 7, 5 => 0x743ee0ce741abbac7340d37b73405c5672fb49e772397c5b71258e106fdf32616f7a267b6f5f618a6ebd3d3c6ebce14c6e1c139a6ce793366c4f90426ac2dd036ac05b6869e2c96068c9207467bc2ba967887f666754fd58670e1cb866dbb4016689ded765d4205c65cee4de657a267a63e0daa3630a18df62f7163562ccf2c4627e3655615a61ae612176f460a49185603cf8c2601b9ea35fc444005f7e12cc5f739b2f5ec9502f5ddd122b5c8581a55c7829765c75eba05c4483305c19f3645bf9ce315abed77359cd48ea599e66135991b0c858ee558458ec5100581dde97580087c357b36da457896fd05788482b56b3e7e05698226a5627727b55e8acb9
  | 7, 6 => 0xb89f86c5b89c9b0fb57b861fb55bb435b3e0c6e7b12eba5eb0632387afba7b93af1a0df1ae88d311adc0bf04adadf1bbada14042abed989daafa63baa964a337a8338574a654f32ba629ffb4a5df2d46a476667ba2d4b0bba07618059f0c4dd99e522e459d735a129d1992669b680f909aff38ec9a3a2cdd97826af996908a209254013c91e4cba9919a97cf91748ace9117501e9085ce4d8fc4254d8f0d1f5a8af0edc38abe55c88a6c67b3897e9e5c897430fa8959ec9e8561294c84d3cffb84a63bd983bdb7d78338b34d830fccba8114bdd57f16c98d7d475ee27cd451587c8e66227c7c8b577acfe91f798b86807923b56e78975718776d562d7567283f
  | 7, 7 => 0xfe9888c1facdb0a8f8936417f7b43823f6be407fee5ea42fee0f2c2ae9d2a346e97086a6e8b96856e8975068e776ca17e42b15fce24d3f82e157204dde096a95dc8abbcedb8828b0dac79d07d8b3a6c1d74b9fccd621e117d545c405d5221d85d168923ccd277a05cb82671bcb03894cc639282cc5f95e5cc53386e3c3f6374ac3d27677c26c7280c21e179cc047c27ec03691f8bde778f5bd0f724abb8b5491ba2d1138
  | 8, 0 => 0x1c4f9d401aea0a4d1ab270b819056fde18d249fc1795e89714d876071398ef5013172ba712afea60127e08431212504612034bf411aa665d100673930f5b4b4d0f3ad1d20f0eb80d0d82bce40ce9471e0c96cc030c7be21b0c773f860c6a0e1c0c5d09e50c0d30c80c00dc9d0bfe0a830adca4e30abeb7b10ab35a530a7b81a90a6e173a0a4627ff0a2c156509de22d1092d7b59089092cb074f5184072f7f9a072b442106f85203069910f8068a022605576b5804d9263804c06354048b09aa03adfa4203976f44030b9f2e030285c302b2e7c002364b0c0207384501dbcf08018e46f8012c9525011ae94c00e490f200e34df100ddf2a3009a68d50028e6e6
  | 8, 1 => 0x3b44520b3a93fdb639def1f939b58883378e462f375cae67367490733670394336650291357b370535758c3a351f28e73517af453415ef49340a2dc333af252d331bd8e2321af59831cd2cc2316461b02f822b562efb36e42ee480802ecb0af82e5e87332e5ad0f42d9c2f0a2d3767d92c3f58a52c07c3d52b7606152b6276682adb030f2a709c1529c14690298a64c9292cd5a028f77bf628d33cda28c7ba932770017726bb18582629e4ba254a64ef25050bbd247c3e7f2406283b23d66c0123771c9923511c7e22e9472922cbe4a52227758f21f21be5216a7a5e209f67772073dbac20413c611f6c42e51ebe6d631e4504de1cf51ab41cb620801c726da0
  | 8, 2 => 0x6718f764668492776673a3f365cf86ba650d018563e0daa3623d59bb61cbcfb861aab76f5faa0f485f42f66a5f0070025c99a7b05c09abb45b642e405b0107145a9e160e5a4f1bf45843cc14583fe4dd57fb0ff157b36da45709eed653af9a6d52c743405288adbf528778155214412e51e8ca485146eedb4fb656414f67b15a4f47666b4f3dc68f4f23b3f54d5b0f1f4d1f0d0a4c3413564b8bd0864b1a6c944a558d76498803884982a83a4974c04748f2133348729a87479eb2bf477d573b4719203d460f732744a1f9124424224d4210a9cf416d3a76416b83fa40fbaa51404f1c0b3f96d4a93f2f8ff33f22939f3ef803273db6d5af3d421e443ceb4816
  | 8, 3 => 0xa4219285a3bc95ada1f93924a1798e489f7083209eb0b8559ea809f799601a5b988a940b97c1956c971d1063971576b3961097e3948b2054924c0e44919acc229117501e90bff9e9904481bd8f0d1f5a8ebcff4e8e53f6198bf9ac1f8af699a0896c6154891d8b7388d9bf0888895147882cc929878f7c00878bfb77863e8dca84cb225e848e733984515c628338b34d82bdd06b80f867437f19460a7e439ce07b0410d47a915ed17a4a86af79eed83c79d6d6de789c2ad6769239d87579939173e2a59b723112c271219ea57014b70e6f18262b6e1c139a6deb298d6ddf9bf86c0355d96bd100ab6990f25068f2e2c1689a8b93687be4eb67c3833567887f66
  | 8, 4 => 0xfcfd74c7fc481500fa3b72c5f4e5aef1f02010b5e9c11186e7b46f4be4c3df4fe2699555e052c65fdd4e61d9da3e4308d8a178c2cd6a2309ccf611f9cb0bf4d2c7b2b977c550af1cc401c7bcc3de79fcc28895cfbe447e4cbcb08eaab8d96746b5f3d32ab55cf615b4ca53c9b1209a82b07cfb78af29480eae42d19aac905a35a87d0737a6ca2c42a443ceb6
  | 9, 0 => 0xfbb07c3fdac79d07cd087d4bbe137c31b398956eb2f317faa11191f49222e77085e9baae6aa6156163e0daa35c4f4d0e5c19f364586cdc5d4328eb013f2081f13dd5d1c1343d60ba2efa422725b09a1415d5932113753dcd06b831c8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x321d0604c940000710c1310c0361c123484400
  | 6, 0 => 0x71081058c04001e610c13010014158144c0401d56108130100150c1310c00000a610c1301005418c544c000114631153010071115450c0401d4204843000071115450c0000002100e20000000980388040114621153000045184454c0401c1234843000003984304c04008404881300000001a31080001d4604c9301000009831080000d4460d53010035118354c0400c4214c13000002984204c04011463115301004518c454c0001c445514300004518c454c040094460953000034158344c00005161081301
  | 6, 1 => 0x57109240c0001c4545503010075105140c040000614c12000045184454c0000003208d2010071181324c0400d4460d53010005984304c040090560913000002984204c040000610c120000604c8324c000150631513010035118354c00014446055300000001221080000c4614c13000045184454c000114631153000051118154c0400002048420000450c1310c000000314c42000071151540c0001c44551430100710c1344c0400d5610813010002984304c04010456051301004518c454c00010c560d1301
  | 6, 2 => 0x71181320c040000610c120100604c8324c0001d4414503000051118154c000000000000020000181310800001e610c130100710c1450c04001e204843000071115450c040000610c12000003984204c040144460553000027059038c0000dc1640a3000000000000004000e610c13010000000000004000e610813010057109240c0400d4460d53010071181320c0401d0604c9300004518c454c0401c4305153010051118154c000184654813010037059450c000000000000020071081058c040000304c4200
  | 6, 3 => 0x10456051301000018121080001c4455143000014158144c0001c4604c930100304c4028c000000304842000007984204c04010856091300000000a210800001e6108130100604c8324c0001444605530000260c9310c000000310c120000304c5310c000084604943000036081210c00001a304c43000000181210800014446055301
  | 7, 0 => 0x18445480000004249020100000590388000000230c1200000001224480000000580a200000008521080400000000e10000000c5310804000063115200000019120480400004500a2000000181240804000000000000000011825480400000000000100000d1204800000060490200000000602880400001440a200000000000000400004249020000001150288040000360552010000190304804000063095201000000000000400005145420100000120288040000304c4200000018430480400000180e200
  | 7, 1 => 0x19020480400006400e201000018132080400000380a2010000184344800000030406201000000602880000001400a20000001885448000000000000010000181320800000000000001000015824480000006315120100000d815480000000180e20100000000000000000038c12000000194304804000006406201000014d35080000002040e201000018134080000000280e20100001843548040000604d420100001813508040000048c120000001051408040000000841000000181350800000000000001
  | 7, 2 => 0x18445480000002040e2000000188454800000000000000000001a2048040000460d520000001154508000000320c92010000000058400000020514201000000e058800000026006200000000000000000003040e20100000000000000000068c420000000060388000000450c120000001451508000000068c1201000011815480000002040a2010000016048800000041450201000000031040000003040a200000000005840400000180e20100000000000000000144c12000000006204800000064406200
  | 7, 3 => 0x1883448040000610c1201000008101880400002040e200000014d35080000000480e20000001843248000000165142000000006038800000001885200000018454480400003640a2010000016450800000042490201000019430480000000580a200000005030480000000181620100000000000000000144162000000000028400000006406201000001645480400004500a20100000852108000000304c4200000011815480400000280620100001583448040000018122000000012058804000060412200
  | 7, 4 => 0x18104880000000000000100000c53108000000610d52010000194204804000034406201000011545080000002040e20100000000000040000068c1200000000e058804000056091201000000002840400001401620000000060288040000000000000000118254804000000000000000000035040400002408420000000d815480400004551420100001150288000000610c1201000008503880000006309520100000002104000000604c420100001843448040000644062010000016038804000026051200
  | 7, 5 => 0x40000314c420000000190488000000314c42010000081018804000036051200000018425480000000185520100000160288040000038d120100001810488040000028812000000000000000000061081201000010d340800000001812201000009501880000000000000000001451508000000460d52000000000000000000001854200000000a0388040000610d5201000000000000000006048420100000000000000000068c1200000000000000400004551420100000163048000000620d5200
  | 7, 6 => 0xc8324804000000084100000018c24480000000000000000000c521080000002040e20100000060388000000631152010000000000004000030412201000005503880400000181220000001842048040000610d1200000014d3508040000000000000000012038804000000000000000000000000000002540e20000000c1310800000042490201000000000000000002148420000001812108000000454c12000000145150804000000000001000001645080400002605520000001843048040000304d1201
  | 7, 7 => 0x184204804000036051201000011815480400000581220100001812408000000038d5200000011825480000000000000000001183548040000000901000000000000000000065081200000001201880000006540e200000008520480000006108120100000160188040000000000000000151540800000056091201000001645480000004551420100001813248040000604c9200000000004840000000688120000000122048000000154c120100001842048040000018812000000184304804000000000001
  | 7, 8 => 0x11835480000006148120000000000000000000068c12000000000000000000000081100000001234480400000188120000001810488000000610812010000184344800000023484200000001202880400002548120000001181548000000204842000000059028800000000000001000015814480000006108120100000590388000000000000000000081048804000000000000000018445480400000688120100000c1058804000045514200000008504880000003040e2010000019058804000060416201
  | 7, 9 => 0x1203880000006440e20100000003104000000620d1200000009815480400000000000100001492508000000000c81010000151540804000003806200000019002880000003640a20000000000000040000260c4200000005904880000000000000100000810488040000018122000000181320800000015412201000000000000400002040e2000000019018804000045514200000010924080400002541220000000c4028800000000000001000000e0288000000604c42000000118254800000032081200
  | 7, 10 => 0x163108000000644c12000000181058800000006406201000001a3048000000610c120100000000000000000604122000000000000004000030515201000000a03880000005145420000001581448000000000000010000118154804000000000000000009105880400006408120000001843048000000304c42000000006450800000002884200000018132480000006041620000000c832480400000000e100000000614480000000000000100001150188040000450812000000000018400000056051201
  | 7, 11 => 0x1883448040000000c910000001942048000000204d5201000014515080400003040a201000000000000000000380a20100001813248000000038812000000184304804000000084101000000000000400006541220100000064508040000038c1200000018835480000003040e20100000c832480000000000000000000000384040000604842000000181340804000000000001000015814480000003048420000000000000000000360512000000000000000000060416201000000a204800000000000000
  | 7, 12 => 0x1604880000006048420000000000584000000610d1201000000004840000000000000000000c8204800000000016101000011815480400000000610000000000000000000604c820000000123048000000604c420100000500488000000604c8201000001904880400006109520000000000184000000604c92010000000000000000000000001000018835480400001600a200000001202880000000000000100000190188040000610c1201000011545080400001541620000000d5028804000045406200
  | 7, 13 => 0x12100000000e31480000000280e201000000000000400002040e20100000d81448040000038c1200000011431080000000000000100000c832480000000641220000001842048040000204842000000105140800000051454200000018430480400006108120100000c5310804000006406201000018835480000000280e200000015814480400000000000100000190588000000150c420000000060288000000604c820100000060488040000000000000000000038404000061115200
  | 7, 14 => 0x18445480400000641220000000c83248000000000061000000000000000000061081201000018c45480400000280e2000000184454800000000000000000018c4548040000058122000000000000000000060416201000018105880400000181220000000c520480000006311520000000510488040000314c4200000018435480000000001610100000000000000000604c9201000010514080000001640a20100000c83248040000000000000000184204804000000000000000018445480000003040e201
  | 7, 15 => 0x6100000011815480000000008d101000000a038800000006412201000019504880000006111520100000160488040000038c1200
  | 8, 0 => 0x5840000000000e10000000002144000000000841010000000140404000000000001000000000000000000000a1010000000058400000000055100000000003840000000000a1000000000210400000000000001000000001840000000000610000000002044000000000c110000000003204000000000811010000000354400000000000001000000004840400000000e10000000003044000000000501000000000048404000000000000000000000000000000000610000000002044000000000d0100
  | 8, 1 => 0x58400000000000000000000031040000000000a1010000000038400000000000001000000020440400000011510000000000184000000000d01010000000254400000000114100000000032440400000000a10000000000484040000000c5101000000000000000000000e1000000000018400000000006100000000024440000000001610100000000584000000000541010000000214404000000000001000000030440400000001210100000005444000000000c8100000000004840000000000e100
  | 8, 2 => 0x3544000000000121000000000038400000000000000000000004840000000001210000000003504040000000061010000000058400000000151101000000002840000000001210000000002544040000000c1101000000001840000000000000100000000184000000000d010000000000284000000000c91000000000204400000000081100000000045440000000000a101000000045040400000008510000000000484000000000d110100000002044000000000161010000000210400000000081101
  | 8, 3 => 0x3044000000000061000000000340400000000000000000000000000400000000000000000000000000000000c1101000000005840400000000a1000000000000000000000016100000000004840000000000e101000000005840000000000a101000000005840400000000e100000000000000000000000a101000000020440400000009110000000001444000000000161010000000028400000000006101000000015440400000008110100000003044000000000c81010000000324400000000054101
  | 8, 4 => 0x2840400000000e100000000021440000000011510100000000284040000000951000000000018400000000081101000000020440000000000000000000000184000000000161010000000204404000000012100000000004840400000000a1010000000018404000000055100000000003840400000001610000000002444040000000811000000000144404000000006101000000003840000000005010000000003404040000000d410000000000000000000000d11010000000028400000000051100
  | 8, 5 => 0x45040000000000610000000000000000000000d01010000000058404000000000000000000032040400000005410000000002144040000000c41000000000140404000000012100000000034040000000000610100000000184000000000d4101000000030440400000000a1010000000038404000000012100000000020440000000000e100000000045040000000000e10000000000484040000000061010000000254404000000016101000000003840400000000e1000000000320400000000006101
  | 8, 6 => 0x1504000000000501000000000000000000000006100000000000000400000000e10100000000000000000000551010000000018400000000016101000000032440400000000e1000000000450404000000016101000000000000400000000610100000003044040000000c4101000000003840400000001610100000001544000000000000010000000144404000000006101000000032040400000000e10000000004504040000000811000000000144400000000000000000000032440000000000e101
  | 8, 7 => 0x1840400000000e10100000000184040000000c910000000000484000000000c410100000000000040000000c4100000000001840400000000e1010000000254404000000050101000000054040400000005110100000000484040000000811000000000048400000000114100000000005840000000001610100000003204040000000c1101000000003840400000005510100000003204000000000c5100000000021440000000000610100000002104040000001151000000000000004000000006101
  | 8, 8 => 0x4544040000000121000000000018400000000115100000000030440400000000e1010000000048400000000000001000000001840000000000000000000003244040000000000000000000450400000000000001000000031040400000000e100000000000000400000000000100000001404000000001141010000000000004000000006100000000032040400000008510100000000000000000000c41000000000018404000000000001000000001840000000001610100000003244040000000c4101
  | 8, 9 => 0x1151010000000018404000000115101
  | 9, 0 => 0x100000000000000000000000010000000000000000000000001000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000010000000000004000000000000000000000000400000000000100000000000040000000000000000000000000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 33 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 33 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_240 : ∀ i, 240 ≤ i → i < 243 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 240 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 243 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240))))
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
private theorem z7_608 : ∀ i, 608 ≤ i → i < 613 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 608 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 613 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 (range_split z7_352 z7_368))) (range_split (range_split z7_384 z7_400) (range_split z7_416 (range_split z7_432 z7_448)))) (range_split (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))) (range_split (range_split z7_544 z7_560) (range_split z7_576 (range_split z7_592 z7_608))))))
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
private theorem z8_256 : ∀ i, 256 ≤ i → i < 264 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 256 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 264 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 18 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 18 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282365410651615552504494623939362816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105105__k11_aux

theorem PEqualNP.Outside.V_meta_105105__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365410651615552504494623939362816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365410651615552504494623939362816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105105__k11_aux.upper, PEqualNP.Outside.V_meta_105105__k11_aux.lower⟩
