import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105572__k11_aux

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
def goal_124 : Nat := 0xfffffffff0000000f000000000000000fffffffff0000000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffa000000f000000000000000fffffffffa000000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffccc0000f000c00000000000fffffffffccc0000f000c00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffecc0000f000c00000000000fffffffffecc0000f000c00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_124
def pairsG : List (Nat × Nat) := [(28, 60), (28, 92), (32, 96), (36, 100), (40, 104), (44, 60), (44, 108), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (64, 96), (68, 100), (72, 104), (76, 92), (76, 108), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120)]
def r1sG : List Nat := [28, 28, 32, 36, 40, 44, 44, 48, 52, 52, 56, 56, 64, 68, 72, 76, 76, 80, 84, 84, 88, 88]
def r2sG : List Nat := [60, 92, 96, 100, 104, 60, 108, 112, 60, 116, 60, 120, 96, 100, 104, 92, 108, 112, 92, 116, 92, 120]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [83752338078816]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x61f617f2
  | 4, 0 => 0x248d1b9b
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x444400004444000044440000444400022002200220022002200220022002201100000011000000110000001100000080808080808080808080808080808084444444400000000444444440000000200000002000000020000000200000011111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | 5, 0, 0 => 0x2d585
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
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
  | 0, 0 => 0x3e0f83c731cf00c03368dac00ffc00000fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8fa3d735cf48d23769daeb7ffd52148fffade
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def pairsG : List (Nat × Nat) := [(25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 96), (33, 97), (36, 100), (37, 101), (40, 104), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (64, 96), (65, 97), (68, 100), (69, 101), (72, 104), (73, 89), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 112), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 89), (88, 92), (88, 120)]
def r1sG : List Nat := [25, 28, 28, 29, 29, 32, 33, 36, 37, 40, 41, 44, 44, 45, 45, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 64, 65, 68, 69, 72, 73, 73, 76, 76, 77, 77, 80, 81, 81, 84, 84, 85, 85, 88, 88, 88]
def r2sG : List Nat := [89, 60, 92, 61, 93, 96, 97, 100, 101, 104, 105, 60, 108, 61, 109, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 96, 97, 100, 101, 104, 89, 105, 92, 108, 93, 109, 112, 89, 113, 92, 116, 93, 117, 89, 92, 120]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [84856161254496, 62798199283772, 84907967406169, 58400102244412, 96882539445340, 83752352831840]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfb55eef2
  | 5, 0 => 0xe39a36bbce86975fccd621f9aa4ffee08efda2e8727cda8771ee2d423c36354829cb4fe7
  | 6, 0 => 0xcfc91526ce189fc0c29dbc89ab927ca78b63455073bf584e7330ab093d78b30f040579be
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cc000000cc000000cc0000032323232323232323232323232323232cc00cc00cc00cc00cc00cc00cc00cc032320000323200003232000032320000cccccccc00000000cccccccc000000032000000320000003200000032000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333333333330000000000000000
  | 0, 1 => 0xcccccc00cccccc00cccccc00cccccf000300030003000300030003000300000000000cccccccc00000000cccccccc0000000000000003333333333333333c0000000c0000000c0000000c000000222222222222222222222222222222220c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3333333222222223333333322222222
  | 0, 2 => 0xcc00cc00cc00cc00cc00cc00cc00cf3330000333300003333000033330000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x30a9e0519dca029c2a6815833854a33ad40519d4902a0670814673040a3290205
  | 6, 0, 0 => 0x702b94068142a68180338540560e050a98700aa2061c0aa4819038142061c0a6081865385406
  | 7, 0, 0 => 0x70285406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0000780007c7efdd9f7ddfe03f8781f87c7e0019f001f000007ffff800000180001f1e3c6079e67bffffe000000
  | 0, 1 => 0x1ffff87fff8000f0000781efffff800007c00001ffffff00000000007866cd5996559e1c39f86198466cd5fffff9
  | 0, 2 => 0x1fc0787e0783ff001ff801f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xea9507a8a07dfefddbf7ddfeabf87a9f87dfe541bf281f956affffffa9aa541aa281f5e3c62f9e67bfffff55d7f5
  | 0, 1 => 0x156af8575f8128f00aa781e6a950000005400000aa280a4a1402a8a078e6cd5996559a1c39d061986f7efffffffb
  | 0, 2 => 0x154078560783ff541ffa81f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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
  | 4 => 1
  | 5 => 5
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x914c449b
  | 5, 0 => 0xb1d9f83791c4f9d57d9d939f5b12134c31484cd7
  | 6, 0 => 0xc3e03a50b31c75fe5c549113328aca9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x50084200
  | 5, 0 => 0x841000010820000100400004208000084100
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
def pairsG : List (Nat × Nat) := [(14, 46), (18, 82), (22, 86), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 96), (34, 98), (36, 100), (38, 46), (38, 102), (40, 104), (42, 46), (42, 106), (44, 46), (44, 60), (44, 108), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (64, 96), (66, 82), (66, 98), (68, 100), (70, 86), (70, 102), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 82), (80, 112), (84, 86), (84, 92), (84, 116), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [14, 18, 22, 26, 28, 28, 30, 30, 32, 34, 36, 38, 38, 40, 42, 42, 44, 44, 44, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 64, 66, 66, 68, 70, 70, 72, 74, 74, 76, 76, 78, 78, 80, 80, 84, 84, 84, 88, 88, 88]
def r2sG : List Nat := [46, 82, 86, 90, 60, 92, 62, 94, 96, 98, 100, 46, 102, 104, 46, 106, 46, 60, 108, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 96, 82, 98, 100, 86, 102, 104, 90, 106, 92, 108, 94, 110, 82, 112, 86, 92, 116, 90, 92, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [85994341552736, 48629102170670, 92694726323794, 92488734761052, 48508775325742, 48508674662460, 59503892258862, 85891498139730, 72783024762464]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 2
  | 5 => 47
  | 6 => 81
  | 7 => 30
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x465f0ea824390d78
  | 5, 0 => 0xfd06aad5f8d960eef402dd65e92b6007e85583a2e15db32ad3df74d6ce3fffb5cbb8dd8fc4b90b47bfe287beb8a7c7d0b6d544fdb297080aac16f8d9a27eb7139ef62d979a1faa0e95befd9393f35667935a41978875d8048798a3fb8700580f834d35ec833ddce17e8869457df5128074da5fb6686cab0963ffef0862bb8b246123566758b3d4b356e9de2c52e5737f4ae4f384481f479042afff743ea4958b39ae9b422b93f7ec27a00c0e23c3a81423aa2b3922c9888506bf2efb
  | 6, 0 => 0xb6213bcdb4e940d3b05481f6affe837badb1ba19ac59e2bfabe7c392aaa68ab3a96cd5bea419e3219fe2d8ea9e3982379a1faa0e93a27af190c14e078870eb76885cb8008329b9df8091dd527e76b2637a2ebd1f795f86c077c76deb75afa42e721a0e6b6fbb5fb46a1ec57e66e4770a60b214fe5ab254d25751c34454a758185204903b51dd7faf4a0b1adc49b7a1584900c2cb47d0e34d449e8a5c41648874412bec663e29456d3cefca9239d71e10365b989035903ac2321fc6b12f2285752cc3c1982c81549625e0acf8233de51b22c9888520b6c2f51f376cbd195438b617bcb8091640bcab10878fbf0efccf080e5f896b0bd32a630794ed700114de3f
  | 6, 1 => 0xf7875418f77c9c79f696dadaf402dd65f1c05751ef1d8f74eb8032d2e6230f7bdfe5c9bdd760a4bccbfd79a1c9dcc0d1c4b90b47c33c3175bfe287bebba866b2b8444e32
  | 7, 0 => 0xf1c05751ef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1c4b9451abfe287beafb03a38a6db65159eb586be9629d1cc91edaff88ed503768a8e202877c76deb743552236b3ea21163fab46e4900c2cb45cf79b5407e18383b20f4e134e3af232cdfff6127880699183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a000a000a000a000a000a00155540001555400015554000155540002a2222222a2222222a2222222a22222250005000000000005000500000000000aaaaaaaa00000000aaaaaaaa0000000140000001400000014000000140000002222200022222000222220002222200055555555555555550000000000000000
  | 0, 1 => 0xa000a000a000a000a000a00000000001555555555554000155540001555400022222222222222222200220022002200555555555555000000000000000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aab11111111111111111111111000000002222222222222222222222222222222200000000555555550000000055555555
  | 0, 2 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0001555400000000000155540000000000008888888888888888888888888888888800055550000555500005555000055550000000000000000aaaaaaaaaaaaaaab41414141400140014001400140014002aaaaaaa80000000282828280000000055550000555500005000000050000000
  | 0, 3 => 0xa000a000a000a000000000000000000111111001111110011111100111111002aaa80002aaa80002a8000002a80000055005500550055005500550055005500a0a00000a0a00000a0a00000a0a0000111110101111101011111010111110102a2a00002a2a00002a2a00002a2a000055555555500050005000500050005000
  | 0, 4 => 0xaaaaaaaa88888888888888888888888940014001400000014001400140000002a222a222a222a222222222222222222500040005000400050004000500040008888888888888888800080008000800155554001555540015555400155554002aaaaaaaa80028002aaaaaaaa800280055555555555555555000500050005000
  | 0, 5 => 0xa8880000a8880000a8880000a888000111111111111000011111111111100002aaaaaaaaaaaaaaaaaaa80002aaa800055550000555500000000000000000000aaaaaaaa00000000a000a0000000000155540001555400015554000000000002aaaaaaaaaaaaaaaaaaaaaaa8000000055555555000000000000000000000000
  | 0, 6 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa001400140014001400140014001400142a8022002a8022002a8022002a80220055005500550055000000000000000000aaaa0000aaaa0000a0a00000a0a0000155555401555554015555540155555402828282828282828282828282828282855554444444444445555444444444444
  | 0, 7 => 0xaa00aa00a000a000aa00aa00a000a00155555555414141415555555541414142aaaa2222aaaa2222aaaa2222aaaa22250505050000000005050505000000000aa00aa00aa00aa00aa00aa0000000000015401540154015401540154015401542828282828282828282828282828282d5440000554400005544000055440000
  | 0, 8 => 0xa888a888a888a888a888a888a888a88954155415541554155415541554155416aaaaaaaa8282828282828282828282855555555555555554444444444444444a0a0a0a0a0a00000a0a0a0a0a0a0000154014001540140015401400154014002a8000002a8000002a8000002a80000055555555555555555500550055005500
  | 0, 9 => 0x155554141555541415555414155554142aaaaaaaaaaaaaaaa82828282828282855555555444444445555555544444444aa88aa88aa88aa88aa88aa88aa88aa8941554155415541554155415541554156820282028202820282028202820282055005500550055005000500050005000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1860a10028006080804
  | 5, 0, 0 => 0xc318120140172c1c4805000c395280140130c1c4885000c31212014006221c4805000c390120140030c3c4805000c707120140030c1c6805000c30712314006122c40050618202120180030c1c50050018389100140030c1c0805
  | 5, 0, 1 => 0xc3074e014003122ca005000c389280140030c984805000c3074a0140030c904805000c30746014003440848050084304120140030c545805000c320127d40030c1cf005000ce8712014003386cd005000cc87120140030c143805
  | 5, 0, 2 => 0x712504005004c186122d401306183895000d8060e0140035e1c48050018395100140030c1d7005004c187125140035a1c4ac5000c309160140030c1c480500183ab12014003541c4805004c1860e5540290c1c4a85
  | 6, 0, 0 => 0xc704b9100181b838c44806260c31c0e25898338c449460018389100141ad38c44ac60619b87120181866225b0060619ab1120181860e24034606718b3120181ad0c1c480606c8307120181aa38c44806260c31c6255948638c44a86
  | 6, 0, 1 => 0x38c449410018186821c4806061a007120181860e2402c6260c31c6225818680c44b460619fb1120181860e0848067c0c307120181b00c7188060618b07120181bd0c1c48060c7189510018186781c48060619db1120189830cc44ba6
  | 6, 0, 2 => 0x2e0c30712019f0638f048060618e31123180030c1ca8050618389007d81860f1048060c71889100181860e24400606ca0b1120189830c1c4806068830712018186390c4806061a131120181860e24028606190071201831c0e244006
  | 6, 0, 3 => 0x2e58e31120181860e1048060618e072a01818612e5d006067189528018186632048062618e31122181860e25c806061a3871201819c12e4a0060c71891120181868c25c806000c3892801418e38c448060618e45120181863855c806
  | 6, 0, 4 => 0x618e314e01818638245806004c1860e254186381c48060671889280181860e24a006980c307120194830c1c480606183891601819c0e24a0060618e09720180030c245805061a587120180030c1c48050618e4a1201818639244806
  | 6, 0, 5 => 0x10830c1c4806
  | 7, 0, 0 => 0x6f431c622403830c718bc1201c00638c448800c0c33738c448070618e311201a3835a18e311201c0130618e3112c0e70638c448070618e31125003cc0618e311201d4830c7188900e0c31c6225d0070618e310e2403830d2ce311201c186393588900e0018638c44806
  | 7, 0, 1 => 0x30c7038900c0019c6224a0062e0c31c622403800618e312a01818638c620900e0c31c62244007000c31c12e403130618e311201c000061838900a0c31c622402870618e41622403830c7188900b1df030c7188900e0c31638c44807
  | 8, 0, 0 => 0x18638c44806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 46
  | 6 => 46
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
  | 0, 0 => 0xf00001c03c7fc001ff800fe00cdb66436bfc000000070000000007ffffc000000000000f000c006640033fffffe0000000
  | 0, 1 => 0xf00001c0003fc001ff800fe00cdb60030327fc0000000000ff0ffffe3fc380336d990da0000cdb66436b3fffffe00000ff
  | 0, 2 => 0xff0007ffffff800001ff80000ff32499bc94c003ffe007ff01000007ffffffc03c0000700f100000079c7003fc00000000f0
  | 0, 3 => 0xf000000000003301990c0cfff000780003e383f81e07e0f91c000078003d00306199018cf1c00067c003f803c0000700f1
  | 0, 4 => 0xcdb66436b3c0000000700f000fdb66436b3c0300000000f100cdb00000307ffc01fff00ff00f007fffffc7ffffe00700f1
  | 0, 5 => 0x664003f800001990dacefffffffe003fbfc000000000000000001c0003fc001ff80000ffffffffffc00000000000000
  | 0, 6 => 0xfcffc7f9ff3f4700701e01c04e0cc0780303e783f800000000ff000078003d3fff81fffe0ff1cf1c079c73d40336dff8dacf
  | 0, 7 => 0xf00781f83c473c71ffffff5ffcdb7fe36bfc000001e71c00e0fe0781f80007c07e1f81f06e30e3f8638c2b80001f9000fe
  | 0, 8 => 0xfdb665f6bff8ff8fe1fe3fb1cf1c079c73d7fffff990dacf1c000079c73d383c01e0700f9e0000780003e3fffffe07e0f9
  | 0, 9 => 0x3ffc71fff1cfffffff879c73d40336dfffffcfe0ffb7e5febfc7fc7e1ff1ff700f18061c63d783f8000700f1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x48f002a9d23c7fd525ffa00fe6dddb6ecf6bfc02800aa7485192ab6fffffd4521400aa200f025c496645233ffffff55cb7ae
  | 0, 1 => 0x48f002a9d23c7fffffffeb7fe25cdb66476b3ffffff55cb7aeb70ffd562dc389736d991dacf25cdb66476b3db552400000ae
  | 0, 2 => 0xffffffffffffe48001ffa0050da32499b894c002ada005ff01000002a8d214563c50be75cf192ab6fffffd47fd525ffa00fe
  | 0, 3 => 0x48f000010028097325991c8cfff5497fe803fba3f81ea7e8f95c5082f8803d09716599158cf7d5496fc803fb6bedbffffff1
  | 0, 4 => 0xb7efff777ff3d23c00aa748f16dfdb66576bbd23400aa348f125cdb66476b3fffd25fff48ffdafb6ffffffc7ffffffffffff
  | 0, 5 => 0x6d5496ec803f89736d991dacfffffffffadffbfd52555800ae92ab6fffffd47fd525ffa00feffffffffffffe4aadb55cb700
  | 0, 6 => 0xfcffc7f9ff3f4500701401404e8dc07a8f23e7a3f81404a0a8ff5497fe803fbfffa5fffe8ff5cf1c2f9d73d6df36dffbdadf
  | 0, 7 => 0xc8fa07a9fa3c77befbffffff5ffddb7fef6bfc42850be75c51e8fe07a9fa3e45c07e1581706a30e3d0628c2bb5525fb200fe
  | 0, 8 => 0x6dfdb6edf6bffaff8febfebfbdefbeffffffd7fffffdddffef5cf1c2f9d73d7a3d01ea748f9e85407a8803e3ffffffffffff
  | 0, 9 => 0x3ffd75fff5cffffffffffffffedfbfffffffdfedffb7edfebfd7fc7ebff5ff74cf182e9d63d7a3f81ea7e8f9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 79 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 79 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 79 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 79 then wireAt i else 0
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
  | 4 => 2
  | 5 => 7
  | 6 => 16
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x820f3aa45e4dcc18
  | 5, 0 => 0xe2b0428a8b39b19b7e76b26344cb320d43268cc01fdc5c5604caa891
  | 6, 0 => 0xf97f9fc2e0379701dab0fc75d9bdb7cfd37497c98eac80a878a8109f74da41bc6972629059c88df7556cd20e427ffe9d28dd5a3c14e06d240bb279f00a46a031
  | 7, 0 => 0xbe7047f660b05f562faee1db2ebb9d35112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1282010050084200
  | 5, 0 => 0x2104000020080000401000010020000100400002008000040100
  | 6, 0 => 0x8020000000000002008000040100000000000000000000000000000000000080200000000000000000000000000000000000000000002008000040100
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 47 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 47 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 81 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 81 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 30 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 30 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(14, 46), (15, 47), (18, 82), (19, 83), (22, 86), (23, 87), (25, 89), (26, 90), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 104), (41, 105), (42, 46), (42, 106), (43, 47), (43, 107), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (48, 112), (49, 113), (50, 114), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (64, 96), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (68, 100), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 82), (80, 112), (81, 83), (81, 89), (81, 113), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (88, 89), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [14, 15, 18, 19, 22, 23, 25, 26, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 35, 36, 37, 38, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 44, 44, 45, 45, 45, 48, 49, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 64, 65, 66, 66, 67, 67, 68, 69, 70, 70, 71, 71, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 81, 84, 84, 84, 85, 85, 85, 88, 88, 88, 88]
def r2sG : List Nat := [46, 47, 82, 83, 86, 87, 89, 90, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 97, 98, 99, 100, 101, 46, 102, 47, 103, 104, 105, 46, 106, 47, 107, 46, 60, 108, 47, 61, 109, 112, 113, 114, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 96, 97, 82, 98, 83, 99, 100, 101, 86, 102, 87, 103, 104, 89, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 82, 112, 83, 89, 113, 86, 92, 116, 87, 93, 117, 89, 90, 92, 120]
def mpG : Nat := 0x1fffffffffffffffffffffffff
def pool6G : List Nat := [84856191996512, 49715611259438, 96891162930780, 93764189957714, 93712548782169, 48508792168750, 65005812473902, 82717534086226, 49612495671868, 93695469578322, 60607715434556, 49732908765742, 85994594197842, 81613494366048, 96891160121948, 49818759090734, 48611871773486, 87201247420512, 87115347410016]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 49
  | 6 => 387
  | 7 => 1578
  | 8 => 759
  | 9 => 40
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfbb0df01f95f03b0f45fd93cf07aaac8eb5e8466eb49a14eeb316122e4b300eedca8e5e8d3db879ad333ebe1d1c6a207ccf7251ec5964acec3743780bf1fa48cbcc41a65a91b04e2a78b384ba69aa2d4a48e96a2a31f4fea9e28ca1a89fb7e3b62bb88f66245046961f4137655c31f46540dc94e5367951f4916be7b424e762d3f7115a538b195ef22a0a7d820451db11fef8b491c405ed41c3949691b80b880183bf97811ee99e80fde56450cdcd9970b5912d903ef53e1034b4a23031577ba0193c9ba
  | 6, 0 => 0x2b98e0dc2b13b24a284522ff269d7fb3258a0915250be1d525084e8d24fd0604242bc83323689d04232fc7a4222beb0021fe232b21b7d7221fc4ce791faf43941e9364ad1e6b9eb91e3915411d74a94f1d657a651c1dc3f11bd5adce1bbef4701ba77e761ad932991a36a87419e1aea019b228fa17f6bf5a175e1cf414f5b0cb1392437d1349b3eb133958aa12733f9d109d3e490fa4811f0f8857ab0ee4a65b0cd500610c9a5cf30c7c13100c6637660baa1cff09b85706093a4ec707d34a4a06615761062f5c01062c9d0c05fc5fe60513977f04dc9399049e2050047c4d1003bd58e30397c63f03706d3b01c6b55201b1e652013df8240134681e00bfb5bd
  | 6, 1 => 0x59d0994f594311d4591270ca58f88df55860b2b5583296c65822fa9f5820fe2756eb6a2555fdc9af55c31f465474307453c019bc538f61305367951f52c867965262709e512f946f4c861e9f4b90a4104b11c2434afe44584a722e714a219f00486807c5468c7e4f44bd9bbc442f1a90439d12e641e11b9b41419aa141054e4b3fdc1ef93f2ed3903f1397123d2f7e003c0ba2fd3b4982753a8701c53a70486739e0c0513951d36f39299cc4386e5ce637e1ea7f3701c3713651acf0364a5801348c67ad3417139f337b9ee93263189b302150a52f4e92402f40cafe2ed93d622e6e77052e5bf54a2dfdcfaf2d9f12ff2d5c8c3d2d46e1252c9d0cdb2c63e273
  | 6, 2 => 0x7f9ec73d7f295d257ef885c97e5a35e57e0822e47d4152417b5ea5627a923dc17a0e01597876b417783530eb77197cae769e952b768759c775fb8f05756cf2637503930974d71f6c74421917738f891b7325846b727f42f7724ddfa9721c5fa471b7a378712fcf907121512a711d2fe67009635a6ffd165c6d4d492d6cf255a66cbff7ea6c6b0fd06bbe70c56b18e1696aba72aa6a807d786a02c2cd68f13b5b68aa4ebf66c5d7b96642c81d6371d025630983e0629331be61524a9260ed7346607817725fa8e1ee5f05279f5ed28d295e0a596c5e0040b65dc6a3485da319b15c4afb385b8c226b5b6a34765b3254f15b22d1cf5a9b867c5a34a7f95a26783d
  | 6, 3 => 0xafcfb7f1af55e4faaf25e297ae49456fad6b7ad7ad1326f9ab55b5bfaaf44816aa4f8a7ea7d8a513a5785833a4a607bba43d624fa43bc6aca406890ca2f5feb8a2afd6dca2159daaa03c5d079f93615a9e8e043c9d8eae4e9d801a9c9c4578699b800e539b044ea29aaba0c9999d6cfc994391b8989d504497ec637e964318b2963921bc95f848139517c3fc94f566229493d545943a00cc93074821908ad457904338558ee06ca18d7a59078cf978fa8cdb9e198c866efb8b013d4088311a1885eadf04853c02a484c5b10d84b1736e847b036083fe82e583a23af982dea46182c2651781e679a881927abf818b75dd813f67c780c5e76e7ff59cbb7fa3885c
  | 6, 4 => 0xd8e8987fd85822b8d7ef0cacd7b1e144d705fe79d6ef451bd5d24e4ad5a299cfd5750786d4b0d2dcd35f4142d32854d1d2f128e8d21f6d7fd1c38146d12d4ba0d0d323d6d090d974d0754ed1d0514d19cff7b1a3cf753506cecd749ace32d83acdaf5c1bcbcd8ef4c9439cb4c92956fdc827ded4c70db1b5c5b93a7fc59c7e1fc5247a9fc4f00109c4ebd212c3d740adc26e164cc19b41a1c18e893ec129aa01c087986fc058d8c1bec7f37dbe787421be573df0be515cd6be3edb35bda66f66bd7f8f8dbd6133feb9a6cec1b96108cfb8c16a90b8420b02b8267b2ab7845ef3b70eb82db36cc8c7b3444b07b228c479b1f8874db17cad53b05433b3b0446090
  | 6, 5 => 0xfc1e5390fc0fa2f6fbb055e7fba68b0cfb9ea1f9fa09fe97f9bdf925f95f03b0f955e751f8a87676f89d1b84f6018892f5ffb6a4f5e29a80f5d78a13f5933afdf5245251f4c5bccef4af4412f490ecd5f46fec94f3a5fe6bf38159caf2bc9c99f1cd761bf12c9683f12b7a0df128cbbdf0b15c8af0869584ef47644aef422d6bed7fdb5fed0c3b79ecc30645ecac5387eaf66373ea91e798e975b710e810966fe7ac0757e704dad0e538acd8e508611de4f26aabe4984eeee451d096e432b5cce28f2b46e27c3b7fe043ab03df4548b4dee1cfa0dea6f372de892a97de60184fde13410ddd6cff99dd004ea5db8d78bbdb43d80fdb1428bedad41763d931ee94
  | 6, 6 => 0xfe509d54fd9021ccfcf62a7f
  | 7, 0 => 0x703f3cf0702ce9706eb86ba06cb4f9006a874ac06a7373d06a58873067fba650679547206702c4b05cb050505b5f86d05b0d54a05936841056a15c80562d82e055b9fab05382aab05356f3f052e909a04c274a204a13fd5047e33be046b9328045ad592044f8bc203e90c9103d1490503bc41f303b4ae7b036ac188032ae2240313303703037fac02e6c1d802d6b59702c3a51a02c36ffb02c0323a02af72fa027217340217f6ea0217769f01db182601d9bbc601cb171101c0a2e701b90754018444850173efe301701e9d01520e140151c79900ed565700e3454100dc2c9a00c2107400bd337000b2724200a6187500a4a32e008fd6070078e0bf0041bcb5
  | 7, 1 => 0x10c2f50510b7f35f10a1038e1090d493107ee145105fae6e10042c160fd04d310f6004aa0f34b9810e9ae28d0e6fa2b50e3a65150e262e370e150fb00e02eb100de7e27f0dd129210dcbec5d0db699dc0d903e330d69f8b30d683f020d634f9d0d1c85c60cd142340bb538790baad0170b7a9a260b719dfe0b4e86960b37ca880ac3c2f00ac27edd0a880c920a7485a10a6f5a300a606dbb0a35e04f0a15f3e70a0e188609f56c9e09ecdd2d09cbe13e09c3526309a42ae609a2783c098f4acd0983d093097a66210975d7d20935c21c091053d108a9fb460891d3ec087b508f085d631f07f0224907d34a4a07b3f6a507847ea50755a6990752c67507392e7e
  | 7, 2 => 0x1a42a17d1a3cd7d11a1c587a19f6988819c3355719a027c119796659197651251973fc4e1931313f1901e0c219011df918fa936918f07d3e18e7007318d90b4118b820461885cd5418687cab185335d21815c0da17f82e6017f3691517dcf0d817a34129179f56e01779615f175f864b175e0d311749637517294bbb16f4d72516db87d516aed34e1622a10b15fa42c915f90cac15e1007b15d0503915c9631715bcb092158ea45c157da31b14e9bf22146ac20b13fdc17713fbf5b41399e5af13870ab213675ed81361064e133f340b13007f4512a4adf711bc458511ae482d119117b411427efe113ef7131135b87b1129b4bb111ba5e110f0ded710d0e741
  | 7, 3 => 0x250832b524a7126b249ed592246cacb8245a8f772409cb5223f4142323daaaca233bb589231f235d231abb22231151c222e550bd22cbbd57229214d4226b6c7c2264a4d9222e29c821c1a0cc21af3d4421a201342192358f2174f91120ae554020a79912209172372086e9f0205f05c32037593c2014f6c6200418631ffdbfd21feb3bf81fe61bc21fb278471f83d1e61f5c86281f3b8bc11e6a2cb51e40eba91e22fe391e15127d1e0a49531e01f7391df8bd821d2f111f1cd5ccc51ca890f01c9abb011c98c68b1c71e4881c5b2ca51c3f3a7e1c2ddfdb1bf5e1041be3ded31bd8fca61bd7173a1baa94c31ae869901ad317441a8af6b41a756e8c1a66daef
  | 7, 4 => 0x2e44bd4a2e2af0ab2e22eb642e08965c2dd1e7c02da28bf22d4018832d20ab452cfe0c6a2ce0e2382cd3970b2cd197e92cc663a72c7c665d2c6000622c4f33532c12554e2bffecee2bdfc8002bbf38c12b57f9062b3f4dca2b2ee6b12b03ffa72ae907422adb17f52a838c252a6230c02a5c92ff2a23f4e029ffda8d29e4108d29e3487529dc2a5529c92c4f29bb7521299da084296d635e2904cf2529018c11290187df28e9e73f28e7344628e4f5a428c747de28557edd2839bed827e6ad5c27af3d69274327e32738bc49272ca48627081a182699e792267858ab26668a43265d76572647d3f2264359e62604191425771f2b256155802559c8a3251ff9a0
  | 7, 5 => 0x3abb8bde395d73d2393dcc743901eade390150a338e0563c388b9820386169bc3833d259380135dd37ea356936c2c61036b3e981365c1b033642a91836269e4a361b784d35fff72035eac76035ad2d64356865c83539ee0d3504a78034fd8f9434dc0e5934b1ebf2347ab70e33f4f10c33a2557d3382ae1f337549813352c39633386e2b3315346132f95b23328181fc32385ea93224facd31db9e1631bf4deb3193c220318250eb316384fa312906ef30f34d8830ea050630cb4cad30c187483096061d3052beca2ffe65202fe70c722fa77c282fa0901b2f6a5a242f54374e2f45eb3b2f40cafe2f3605002f3496002ebf4c122ea2529b2e62bb862e5b0b2a
  | 7, 6 => 0x452fd3f844e4184544c5664a44422726442856a043c39038436df6ca434e2aa44345535f42ea671542e5da05428bfec14283469f427d6d00427afdc5426d23c9426384a34251943e4234e40241ee1c4e41dca50e41ba6c90413e9ec7412ec884412de94d40e2dda140d2088b40438986403b1c19400fab323fec9e6d3f8ec7693f66c3a93f0028873ec585cf3ebef24e3eb2fc8a3eb17d2b3ea2494b3e9e3d9f3e64f3fa3e43a00d3e4078ba3e16d9033e0eeced3dff59f23de22c653dbcd7213d6d90453d4c1ae43d2f48c03d2edc593cf23fa03cd70c963cabcc2d3c763adf3c6ac7813c6600cc3c3132a73c09677a3bc964ca3b9c97af3b4982753aef7cbf
  | 7, 7 => 0x4e04f6154deb8f024deb255e4dce60824dcd86d54daf738d4d974eeb4d7ce0cc4d6c88044d5c95d24d4045134cb435194ca12d4d4ca055284c83a5fa4c37c6724bec6c984be803844bd794d14bd606374b6418664b4d97c54b4903c74b4226204afb74aa4a77870c4a3d53c24a1e2fb04a07da0049ddea4d49dd75b74991c11b498c6bec494dc8ea491384b748a0f85a485b9b8f48471d164842a79c483633aa4819dac648171bd14800f8fb47fd916947ea749447e6deab47b536f4478b049c4784e9054776b23b472c79c246eb99b446dcc42c4686652545f52fd445ea10404598f8e74588bb00458405e845805f4b4575c7ca45553f88454df6fc45381c64
  | 7, 8 => 0x580bbd9557ef206b57eebc4c57d39ac257cfe6d457b3b76857973c495761663a57542c31574a2e1a56d92d1d56b5173b56b3e7e0567f2d7855eca32755e5f96d5596417f556ef3b354ff352254c5c3a154adaf955497707f549072755476faa35462dc16543b8d5a54340bc05432c2115402e19b53fe502253da855c53d021ab53ba1c8253b93c00539ee2765392541d536a91e25357a39c53416915533f520a532dee84530a146a52bede4352b0354c5275974e523ac7af5230629b51faa84251bd311251bb169f518effe45172d670514ae5235127d96850d1b4cd500047f24fdc9dd44f9b58fd4f56b0d64f475a144edfaee24ec9f5e44ebf7f264e649101
  | 7, 9 => 0x62750143627109ae6236c44d622700646205ebd861e7721761b8fef361b207b2619bbb0c6101f15c60c2b5c860b1a4a160ab469e6083448560171ebd5ff834195feaad155fd8ab745fa1511e5f8d5de55f57bf115f368a445ee1b02f5ec9c80b5ec709475e7a70745e21f32a5e1458e55e0842b65dc02c935d81b6995d78e3785d557ca95d3c35495d378f395d0687fb5cc82cfa5c6f7e7f5c6f06355c51a3b65c40e5725c071ca95be9bf4c5b9ca7bf5b8875b95b72c7095b2f385c5a9e3d925a9addfb5a9269665a6aa0d55a226af15a0cd1305a0910cb59e4753359b96e77598fc8a5595d7527594ce29959489bb9593190ac5843081a5830b5a3581f7268
  | 7, 10 => 0x6df490486df22b9e6dd47e7a6dd475796da979336da1d0876d92bfd56d835fa16d7205746cf2899a6cec92016cb71cf26cae71b66c6c735f6c4a3ae16c3955c36bd7c96d6bc734426bc2002f6b9178b06b7f01cc6b34f9f16b12ba756af45aa56acca3e36ab70fe66a5d6d8d6a2fa1c46a09992e69fa57be69d17f0b69a3cd4069673a656931d89668c8a28a68bb603468b92df76884795d685d432568196025679e9220679d2e7c67626fc16747949566e9484066cce624661cab186617eb9e657748676566451d655879f064e4a61b6482279c647651c36432002464271bc163f6989a63d7187c637cb39063686534630a18df62f2ad8e62c30789629bae85
  | 7, 11 => 0x7b0fbf7b7acfa6757ac9fa527a9013887a33cbf279f31e1879bc33b479a807f879945916796f77757967704c7923b56e790c87ae78c5b32378804a3378756459786ac26e77ed71b477be71ec77311d3476e2099a766a6605764d160f762c3d857610b796758df98c754e146e75336791751052f07503930974bdfad9746f70fc7461190d744c28c0743ee0ce73fad5ba73dba243739859d47378819a731dec597318b350728b6a44727c228272723b4772562a0c721be5d9720bcf6a71f0a60171bb6861713c407e708c04e070607915705a60a270509656703d20ac70303bef6ffacb6a6ff9f4c36f7ac8ff6f0d31046e93a4626e843f0f6e6c0d696e026f15
  | 7, 12 => 0x84219e82840071208395fa12833ce7a083337b9383134f62830c0e6282efcd1082cf0947828287ca82649a208255a15a8250d81882483f678218446381c1eef581a40185817b5ce48168d1ec816145a28142ead881141d2981123de180e6c36080b0ace980b06233809a2239803791287fefb15a7fbbfeb07f6653577f570ff07f273ed07f19fcc57ebd748f7ea358697e836c017e5eea247e59516f7e581edc7e36f1407e0913087de7de3b7dd0fff87dbea5f77db005917dadb6747d96e0037d7f39fa7d595e407d58310d7d13eaf27d0d2faf7d0061bb7cff4c067cf068a87ce0a9cc7c71808a7c09507f7c06d0a07b6690d07b643d287b3c52347b205a2c
  | 7, 13 => 0x8e51afca8e112fb38deb1aab8dc931fe8d3c171e8d391bff8d2b7cd68d2739828d1a424e8ce27afb8cadea3e8c85d2718c54985a8c4661908be6761c8b71a4718ae13be38a891d648a36db3189fc154189f3052f89b3c79a898c180c8973e9a489717e808959ec9e890a3ec588f805f588dc4f8288d0d839889e29b888816c498876fd14884a06e7884634b0883da61f880cee86880948ff87ef607b87b2204c87a8c8a6875cc5a7875bae1686e9adc28698f625868b433b8687d54986798d9d861c2e0f85fcbcd385eadf0485c8c0fd851263eb84f56da284f1a8d884eb44ee84deea4584bc4dc284b54a5f8498df1c848f9194847892e4845e76be84289c5e
  | 7, 14 => 0x9b78c7539b7673659b5a5bf79b1fd6049b0d9c679aa4855f9a74c3bf9a71029c9a5d01ff9a552cae9a383f6a999572f6998c1a00998905879980fa6c984822e49757991a97462e2197457b0a970c7314970011f096c9241496c84868969f2afe965eaf39961a947895ffada995aa98819596f355957ed42b9575994b95738f3a946084ed93e0da4193da54a193921dff937bc7e493646bf09329b468928f37499248a43491eef7d391e919b991d10b0191bbdcff91b934fc91945fd9917a4b4e914fc5009144f39b912e894791238f3e90faa972907799549063591e9033c7bb8f6d2afa8f4736618ef38f198ebddac68eb7a4f68eb62a0d8e765a8e8e756af4
  | 7, 15 => 0xa4dddfcfa4d55030a497090fa49337c9a454e127a44f2b4aa44775c2a40dcb03a4086663a3f43a8ba3b43106a3a292e9a36da1b9a31f8dcaa30fcab5a2feb719a2d7f20ba2c9a55ca20951b7a1ff4b3ca1e98882a1c4a359a1bba7cca1805d3ea13221a4a117e473a0fc0317a0c698b2a00816c69ff4d8319feabf7b9f8d98769f7181e09f5e27cd9f2dd7079ecfa8da9eb66e449e9673539e5a14da9e57715f9e5494c79e3579fd9e2701e89e176ecb9e0b91d79e0341399df5cf459dbfc3e49d833d0d9d6834e89d1cd3b69d12b76f9cfce74e9cc42ee09cbd756f9cbc98229ca0039b9c8253ef9c6159889bdba5659bd8e9f99ba634639b92527f9b7fba93
  | 7, 16 => 0xaeb1f0d4ae996afaae86b496ae322b3fadf88a58adcaebecad5428b2ad4d9ebcad3439d3ac9d4b7eac82173dac65e7a8ac5bd2c7ac564c50ac2c6002ac132a3dabb90372aba21d90aba20c32aba17a17ab992b85ab8d39dcab392a54ab2fb116ab2b35feab05ec51aafffa6caaf7b587aa94cd84aa9420a4aa3945d7aa1d5a1ca9ff50dfa9f54c86a9e134e3a9db4af4a9ac6137a92d2baba8b0567ea8994e10a88f0d86a86b4b78a868787fa8651b91a8472532a82e5aaba7c9973aa7a959eca73eb1aba71f4004a6eefa16a6c5ca76a6b7216ca681b707a647fbd9a638dc61a616e4bfa60106a0a5fb676fa5f962d5a56f79faa5577d20a5131d6fa5037e37
  | 7, 17 => 0xba1fafb0ba0d184db9b383c1b951b987b9113bbdb908a40ab8f1c043b8e17e1bb8d0c4b4b8ced7c7b8c50f40b875425cb84bc6d0b846c6edb8326cf4b792de14b78e6097b754e947b6d3c395b6c80653b6c19e31b6a0808bb5e996d6b5c9bb84b5c10d88b5b165e7b5a4d64fb5a1662ab56f331db55bb435b54488cab53e23dab5371cfab530286ab51290e2b5100330b50b2473b4cbe86fb4b41887b47928f6b3dd09e5b3370593b32dd002b2c13eabb2789a5bb2115aa0b20a6775b1c24a7fb1a32fb5b17cad53b13fee63b1227ec1b1144080b0eb5c7fb0b93c27afbc9eafafa095e0af9c5338af78afc3af750a15af44ccefaee51bb2aedcd46baecd5a69
  | 7, 18 => 0xc4aab6ccc4a55fa2c4972eefc47e3942c4198dc8c403ad38c3d0f86dc3cfae4fc3aba13ac39c7124c37cf984c3246cf4c2ac51bfc2a30e25c25b691bc24e5a2fc2392c1fc220d8d2c1ef4465c1dcdf04c1d96180c1d8c557c19b8a6cc1894602c17e92afc1609695c1322c55c11ae565c0f11e14c0c99b53c05b6139c047c27ebff2a1a9bfb8d8f8bfb67be1bf6b2baebf57f4fcbf4e00cbbf40bc43bf16cc31bebb03bdbe8be309be75521abe1065d6bdf6d7c0bd816734bd492427bd13b98abd0e7074bcf52ed7bcb49530bc8cd5b6bc7cbc86bc315068bc21c0afbbf8801ebbc864ccbbc40b66bbc3745abb83c426bb34bab4bb3418a8bace1b3bba8f6dd0
  | 7, 19 => 0xcf64d7cccf407144cf363497cf1008b0cf007eb0cee5fbffceb75b5dce860bb7ce70edc0ce638dd7ce4da72fce26e691cded8847cd88a925cd886acdcd2dcdf1cca371dacc9c318dcc669e25cc660926cc5c9d4fcc446739cc057ca9cbc5e90bcbaf31f0cb37e1d1cb214f4fcb1388dccaf61bb6ca8794b4ca7fe95aca483f32ca1b98ddc9911ba5c96a27d9c952a32ec945605bc90df1b9c8c84686c8c44279c83e3575c825cba5c813aa97c7d6f5bac7adb006c7acca24c7a59af4c7778c84c6e41e55c67ed741c5e44d54c5d9fc4ec5d810bac5687563c56630fac55a2346c5464492c537b917c5330afec5321e52c53154c8c5049210c4d47b91c4c92326
  | 7, 20 => 0xd9ec8cf9d9e4c081d9c529f5d969bdaed9521e35d8d29febd8c02ba6d8b84927d8b3a6c1d82d9777d8114532d80a149bd7fcaa73d7d4e6b9d7b888aed79fc674d72631afd70242c1d6dfe4e7d6cee20ad682427ad654ba97d61d082dd600bbaed5fe0f03d5d24e4ad545c405d4e71ac7d4c61c2dd4944f59d475fa2fd46a395dd43ee6d4d40d082cd3e17c61d3cffe8dd3c5372bd3b13f3bd39f0defd39c51fed31ed56bd2deebe0d2bf91f9d2ba8ec5d295f810d28a48fcd263a3ccd2514c02d240b5b8d1d9204fd144a0a0d0f9b3c2d0dc7e4fd0d19668d0cd38b1d0563805d045cd86d0344fcdd02cc86ad008803ecfce2b98cfcce651cfa4cb5dcf765337
  | 7, 21 => 0xe4a4eb30e485ba91e43165f4e4205b86e401dd14e3818e94e36622a8e353a926e329c42fe2e37376e2e25028e2a5312be2690cf4e2279065e2134819e2079320e1e899f6e1d46842e13cfe9de0e5c152e0df838de0cb4e32e08e32fbe02fe6a6e0277a65dfdd4bbcdfc005fcdfa25f33df7434b4df6be908df6a9961df58acbddf564744df358e02df0dc7fededfcd84dea88205de50faa1de2ff72ede096a95ddf24ff3dd777b33dd6ea5dadd3d3700dd17d239dd018e73dcf620c1dceecd67dcc2863adc9f5b07dc198727dc16dd87dbb49797dba99926db87ebc1db8792ffdb71c8ebdb57c61adb357291db2e107ddae8fa02daa84752da880b28da222d67
  | 7, 22 => 0xeed5d4fdeebbc534eeaa50fcee9f484bee937b89ee5d5774ee587d50ee573222ee42a838ee0f2c2aee0badebedbdd211edb1d2a7edaa811fed4a3ecaed22a832ecb0f16ceca9b022eca061deec74205eec1a55b1ec0c0acfebc656c8eba6de57eb936030eb8c765feb477ce2eaf3ab7deae07d5beab89a10eab07953ea55b66aea4dbb54ea381830ea2c7e8ae9d2a346e9685b51e9608915e8b96856e87e4c4ee8551ca6e83b6323e7f9ecdfe7d97a98e7ce666ee7bf7392e7014dfae6d61eabe6c11eb9e685ffaae668c321e627e114e6264571e619fd63e603d098e5f107d1e5d3c32de5abbc3ae5a4353ce592816be580e850e56bc6ade4d7559fe4b3fc33
  | 7, 23 => 0xf929c5dcf905cab7f8e60afef8d54773f8aa079bf874c9fbf85e3bcef85763bff838a23cf7fd7f57f7db01daf7cb9982f7ae3510f780c77cf76ec7a4f70fa131f6ba9977f6b2e08bf6819ca5f5ef30d3f5c805f0f55cc17ef55b6da7f523895df4f61812f4dc7dbaf4cad83af4c4b163f4b52652f49dd205f4959a9af48dc47df46e1d1ff44badfaf412e784f373d2a8f3667e36f345da00f3412ecff2f19ae5f275d383f264f621f2536c16f2426102f23eb278f23e7812f2366f09f1ee5b8bf11a2739f0dc726cf0b3b958f0934123f06eead0f00bec8af008d9a9efeb3a30efd50b66ef728f91ef55f99cef3d1e8fef085f30eefe3d26eefdf988eee42dfd
  | 7, 24 => 0xffe836c7ff797c13ff76e918ff4bb2c3ff32a2fdff27f417ff0e5f39fedb5971fec11671fe8e9fb3fe2f774dfe2588abfe213fb4fe1ab7c0fdd7a6affd9c6aa0fd9b6b34fd3d5f87fd3cf676fd1521c2fd0886c5fcd3c5d1fc792c06fc6db308fc67ec09fc5978d2fbc92630fb914d86fb8189c6fb5e3d05fb44f4a7facdec7efa157eacfa0eb0fffa06cc4ff9f3480af9b12052f992519bf9867827f96f133ef9573119f94729ae
  | 8, 0 => 0x1c4397801b5837d81b23c1681a80a4a91a69146e19cec221194af0fa191da05119056fde17beeb92179e92531783eafc168f19c1166078f4165c071915ecdf7b15c9f8f414e4c638144d75e4143b447a13e03d4013d5d67113b0aa6913525e1412f6841612afea601203cd3d12034bf41134d98b10fb98ac10cf47f7105fae6e100673930e5087eb0e0815b50c6a0e1c0c5d09e50b0609310a7c280e0a1fa6d609de22d109c00ece0959750709362f25090539cd085d45d508132e7707db97c8072f7f9a0703f3cf06d3b6a90681adb405dedabf0455b239040b5797039fa6b502c61e3b0207384501701e9d0163536b01203cb50067243900274461000825aa
  | 8, 1 => 0x32c6f1313271372f326090e231b11721316461b03158e5f7315793513148001930f8a76830290db42fd2b83c2eeb9d9e2ecb0af82ecb07db2e8161812e5ad0f42e1d54c32de250752d9c2f0a2d5db3a82d4e2c012d194d4a2d137bb42c54b4db2c07c3d52b6edaf12b61d0852b1fd4852a68cb132a23fcd82a134ad929cf964b299e18fb2946da2728e43b1e28d33cda28c93b4a27dc96a026516308263c19f42603f20d25eb3ab625cf8ed225050bbd24582c8423d4433c23c8f7f122a83ace2276c64522643afd211ed87820d53b2f20d44a152073dbac1fdcceb81f7a0c981f233dd11f1de2f31ee09f861ebe6d631dedaf2f1d6cc1251d29cf891cf51ab4
  | 8, 2 => 0x4729fcca465611ed462e36a14553225e455186bb454ab35b451c491b451304ac44a1f912446905d6431145a443007ac44210a9cf41dca50e41bedf38416b83fa41579f7d4129e34b40fbaa5140bb7374405751c53ff68f7c3fb6052e3fa2db913f6bf1183f3c68383ea9d6383e95daab3e8e344a3e70b6583d5b38783d156d413c9cdd8f3c82caf53c72e43a3c47a3c83c1a0eb13b7a38d33b6409d33ab903833a5d6d8d39a231d3394fb8b4394f0793392c4c5d38fa1ff638b59803379bce513758d8c136703f89362d840b360b263135fd66493539ee0d351f4ba535099d5034fd8f9434f2412834a6bbf3348ca959346df1223415ef493380ffa7331bd8e2
  | 8, 3 => 0x5aec5f875ad63cb15abc8ed05ab1743c5a659f515a4f1bf45a3189ca598a1078595bcad858d9d41758afec95587c401157a2648957897d1856f6dacc56cab36256bc14ea5628883b555817c955229a3554faa4b65497707f546451005398c6f2536d36bc53580fea53203740530624a652f4ce4052d9dbb352c7434052877815526dcb4f5259d3f651e8ca4851b693ab5193eedc5169f3c25148bef550cbe8454fd860234fd261444f67b15a4ef8d9b44d7b386b4d654bd94d6518eb4d625a1e4d5b0f1f4d2c78994d0926484c976bcf4bda97b44b8cf7014b7de2204a80849f49d14abc48c49ed048812873485d335648262bfc47aeab82479eb2bf4747e7a8
  | 8, 4 => 0x6c6fb5386be59fe46bc50eb06ba5f3e66ba28d866b6945db6aad1ab56a865dcd69f7689d69a020e96990f250698745fb68cac957686b79bd67d1ec95679d2e7c66a00faf6633c4bb66337e2b661c891c65cf86ba65c297b665b7cff065a9e55465a3f96a6589e6d0657e3cb1655ad617648b31c7638c7ff9630983e06256236e6252acaa623d59bb61c4ca0961aab76f619d587e6151ec7461437d3a60de9ed75ffebdc45fe8db155fdbcaf95f42f66a5ee1b02f5ed814615ec0a0d45e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d220a4f5cf92bd15cd9d4965ccd19515c5a729c5c09abb45be9bf4c5b77f64b5b4e31865b104e755b03cc9f
  | 8, 5 => 0x7e5546467e439ce07e29b6107e29734e7dbe67387caee35a7c64df8a7bf5a68f7be224367bc5fc4b7b71e4607b6994847b4f81ea7a915ed17a73dcc57a4a86af796de2c7790c87ae78bbf1df78684b4e7824a817781bbe88781b5a2d77d546257761408c775fe21d7718055976ce82737656ba3b7610422375d9148e75ae762f757c98e97432ac4a73effae773d6544573c806ee739aba4d736600f472ddcc4d723112c271ed8a3971d18b37712eded371246430709007b3702538917014b70e700d6a296ffb47d66fe334a96fc23a426f7703606e9f6f316ddf9bf86ddf391b6dc9ac696db8b9526d9049156d7021b16ce1db266ccba2d86c9dac1a6c723022
  | 8, 6 => 0x97c1956c97a08bf09749932f973ed5bb971b78fa971576b396bfd52d95f6170294be327a948b2054943c37c09422854893ef512a936e5d7d924c0e4492251e76913ca0a890bb5efa9089b0019016997d8feaa4688fd5b8278fb8059a8e9eb3de8e51afca8d7050208d2ca4e58cf9d90f8cf5db518ca08ee28c2c63ac8bf9ac1f8bd5dd3d8b313f378b1197d98a80765f8a59084f8a31c075890870db887fc3178870e3ea882cc929873abcfc873a781287229b29869920c38679d8ee863e8dca85618e7785096e7584554d61843c13038379858d8335bccb82912c538269d1828245fc6c81a0fddb81825f16815e91d780761e00805cdfa17f4e6f717e66cd0b
  | 8, 7 => 0xad512624acd12ef0ac857047aba938e9aba72f48ab8d39dcab8343f3aaab0016aaa5def9aa913bfaaa8f5ebaaa2928b5aa048108a9167427a8836763a81a4110a787170ba7451c10a69ea38aa676e48fa6132c8fa53e5d47a5131d6fa503ab16a4dddfcfa44f8f04a3bc95ada2dc573ea2856c09a22ad984a1227608a0580e3aa01ea3699fdffdca9f665d639e80c2f39e7fde839e6b37349e57715f9ddc40279d7dd3be9d74f3089d5b548d9d4346a79d1ccf2c9c8471599c702a6a9c5450049bdba5659b2729919af4a6149ac5a49b9abe4f199a74c3bf9a6fb1559a24df759a1ae87b99f35381999d40fd99563c299953801d988a940b9856c76d980b9786
  | 8, 8 => 0xbfa849dfbe91cc00be9151c1bdab94d2bd29a123bcfc50b1bcfa3e40bceb6dddbcb47917bcb08eaabca76cc7bc61b383bc493651bbec2fc5bb73ec4ebb4b2d4bbaf6b536bad4500ebac7e909ba84f501ba7e2584ba6412eaba09eb20b94a71c2b91526ddb8a6039ab873dd03b816bc4ab7f3667ab77b7096b7687b7fb74b13ccb7304f88b6e81122b6c71285b6b87180b6ad522db655f301b55cf615b4e46663b4ca53c9b4c678f3b3a73663b36f1e86b359fd8cb3491b5db3294770b2eae545b2de2e72b2aee19fb270e6dfb1b9b89cb1969067b1835a13b12b8a76b10a55a9b0ba412eb07988ffafdf0f0daf93f7f8af29480eae97cbcaadeac070adb40031
  | 8, 9 => 0xd5785759d513ef94d513864bd4f48d21d4e71ac7d4a2d4acd4a1fb70d4950c5cd395ba5ad33a43c5d303e22ad2ef3c3dd2e7ae7fd220727dd2093797d1bae1c4d1866965d170931fd157a9bfd134612bd0a58c92d0a04b2ccfe6e6c3cfa4cb5dcf83d0f6cf7e006acf2a06eacee4c0d7ce88a557cdfdc547cd6a2309cd1d64afcd1adb1fccaea0ebcca371dacb9ed109cb56f0a8caea6e3dcaa8a944ca30b375ca247a61c9a9074bc95ae30ec93813c2c92832a7c8056c20c78ef939c74fc98cc749d4ecc6fce2b0c5d12534c550af1cc4c3a943c44606acc3c94e1ec397ce49c25b793ec24a4dcbc2054b3fc1c7c6d9c1162fb5c0b1d38bc01f313fbffa6377
  | 8, 10 => 0xeb6e52dfea35130de9b0e5b2e98d012ee8d3dd55e8327a9ee8083267e7ee5fdde7ab06f8e7a23e5ee6c9add1e6b6c017e61bc707e60659a2e5b3348ae591dc4ae548998ee5439b84e4fa4eb6e4ee52bee48b24f7e3e7eb29e3db6be9e39c45fae2079320e1b418c1e1424fc0e02ff8c6e0197569dffc3c88dff6d8e6dfdc66f4dfdbee33df7e4a35df632782df333469df3041e7deea97d0ded08536de2863bfde1a2cf5dd999779dd836026dd2676c2dcdb46dbdb9cc1d4db8792ffdacbd15ada67937eda3bba91da117184d9997548d980a4dad92f797bd909a4cbd8bf007fd8a058a1d76b586dd7575791d744e4e4d7202886d6901927d64c5e49d6324223
  | 8, 11 => 0xffdd1f43ff42f187ff27f417ff1600c5fea82cddfe27bbcafe1aa226fcfd74c7fc566e63fc53be82fc481500fbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8cfa3b72c5f9305a69f88aecd1f855826cf83aaf27f8213c27f7e6fda7f7cd2e3af7705476f6ba45b7f65a6128f5fca222f5d284e5f589f083f4e5aef1f4abbd70f4985f28f43ab31cf412b20ef2d80fa1f2301733f1551f9cf0cb414af062e301effe5403efd70c9eefced22eef56e089ef463ff4eef0d408eee682d4ee9ef714ee573222ee43f5cfeda38237ed87fde6ed529dd5eb9a0147eb96dffc
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2c2f82f95b777c4cfb398956eac905a35aa83b7faa4f402a5904481bd8e70a8f4867a875885e9baae7be7163e6992b6f74d8b8bdc475dbbe84328eb013d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000ffffffff00000000f0f0f0f000000000fa00fa00fa00fa00f000f000f000f000ffffffff00000000ffffffff00000000ff00ff00fa00fa00f000f000f000f000cccccccccccccccccccccccccccccccc0000ffff0000ffff0000ffff0000ffffffffffffffffffff0000000000000000
  | 0, 1 => 0xf000f000f000f000f000f000f000f000ffccffcceecceeccccccccccccccccccff00ff00fa00fa00fa00fa00fa00fa00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00f000f000f000f000fa000000fa000000fa000000fa000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccc800ccccc800ccccc800ccccc800
  | 0, 2 => 0xff00ff00ff00ff00ff00ff00ff00ff00fefefefefefefefe000000000000000005ff05ff05ff05ff05ff05ff05ff05ff33333333333333333333333333333333ff00f000fa00f000f000f000f000f000fa00fa00fa00fa00fa00fa00fa00fa00ccccccccccccccccc0c0c0c0c0c0c0c0ff00ff00fe00fe00f000f000f000f000
  | 0, 3 => 0xfa00fa00fa00fa00f000f00000000000fffffffffffffffff0f0f0f000000000ffffffff000000000000000000000000fa00ff00fa00ff00f000f000f000f000feccfeccfeccfeccccccccccccccccccfefe0000fefe0000fefe0000fefe0000ff00ff00ff00ff00f000f000f000f00000000000ffffffff00000000ffffffff
  | 0, 4 => 0xfefe0000fefe0000f0f00000f0f00000ffff0000ffff0000f0f00000f0f00000fafafafafafafafa000000000000000001ff01ff01ff01ff0fff0fff0fff0ffffffffffffffffffff000f000f000f000fa00fa00fa00fa0000000000000000000000000000000000ffffffffffffffffffcccccceeccccccffcccccceecccccc
  | 0, 5 => 0xeeee0000eeee0000eeee0000eeee0000f000f000fa00fa00f000f000fa00fa00ff00fa00fa00fa00f000f000f000f00000000000ffffffff0f0f0f0ffffffffff000f000fe00fe00f000f000fe00fe00feccccccfeccccccfeccccccfecccccc00ff00ff05ff05ff0fff0fff0fff0fffff00ff00fa00fa00ff00ff00fa00fa00
  | 0, 6 => 0xff00ff00ff000000ff00ff00ff000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffff00000000000000000000fafa0000fafa0000fafa0000fafa0000ccccc8c8ccccc8c8ccccc8c8ccccc8c8fffffffffafafafaf0f0f0f0f0f0f0f0eeeeeeeeee00ee00eeeeeeeeee00ee00ffccccccffccccccffccccccffcccccc
  | 0, 7 => 0xcccccccccccccccccccccccc00000000fffffafafafafafaf0f0f0f0f0f0f0f0f000f000ff00ff00f000f000ff00ff00fafafafafafafafafafafafafafafafaff00ff00ff00ff000000000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffff000000000000ffff000000000000
  | 0, 8 => 0xfff0fff0fff0fff0fff0fff0fff0fffccccccccccccccccc800c800c800c800f0f0f0f0fffffffff0f0f0f0ffffffffffffffffccccccccccccccccccccccccffcc0000ffcc0000ffcc0000ffcc000000ff00ff00ff00ff00ff00ff00ff00ffaa00aa00aa00aa00ff00ff00ff00ff00ff00ff00aa00aa000000000000000000
  | 0, 9 => 0xffffccccccccccccffffccccccccccccfecc0000fecc0000fecc0000fecc0000fff0fff0fff0fff0f0f0f0f0f0f0f0f0ff00fa00fa00fa00ff00fa00fa00fa00ff000000ff000000ff000000ff000000cccccc00cccccc00cccccc00cccccc00fafafffffafafffff0f0f0f0f0f0f0f0ff00ff00aa00aa00ff00ff00aa00aa00
  | 0, 10 => 0xfa00fa0000000000fa00fa0000000000ff00ff0000ff00ffff00ff0000ff00ff0f0f0f0fffffffff0f0f0f0fffffffffffff0000aaaa0000ffff0000aaaa0000ffffffffffffaaaa00000000000000000ff00ff00ff00ff00ff00ff00ff00ff0fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f000000000
  | 0, 11 => 0xfafafafafafafafaaaaaaaaaaaaaaaaafa00fa00fa00fa00fa00fa00aa00aa00f0f0f0f0f0f0f0f0f0f0f0f000000000ff00f000ff00f000f000f000f000f0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffefefefefefefefef0f0f0f0f0f0f0f0ee00ee00ee00ee00ee00ee00ee00ee00fffffffffa00fa00fffffffffa00fa00
  | 0, 12 => 0xfefefefefefefefefefefefefefefefefafafafafa00fa00fa00fa00fa00fa00fffffffffefefefef0f0f0f0f0f0f0f0fef0fef0fef0fef0fef0fef0fef0fef0ff00aa00aa00aa00ff00aa00aa00aa00f0f00000f0f00000f0f00000f0f00000eeeee0e0eeeee0e0eeeee0e0eeeee0e0cccccccccccc0000cccccccccccc0000
  | 0, 13 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0fffafffafafafafaf0f0f0f0f0f0f0f005050505050505050505050505050505ffffffffaaaaaaaaffffffffaaaaaaaafac8fac8fac8fac8fac8fac8fac8fac8ffffffffffff0000ffffffff00000000fe00cc00fe00cc00fe00cc00fe00cc000000000000000000f0f0f0f0f0f0f0f0
  | 0, 14 => 0xfffffffff0f0f0f0fffffffff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f00000000000000000ffff0000ffff00000000ffff0000fffffa00fa00fa00aa00fa00fa00fa00aa00fffffa00fffffa00fffffa00fffffa00ffccffccaa88aa88ffccffccaa88aa88ffffffffffff0000ffffffffffff0000
  | 0, 15 => 0xeee0eee0eee0eee0eee0eee0eee0eee0cccccccccccccccccc00cc00cc00cc00faaafaaafaaafaaa0000000000000000ffffffff00000000ff00ff0000000000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffa00fa00fa00fa00fa00fa00ccccccccccccccccc8c8c8c8c8c8c8c8ffccffcceecceeccffccffcceecceecc
  | 1, 0 => 0xff00cc00ff00cc00ff00cc00ff00cc00ffff0000ffff0000000000000000000000ffffff00ffffff00ffffff00ffffff00000000000000000f0f0f0f0f0f0f0f00ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fff000000aa000000ff000000aa000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | 1, 1 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee00000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ffeee0000feee0000feee0000feee0000ffffffff00000000fa00fa0000000000fa00fa00fa00fa00fa00fa0000000000fffffffffafafafafffffffffafafafaffffffffccccccccffffffffcccccccc
  | 1, 2 => 0x505050505050505fffffffffffffffff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0fafafafafa00fa00fafafafafa00fa00fff0fff0aaa0aaa0fff0fff0aaa0aaa0ffffffffffffffff0f0f0f0f0f0f0f0fff00ff00fa000000ff00ff00fa000000ffff0000ffff0000ff000000ff000000fa00fa00fa000000fa00fa00fa000000
  | 1, 3 => 0xaa00ff00aa00ff00aa00ff00aa00ff00eeeeee00eeeeee00eeeeee00eeeeee00fafffafffafffafff0f0f0f0f0f0f0f0fafaaaaafafaaaaafafaaaaafafaaaaaffff0000cccc0000ffff0000cccc0000ccccc0c0ccccc0c0ccccc0c0ccccc0c0f0f0f0f0f0f0f0f0f000f000f000f00000000000050505050f0f0f0f0f0f0f0f
  | 1, 4 => 0xfffffffffaaafaaaf000f000f000f000fafafafafafafafaf000f000f000f000ffffffffffccffcc0000000000000000fa00fa00fa00fa00ff00ff00ff00ff00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000ffffffff00000000ffffffff0000ffff0000ffff0000ffff0000aaaa0000ffffffffaaaaaaaa0000000000000000
  | 1, 5 => 0xfafafafafafafafaf0f0f0f0000000000f0f0f0f000000000f0f0f0f00000000fe00ee00fe00ee00fe00ee00fe00ee00f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0fff0fff0fff0fff0fff0fff0fff0fffefef0f0fefef0f0fefef0f0fefef0f0ffff0000ffcc0000ffff0000ffcc0000f0f0f0f0f0f00000f0f0f0f0f0f00000
  | 1, 6 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000fffffffff0f0fffff0f0fffff0f0fffff0f0fa00c800fa00c800fa00c800fa00c800ee00ee00ee00ee000000000000000000fffffffffafafafa0000000000000000fa00ff00fa00ff00fa00ff00fa00ff00ccccc000ccccc000ccccc000ccccc000
  | 1, 7 => 0xffffffffaaaaaaaaffff0000aaaa0000ff00ff00fa00aa00ff00ff00fa00aa00fffffffffafafafafafafafafafafafa0f000f000f000f000f000f000f000f00ff00f000ff00f000ff00f000ff00f000faaafaaafaaafaaafaaafaaafaaafaaaff00ff00fa00fa00ff00ff00aa00aa00f0f0f0f0fefefefef0f0f0f0fefefefe
  | 1, 8 => 0x33ffff0033ffff0033ffff0033ffffffccffccffccffcc0000000000000000ffff0000ffff0000fa000000fa000000ff00ff00aa00aa00aa00aa00aa00aa00fff0fff0faf0faf0f0f0f0f0f0f0f0f0f0f0f000f0f0f000f0f0f000f0f0f000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000f000f00000000000
  | 1, 9 => 0xff00ff00fe00fe00ff00ff00fe00fe0000000000fafafafa00000000fafafafaff00ff00ff00ff0000ff00ff00ff00ff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0cccccc00cccc0000cccccc00cccc00000101ffff0101ffff0101ffff0101ffff01010101010101010f0f0f0f0f0f0f0f00ff00ff55ff55ff00ff00ff55ff55ff
  | 1, 10 => 0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffa00f000fa00f000fa00f000fa00f00000ffff0000ffff0000ffff0000ffff00ffffcccc00000000ffffcccc00000000fffffffffefefefe0000000000000000ffccffccffccffccccccccccccccccccfa00ea00fa00ea00fa00ea00fa00ea00ffffffff00000000fafafafa00000000
  | 1, 11 => 0xff00ff00ff00ff0fff0fff0fff0fffffffffff0000000000000000ffffffffffffffffffffffffffff0000ffff0000fe00f000fe00f000fe00f000fe00f000feeefeeefeeefeeef000f000f000f000ffffffffffffffffffffffff00000000f0f0f0f0f000f000f0f0f0f0f000f000fff0fff0faf0faf0fff0fff0faf0faf0
  | 1, 12 => 0xff00ff05ff05ff00ff00ff05ff05ffff00ff00ff00ff00f000f00000000000ffffffffffff0000ffff0000ffff0000fffffffffffffffffa00fa00fa00fa00ffff0000ffff0000fafa0000fafa000000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0
  | 1, 13 => 0xff00ff00fa00fa00ff00ff0000000000fffc0000fffc0000fffc0000fffc0000cccccc00cccccc00cc00cc00cc00cc00ffff0000fefe0000ffff0000fefe00000000ffff0000ffffffff0000ffff0000ffffffffee00ee00ffffffffee00ee00ff00f000fa00f000ff00f000fa00f000ff00ff0000000000ff00ff0000000000
  | 1, 14 => 0xffffffffff00ff00ff00ff00ff00ff00ffffffffeeeeeeeeffffffffeeeeeeeefafffafffafffafffafffafffafffafffefefefefefefefeeeeeeeeeeeeeeeeefffff0f0ffff0000ffff0000ffff0000fffff0f0fafaf0f0f0f0f0f0f0f0f0f0ff00ff00ee00ee00ff00ff00ee00ee0001ff01ff01ff01ff01ff01ff01ff01ff
  | 1, 15 => 0xfafafafa00000000fafafafa00000000cfcfcfcfcccccccccfcfcfcfccccccccffffffffffffffffff00ff00ff00ff0000ff00ff00ff00fffffffffffffffffffafafffffafafffffafafffffafaffffffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffeeeeeeeeeeeeeeeeeeeeeeee
  | 2, 0 => 0xaaaaffffaaaaffffaaaaffffaaaafffffffffffff000f000fffffffff000f000f000f00000000000f000f000000000000f0f0f0f0f0fffff0f0f0f0f0f0fffffaaaa0000aaaa0000ffff0000ffff0000fafafafaaaaaaaaa0000000000000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaa00000000550055000000000055005500
  | 2, 1 => 0xaaffaaffaaffaaffaaffaaffaaffaafffffffafaaaaaaaaafffffafaaaaaaaaaf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0000000000000ffffffffffffffffffffffaaffaafaaafaaaffaaffaafaaafaaafffffafafffffafafffffafafffffafafff0fff0fff0fff0fff0fff0fff0fff0ffffffffaaffaaffffffffffaaffaaff
  | 2, 2 => 0x555555550000000055555555ffffffffff00ff00ffffffffff00ff00ffccffccffccffccffccffccffccffccff00ff00ff00ff00cc00cc00cc00cc00eeeeeeeeeeeeeeee000000000000000033333333333300003333333333330000f0f0f0f0f0f0f000f0f0f0f0f0f0f00011001100110011001100110011001100
  | 2, 3 => 0xf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0faaafaaaaaaaaaaafaaafaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaa0000000055555555ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffffffffcccceeeeccccffffcccceeeeccccfafafafafafafafafafafafa00000000ccccccccccccccccccccccccffffffff
  | 2, 4 => 0xfafafaaafafafaaafafafaaafafafaaaffffffffff00ff00ffffffff00000000fefeccccfefeccccfefeccccfefecccc00330033003300330033003300330033f0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000000fffffffffffff0f0f0f00000000000000000ff0fff0fff00ff00ff0fff0fff00ff00
  | 2, 5 => 0xffffeeeeeeeeeeeeffffeeeeeeeeeeee0f0f0f0f0f0f0f0f0f0f0f0f00000000fafaaaaafafaaaaaaaaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaafafaaaaafafaaaaa000000000000000000f000f000f000f000f000f000f000f0f0f0f000f000f000f0f0f000f000f000ffffff00ffffff00ffffff00ffffff00
  | 2, 6 => 0x1010101010101010101010101010101ffffffffffffffffffff000000000000fafafafafafa0000fafafafafafa0000ff00ff0fff00ff0fff00ff0fff00ff0fffffffffeeeeeeeeccccccccccccccccff00ffffff00ffffff00ff00ff00ff00fffffffff0f00000fffffffff0f00000fafafafaaaaaaaaafafafafaaaaaaaaa
  | 2, 7 => 0xfffffffffffff0f00000000000000000ffffffffaaaaaaaaffaaffaaaaaaaaaafa00aa00fa00aa00fa00aa00fa00aa00fefefefeeeeeeeeefefefefeeeeeeeee05050505050505050000000000000000faaa0000faaa0000faaa0000faaa0000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffff0f0f0f0f0f0f0f0f0f0f0f0f
  | 2, 8 => 0xffff0f0fffff0000ffff0f0fffff0000fafafafaeaeaeaeafafafafaeaeaeaeaf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a000000000fffffffffffffffffffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc0000000000000000aaffaaffaaffaaffaaaaaaaaaaaaaaaa00ff0fff00ff0fff00ff0fff00ff0fff
  | 2, 9 => 0xff00ffffff00ffffff00ffffff00ffffffffffff00000000ffffff0000000000fcccfcccfcccfcccccccccccccccccccfefeeeeefefeeeeefefeeeeefefeeeeeffffffff00000000ffff000000000000ff00ee00ff00ee00ff00ee00ff00ee00f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a00000ffff5555ffff0000ffff5555ffff
  | 2, 10 => 0xaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaaf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f011111111111111111111111111111111ffffaaaaaaaaaaaa0000000000000000ff00ff00ff00ff00ff00cc00ff00cc00
  | 2, 11 => 0xffffffffffff0000ffffccccffff0000fffafffafafafafafffafffafafafafaf000f0f0f000f0f0f000f0f0f000f0f0ffff0000ffff0000ff00000000000000f0f0f0f0f0f0f0f0ffffffffffffffffff00ff00ff00ff00fa00fa00fa00fa00cccccccccccc8888cccccccccccc8888aaaaaaaaaaaaaaaafafafafafafafafa
  | 2, 12 => 0xfcccccccfcccccccfcccccccfccccccc05050505555555550505050555555555f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0ffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff00000033333030333330303333303033333030f0f00000ffff0000f0f00000ffff0000
  | 2, 13 => 0xfff00000fff00000fff00000fff00000fafafafafafafafaffffffffffffffffffeeffeeeeeeeeeeffeeffeeeeeeeeeeffaaffaaeeaaeeaaffaaffaaeeaaeeaaf0f0f0f0f0f0f0f0f000f000000000000f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3fffffffffffffffffcccccccccccccccc00ff00ff00ffffff00ff00ff00ffffff
  | 2, 14 => 0xfffffffffafafafaaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaff05ff05ff05ff05ff05ff05ff05ff05ffffff00ffff0000ffff0000ffff0000ccccccccccccccccffffccccffffccccf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0000000000000000000ff00ff00ff00ff33333333333333333030303030303030
  | 2, 15 => 0xfafa0000fafa00000000000000000000ffffffffeeeeeeeeaaaaaaaaaaaaaaaafaaaaaaafaaaaaaafaaaaaaafaaaaaaa0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0afeeefeeefeeefeeefeeefeeefeeefeeeffffffffeeeeeeeeffffffff000000000000000000ff00ff0000000000ff00fffafa0000fafa0000aaaa0000aaaa0000
  | 3, 0 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cffffaaaaeeeeaaaaffffaaaaeeeeaaaa00ff00f000ff00f000ff00f000ff00f0ffffffff00ff00ffffffffff00ff00fffafafafafafafafafafafafaaaaaaaaafefeaaaafefeaaaafefeaaaafefeaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa
  | 3, 1 => 0xf0f0f0f0f0000000f0f0f0f0f0000000fafafafafafafafafafa0000fafa0000aaaaffffaaaaffff0000000000000000ff00ff00ff00ffffff00ff00ff00ffffffffffffaaaaaaaaf0f0f0f0a0a0a0a0faeafaeafaeafaeafaeafaeafaeafaeaeeeeeeeeeeeeeeeeffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 3, 2 => 0xffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000fffffffffffffffffafafafafafafafaf0f0f0f0f000f000f0f0f0f000000000aaaaaaaaaaaaaaaaaaffaaffaaffaafffff0fff0fff0fff00000000000000000ffccffcccccccccccccccccccccccccc000000000f0f0f0f0f0f0f0f0f0f0f0f
  | 3, 3 => 0xf0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3aaffaaffaaffaaff0000000000000000aaffaaffaaffaaffffffffffffffffffcccccfcfcccccfcfcccccfcfcccccfcfffffffaaaaaaaaaaffffffaaaaaaaaaaeeffeeffeeffeeffeeffeeffeeffeefff000f000f000f000f000f00000000000fafafafafaaafaaafafafafafaaafaaa
  | 3, 4 => 0xffff0000ffff0000fcfc0000fcfc000000000000555555555555555555555555000000000000ffff0000ffff0000ffffffff0000fafa0000ffff0000fafa000000000000ff00ff00ff00ff00ff00ff00ff000000ffff0000ff000000ffff0000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 3, 5 => 0xffffffffffccffccff00ff00ff00ff000000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaafa00fa00aa00aa00fa00fa00aa00aa00ffff0000aaaa0000aaaa0000aaaa0000ccccffffccccffffccccccccccccccccaaaaaaaaaaaaaaaaffaaffaaffaaffaa
  | 3, 6 => 0xffffff00aaaaaa00ffffff00aaaaaa00aaffffffaaffffffaaffffffaafffffffffffffffffffffff0f00000f0f000000000000011111111000000001111111100000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000ffffffffffaaffaaffffffffffaaffaa
  | 3, 7 => 0x5000500050005000500050005000500ffff0000ffff0000ffff0000cccc0000ff00ff00ff00ff00ffffffffffffffffccffccffccccccccccffccffccccccccaaaaafafaaaaafafaaaaafafaaaaafaf00ff00ffffffffff00ff00ffffffffff333333003333330033333300333333000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
  | 3, 8 => 0xfafafafafafafafafa00fa00fa00fa00faaafaaafaaafaaaaaaaaaaaaaaaaaaafafafafafafafafafafaaaaafafaaaaaf000f000f000f0000000000000000000aaaaaaaaaaaaaaaaffffaaaaffffaaaaff00ff00ff00ff00ff000000ff000000fafafafafafaaaaafafafafafafaaaaaffffff00ff00ff00ffffff00ff00ff00
  | 3, 9 => 0xf0f0f000f0f00000f0f0f000f0f00000feccfeccfeccfeccfeccfeccfeccfeccf0f0f0f0f000f000f000f000f000f000ffeeffeeaaaaaaaaffeeffeeaaaaaaaafafafafafafafafaeaeaeaeaeaeaeaeafafaeaeafafaeaeafafaeaeafafaeaeafff0fff0ff00ff00fff0fff0ff00ff00ffff0000ffff0000f0f0000000000000
  | 3, 10 => 0xff00ff0000000000ff00ff00f0f0f0f0f0f0f0f0f0f0f000f0f0f000afafafafaaaaaaaaafafafafaaaaaaaaffffffff00000000ffccffcc00000000f000f000f0f0f0f0f000f000f0f0f0f0ffffffff0000ffff0000ffff0000ffffffaaffaaaaaaaaaaaaaaaaaaaaaaaaaafffff000fffff000fffff000fffff000
  | 3, 11 => 0xfffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000aaaa00000000000000000000000000000000000000000000ffffffffffffffffeeeeeeee0000000000000000ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccff0000ff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00cccccccc
  | 3, 12 => 0xfffffffff0f0f0f0ffffffff000000000f0f0f0f0f0f0f0f0f000f000f000f00111111111111111100000000000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffcfcfcfccccccccccccccccccccccccc00000000f0f0f0f0f0f0f0f0f0f0f0f0
  | 3, 13 => 0xcccccccccccccccccccccccc888888880f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffafaaaaafffffffffafaaaaaf0f0f000f0f0f000f000f000f000f00000000f0f00000f0f00000f0f00000f0ffffffffffafafafaffffffff00000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00
  | 3, 14 => 0xf0f0f0f0f0fff0fff0f0f0f0f0fff0ffffff00ffffff0000ffff00ffffff000000003333333333330000333333333333fffafffaaaaaaaaafffafffaaaaaaaaaffffffffff000000ffffffffff000000ffffffffaaaaaaaacccccccc888888880505000005050000050500000505000000ff00ff00ff00ff00ff00ffffffffff
  | 3, 15 => 0xf0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffffffffffffffff00ff0000000000ff00fa00ff00fa00ff00fa00ff00fa00ffffffffaaaaaaaaff00ff00aa00aa00fffff0f0fafaf0f0fffff0f0fafaf0f0ffaaffaaaaaaaaaa000000000000000033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00
  | 4, 0 => 0xffff0000ffff0000ffffaaaafafaaaaaffffaaaafafaaaaaffffff00ffff0000ffffff00ffff0000ffff0000ffff0000f0000000f0000000ffffffffaaaaffffffffffffaaaaffffffffffff00ff00ff00ff00ff00ff00ffffffffffff00ff000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f000f000
  | 4, 1 => 0xffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00fffcfcccccccccccccfcfcccccccccccccaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0ffff0000ffff0000ffffffffffffffff
  | 4, 2 => 0xffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000ffffffff05050505050505055555555555555555000000000f0f0f0f000000000f0f0f0fff00fc00ff00fc00ff00fc00ff00fc00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c00f0f0f0f0f000f000f0f0f0f0f000f00ccccccccddddddddccccccccdddddddd
  | 4, 3 => 0xfff0fff0ff00ff00ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f0ffff0000eeee0000ffff0000eeee00000000ffff0000ffff0000fffffffffffffff0ff00fff0ff00fff0ff00fff0ff000f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffff
  | 4, 4 => 0xfffff0f0ffff0000fffff0f0ffff000000000000ffffffff00000000f0f0f0f0ff00ff00ff00ff00ff00ff00cc00cc00aaff0000aaff0000aaff0000aaff00000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000000ffffffff00000000ff00ff00aaaaffffaaaaffffaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0fff0fff0fff0fff
  | 4, 5 => 0xf0f00000f0f00000f0f00000f0f0000ffff0033ffff0033ffff0033ffff0033ccffccffccffccffccffccffccffccffaaaafafaaaaafafaaaaafafaaaaafafaffffccccaaaa8888ffffccccaaaa8888fefefefeaaaaaaaafefefefeaaaaaaaa0f0fffff0f0fffff0f0fffff0f0fffffffffffff00000000fffff0f000000000
  | 4, 6 => 0xfa00fa00fa00fa00aa00aa00aa00aa00ffffeeeeaaaaaaaaffffeeeeaaaaaaaaff00ff00ff000000ff00ff0000000000ffffffffeeee0000ffffffffeeee0000aafaaafaaafaaafaaafaaafaaafaaafa00000000555555550000000000000000ffffff00ffffff00ff00ff00ff00ff00ffff0f0fffff0f0fffff0f0fffff0f0f
  | 4, 7 => 0xffffffffffffffffffffffffaaaaaaaaffffffffffffffff00000000ffffffff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0eeeeffffeeeeffffeeeeffffeeeeffffaaaaffffaaaaaaaaaaaaffffaaaaaaaafffff0f0aaaaa0a0fffff0f0aaaaa0a0fafafafafafafafac8c8c8c8c8c8c8c8
  | 4, 8 => 0xfffffffffafa0000fffffffffafa0000fffcfffcfffcfffcfffcfffcfffcfffc00fa00fa00fa00fa00fa00fa00fa00fafffffffffcfcfcfcf0f0f0f0f0f0f0f000000000555500000000000055550000aaaaaaaafafafafaaaaaaaaafafafafaff00ff00f000f000f000f000f000f000000000ff000000ff000000ff000000ff
  | 4, 9 => 0xcccccccccccccccc0000cccc0000ccccffaa0000aaaa0000ffaa0000aaaa0000ffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcf11110000111100001111000011110000ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000
  | 4, 10 => 0xcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdffffffffccccccccffffccccccccccccf0f0f0f0f0f00000f0f0f0f000000000ffffccccffffccccffffccccffffccccfffffffffaaafaaafffffffffaaafaaaffffffff00000000ffffcccc000000000000000000000000ff00ff00ff00ff00f0000000f0000000f0000000f0000000
  | 4, 11 => 0xff00ff33ff00ff33ff00ff33ff00ff330555055505550555055505550555055500000000eeeeeeee00000000eeeeeeeeaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbfafaaaaaaaaaaaaafafaaaaaaaaaaaaa000f000f000f000f000f000f000f000ffffffffff000f000f000f000f000f000ff00ff00ff00ff00ff00ff00ffffffff
  | 4, 12 => 0x50555550505555505055555050555550000ffcc0000ffcc0000ffcc0000ffccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccccccccccccccffcccccccccccccc00005555555555550000555555555555
  | 4, 13 => 0xffff0000ffff0000ffcc0000ffcc0000ff0fff0fff0fff0fff0fff0fff0fff0ff0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0f00550055555555550055005555555555fafafa00fafafa00fafafa00fafafa00ffffffff05050505ffffffff05050505ffffffff0f0f0f0fffffffff0f0f0f0f
  | 4, 14 => 0xccccccccccccccccc000c000c000c000aaaaffffaaaaffffffffffffffffffffccccccccccccffffccccccccccccffffaabbaabbaabbaabbaabbaabbaabbaabbff000000ff0000000000000000000000fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0
  | 4, 15 => 0xcccc0000cccc0000ccccccccccccccccffffffffffffff000000000000000000ffffffffaaaaaaaaffffaaaaaaaaaaaa0000ffff0000fffffffffffffffffffffafac8c8fafac8c8fafac8c8fafac8c8ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00000000050505050000000005050505ffffffffcccccccc0000000000000000
  | 5, 0 => 0xff00ff00ff00cc00ff00ff00ff00cc0000000000f0f0f0f000000000f0f0f0f0fffffffffafafafaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff33333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff000000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f500ff00ff00ff000000ff00ff00ff0000
  | 5, 1 => 0xfffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ffff0000ff000000ffff0000ff0000000f0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c00000ffff0000ffff00ffffff00ffffff00ff00cc00ff00cc00ff00cc00ff00cc0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f
  | 5, 2 => 0xfffafffafffafffafffafffafffafffa00000000333333333333333333333333ffffffffffccffccffffffffffccffcc0000ffffffffffff0000ffffffffffff0000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaffafafafafafafafafaaafaaafaaafaaa
  | 5, 3 => 0xff33ff00ff33ff00ff33ff00ff33ffffffffffffffcccc0000000000000000ffffffffffffaaaaffffffffffffaaaafffffffffefefefefffffffffefefefe0000ffff0000ffff0000ffff00000000fff0f0f0fff0f0f0fff0f0f0fff0f0f000ff00ff00ff00ff00ff00ff00000000fefefefefefefefecccccccccccccccc
  | 5, 4 => 0xff00ff00ff00aa00ff00ff00ff00aa00f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f000f000f0000000f000f000f0000000f000c000f000c000f000c000f000c000ff00ff00ff00ff00ff00ff00f000f00000ff00ff0000000000ff00ff00000000ff00f000ff000000ff00f000ff000000fefefefefefefefeaaaaaaaaaaaaaaaa
  | 5, 5 => 0xc0c0c0c0ccccccccc0c0c0c0ccccccccffee0000ffee0000ffee0000ffee000000000000ffffffff00ff00ffffffffff0505ffff0505ffff0505ffff0505ffff0000000000000000ffffffffffff0000ffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00fffffafafafafafafffffafafafafafa
  | 5, 6 => 0xff00ff00ff00ff00ff00ff00aa00aa00fafafafaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000cccccccc00000000aaaaaaaaaaffaaffaaaaaaaaaaffaaff0f0f0f0f0f0f0f0f0000000000000000ff00ff00ffffffffff00ff00fffffffffafa0000aaaa0000fafa0000aaaa0000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0
  | 5, 7 => 0xff00ff00ff00ff00f000f000f000f0ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000feaafeaafeaafeaafeaafeaafeaafeaaffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff
  | 5, 8 => 0xffffffccffffffccffffffccffffffccccccccccccccccccffffffffffffffffffff0000ffff0000cccc0000cccc0000fcccfcccfcccfcccfcccfcccfcccfcccf0f0f0f0f0f0f0f0f0f00000f0f0000000003333000033330000333300003333ccccccccffffffffccccccccfffffffff0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3
  | 5, 9 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffffccccffffcccc0000000000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0fff0fff0f0f0f0f0fff0fff0f0f0f0f000000000333333330000000033333333ffffccccffffccccccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000f0f0000000000000f0f0000000000000
  | 5, 10 => 0xffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfccccccccc0303030303030303030303030303030300000000000000003333333333333333ccccffffccccffffccccffffccccfffffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000
  | 5, 11 => 0xffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000ffffff00ffffff000000000000000000fff0fff000000000fff0fff000000000fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfcffffeeeeffffeeeeffffeeeeffffeeee
  | 5, 12 => 0xfffffff0fffffff0fffffff0fffffff0fcfcfcfcfcfcfcfcccccccccccccccccff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffff00ffffff00ffff0000ffff0000fcfcfcfc00000000fcfcfcfc00000000fffff0f000000000fffff0f000000000
  | 5, 13 => 0xffffffffffffffffeeeeeeeeeeeeeeeefffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000f0f0f0f0000000000000000000000000fffffffffffffffffffff0f0fffff0f0ff00ff00f000f000ff00ff00f000f000ffff0000000000000000000000000000
  | 5, 14 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000fc00fc00fc00fc00fc00fc00fc00fc00ff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccffeeffeeffeeffeeffeeffeeffeeffeefffffffffcfcfcfcfffffffffcfcfcfcffff0000f0f00000ffff0000f0f00000
  | 5, 15 => 0xffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0f0f00000f0f000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x101a0640200140702c0206000501c030081800140705c0600816501c060081500140401c050500050100704c0200140704806044005010070400200140401c0f03800501c0d01802001407030060080050100b008010014040280902000501c060140200140400c02004005
  | 5, 0, 1 => 0x5c060980209541201802004005010070082400140401c230082250100700c140014170680600800501c0600c0200142101c12018025010070800f00140401c1f0080050100702c020014070481e0081d50100700c0200140704806050005010070700200140401c0f06c005
  | 5, 0, 2 => 0x1c1201802001412018260080050101c0080100140401c0504400501c2e0081800140401c2d00800501c120082c0014040482604400501c2b0081800140401c2a03c005010070082900140705c0604425501c280180200140409c0b0080050840401c0b0094210100700c025
  | 5, 0, 3 => 0x40c00f0bc005
  | 6, 0, 0 => 0x401c120244600180001c12114020600060000401c120244400180001043048090080060000401c32008420018000840401c4103c0260000401c0f008001018000e8170243f0d81d60000401c170f802001800010070f03d0080060000401c3c08c020ed8000e839024020d81d6000380dc09008360d5800010170d0090cc0060000401c170c8140018000100703c31008006
  | 6, 0, 1 => 0x4150170240214d800010070280f0080060000401c020d8520018000101706851008006000041200f008010018000840401c121400260000413c07048090018000104e048090080060000401c12134020018000100713009008006000210104b0244a0d980001c3c018190080060000401c190080009580001017124020040060000401c48008470018000101706809008006
  | 6, 0, 2 => 0x405c3c09811001800010070f05c0080060000413c17024360d5800010070300216c0060000405c51098020958000840401c1202414600004048510080100180001017168020040060000703c59008180018000840401c170c80260000405c0909c020018001600715c090080060000401c120640200180001c56024020d80060000401c12008550018000840410c0f008366
  | 6, 0, 3 => 0x401c121a00200180001c1719c060080060000401c120780200180001c170f0020b00060000401c3c0641400180001007198090080060000401c1719402001800010071900f0080060000401c6303c02001800010070640500800600004030090080100180001017188610080060003805c09180360d580001c390243f0d81d60000401c190085f001800010071785d008006
  | 6, 0, 4 => 0x41c80a0240200180001009008150040060000401c7103c02001800010170680f008006000700e0120240200180001c4803c020600060000401c2802402001800010070a06f0080060000401c170a809001800010070085b0540060000401c171b80200180001c17018021b40060006c0100700c02001800010071ac0f0080060006a13c1702436001800010071a409008006
  | 6, 0, 5 => 0x401c481ec020018000840401c3c0640260000401c7a0240200180001007048091e40060000401c7803c0200180001c170f00600800600007048510081800180001c17168020600060000401c281440200180001007048450080060007701c281400200180001c17008361d80060001701826008361d580001017024020d87460000401c730240200180005c3c01826008006
  | 6, 0, 6 => 0x410c020d847001800010070480906c006000040244a0d8850018000104b1283616c0060000405c1a140020018000100705c022102560000401c83024020d980001c17208020d80060000401c8103c0200180001007048800080060000401c0f1fc0200180001c7c0247e0d83b60000401c1708c021f580001c0c024020600060000401c171441109580001c7c04809008006
  | 6, 0, 7 => 0x401c2803c020018002380705c090083660000401c8d0083600180001c17144060082560000405c4e024020018000101723009008006000070488b024020018000100722809008006000040c0170242f0018002240705c06008006000000100702c0200140001012140020040060000401c12024020d58880108702436000867000000100700c0200140001c0900815060006
  | 6, 0, 8 => 0x401c1202408001800010170c802004006000431f00900836001800010072500f008006000040480909802001800010070480224c0060000401c920240200180001091048090080060000401c120244a0018000100705c49008006000040680900842001800010070481416c0060000401c900240200180001c170d0060080060000401c3003c8f00180001c170f006044006
  | 6, 0, 9 => 0x401c09014020018000100f0089f0040060000412c09278020018000100705c090380060000401c172740200180001007270190080060000426c8702436001800010170d00926800600004048510980200180001007048990080060000401c170089800180025c0401c171440260000401c120240200188801017258360008670000401c9503c020018000101202414004006
  | 6, 0, 10 => 0x401c0c024020018000840401c120085b60000401c1729c020018000100705ca6008006000070485000818001800010070a0500080060000401c0f008362958000100705c510502560000401ca4024020018000840405c1a0240260000705c060080009580001007120a300800600017024020d8a200180012c09128360600060000428417024022818001dc0704850008006
  | 6, 0, 11 => 0x7048090501800180001c17048060080060000401c280241400180001c170c8020600060000401c12008ae001800010072b4090080060000401c120246000180008404048090080160000401c122b00200180010c0f008360600060000401c122ac02001800010172a862008006000042a40f0083600180001007034090080060000401c51008420958000e0172a0020d8356
  | 6, 0, 12 => 0x401c090081500180001c170180217c0060000410c9900836001800010072d0090080060000401c0f008002cd8000103c064020040060000401c17144022c980001007048090cc0060000405c8c03c0200180001007048090440060000401c1225802001800010b1024020040060000421c09008360d58000104b024b00d80060000401c172bc020018000100703051008006
  | 6, 0, 13 => 0x401cba0640200180001c170f01e0081d60000704850008000758000840401c121a00260000401cb9024020018000100705c510081660000705cb80081800180001007144020540060000405c96008360d580001c3c01802108006000040e81202402001800010172dc020d8006000b605c090083600180001007048510440060000705c3c01814001800010b504862008006
  | 6, 0, 14 => 0x70f01900818001800010071cca8008006000042fc1702402219800010070300f0080060000401cbe0240200180001c172f4060080060000401c121740200180001007048a30080060000401c4103c0200180001007048022f00060000401c170241b00180001c12024060080060002101c12024020618000840401c28024026000042ec62268360018000100704802210006
  | 6, 0, 15 => 0x405c09008ca0018000100705c023240060000401c0f008c80018000100f0083631c0060000401c120243f001800010432e80f0080060000412c0f2c03600180001c7c024020d8c6600004048c5024020018000100703c023100060000401c1730c020018000840705c3c01802600007048510180200180001007048c20080060000401c123040200180001c172e8c0008006
  | 6, 1, 0 => 0x401c2005c090018000100704851050006000040480216c0100180001007024020d8cd60000401c0f008000898000100703050008006000210100703c5900980001007034c10080060000401c5a02c020018000100705ccc008366000040e81702402281800010071200f0500060000412c0932c360018000100705c320080060000401c12144021d5800010170680216c006
  | 6, 1, 1 => 0x412c0f008360d5800010070f0050080060000405c3420002001800010072e8230083b60000401c170240234d8000100703c8f3480060007c24409008360ed80001007168021080060000401c120180200180001007344090080060000734012024020018000100733c0900800600004068120240200180001007274021080060000401c0f0089f00180001c1711402338006
  | 6, 1, 2 => 0x40f026064020018000101714402004256000070f03d008180018000101a030090080060000705c9c0180200180001007358090080060000401c122a0020018001b00410c0f0080060000412c0f128360018000840401c4803c02600004024020d8d500180001007140020540060000401c190086d00180035017024020d83560006c0104b0244a0018000100719c19008006
  | 6, 1, 3 => 0x401c121440209580001c120085b0600060000401c1736c02001800010070a00216c0060002101007048510098000840401c171680260000401c3c064020018000100702414054006000da01c120240207580005c1a024020600060000401cb10240200180001007120d90080060000401c3002459001800010170d0090083560000401cd803c020018000100705c020d8d76
  | 6, 1, 4 => 0x705c3c300020018000105405c090083560000401c120247e00180001c17024020d8de60000401cd125802001800010dd048090088660000401cdc024020018000840401c0c02402600012024020041800180001028024020040060000401c17078020958000100705c0b0080060000405c5a09c020018000840401ca40240260000410c48024020018000100705c03008006
  | 6, 1, 5 => 0x4394120240200180001007390090082260000412c0f18036001800010430f00f0080060000438c12024020018000100704809268006000170f0060080100180001c170c80600800600007024020d8e2001800010e1024020d80060000401c5e0240200180001017008363800060000401c2a04809001800010070f00237c0060000412cc2128360018000104b0f009128006
  | 6, 1, 6 => 0x401c34064020018003a80401c0f0080060000401c3c064110018000e817174020d81d60000401ce90240200180001007024030080060000401c51064020958000100700c02000a06000070f01201802001800160073a0090080060000401c09008e70018000100705c230082560000401c3c398020018002240401c1900800600021010070240205580001c1714402060256
  | 6, 1, 7 => 0x70a00900818001800010073c40f0080060000705cba0180200180001007024023c00060000412c0f0bc02001800010073bc090080060000405c34024600018000000704806008005000043b80f008360018000104b024ed0d80060000401c3200c02001800010070240b0080060000401c1214014001800010ec05c09008006000043ac17024020d9800010071640211c006
  | 6, 1, 8 => 0x1007048d90080060000401c173c8020018000100f16402004006
  | 7, 0, 0 => 0x6c05c09008010600070000401c17024f80080070000401cf7024020d8007000883500705c090d80070000405c910248f008007000f60100705c0216c0070000401c1714436050757000da01c1703c020d81d70006c0100705c0f050007000da0e817024020d81d70000705c3c34009008007000210100705c090086d70000401c173d4090080070000401c17024f4008007000043cc17024020d80070000405c1a0f009008007
  | 7, 0, 1 => 0x401c17024023100070000401c173f83616c007000890100705c500080070000401cfd0083616c3b70000405c0900836004357000fc0100703c020d80070000401c8f0085b1080070000401c480240f0080070000401c170f0060080070006c010dd05c090088670000705c020d8470600070000702419008360600070000401c090fc361080070000405cfb02402004007000043e809008363e40070000405c090988f008007
  | 7, 0, 2 => 0x401c1703c02000257000210100705c020d8bc7000210100740c170240270000401c17024020010270000401c51008361087570006c0100703c021080070000401d0105c090500070000401ce8048090080070000401c370083616c0070000401c17024024000070000401c3c0480216c0070002101c17024060083670000401c17024022808670006c0100705c091f80070008901c173fc090080070000401c3c14402108007
  | 7, 0, 3 => 0x401c17024440d80070000401c4b03c360500070000405c910083616c0070010c0100705c09008367000f601017024020040070000401d0b05c0900800700004428170d0090080070000705c9c02402060007000210100705ca30083670000401d0903c360500070000401c48024020003b7001080100705c09008007000210100705c090090770000401c171283616c0070010601c17414020d80070000401c1700836410007
  | 7, 0, 4 => 0x405c090083631c0070001703c020d8010600070000401c17444020d80070006c010070a0090080070000401c17024024400070000401c1703c0243c007000043f409008360043b7000040248f008420040070000401d0102402108007000044380705c09008007000000101706809008006000210100705c5d0083670000401c170d0500080070000401c174348f0080070000405c260083616c0070000401c172f409008007
  | 7, 0, 5 => 0x401c170085b45c0070011601007120090080070006c010074540f0080070000401c172648f0080070000401c0f009140d80070000401c17024023200070000405c360505b004007000040dc0900836004007000043741703c020d88670000401c4b0247e0d80070000401c0900842001137000700105405c090080070000401c171889a0d8007000040f012024020040070000437407048090080070000401c1702436448007
  | 7, 0, 6 => 0x401c12144090080070000401c17168090080070000401c172e80216c0070000401c3c2ac021080070000401c0f008363e40070011b0100705c51008367000044680705c090080070000401c17120090500070000401c17464090080070010601c17140020d80070000401c17024020540070000401c1703c7e0d800700000010070480216c0060000421c09008360008670000405c09128360040070000401c17025180d8007
  | 7, 0, 7 => 0xda01c17174020d81d70000401c170f0a80080070007701c171408f008007000042d4171889a0d80070000405c090080145c0070000413c0705c090d80070000401d20024020d80070000401c1747c020d8007000890100705c090500070000401c174780f008007000210111d01c17024027000210100705cc2008367000210100705cc10083670011c0100705c09008007000040083616c420040070006c0100705c09268007
  | 7, 0, 8 => 0x405cba02402004007000044a04b0248f008007000210100705c091640270008901007024021080070000401c1749c09008007001260100703c020d80070000401c17494090080070000401c4b048090080070000401c0f008364900070000401c48024021080070000401c1748c020d80070000001012024020040060000401c17024020d92270000401d09048090080070006c010e505c090080070000401c17144020d9217
  | 7, 0, 9 => 0x13101c17140020d80070000705d3002402060007000044bc4f01c170240070000401cbb0f0090080070000401c1703c9a0d80070000401c17008364b80070000401c173d4ab0080070000405c99008360040070000401c17024024b40070000405c090092c0040070000401c17024020012b700021010070e4090083670000401cab008364a80070000401c170d0090500070000401c17024020002270000401c174a4020d8007
  | 7, 0, 10 => 0x705c0900818000a07000210100705c8f0085b7010d405c09008360008680000437417024020d8357000044d817024020d88670000401c174d4090080070000401d34024020d80070000401c34024021080070000401c3c03c020003b7000210100705c090fc3670000401c1702533008007000da01c170f0090081d7000170240241c01060007000da01c17304020d81d70000401d1512009008007000044c80900836004007
  | 7, 0, 11 => 0x705c3c0085b0600070000401d3e05c090080070000401c174f409008007000044a009008362140070000401c174f0090080070000401c17024020013b70000401c170240227c0070000401c1703c0217c0070000401c174e80f0080070000401c174e4020d80070000401c12024020001d7000044a04b0083616c0070000401c17008364e0007000210100705c3c144027000043941703c020d80070000401c17024024dc007
  | 7, 0, 12 => 0x116010070f00f0080070006c0100705d45008007001443680705c090083670000401cab0d8141080070000705d43018020d80070000401c17144020d94270007705c50008360040070000401c172ac8f008007000970100705c090080070000401c870083616c0070000401c09009411080070000401c09008365000070000401c170f0510082570000401c17024020d93f70000405c9600836000867000211b00401c1703c027
  | 7, 0, 13 => 0x401c1703d4d0d80070000401c1753009008007000210100705c090091370007052c17024020d80070000401c172a0360500070000401c170f00f0500070000401d4a0248f00800700021010170248f0080170002101007404170240270006c0100705d490080070000401c17140020002570000401c1702402520007000da01c39024020d81d70000451c170083616c0070000401c170248f3480070000401c1751809008007
  | 7, 0, 14 => 0x100705c510082560000401c170f0091f80070006c0100705cd9008007000700e017024020d83570000401c12024620080070000421c09008360040070000705c0900836060357000da01c170243f0d81d7000210100712c0f00836700004374170f0090088670000401d50024020d80070000405c4b024020d83570000401d4f03c020d800700021010074240f0083670014e01c17024020d8007000170f00900801060007
  | 7, 0, 15 => 0x401c12028090080070000401c171803616c0070000401cbb02436050007001560100705c090080070000401c5405c090500070006c010073dc090080070000401c17554020d800700021010170083616c0170000401ca8008361080070000405c80188020d80070000401c3c03c021080070000405d540083654c0070000401c1703c025480070000401c17024020015170007701007064020d80070000410ce8024020d8007
  | 7, 1, 0 => 0x401c280f009008007000073f409008360603b70000405cab00836004007000070248f00842060007000210100705c480240270000401c17574020d80070011601ce8364020d80070000405d5c024020d80070015b0100705c680083670000401c0f0d8140003b70000401c3c56809008007000da01c17024360501d70006c0100705c095640070000401c1756009008007000f601c1702402060007001570840401c170085b7
  | 7, 1, 1 => 0xda01c09008361081d70000405c1a50c090080070006c0100702414108007000044a007048090080070006c0100705c091100070006c0104305c09008007000212240401c17024027000700e037024020d80070000401d150f00f0080070000405c4b0244a0d80070000705c360505b0600070000457c17024020d8007000070dc0900836060007000070f012024020600070000401c54024021080070000401d5e05c09008007
  | 7, 1, 2 => 0x401c17048500080070000401cf703c020d8007000042d4171888f008007000170242600836060007000172440900836060007001160100703c360500070000401c170443616c0070000401c17590020d80070000458c17024020d8007001570840405c090080170000401c17024140002570000405c09180360040070000405d62024020d88670000401c17024365840070000705c0912836060007000170256000836060007
  | 7, 1, 3 => 0x401c175ac020d80070000401c17008365a80070000401c12025690080070011601ce80248f0080070000401c170250f050007000210100705c340240270000401c17024020007d70000401c1215c090080070000401cd805c090080070000405c3c38c090080070000401c09008365a00070000401c1759c090d8007000070083616c420600070000401c170f0092680070000401c17024025980070000401d6500836108007
  | 7, 1, 4 => 0x405c96008360040070000405c09188020d83570000402426064020d80070000001c12024020600060000401c17024365c0007000070243d0083606000700004394170f0090080070000439417304020d80070000401d6f03c020d800700000010070a0090080060000437417024360508670016e0840401c170240270000401d6d05c090080070001702436050010600070000401c09008420002570000401d6c05c09008007
  | 7, 1, 5 => 0x401d75024021b40070000437409008361088670006c0104f01c170240070000900836108010600070000705cba024020600070000401c171400217c007000045d017024020d80070000401c0f0d8141080070000401c1703c440d8007000210117301c170243670000410c1703c020d8007000040e8170248f0080070000401c12024020003b70000405c09044360040070000401c175c88f0080070000401c09008365c43b7
  | 7, 1, 6 => 0x401c175f40900800700021010072ac020d84270011601007048090080070000401c170085b5f00070000401c175ec090080070000401c170083611c0070017a0100705c090080070000401c09064020d80070000401c0f008365e40070000401c091f8361080070000705c99008360600070000401c17024025e00070011601ce80083616c0070000401c170bc0216c0070000401c17024025dc0070000401c17024025d8007
  | 7, 1, 7 => 0x1830100703c020d8007001163a009008360040070000405c090bc020040070000401c1760809008007000210100705ca8008367000210100705c3c03c0270000401c1704809050007000073f47c024020d83b70000401c0f348020d80070000401c17604090080070000401c170f050050007000040e8170083616c0070000401c172e80211c0070000401c17024026000070000401c17024020017f70000401c17024025f8007
  | 7, 1, 8 => 0x12812c09008360600070000705c090188f0080070000401c1719c0216c0070000401c17008366180070002101c170248f008187000046140705c090080070000401c0900836610007000171f091024020d80070000401c12024021080070006c010071200f0080070000401c171440217c7570000401c1702402000b270000401c3c140021080070000401c172a8090080070000001c170f0060080060000413c0705c0f0d8007
  | 7, 1, 9 => 0x401d8c024020d80070000401c09268361080070000401c170258b0080070000401c172e8230080070000401c1723c022f00070000401c1762809008007001890840401c170240270000401c170245f0500070000401cfd024020d8c6700021010072ec090083670000401c1703c026200070000405cba03c02004007000043941702436050007000210100715017024027001570100705c0f0080070000401c170083661c007
  | 7, 1, 10 => 0x89010070a0090080070000401d15048090080070000401c17008366400070000439409008361080070000705c7c024020d80070000705c09300020d80070000401c1763c020d80070000401c171748f0080070000401c17638090080070000401d750f0090080070000401c17024020018d70000721c09008360600070000401c170f0d90080070000410c1728c020d8007000210100703c020d83b7000211b00401c17024147
  | 7, 1, 11 => 0x401c17650020d8007000214580401c0f0083670000401c170090716c0070000401c1727051008007000210100705c090082570000401c090083637c007000211b00401c090084270000401c170240264c0070000401c0f008360019270000405c67024020040070000705c060083616c0070002101c170083616c1870000401cf70f0090080070000401c090085f1080070000401c17025910d80070000401cf7304020d8007
  | 7, 1, 12 => 0x210100705c0f0d8147000210100705c090090f70000401c170259c0d80070000466c0705c090080070000401cab0090f1080070000401c12024500080070000401c170259a0080070000705cab008360600070000705c7c264020d8007000700104f05c090d80070000401c39664020d80070000401c17660d90080070000405c090086d0040070019705c09008366580070000705c50008360012170000401d9504809008007
  | 7, 1, 13 => 0x1570840705c09008187000700e017024600d80070000705c09180360600070001702406008360040070000401c09008420019e70002105c09008360041870000401c3c024141080070000401c172f4c10080070000705c3c114020600070000401c170f0091100070000401c17304440d80070000405c4b024600d80070000401c173088f0080070000410c170f0090080070000401c173048f0080070019d0100705c09008007
  | 7, 1, 14 => 0x401c09009521080070000401da805c090080070000410c0903c020d80070000405da7024020d8007000210100703c020d84270000401c17024026980070000405ca3008360040070000401c67048090080070000405c0900836694007000210100705c091f83670000401da405c090080070000401da3024020d80070000405c020d8bc004007000176880900836060007001a105c09008366800070000401c1767c020d8007
  | 7, 1, 15 => 0x46c817024020d80070000401db1024020d8007001b001007120090080070000401daf024020d80070000401c12024021b4007000044740705c0216c0070000401c09008366b8007001ad0840401c170240270000401c176b0090080070000401c176ac090080070000401c17024026a8007000042d407048090080070000401c17024020001670000401c37024020d83570000405c5d008360040070000405c096a436004007
  | 7, 2, 0 => 0x413d1d01c170240070000401c170c809008007000210100705c3c1400270000413c0705c3c02400700021010074540f0083670000401cf7024360500070000401c170c802000a07000ea0100705c090080070000401c09398020d80070000705c09044360600070000412c0f008360008670000705c96008360600070000401c1736436050007000000100703c590080060000401c170f04d0080070000401c390248f008007
  | 7, 2, 1 => 0x7701c174c0500080070000401c17024026d80070000401c173ec09008007000701b03805c090080070000447417024020040070000401c62064020d80070005801007048090080070000405cc2008360040070000405c096d4020d88670000405cc1008360040070000401cd9008361080070000401c4d03c020d80070000401c171640216c0070000401c17024026d0007000210100705c12024027000046cc17024020d8007
  | 7, 2, 2 => 0x401c17025bc0d80070000401c17024026ec007000043f491024020d83b7000210100705c092683670000401c17304026200070000401c17024020d8357000043b817024020d80070011601c09008366e80070000401c17024366e40070000401cf5024021080070000401c170085b6e00070000401c1749cc20080070000401c171448f0087570000401c390083616c0070000401c09064110d8007000046dc0705c09008007
  | 7, 2, 3 => 0x401c17704090080070000705c090bc02060007000047000703c020d80070006c0100705c0211c0070000401c1703c020007d700021010e505c090083670006c01007024190080070000401c1759c0f0d80070000401c17024026fc0070000401c173c4090080070000405c4b0242f008007000046f817024020d80070000401c170fc3616c007001bd0840401c0f0083670006a01c17024020d81d7000b505c6200836060007
  | 7, 2, 4 => 0x401c09110361080070000401c17024fe0d80070000410c09008361080070000401c4b03c8f0080070000401c1771c090080070000401c17024027180070000401c1771409008007000040e409008360040070000401d0903c8f0080070000401c1708c020d9c470010801007024021080070000401c170f00215400700021011c301c17024027000210100705c090085f70000405c09164020040070000401dc203c020d8007
  | 7, 2, 5 => 0x405c8f0085b0040070000401c67030090080070000401d0105c0216c0070000405c09580020d80070000705cba03c020600070000401cbb0249a0d80070000405c090fc360040070000405c34024020008670000401c0f0090f1080070000401c17728090080070000401c37024020d80070000401c170f019008007000700e01703c020d80070000401dc903c020d80070003a05c09008360600070000405c09720020d8007
  | 7, 2, 6 => 0x401cf7734020d80070000401c17024020004070000401dcc05c090080070000401c1903c020d80070000405c51008360047570006c0101703c020040070000405c09098020d8007000042d417270620080070000401c170085b0011370000405c91024020d80070000401cfd264020d83b70000401c4b0083611c007000210100705c3c0241470000405c3c144020040070000401d090083611c0070000401c17025cb008007
  | 7, 2, 7 => 0x405c090083674800700000010071200f0080060000405c91264020d80070000401c17024027440070000405c1a0248f00800700021010070f0090084270000474017188020d8007000210100705c090095270000705c67024020600070000401c1773c020d8007000da39417024020d81d70000401c0f008362140070000401c175f40f0080070000401dce04809008007000210100705c410240270000401c175ec0f008007
  | 7, 2, 8 => 0x412c0f008360040070000401c17009d516c0070000401c1703cb00d8007000044240f008360040070000405c09008010011370006c01c171f0090080070000401c172700f0080070000705c090086d0600070000413c07024361080070000775017024020d80070000705dd3008360600070000401c1702588050007001570100705c090500070000440417024020040070000401c090f4020d80070000401c0908c020d83b7
  | 7, 2, 9 => 0x401cf52ac021080070000705c09009070600070000401d32024020d80070000401c12024020007570000705c020d8bc060007000210100705cd90083670000703c020d81875c007000890100705c0216c0070000401c17758020d80070000401c17264020d80070000401c17024024b00070000401c09009881080070015701007024021080070000405c091882f0080070000401c171200216c0070000401c3c04851008007
  | 7, 2, 10 => 0x405c48024020040070000401c17078020d87570000401c1702402001dc70000702406064020d80070000476c17024020d80070000705c5d008360600070000401c17025da0d80070006c010a105c0900800700021010073dc09008367000071f04b024020d80070000453c09008367640070000401c170f01e0080070000705c09760360600070000705ca300836060007000044a04b0244a0d8007000044bc0705c09008007
  | 7, 2, 11 => 0x401cff048090080070000401c17780020d80070008901017024020040070000401c1777c020d80070000001007048510080060000401c1702402001de7000000100705c5a0080060000401c170f0680080070000401c0c0f0090080070000705c09008367741d70000401c17024600d83570000401c170d00216c0070000415017024020008670000705c7c03c020d80070000705c0f300020d8007000047404b024020d8007
  | 7, 2, 12 => 0x705cc1008360600070000401c17024027a4007000210100702436050427000210100705c091103670000401c17008367a0007001e701c17140020d80070000401c1700836798007000210104305c090083670000401c172e8510080070000401c1702402001e570000401cab23c021080070000405c09008367900070000401c170240278c0070000401c17028090080070000401c17025e20d80070000401c17025e10d8007
  | 7, 2, 13 => 0x401c174c00f0080070006c0100705c097bc0070000401c37024600d80070000401c17008367b8007000da01cf7024020d81d7001ed0100705c090080070000401c176085d0080070000401c177b0020d80070000405c62008367ac007001ea0100705c090080070000401c172a08f0080070000405c3402402004007000704743805c090080070011d01c1702402060007000700e0170f0090080070000705cc200836060007
  | 7, 2, 14 => 0x70e409008360600070000401c17628a30080070000401cbb0248f0080070006c0100705c090083570000705c09164020600070000401c1703c02000a070000401c170f00211c0070008901007048090080070000401c3c02419008007001f301ce8024020d80070000401c17024027c80070000401c17024027c40070000405c0f009070040070000001007030090080060000451c17024020d80070000401c09008367c0007
  | 7, 2, 15 => 0x700100704809008007000042ac020d8420040070000401c34048090080070000401c17728960080070000401c1702402001fa70000401c17024367e4007000210104f01c170243670000401df8024020d80070000401c177dc020d8007000da01c17024440d81d70000401c0f23c020003b7000da01c170248f0081d70000401c172ac020d8007000047d817024020d80070000401c17024367d40070000401df405c09008007
  | 7, 3, 0 => 0x705dfe024020d81d70000401c020d8470003b70000401cbb0083616c0070000401c5405c0216c007000210100705c090098870000405da2024020d80070006c010073f4090083b70000401dfd0f0090080070000401c17270500080070000705c3c144020600070000401c177f0090080070000705c8f0085b060007000047ec0705c090080070000705c09008183380070000401c170f0450080070000705c090fc36060007
  | 7, 3, 1 => 0x401c1703c020d83570000401c170f0091e4007000da01c170083616c1d70006c0100705c1416c0070006c010070dc09008007001160100703c8f0080070000401c3c024020540070000401c170f0230080070000401c17800020d80070000705c51008360607570006c01c1703c020600070000405ca8008360040070000405c09098110d80070000405c3c03c020040070000401c177fc020d80070000401c09170020d8007
  | 7, 3, 2 => 0x740417024020600070006c01017024260080070000401c0943c14108007000048144b024020d8007000040e817024020d81d70006c01017244090080070000405c09810020d80070020301017024020040070000401c3c14419008007000700e017024360500070000401c09008368080070000401c17190090080070000401c1708c020d87570006c0100705c091280070000401c1718c090080070000401cfd024020da017
  | 7, 3, 3 => 0x401c17824020d80070000705dac02406008007000074240f008360600070000401c170085b0002570000705c0900818001137000042ec0900836004007000f60100705c0f0080070000705c7c0f0090080070000415017024020040070006c010070085b108007002080120705c0900836700004374170248f00886700116010070083611c0070000401c51064020d8757000048180705c09008007000170248f00801060007
  | 7, 3, 4 => 0xda01c17024026201d70000401c4b0244a0d80070000001007024020540060000705c09008360b00070000401d43048090080070000401cfd03c020d83b70000401c170d81411c0070000401ce4048090080070000401c0f23c021080070000403c020d8010003b70000401c09064360500070000401c1703c02718007000700e00900836108007000da05c09008360041d70006c01017024140040070000712c0f00836060007
  | 7, 3, 5 => 0x401c170f0800080070000401c17024028300070000442807048090080070006c01009008420040070000401c1782c020d80070007701c17018020d800700004374170083616c8670000401c1703c4a0d80070000401c020d8472f00070000401c17828020d8007000170083616c010600070000401c0900976108007000fc010073f4090083670000401c170090f16c0070000452c17024020d88670000401c3703c020d8007
  | 7, 3, 6 => 0x44544303c020d80070000705c48024020600070006c0100705c99008007000071f009008360003b70000401c0900980108007001160100f008360040070000401c171f83616c0070000483c17024020d80070000405c2603c020d80070000401c17270090500070000405c9103c020d80070000405c09008010002570000483817024020d80070000401c020d8471080070000401c17834090d80070000401c171ac09008007
  | 7, 3, 7 => 0x40e817024020d80070000401e13024020d80070000401c17848020d8007000215580401c170240270000401c17024025f00070000401c9c024021080070000401c2303c020d83b70000705c5d008360001d70000401c17008368440070000401c1703c0245c0070000401c17026100080070008901c17024020600070000405c0f0d8140040070000405c090090f00400700004394f7024020d80070006c0100705c32008007
  | 7, 3, 8 => 0x401c12024020002570000401c170480216c00700004394170248f0080070000705c34024020600070000705c50008368500070000401c4b264020d8007000771b00705c500080070000403c020d8420040070002101007048090080070000405c091f8360040070011601c7c024020d8007000210100705d580240270000401d150083611c0070000401c7105c090080070000401c4303c020d80070006c0100705c7b008007
  | 7, 3, 9 => 0x210100705d640083670000401c17874020d80070000401c172683616c0070000401e1c05c090080070000405c090083686c0070000401e1a03c020d80070006c0112812c090080070000401c17008368640070000401c17860020d80070000401c87258020d80070000401c17026170080070000485817024020d80070000401c1702402854007000041c807048090080070000705c7c024360500070000439417024440d8007
  | 7, 3, 10 => 0x401c170085f16c0070000401c7805c090080070000401c17008368800070000401c0c50c090080070000405c1202402004007000047404b03c020d800700004394170083616c0070000401c1774c020d80070000405c3c14002004007000044540f008360040070006c0100721c090080070000401c170f0090083570000401e1f024020d80070000401e1e024020d80070001702406098020d8007000071f00900836108007
  | 7, 3, 11 => 0x401cfd0f0090083b70000405c0900a21004007000074547c024020d8007000044a04b03c020d800700021010070240243c427000210100705c0f23c0270000705c09018020d80070000401c1900836000757000070e409008360001d7000211c03805c090083670000405c0941c140040070000405c09268360040070000401c09668021080070000401c174c009050007000072ac020d842060007000211b00401c170085b7
  | 7, 3, 12 => 0x401c17024028900070000401d30024021080070000401c170f01416c0070000405c090085f0040070000401c370f0090080070000401c170083688c007000580100705c09008007000700e0172a0020d80070000705c09008368880070000705ca8008360600070000705c3c03c020600070000401c17008362f00070000401d0305c090080070006c0100705cab0080070000401c1702414000a070000401c0f0083675c007
  | 7, 3, 13 => 0x401c0900842000a070000401c1719c510080070000705c09008368980070006c0100705c091800070000401c3c04850008007000210100705c020d84770002101007024190083670000401c17174020d80070000401c173084a0d80070000401c170f009128007000043941702402620007000040240241c420040070000401c17025a90d8007000211b00405c090080170000401c8703c020d80070000401e25024020d8007
  | 7, 3, 14 => 0x405c3c024140040070000401c178a809008007000042d417008368a40070000401c173648f0080070000401c17144021b4007000072ec09008360600070022801c17024020d80070000715017024020600070000401c172e9050080070000401c17188110d80070000401c3c0085b1080070000401c170095216c0070000489c17188020d80070000405c3c024260080070000401c170f00224c0070000405c910f009008007
  | 7, 3, 15 => 0x401c17304020d8007000048c44b024020d80070000401c17024f81100070000401cf7024440d8007000048c017008368bc0070000401c17024360503570000401cf70248f008007000048b817024020d80070000401c0f8b4020d80070000405c0900a2c004007000048ac0705c090080070000401c17204090080070000703c020d8180003b7000000104b0244a0d80060006c01c1702414060007000210100705c9c024027
  | 7, 4, 0 => 0x1570840401c1703c027000048d80705c090080070006c01c09008420600070000401c1703c600d8007000040f009008420040070000405c09009520040070000001007048500080060000439417024020d88670000401e35024020d8007002340100705c090080070000401c17024028cc007000210101703c020d80170000401c17024020023270006c0100705c090440070000401c17308020d80070006c0100705c96008007
  | 7, 4, 1 => 0x401c1773809008007000048e40705c090080070000401cf70083616c0070000401c170248f110007000da01007048090080070000401c096f0361080070000401c170f0990080070000401c172e8500080070007001087024020d80070000413c17024360008670000401c17024028e00070011601c0f008360600070006c0100705c090085370000401c09008361083570000401c17024028dc0070000705c0900818000257
  | 7, 4, 2 => 0x401c120240216c0070006c010b505c620080070000405c0f810020d80070000401c3702436050007000000104303c020d80060000401c39024020d80070002101c171f0090083670000401c3c04809050007000073a009008360020170000705c0f0d8140600070000405c098ec020040070000705c090090f0600070000405c3c144260080070000405c0900a3a0040070000401c17660090080070000401cfd024360503b7
  | 7, 4, 3 => 0x705c0900a420600070000405c09098360500070000401c17024023380070000405c91024360500070000705c091f836060007001161b0073a0090080070000405cd9008360040070000401c1703c110d80070000401c17904020d80070000412c09008369000070023f0100705c09008a070000705c09008368fa3d7000dd05c09008360608670000405c09008368f00070000405c51098020d8757000f60100702402108007
  | 7, 4, 4 => 0x44a04b0f009008007000000100705c320080060000401cf7024026200070000401e4603c020d80070000401c3c024029140070006c0103a05c090080070000401c09128361080070000401c99008360003b70000401c360505b108007000043dc09008360040070000401c17910020d80070000401c171103616c0070000410c170083616c0070000703c020d8420600070007701c170f0500080070000401c170240290c007
  | 7, 4, 5 => 0x210100705c09008a070000405c09110360040070000401c172e8090500070000705c3c140020600070000401c170a009008007000074540f008360600070011601007264020d80070000401c870f00900800700021010170240241c0170000413c0705c0923c007000210100705d300240270000001007048090500060000402426008361080070000424409008361080070000401c170241445c007000044a04b308020d8007
  | 7, 4, 6 => 0x401e4c024020d80070000401c17264360500070000401c17024446200070000401d43064020d8007000210100705c3c0085b70000401c170264b0d80070000401c090084245c0070000401c17024029280070011601ce803c020d80070000705c12024020600070000401c09008369264870000401c1703c2f0080070000401c3005c0923c00700004024360504200400700021010076a017024027002470100705c09008007
  | 7, 4, 7 => 0x401c170f0ab0080070000401c9405c090080070000474017940020d80070000705c09018110d80070000405c090d80193c0070000401e4e05c090080070000401cba02402108007000040e81703c020d80070000413c0705c3616c0070000705c06188020d80070000401c4b2e80f0080070000401d200083616c0070024d01c17024020d80070000705c09268360600070000401d092e80f0080070007001017258020d8007
  | 7, 4, 8 => 0x6c01c17024060080070000401c1702402754007000211b00705c090081870000401c172540900800700021010170f009008017002530100705c090080070000401c170098816c0070000401c170f0ac0080070025201c17024020d80070000705c090085f060007001570100705c0216c007000880100721c090d8007000e505c09008360600070000401c9900836108007001bd01007944090083670000401c0f00836000c67
  | 7, 4, 9 => 0x401c170f0022b80070000401c17026570080070006c0100705ca30080070000405d2300836004007000049580705c090d80070000401c1719c0f008007000890100705c6f0080070000705c7c0247e0d80070000401c17954020d80070000413c17024360040070006c0100705c022f00070000401cab03c020d80072200495017024360008680007701c17140360500070000401c170f00918000700077010070a009008007
  | 7, 4, 10 => 0x401c12024020540070000401c38048090080070000401c0f008369680070000405c09009880040070000401c1703c021b4007000213d80401c170240270000401c17964020d80070000705c3c024140600070015701017024020040070007701c50008361080070000705cc1140020d80070000401d15264020d80070006c0100705c5d0080070000401e58024020d80070000401c172a0020d8357000044a04b02436050007
  | 7, 4, 11 => 0x2101c1703c020d81870000401e6105c090d80070008801007048090080070000401c17024029800070000401e5f024020d80070000401c17024029780070000401c170f0090440070000401c17704a800800700021010070248f0084270000705c09008189740070000401c170f0960080070000401c17024029700070000401c1796c090080070000401c17144090082570000401c17734020d80070012601ce8024020d8007
  | 7, 4, 12 => 0x401c1703c0241c007000210100705c09128367001f30100703c020d80070000405c09008369980070016e0100705c09008007000070f00900842060007000210100705c360505b70000799417024020d800700021010070dc090083670000401c17024029900070000705c09009520600070000705e63024020d80070000401c17024029880070000705c0603c020d800700021010070f0120240270000401c170f0090cc007
  | 7, 4, 13 => 0x42d4170f062008007000891dc0705c50008007002690100705c090080070026801c17008362b800700021010070083616c4270000401c170240299c007000040e817174020d80070000401c172ac36050007000210101702426008367000045cc0705c090d80070000401c17024025040070002101017244090083670000401c372a0020d80070006c0100705cc20080070000405c090089f0040070006c0100705cc1008007
  | 7, 4, 14 => 0x401cab008361080070000401e6c024020d8007001570840401c17024147000000840401c12024026000047d809008361080070011601ce80f0090080070000705cd9008360600070000401c17024029ac007000210100705c090091770000401cbf05c09008007000210101702436050017000042d4170d0090080070000401c179a809008007000880100705c960d80070000401c1202402000227000890100705c51008007
  | 7, 4, 15 => 0x40e8170f0090080070027101c17024020d80070000401c0c0248f0080070000401c179c0020d80070002101009008361080170000401c170d051008007000210100705cba024027000049bc17024020d80070000401c170f0510440070000453c0f00836004007000073dc09008360600070006c010070e4090080070000401c4b308020d80070000401e6e008362f00070000401c17024020d8a570000401c179b4020d8007
  | 7, 5, 0 => 0x401c17026750d8007000042a417024020d80070000401dff00836108007000210100705c990083670006c0100705c090fc007000040e017024020d83570000401c3003c020d80070000401c17024029d0007001570840401c090084270000401c0f008360027370000401c179c8020d80070000401c17144110d8757000044740705c0f0080070000401c09180361080070000401c172a0020d8007000da0100705c09008a07
  | 7, 5, 1 => 0x401c17024020da7e70000702436050420600070000705c0911036060007000700e0170248f0080070006c0100705c510087570004305c0900836060007000049f40705c090080070027c010dd05c090083670000401c179ec090080070000401c4b024590080070000401e7a05c09008007002030100705c090080070000401c17024029e40070000401c17025690da7870000401c1703e770d8007002760100705c09008007
  | 7, 5, 2 => 0x211dc0705c500083670000705c3c140020001d7000210100705c3c1a00270000401dfe024020d83b7000210100705c099fc3670000401c09044361080070000401c3903c020d80070000401c9600836108007000040e839024020d800700000010070f019008006001890100705c090080070000401cbb024020d80070000405d5d008360040070000401c1703c590080070000401cfd04809008007000049509b05c090d8007
  | 7, 5, 3 => 0x210112812c090083670006c0100712c0f0080070000401c1700836210757000700e0170083616c0070006c010074240f0080070000401c1703c3f0d8007000042d417188360500070000401c17594020d8007000040e8170243f0d80070000401c170f0022100070000401c1723c0211c0070000401cba03c020003b70000401c1719c500080070000401c090648f0080070000401e09008361080070000401cfd0247e0d83b7
  | 7, 5, 4 => 0x210100721c09008367000042d462008361080070000401c1702436a0c0070011601d013a0090080070000405c910247e0d8007000073dce8024020d80070000705c3c02406008007001160100703c020d80070000705cc1018020d80070000401e82024020d80070000401c17a04090080070002101c170f0090081870011601ce8024360500070000401c0900836a000070000401c17140021b40070000401c0243c5b108007
  | 7, 5, 5 => 0x401d0105c0f0080070006a0e017024020d80070000439417024020d83570007701c17008361540070000401c090bc021080070000401c1702402a100070000401c170f0a3008007000040e817024360500070000401c12024020008670007013c3805c090d80070000401c190083616c0070004f01c17024360600070006c010170085b00400700116010072e80f0080070000495007048090080070000401c170f0022f0007
  | 7, 5, 6 => 0x40e809008361080070000401c17024029080070000401c1700836a200070000401c1703c020011370000401c0f008362f00070000401c170f1050080070000705c09009880600070015701c17024020600070000401e87024020d8007000040240243c420040070000705c4500836a180070000401c172e80f0500070000405c0f23c02004007000073dc7c024020d80070000401c170f05d008007002850100705c09008007
  | 7, 5, 7 => 0x401c1747809008007000073a009008365e40070000401e8e03c020d8007001ad0100705c090080070000401e8d03c020d80070000401cba03c021080070000405c020d8470040070000401c0f008360024870000402419008360040070000401c1700836a300070000401c17a2c020d80070000405c0900836a28007000210100705cab0083670000401c0900836a240070000401c172700216c0070000401c0f00836108007
  | 7, 5, 8 => 0x2530100705c0f0080070000401c4812c090080070007005c0900836a500070000705c3c144060080070000401c170f0c20080070000405c0900836a4c0070000401c39174020d80070000401c170f0c10080070000405c0900836a488670000401c1702402a440070000401c17a4009008007000210100705c091803670028f0100703c020d80070000401c17144020002570000401c172647e0d80070000705c7c0248f008007
  | 7, 5, 9 => 0x705c7c0083616c007000890100705c0f0080070000705c09018360500070002101c17024360501870000401d152e80f0080070000401c17a40990080070000401c171743f0d80070000401e97048090080070000401c67024021080070000401c171200f0080070000401c172a0600d80070000401c1702436a580070000405c9c024020040070000705c51018020d87570000401c17024141b4007002950100703c020d8007
  | 7, 5, 10 => 0x401c17024020da9e70029d0105405c090080070000401c390f009008007000700104b03c020d8007000210100705c090443670000401c1702507050007000210100705c960083670000495017024020d83570000401c170d8142f00070029c0100705c090080070000405c0900836a6c0070000401e9a03c020d80070000401c090086d1080070000401c0900836a640070000401c17068090080070000401c1702698008007
  | 7, 5, 11 => 0x401c170d00f0080070000401c37a94020d80070000401c17a90020d80070000401ea3024020d80070000401c1703c029780070007035017024020d80070018301c0900836a880070000439417024020d80070000401ea1024020d80070000401c17174360500070000702406008361080070000401c1702402a800070002101c09008361081870000401c0900836a7c0070000401c1702402884007001bd0100703c020d8007
  | 7, 5, 12 => 0x401c0900a241080070007701007048090080070000401ca30083610800700004aa00705c090080070006c01007a9c090080070000405c6706809008007000171f009008360040070000401c09009071080070000470c0705c090080070000401c020d8bc1080070000401c170f0090fc0070006c010072ac021080070000401c0903c590080070000405c09008010018d70000401c17a98020d80070000401c174e809008007
  | 7, 5, 13 => 0x210100705c090bc0270000401c170085b000a070000401c12024020040070000401c1704851008007002ab0100705c090083670000401c172ac0243c0070000401cbb188020d80070000405c0241c5b0040070000410cfd024020d800700021010b505c620083670000401c17026aa0d80070000401c174c00216c0070000401c170f0510087570006c0100705ca80080070000401ea9024020d80070000401c5d00836108007
  | 7, 5, 14 => 0x401c17104090080070000401c17a94020d80070000401c17ac0020d80070000401c390243f0d80070000401c17024028b00070000705c09abc360600070000401c170254d0d80070000705c09078020d81d7000044740705c0905000700004ab8170248f0080070000401c17308360500070000401c17024020019e70000705c0900836ab40070000401c1702402ab00070000401c173043605000700021458073a009008367
  | 7, 5, 15 => 0x6c0100703c020003b70000401c170083624eb370006c3680705c090081d70000447407024021080070000401cc2008361080070000401cc1008361080070000401c4b0f00f00800700007ac8090083675c007000074f8171f0090080070000405d30024020040070000401c17ac4090080070000401d090f00f008007000210103a05c090083670006c010072ec090080070000401c170248f0083570000401c1202402060007
  | 7, 6, 0 => 0x6c01c170085b0600070000405c3c0085b0040070000401c0f008360020170006c01007adc090080070000401c39024360500070000401c17030090080070000401c1702402ad8007000042d4bb188020d80070000405c0900801000a070000401c17654090082570008801c17026b50d80070000401c0900a331080070000401c171440217c00700070010170d0090080070000401c1702402ad0007000210100705cba03c027
  | 7, 6, 1 => 0x401c87a90020d80070000705c0f23c02060007001161b00401c0f008007000210100705c670240270000401c17664020d80070000405c0900836afabd70000401c0916402108007000210100705e1d0083670000401cfd0248f0083b70000401c17af0090080070000401c170083616c3570000401c170263b008007002bbae80705c090083670000401c1702402ae40070000401c17024028e80070003805c0900836ae0007
  | 7, 6, 2 => 0x705c06008360007570000401c17b00020d80070000401cbb03c020d80070000401c170f0510500070000401c5405c0f0080070000401c17364020d80070000401c0900836afc0070002101007878090083670000401c370248f008007000070240243c42060007
  | 8, 0, 0 => 0x10070243605042001c000000401c17024440d8007000000104305c0900836001c002200401c170f0090080080000401c17026c3008360020000111d01c3805c090080080000401c3805c3c024020020004580705c09008360600080000401c17024020dac20020000100705c09b04020d800800000010073dc0900836001c001b00401c17024020008680000401c17024020da3e0020001b0049500705c090080080000401c090083616c420020000100705c0f0083611c008
  | 8, 0, 1 => 0x745417024020d818002000000210100705c3c0240270007701c1702450008360020000100705c0923c020007580000401e4605c090083600200001017024020d8016800080000401c1702402b143600200001c17024020d8420600080000401c17b1009008360020000101714409098020d80080000401c1703c020d80021a0000100705c0900836a880080000401c171f009008360020000125401c1703c020d80080000401c1708c0f008360020000100705c09264020d8008
  | 8, 0, 2 => 0x401c17024020d80031a0000100705c0900836850008000771b00401c170240200200001c170245000836060008000213680401c17024020da0001c0070e017024020d8008000000100705c0900988001c00001570100705c09008007000700125405c0900836002000010070e017024360500080000401c170083616c001d6000012c701c17024020d8008002c60100705c09008360020004580705ce8024020d80080000401c17024020da920020000000413c0705c090d8007
  | 8, 0, 3 => 0x770100705c0f00836002000010079b817024020d80080000401c17024ac008360020001b00401c1702402060008000b501c17024020d8180020000101755009008360040080000401c172ac09008360020000100705c0900836af80080008801007024020d84200200001017024020d8010007580000401c17024020d8000d60001b00401c17024020040080000401c38024020d842002000010073f4170f0090080080000401c17026c8008360020000840401c17024020d85b8
  | 8, 0, 4 => 0x401c1703c020d8180020004580401cfd024020d8008001f30100705c090083600200056c0401c17024020d8008000000840401c0900836109c000100705c09110020d80080000401c170f0090080021a0000100705c0f008360040080000401c1794409008360020000100705c09008362b8008000049500705c3c024020020001c00401c170248f008008002680100705c020d85b002000010073f409008360003b80000401c17024020da5a002000000210100705c090d8147
  | 8, 0, 5 => 0x453c17024020d801002000010b505c09188020d80080000401cfd024020d8420020000100705c09b28020d80080000401c17b2409008360020001b00401c173a0090080080006c0100705c091bc02002000011d001c17024020d800800021012ba01c17024020da000220049500705c090d80080006c0100705c0900800282000010073f41702436050008000700100705c020d85b0020000112801c170244a0d80080000401c17024020da490020000100705c09258020d8008
  | 8, 0, 6 => 0x401ce812c0900836002000aec0401c17024020d80080000401c1714409044360020000100705c09009070040080000401c174c009140020020000100705c51188020d80080006c010dd01c17024020020000840401c3805c090083680000401c3005c09008360020000100705c0900836002738002080840401c17024020da0000100705c0900836b2c0080000401e9705c3c024020020001a80401c17024020d80080007001017024020d8010020000104f01c17024020d8008
  | 8, 0, 7 => 0x770100705c3c024020020003d86c0100705c090080080000401c09008361080021a0000000401c090090f1080070000495007024020d8420020001b00401c17144090080080000401c170e409008360020000000401c1703c8f008007000001c03805c0900836001c000100705cba0240f0080080000401c173a00f008360020000006c0100705c0216c007000212200401c17024020da00001007454fd024020d80080000401c17024360500021a0000100705d430083616c008
  | 8, 0, 8 => 0x401c17024020d88400200001c17024020d8180007580000705c09140020d8000760000840401c17024680083680000401c170f009008010020000000401c170083611c0070006c0100705c4b02402002000010dd01c1703c020d800800000010070241900836001c001dc0401c17140020d8008000001b00405c0900801001c001b00401d0905c090080080000401c17b100f008360020000101750c0900836004008000210100781c17024020da0000840401c170248f008008
  | 8, 0, 9 => 0x101703c020d801001c00010074241703c020d80080006c0100705c09008000760001b00401c170240245c0080000401c17024020d8bc0020000100705c09008368a4008000048140705c09008360020000100705c0900836002ce80000401c1702402b34360020000000401c17270090080070000705c0900836061960020000100705c5103c020d80080000401ecc05c09008360020000100705c3c02402060008000210100705c020d85b0020000100705c09008367ac008
  | 8, 0, 10 => 0x401c1724409008360020000100705c09008367740080000401c17b3c020d85b002000a3c0401c17024020d80082200401c17024020d80021a4000100705c09414020d8008001570840401c17024020020001c00437417024020d80080000401e8e05c090083600200001007a3417024020d800800021010073f417024020da0000100705c09174020d80080000401c17024020d8009220000840405c09008360040080000401c17024a3008360020000100705c4b03c020d8008
  | 8, 0, 11 => 0x210125401c17024020da0000100705ce80f0090080080000401e9a05c090083600200001c1714409018020d80080000401c17024c2008360020001dc0401c09008361080080000401c1730409008360020001b00401c17024620080080000401c1702436050010020000100705c0f008360001d80000401d3605c09008360020000100705c0900836001c48002950100705c09008360020000000705c7c024020d80070000401c1702426008360020001dc0401c1702436050008
  | 8, 0, 12 => 0xda0100705c0923c020020001b0044a00705c090080080000401c171880f0083600200001017024020d80154c008000000100705c0900800281c00010dd01c170f0090080080000401c0900836108180020000000405c0900907004007000000100705d3002402001c001c00705c09008360600080000401c0900836108010020006f40401c17024020d8008000210100705c090083621a0001c00405c4b024020d80080000401c1702436050180020000100705c0900836ae0008
  | 8, 0, 13 => 0x401c172ac020d8420020004580401ce8024020d80080000405c09b4c020d8010020000100705dfe024020d80080006c0100705c095a4020020000100705c51024020d87580006c0100705c0903c02002000011d001c1703c020d8008002d20100705c09008360020000100705c3c144090080080000401c170248f0085b002000b440401c17024020d8008000891dc0401c17024020020000100705ed0024020d8008000000100705c3c0085b001c00010073a009008360003b8
  | 8, 0, 14 => 0x401c17024020d80080600001007404173a0090080080000401c1758809008360020000112801c1703c020d80080000401c173a0090d8140020000000401c17024020d83570006c0100705c09008000ee0000100705c4b0f009008008000044a00712c09008360020000006c01c170240206000700000010170f00900801001c0001007424170f009008008000da0100705c020d85b002000010070262d008361080080000705d43024020d818002000010073f4170247e0d8008
  | 8, 0, 15 => 0x401c170f009008000760000100705cc1008360001d80000405c090083616c010020000100705cbb024020d800800000010073f409008360edc000000401c0923c02108007000043740705c090d8140020000100705c0f5a4020d8008001161b00401c1702402002000010073a00900836108008000da01017024020d801002000000f60100705c09008007000700101702462008360020000100712c0903c020d80080000401d090240f008360020000100726c17024020d8008
  | 8, 1, 0 => 0x401c17144090d8140020000840401c17024020d80180000437407024020d8420020003f00401c17024020d80080000401c17024020dad50020000840705c09008360600080000401c17024020dad40020000100705c09008366800080000401c090083610aa20020000100705c0f008360003b8000000100705c360505b001c000000401c37024020d800700000010070f01202402001c000000705c0f00836060007000211dc0401c17024020da0000103805c0900836000868
  | 8, 1, 1 => 0x100705c0900917001c000100705c4b0243605000800000010170243605001001c000100742417024360500080000401c1702406008360020004580401c1703c020d8008000210100705c0900836062000b5c0401c17024020d8008001440100705c09008360020000000401c020d85b1080070006c0100705c09008420020000100705ed6024020d800800000010170242600836001c00010078c417024020d80080000401d153a009008360020000000405c91024020d8007
  | 8, 1, 2 => 0x401c17024020da4000200001c17024020d8180023d800004b600705c0923c020020000100712c09008361080080000401c3805c0923c020020001b00401d1505c090080080000401c1714062008360020000100705c09009140d800800000010090083610801001c00010074240900836108008000043e80705c09008360020000000401c172e8090080070000489c0705c09008360020000100705c3c02462008008000000000401c1202402001800010071440900836108008
  | 8, 1, 3 => 0x401c17b680900836002000010b501c17188020d8008000044a00705cc2008360020000112801c170f0090080080000401c175500900836002000010070e0170083616c00800004b640705c09008360020000100705c0f414020d80080006c0100705c091400200200001017024020d8017640080000401c1702436050000760000100705c020d85b002b380000401c17024020d8f90020000123001c170083616c0080000401c1703c020d8420020000000401c17264020d8007
  | 8, 1, 4 => 0x401c170f0095a40200200001007b6c17024020d80080000401c17024a8008360020000100705c3c0240f0080080000413c070e017024360020000840401c173a009008368000880100705c020d85b0020004980401c17024020d8008000001dc0705c5000836001c00010074541703c020d80080000401c1703c020d80071200001007024020d8420001d80000401cab024020d8420020000100705c0900836490008000700100705c09008360d60000100705c0900836658008
  | 8, 1, 5 => 0x2680100705c09008360020000100705c510083600075800070010070dc0900836002000084043740705c090083680000401c170083616e2f0020002200405c0900836004008000000100721c0900836001c000100705c3c024020003b80000401c17024620d8140020000100705c5003c020d80080000001c170f00900818001c00010070e817024020d8008000040e017024020d801002000000044a04b024020d80070006c010b501c1702402002000000210100705c0923c027
  | 8, 1, 6 => 0x705c090083616c180020000000401c172ac020d80070000401c1702402ad4360020000100705c0900836a500080000401cfd05c0923c020020000840401c1714409008368000042d40705c0f008360020004580401c170f009008008000da01c17024020d81800200001007024020da49108008000880100705c095a436002000010070240f008360003b80000401c17024020d800b720000100702462008361080080000495017024020d80021a000000210100705c020d85b7
  | 8, 1, 7 => 0x401c170f009008420020000100705ede024020d8008000044a007024020d8420020000100705c096d4020d80080000401cfd05c020d85b002000001570840401c170240270000401d1505ca30083600200001007b7417024020d8008000210100705c4b024020da0004580401c0903c020d80080000401d4f05c09008360020000002101017024020d8017000210100742417024020da000b18210100705c090083680000401c1702650008360020000112801c1702436050008
  | 8, 1, 8 => 0x401c0900836108000ee0000100705c09008364a80080000001c090083610818001c0001007454170f009008008000043f417024020d8010020000840401c17024020d81d80000401c095a4020d8420020000000401c17258020d80070000401c0903c020d8420020000100705c0923c020008680000401c1702436050000ee000a746c0100705c090080080000001c170243605018001c00010d401c17024020d800800007ac817024020d8180020000100705c0903c36050008
  | 8, 1, 9 => 0x210100705c09188020da0000011601ce8024020d8007000000100705c090bc02001c00010075bc17024020d80080011601007024020d84200200056c210100705c0900836800000010b505c6200836001c000840401c17944090083680000401c170f00914002002000010074540903c020d80080000401c170083616c0021a000010073dc17024020d80080000401c176543c02402002000012df01c17024020d8008001160100705c090d8140020000125401c170083616c008
  | 8, 1, 10 => 0x4b880705c09008360020004180401c17024020d80080000401c1750c51008360020000100705c09008365e4008000000100705cba03c02001c0001c3805c09008360600080000401c170f0090086d002000010b501c170f009008008000000103a05c0900836001c000100705ee1024020d80080000401c1719c3c024020020000100705c090d8141080080000405c09008360040021a000012e001c17024020d80080006c0100705c09008001d60000125405c0900836004008
  | 8, 1, 11 => 0x401c170248f008010020001b00401c1712009008008000000100705c090086d001c00aec210100705c09008368002e30100705c09008360020000100705c09140360500080000401d15024020d84200200060c0401c17024020d8008000000100705c6702402001c001dc0401c170248f008008000700100705c09180360020000100705c0f00836000758000210112801c17024020da0000100705c09348020d80080008801c17024020d81800200001007024020d842002488
  | 8, 1, 12 => 0x100705c020d8bc001c000840401c17024020d83b80000401c09140020d8420020004c40401c17024020d80080000401c170248f008180020000000705c09018020d80070000401c17b9409008360020001dc0401c170083616c008000000840705c0900836061c0001007b9017024020d8008000891b00401c17024020020000100705c09008360023d8000da01c17024020d8000760000100705c09b3c020d8008000210100705c095a4020da0000840401c170240f008368
  | 8, 1, 13 => 0x214580401c17024020da0001dc0405c09008360040080000401c17024d9008360020001c06c0100705c090080080000401c17024020d80064a0000100705c090083654c008000000100705c5d00836001c000100705c09b98020d80080000705c0900836062860020003680401c17024020d81d80000401c170083616c01002000010b501c1702436050008000000100705ca300836001c006c06c0100705c090080080000405c090083600400af60000000401c170240241c007
  | 8, 1, 14 => 0x401c170083624c5b00200001c171140900836060008000210100705c090083610a0001c00401c1703c020d80080000405c090083600418002000000044740705c09008007000000100705cc200836001c000100705c0f940020d8008000000100705cc100836001c00010e505c09008360001d80000401c17026d300836002000012e701c17024020d80080000437417024020d80021a00001cfd05c0900836060008000042d407024020d8420020000100705c020d85b060008
  | 8, 1, 15 => 0x43740705c0923c020020000100705c5000836000758000210100745417024020da0000100705c09008365c40080000705c09008360600021a0000000401c39024020d80070000401c17ba409008360020009500705c09008360600080000401c170f009008001d60000101712c09008360008680000401c17024020d800ba20008fc6c0100705c09008008000000100705c0916402001c006840405c09008360040080006c0100705d43024020020000100705ce80248f008008
  | 8, 2, 0 => 0x211b00401c17024020020003d80401c170248f0080080000401eb205c09008360020006f4210100705c090083680000401c171440923c020020000100752c17024020d8008000000100705c51008361d5c000006c0100705c0f008007000210100705c09140020da0000100705d4303c020d80080000401c170f0ff024020020000000401c170f051008007000000100705c8f0085b001c001b00401c5405c090080080000401c1713409008360020000100705ce80083616c008
  | 8, 2, 1 => 0x401c17144020d85b002000084042d40705c090083680000401c1719d43024020020000000401d0903c020d80070000401dc905c09008360020000000401c17024020011370000401c1712c0923c020020000000405c0923c020040070000401d0905c0923c020020000000401d0105c090080070019701c17024020d818002000010173a009008360040080000401c17708090083600200001cfd05c7c024020d8008000047000705c0900836002000010dd01c170083616c008
  | 8, 2, 2 => 0x401c1712c020d85b0020000840401c1703c020d80080000401c17024190083600200001017024620083600086800000010170083616c01001c0001007424170083616c008000f62200401c17024020020000100705c090d814000758000043e807024020d842002000010dd05c09008360040080000401c17024020d8550020002240401c170f00900800800004ba80705c09008360020000100705c090090f1080080000401cf7024020d8000760000000401c4b03c020d8007
  | 8, 2, 3 => 0x2240401c1702402001c00010b501cbb024020d80080007701c17024020d8180020000000401c17120090080070000401c0900836108001d60000100705c09110360001d8000700100705c3c024020020000101714409008360040080000401c170f034024020020000100705c0923c020001d800004ae80705c090083600200001007024020d8423e40080000401c17024020d800bae0000100705c09008362140080000401c17024020d9d90020004180401c1703c020d8008
  | 8, 2, 4 => 0x405c0900836af8010020000100705d430f0090080080011b0100705c09008360020000100705c091888f008008002ec0100705c09008360020000000401c170d0090080070000401e6e05c020d85b00200001c17024020d81875c008000043740705c090083621a0000100705c020d85b0001d8002080100705c090083600200001c17024020d8010600080000401c17024020d800ace0000101712c09008360040080000442417024020d8010020000123001c17024020d8008
  | 8, 2, 5 => 0x401c17026ef23c020020000100705c091a0020d800800000010072ac020d842001c001c00401c17024360500080000401c17024020da2f0020000100705c620083616c0080000401eee05c09008360020000110a01c170f0090080080000401e0705c09008360020000100705c09009880001d80000401c170241e008360020000100705c09008360012180000401c1750c500083600200001017024020d8010001d80000401c170083616cae002000012ed01c17024020d8008
  | 8, 2, 6 => 0x401c170240f23c0200200001007bc017024020d8008000210100705c3c02402002000010e501c17024020d80080000405c09188020d8010020000100705c0900836a18008000043f41724409008360020000000401c172a0020d8007000000100705c3c03c02001c001c00401c09008361080080006c0100705c090085b00200001c17026c1008360600080000401c17024020d9ba00200001c17024020da3e060008000044a00705c0923c020020001b0da0100705c09008008
  | 8, 2, 7 => 0x401c17024020d847002000010b501c170249a0d8008000da0100705c0f00836002000368040e817024020d800800000010072ec0900836001c000000401c5405c090080070000401c170248f008000ee0000100705c09008360014280000001c170248f00818001c000100705c3c02402000258000044a00705c020d85b0020000840401c17024020d87580027c0100705c090083600200001c173a00900836060008001160100705cd9008360020000100705c0900836074868
  | 8, 2, 8 => 0x401c1711409008360020000100705c020d85b0003b8000001b00401c0900842001c004580401c170248f0080080000401d43024020d8420020000000705c020d85b0600070000401cfd05c99008360020000112805c09008360040080000401c09008361092a0020000100705d690083616c008000dd01c17024020d818002000bc40401c17024020d80080000401c1703c020d85b0020000000401c0f008360003b7000003680705c0900836075c000006c0100705c09050007
  | 8, 2, 9 => 0x401c5102419008360020000000437417024020d88670000705c4b024020d8180020004580401c170083616c0080000401ef305c090083600200000017024020d8010600070000742417024020d8180020000000401c1703c36050007000000100705c090090f001c0001007bc8170248f0080080000401c1702423008360020000101702569008360040080000405c0903c020d80100200001c171440900836060008000004580401c0f00836001c000000401c1702402000257
  | 8, 2, 10 => 0x401c17024020d800bda000084700100705c09008368000da0100705c5d008360020004580405c09008360040080000401c170083616cbc0020000100705c09008360027880002101007024020d8420020000100705ef5024020d8008000000100703c020d842001c000100705c37024020d80080000401c170f01202402002000010073f417024020d83b80000401c170248f008420020000840401c17024360500080000405c0900836004000ee0000100705c0900836002f48
  | 8, 2, 11 => 0x405c0900836108010020000100705c091408f0080080000401c4305c090083600200060c0401c0900836108008000000100705c1202402001c000000401c170f050008007000881b00401c17024020020000000401d1503c020d8007000700100705ca8008360020000100705c80024020d80080000465c0705c090083600200001c17024020d8180001d8000044544305c0900836002000012f701c17024020d80080000401c170083616c420020001b00401c3805c09008008
  | 8, 2, 12 => 0x42d40705c0923c020020002200401c1703c020d8008000000846c0100705c09009c000100705c500083616c0080000705c09188020d8180020000840401c1750c090083680000401c1719c0923c020020000000401c170240217c0070000401e1a05c09008360020000000439417024020d80070000401c17024020d800af60000100705c3c0240216c0080000401c3805c0f008360020000125401c87024020d80080000401d1505c020d85b0020003680401c170f009008008
  | 8, 2, 13 => 0x840401c1703c020d9c004a00705c09008360600080000401c17024020d9d70020000112805c4b024020d8008000042d40705c020d85b002000012fa01c17024020d80080000405c09140020d8010020003680401c170243f0d8008000000100705c3c02414001c000100705c090085f000758001e70100705c090083600200001c173a009008360001d8002f90100705c09008360020003680401c39024020d80080000445417024020d8010020000100705c0900836002f88
  | 8, 2, 14 => 0x2fc0100705c09008360020000125401c17258020d8008000770100705c51008360020000100705c090d81416c0080000705c095a4020d818002000010b505c090083600400800004bec0705c090083600200001c170240f00836060008001a10100705c09008360020003680401c17024360500080000401c1721c09008360020000000401c3c02402108007000000100705c0900952001c000100705c9c02462008008000700103805c09008360020001b00401cfd05c09008008
  | 8, 2, 15 => 0x10073f41703c020d80080000401c170262d008360020000000401c17364020d80070000401c17024020d89300200001c17024020d8180003b80000401cfd12c09008360020003680401c0900836108008
  | 9, 0, 0 => 0x4580401c17024020d80080100705c09008360003b80000705c09008360600070100705c095a4020d80080100705c0903c020d80080112801c17024020d80080100705c09188020d80080100705c09008360001d80100705c4b024020d80080000405c09008360040070100742417024020d80080100705c51024020d80080000401c170083616c007010dd01c17024020d80080000401c170248f0080070100705ce8024020d8008
  | 9, 0, 1 => 0x10070e017024020d80080000401c09008361080070000401c17024360500070100705c090083616c0083680401c17024020d80080000401c170f0090080070840401c17024020d80080000401c1703c020d80070006c0100705c090080070100705d43024020d80081c00401c17024020d80080100705c0900836000758010b501c17024020d80080100705c09140020d80080100745417024020d80080100705c0900836108008
  | 9, 0, 2 => 0x100705c09008360600080100705c09008360040081dc0401c17024020d80080100705c09008360008680125401c17024020d8008010073f417024020d8008000210100705c090083672200401c17024020d8008
  | 10, 0, 0 => 0x401c17024020d8007
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfffe0000003ffffc00000fffe0000000000001fe1f81f8000000007fe600000000fc0003fc0600000000007fffffffffe00000001ff9800000003f0000ff018000f0f1e79e1e18079e6786fc0007ffffff00000fffffc0007ffffffffff800000000000000
  | 0, 1 => 0x1fe0000000003f0000ff018000fcfde79e1e18079e6786fc0007fe6000cc000ff2003fe860003fff0007e0007ff001ffc30001fff800000003f0000ff018000000000198000000007fd003f07f80fc000ff0fc0fc3fc660003c3000078786018001e1bf
  | 0, 2 => 0xf001fffc003fc003ffc00ffe187fcfffdffc000000000000003fff8019fff33fff00dffc0179fffc3c386187879fe18661e400001fe0000000003f0000ff018000ffcc00198001fe4007fd0c0007878f3c00f00000f03c0660003fff000000007e0001fe03
  | 0, 3 => 0x1ff9800000003f000000007fffffffffe01fe1f81f80000000000000000000000000000000003fff800000007e0001fe030001fffbcf3c3c300f3ccf0df87fc0000001f9ffc000007fff3c007fff00000000fc0003fc07ffffffffff80000000001ffff
  | 0, 4 => 0xff8000000003fc000000ff187fff000000001fe0000007f8c03fe7fe6ff2000000000000001fffc000ffffffff81fffe01fcffffffffffc00003f0000ff018000ffcc0000000000000000000000000000ffffffffffffffe0003c3c79e7ff8601e799f9ff
  | 0, 5 => 0xe380000003f3f3800000fcfe0000ffcc00000001f80007fd0c0007fe600000000fc0003fc07ffffffffffff80781f81fffff0001fff800000003f0000ffe18000f0f1e79f9e18079e67fffffff8019ffffffff03fffc03f80003ff30007f8007ff801ff43
  | 0, 6 => 0xf0000000003fc003ffc00ffe0071ccccd96599995c6595665abfff80000000000000000000001ff0000000667fd000001ff780001e183cc3c3c300c3c8f0df87fcffcdfe401fe1f81f87f8cc0007e7e000fcfcee3efbbf387e003c3c79e7ff8601e799ffff
  | 0, 7 => 0x1e1e3cf3c3c300f3cc000007fcffcdfe401fe1f81f87f8cfc007fff00000000fc0003ff861ff3ff37f9667fd7f97f5ff7bf001fffc000000000000000007fff0000001ffffe0000000003c007fff000ff000fff000000000000000007ffff8000000000
  | 0, 8 => 0xfffe01fffffffffc0ffff00fe0000f0f1e7980000060007840fffffffffff00ff0fc0fc3fffe0003c3c79e7878601e799e1bff0000000003ffc3000000fffe07ff0001ffe01ffe001ff800f00006666000ff000fff003ff860003333000000000000000000
  | 0, 9 => 0x1e1e3cf3ffffc0f3ccf0df80000000001f9e18000007fff3ff07ffffc000ff0fc0fc3fc660003ff30007f8007f9001ff43f0000000003fc00000000ffe00000f0f0001e1e1807800786fc3fe7ffffff00ff0fc0fc3fc6600033330007f8007ff8019942
  | 0, 10 => 0x330003fc800000007ff0001ffffe001ffe00000f3ffffffffffff00f03f03ffffe1c700000007ffff8000019968ffff999b2c8000000000000007fe000fff81fffe007ff8007c3ffffffffff00ff0fc0fc3fc660000000000007f87e07e00000
  | 0, 11 => 0xff9ff9bfcb3332b8cb2accb50000ffcc00198001fe400665083f07f80fc000ff0fc0fc00001e003fc0000000007e0001fe03f03e01fc0fffc03c0fc0f00e607fcfffdffc01fe1f81f87f8cc0007e7e000fc000e3e003f3860003ff30007ffffffffffff43
  | 0, 12 => 0xff9fffbffbf3ffbffbfeffff8000ffcc00198001fe4007fd0c3fe7ffeffe00ff0fc0fc3fc661f83fff7e07e7f87ff7e1fff300019998003fc0038c800cca107e0000000001fe0000007f8c038e7e00f80fcfcee00f83f3fe00000000007878601e799e1bc
  | 0, 13 => 0xe01980320003fc3f03f0cc1107fcffcdfe401fe1f81f87f8cfc01801900d3300500d01401081c733336597ffffffffff996a0001ff9bcc333c23fcbc8ffbdffff0000001ffffffffff800000007878000fc00003c003ff860000000000007f87e07e1fe33
  | 0, 14 => 0xfc1fe03f03ffffffffffff1987e0ff01f81fe01e07e07ff8cc3f07f80fc0000000000000001fffc000000000007ffffe00030001999800330003fc800ffa17fffffcc001ffffffe4007fffc0006666c30fff0cffff3332d5fffc0000007fffffffffffffc
  | 0, 15 => 0xe01f9fbe03f3f038fbe0fcf98000f0f1e79e0000078007860c38e7fe6cb200000000000000000000000007f8007ff80000000e01fe0320003fc3f03f0ff118000ffcc00198001fe4007fd0c0007878f3cc0f08030f23c2760003f3f79e7ff867fff99f9ff
  | 1, 0 => 0xf001e1e0003fc0000f000ffe1ffff00000000000000000000003fffffffff00ffffffffc007e00000000007f80781f81e01cc0ffe0003ffffc003ffc00ffe1f81f00fe07e01fe1f81f8007300000000000ff0000000033281fffffc07e0007f87e07e1fe33
  | 1, 1 => 0xe39f9fbefbf3f3b8fbeefcfffffffffffffffffffffff8000000fff8003f0000ffc003ffc1e1c700000007e7e7000001fffc0000000000330003fc80000000000ffcc00198001fe400000003fe7fe6ff2ffffffffffffef60003c3c79e7ffffffffffe1bf
  | 1, 2 => 0xf0060064037ffffffffffffff87e0f001e0001fe0001e07f8cc0007fe6000ccffaff2febfe861c033336407fff87fffe19962ffffffffffffc03c0fc0f00e600000000001fe001ffe007fd03fff8000000ff000000003ff800000000000660007f9001ff40
  | 1, 3 => 0x1fffc00330003ffc00cca1871cfcfc001f9f9dc7c007e7fc3ffffe6fff00ff0fc0fc3fc661ff3333659667fd719655ff7a00000000003ffffc00000f0de0000f001e01e1e18001e0786fc3f07f80fc000000fc0003fc07e00c00c806ff80781f81e01cc
  | 1, 4 => 0xe39ff9b2c800003f0000ff0187fcffcdfe400001f80007f80fc007ffff3c0000000000000000003ff30007f8007ff801ffc30001fe03c0003c03f03c0ff19ffff000000000001fffffffff3fff8000000fffff00000332d01c73333659000000000000000
  | 1, 5 => 0xff9ff9bfc803fc3f03f0000000000000001fe01e07e07800000007e7e000fc000e3e003ff860003c00780007f87e07e1e0330ffffe03ffc03ffff03ffff1f87fcff01f81f9ffdf81f87ffffc000000000fffff000003fff81f80000000007f87e07e1fe30
  | 1, 6 => 0xfc001fc0fc03fc00fc0fff180000fffffffffffe000000000ffffff80fc0ffffffc0fc3fffe0003c3000066000018001ff430001f9f80000000000000000007fcffcdfe40000000000000000007fff000cc000fff003fe860003c0000078786000001e1bf
  | 1, 7 => 0xe39999b2cbffffc00000ccb40000cccc001fe001ffe007fd083fe7fe6ff2ccffaff2febfef7e00003f8007f80001f80001c0f001fe00003fc003f0000ffe1871cffcd96599995fe5957fdac0007fe6000ff000fff00332841ff3fff7ff007f87e07e1ffff
  | 1, 8 => 0xfffffffffc003cffffff0001f800ffffe78000000000000003fff8000000cc000000003fe8000033330006600071900199420fc1ff9bf0003fc3f03f0ff1987e0ff0000001fe1f80007f8cc3f07f80fc000ff0fc0fc3fc660000000000000007e00000000
  | 1, 9 => 0x1fff8003fc003ffc00ffe187fcffcdfe400000000007fdefc007fff00000fff000ffc0079e07c03f81f807f87e07e1fe3300000000003c3c300f000f0de7803ffffffe06003fffff8000fc018001001ff00f03f03c0399fffccccfff807ff8007fe66bd
  | 1, 10 => 0xfc1fe03f03fc03c0fc0f00e60000ff0000198001f80007fd0c3ffffff00000ffffff000007e00000000007ffff81e79800000ff9fffbff8000000000000007800ffffe79e1e18079e6786fc0007e66000cc000e32003fe860000000000667fd7f97f40000
  | 1, 11 => 0xffe0003fffffffc0ffff00fe0000000000000000000007fffffffffffffffffff000003fff80003fc00007e0007e0001ffc30e39fffbef800003f0000ff01fffffffffffffffffffff800000007f8000000ff0fc0fc3fc061f83ff37e07fff87fffe1ff73
  | 1, 12 => 0xfffe0067ffc03ffc003ff005e7800fffe00000001f800000003fff8000000fffff000003fff9ffffffffffe60007f9001ff43fffe000000333fe800000ffbc7800fffe00001ffe001fffff0fc000000fffff000000fffff81e07ffc07e07f807fe07e001cf
  | 1, 13 => 0x1ff98003fc003ffc0000007fe00000001ffff8000007fff00007878000f000003c003c3061ff00000007ffff800001fffc0001fffffffffffc00000fffe0000fcfc001fffffffffffe70c0007f80000ff000fc0003fe8600000000007f8007ff8000000
  | 1, 14 => 0xf001fffc003fc003ffc00ffe1871cfcfdf7dfffffffffffe7fc3ffffe6fffccfffff2ffffefe1ff3fff7ff7e7e771f7ddf9fffffe0000003ffffc00000fffe07fcff01f8001fe1f81f87f8cc0007e7e000ff000fff003f387fffc000fff81fff800ffe003c
  | 1, 15 => 0x333febfcbfa00000000f0f1e79ffe1e07fe7f86ffffffffffffff000fff003ff861ffc0007fffffffffffffffff0ff9fffffff33febfffffffbdffff0001fffffffe001ffffff03ff800000000fff00000000781c73f3f7df7e7e771f7ddf9ff
  | 2, 0 => 0xe39fffffff3332bfffffccb58000ff00001ffffffffffff80c000000000000000fc00000001e07fffffffff80781f81e01cf0e380000003ffffc00000fffe071ccccd96400000000000000038e6666cb2ffccafffcab32d5e000ccc800000000000006681
  | 2, 1 => 0xfff999bfff33fff8cbffccbf071ccccd965ffffffe5fd665a83807f80f8000fc0fc0f83fc660003fffffffffffffffffffff0e39ff9b2cbff32bfff2affb5ffffffcdfe5ffffffe5fd7ffffff07ffffc0ffff0ffffc3ffe61fff3337fffffffffffff997e
  | 2, 2 => 0xf1c66664d340000000000334af800fffe001fffffffffffff0fc007ffff3cfff0cffff33ffffe003fff8007800001e001e1830e39f9fbef8000000000000007fff00000001e1e7f8619879003f07f8000000ff0fc0fc3fc67e0000c0800018000e08000600
  | 2, 3 => 0x1e003c0003c00003c0ff19871ccccd96599995fe595665a838e6666cb2fffffe32cab32d5e38cccc9a6ffffffffffffffff03e01fc0ffffffffffffffff871cf0f1e79ffffe079e67e7fc3fe7fe6ff2ccffaff2fe800000003c3c79e7878601e799ffff
  | 2, 4 => 0xff9ff9b2cb33febfcb2affbdf800fffe001ffffffffff800003fe7878f3cfcffe03cf33fffe1ffc0000618007980006600000fc1ffffffc03fc3f03f0ff19ffffffffffe00000000000000c3f07f80fc0000000000000001e003fff8007f807fff81fffc3
  | 2, 5 => 0xe39f9fbefbfffff8fbeefcfff81f00fe07ffe01e07e07800003fe6666cb2ccccae32cab32d41c73fffe59666657ffe55996b0ff9999b2c80000000000000007e00001f8001fe0001f8000c00007f8000000ff0fc0003fc07fffffff8007fffffff801ffff
  | 2, 6 => 0xf00600040040c0040040100007ffffffffffffffe00000000003fe0000000ccffaff2febfef1e003fff81fff8007ff81fffc30e39f9fbefbc3c300f3ccf0dff800ffffffffe001ffe007ff0c3f00000000ffffffffffffc601c73333659667fd7f97f5996a
  | 2, 7 => 0xfffffe03f0000000000000000071ccccd965ff995fff95665a80006666000cc000e32003fe841c73f3f7df7e7ff7ff7fdf9fff006006403400000000000000071c000000199994000007fda03f07f80fc000ff0fc0fc3fc61e07c03f81fff80781f81e01cc
  | 2, 8 => 0xfffe0000003ffffc0fc0ffffe071cfccdf6599ff5fe5fd7e5ec3f06600c8000ff0fc0fc3fc65fffffffffffffffffffffffff0fc1ffe3ff3c3ff3ff3fcffdf87e0fff1ff80000000000000003ffe666fffccccae32cab32d41ffc03ffff807ff81fffe003c
  | 2, 9 => 0xf001ffffffffc003fffffffe180000000001fffffffe00000000007ff8f3cf0f0c03cf33c37e1ff3f3f7df7e7ff71f7ddffff00000000003ffffc0000000007800fcfc001fe001c7c007ff0c3f07f80fc000ff0fc0fc33045e38fffffff800007ffffe6697
  | 2, 10 => 0xe39999b2cbffffffffffffff871ccccd965ffffffffffe65a83f07800f0000ff0fc0fc3fc661f83ffffff807f87ffffffe330001fe03f0000003f03f00001f8e3030208206062382088180038e6666cb2000000000000001e003fff8007f80001e001ffc3
  | 2, 11 => 0xfffe0000003ffffc0f3ccfffe07fcffcdfe5ffff5ffffd7fdec0007f80fc000000fc0fc3fc07fffc0000007f80000000000000fc1fe03f03fffffffffffffff800fffe00198001fe4007fd0c0006060c30f0f0c03cf33c37c1c73333659667fd7f97f5ff7b
  | 2, 12 => 0x1e1e3cf3c3c300f3ccffdff8e3333269a6600a01a0299a543ffff80fff00ff0fc0fc3fc661f80000000007f87e07e1fe33fffe0000003fffc000000fff87fffffffffffe000000007ff03fff87800c00f0f3fc00c03c81fffc000000007f8000001fffc
  | 2, 13 => 0xffc00000003fffc000000fff807fcffcdfe5ffffffffffffffc38e7e7efbefffceffffbbf3fe1c73f3f6597fe657ffe55f9eb0fc1fe03f0000003f000000007fff00fe1fffe1fe07e1f80733fffffffffff0f0c03cf33c37e1fffffffff807ff8007fe003f
  | 2, 14 => 0xff9ff9bfcb3332b8cb2accb507ffcccd96599fffc6595665fbc01ffff00dff005fff017ff8ffffc0000007ffff800001fffc0001e1e3cf3ffffc0f3ccffff87e0fc01f0001fe1c01f07f8cc000000000000fff000ffc0079fffc3c3861800787e00601e00
  | 2, 15 => 0xff8000000000000000000000071cfcfdf7d99995c6595665a838e6666cb2ccccae32cabfed400700330197f80781f81e01480e39fffbefbf3f3bffbeeffff871cfcfdf7dffffffffff800003ff8000fff0000000000000781ff0000000666650000019968
  | 3, 0 => 0xf03e0000003fc03c0fc0f00e6781f00f0079fe01e078060073038e6666cb2fffffe32cabf3fc1ffc0007e0007ff8007e0003c0ffe0003fffffffffffff001e07fcffcdfe599ff5fe5fd665a83fe6666cb2fcffee32cabfffc1c73333659667fff197ff996a
  | 3, 1 => 0x3fc3f03f0ff0007fcffcdfe599ff4000007fde038e7ffffff000000000000001e003ffffffff8007ff801ffc30e39999b2c803fc3f03f0cc11071cffcdf6599f95fe5f57fdec38e7e7efbeffffffffffffffe1c7333365966665719655996a
  | 3, 2 => 0xfffffffffffffffc00000ffffffff000000000000000007fff3ffffffffffccffaff2febfef60003fc0000007f87e07e000000e39999b2cb33fff8cbffccbf7fe0fffff800000000000000000007878f3cf0f0c03cf33c37fe07c03f81fff80781f81e01cc
  | 3, 3 => 0xffffe03f0c03fcff03f3ff1987ffcccdffe0000000000000003ffe666fffffffffffffffffe0003c3ff9ff878601ff9fe1bf0e39999b2cbffffffff2accb507fffcfdffff9fffc7dfffe7fc0007f8000000000fc000000001c73ff3659667fd7f97f5ff6b
  | 3, 4 => 0xfffe0000003c3ff000000ffde78e3333269a6666a39a6a99a540007ffffff00000fffffc00061ff00000007ffff800001ff78f001fffc003fc003ffc00ffe1ffff0000001fe000000007fff00007ffffffffffffffffc00060000000000000007ffffe0000
  | 3, 5 => 0xf001ffffcf3fc003ffc00ffe187ff0001ffe01ffe001ff800f038e6666cb2ffffffffffffffe1c73333659667fd7f97f5996a0001999800330003fc800cca1071c00000019999400000665a00007fffffff0f0c03cf33c37e1c733336597fe657ffe55ffeb
  | 3, 6 => 0xe399998003fffffffc00ccb507fffffffff99ffffffffe65ffffffffffff00ff0000003fc61e38c0c0820800000000000600fffe0000003ffffc00000fffe7fff0000001ffffe000007f8c3c007f80000ff000fff003ff87fc73fffe597ffffffffffffeb
  | 3, 7 => 0xf0000064000cc0000340000407fff0000001ffffe00000786f3c007fff000ffffffffffffffe0003c3c79e787ff81e7ffe1bf0e3999ff2ff3332b8ff2fccb57fffffffffe01ffe001ffffffffff87870000f0f3fc30003c80007003f01f7e00701f01c01cc
  | 3, 8 => 0xff9ff9bfcb30003fc800ffa1871cffcd96599995c6595665a83fe7fe6ff2ccffae32cabfef40003fc00000000000000000000e39999b2cbfffff8cb2affff7800fffe001fe000000007ff003fe6666cb2ccffaff2febfef5e003fff8007fffffff801ffc3
  | 3, 9 => 0xfc0000000003fc3f0000ff180000fffde79f9e19ffde67fffc0007f8000000000fc0003fc061c733336597ffe77fffdd996a0ff9ff9bfcb33f2b8cbeafcbd87fcfccdf6599ff5c65f57fdefc007fff000ffff0ffffc3ff87fffc000000007f80000000000
  | 3, 10 => 0xf001fffc0000000000000ffe187e0ff01f8001fe1f80007f8cc38e6666cb2ffccfe3fcbf32d400000000007ff867fff9800000fc1fe03f0000003f0000ff198000ffffffe00001fffff8000c38e6666cb2ccccae32cab32d5fffffc00007fffffe0001ffff
  | 3, 11 => 0xfc1fe03f0003fc3f03f0ff19871c0000000000000000000000000000000000000000003fffe1c73f3f7df000000000000000fffe0000003ffffc00000ffe00000f0f1e79e1ffe079fff86fc0007fff00000000fff00000060003c3c79e7800001e001e1bf
  | 3, 12 => 0xfc1fe03f03ffffffffff0000781f00fe07ffe00007e0000703c7181810410000000000000000003ffffff800007ff80000030e39999b2cb3332bfffffccb58000f0f1fffe1e18079fff86fc0007878f3cf0f0c03cf33c37e1f83fc07e0007f87e07e1fe33
  | 3, 13 => 0x1e1e3cf3c3c300f3ccc095781f00ffffffe01e07fff807303fe6666cb2ffffffffffffef41f83fc0000000007e0001fe03000001fc0fc000000fc0f000007fcffcdfe5ffffffffff8000038e6666fffccccae32fff32d5e07c03f8007f80781f80001cc
  | 3, 14 => 0xffffe03ffc03fc3f03f0ff1fffff0000001ffffe001ffffff3fff87870c300000fc30cc3c801c733336597fffd7ffff5996af0000000003ffffffffffffe0071ccccd965e1e18079e6604abc0180000003300500000001081ffc0007ff807ff8007ffffff
  | 3, 15 => 0xfc1fe03f0003ffff03ffff19ffffffffffffe001ffe0000003c007fe6000ff000ff2003ff861c733336597f8007ff80199420ff9fe03f03ffffff03f0ffbd871ccccd964000000000000003fff87870c30f000fc30003c81e003fff800780007fe001ff83
  | 4, 0 => 0x3ffffc00000fffe07fccccd965fffffc65957fdebfff8000000ffffffff003fff9fffc00000000000000001fe000e39fffffffffffffffffccb587ff0001ffe01ffe001ff800f3c007fff0000000000000000001f83fc07e0007f87e07e1fe03
  | 4, 1 => 0xfffe0000003ffffc0fc0ffffe7fff0000001ffffe001ffffff00007878f3cf0ffc03cf33c37e1c7f33365fe6667f1965f996e0fc1fe03f0003ffff03ffff1f87e0ff01ffe01fe1f81ffff8cc3ffff80fc000ffffc0fc3fc7ffffc0000007ffffffffffffff
  | 4, 2 => 0xe39999b2cbf3f3b8fbeeccb57fff0000001ffffe000007ffffc01801900d333351cd354cd2be07c03f81f8000000000001ccf001ffe0003fc003ff000ffe187e0ff01e0001fe1f81e07f8cfc00007f000ff00f03f03c0381e38fcfcfbef878601e799e7bf
  | 4, 3 => 0xf001fffc003fc003ffc00ffe1f8000000001fe001ffe007ff0c0007f8000000ff0fc0fc3fc661c700000007ffff800001f9fc0001ffffffc00003fffffffffffe0fffe001fffe1ffe007ffcfc0f807f03fff00f03f03ffffe1f83ffffff807f87e07e1fe33
  | 4, 4 => 0xfffe0000003ffffff03f0fffe7fffffffffe00000000007f8cfc007fff000ff000fff003c3061ffc000000667ff800001997cf00001fc0f3fc0300fc0c00e67fffffffffe00000000007ff0c38e7ffffffccccae32cab32d5e07c03f81ffffff81fffe01fc
  | 4, 5 => 0xf03e0000003fc03c0000000e67fff0000187ffffe00019ffff03fff878ffff0fff03cfffc37e1c73ff37f9666657f97f5996b0e3981830c3ffffc0f3ccccb5071ccccd965f9ffdffdff665abc0ffffffffff00ffffffc039e00000000007fffffe07e00000
  | 4, 6 => 0x1ff98003300038c800cca1071ccccd965fffffc7df7665abc000000000ff000fff00000001c700000007fffffffffff9fc0ff9999bfcb33feb8cbfaccbd78e3333269a000000000000003fffffff000ff000fff003ff87fffc03f81ffffff81f81ffffc
  | 4, 7 => 0xfffffffffffffffffffffccb57fffffffffe00000000007ffffffffffffff0000000000000000003ffffff800007e07e000030e39ffffffff3f3bffffffcff871ccccd96599995fffffe65a838e6600c80ffffffc0fc332d41ff3ff37f960784018791e13b
  | 4, 8 => 0xff80000003ffffffffffffbc7fe0ffffff9ffff9ffffe7fffc3fe0000ff200ffa000fe800701f83ffc7fe007f87e07e1fe33f1c600000000000000000334a07fcffcdfe599995c65957fdec0007f8000000000fc0003fc0600000007ff800000007fe0000
  | 4, 9 => 0x1e1e3cf0000000f3cc0001871c0000001ff99400000665a00000000000ffffffffffc0079e003fff8007f8007e0001ffc30001e1e3cf3ffc3c0ffcff0fff8e30000000060620000001803ffffffffff00fff000ffc00781ffc0007ff800000000000000
  | 4, 10 => 0xf007e1e7cf7cfc340f7cdf0df8000f0f1e79ffffe079e6786fc3f0000000000ff0fc0fc00001ffffc3c79e7ffff81e799ffff0e39ff9b2cbffffffffffffb580000000001ffffe079e6000000000000000ff000fff003ff86000000000000000000001fe00
  | 4, 11 => 0xf001fffc30ffc003ffc33ffe1f8e3003269a6666a01a6a8025038e7e7efbe00000000003f3fe1c7333365967e7dff9e779f6a0e39999b2cb33feb8cb2accb5001f000007e0001e00007800300007f8000000000fc0003fc07e003fff8007f8007ff801ffff
  | 4, 12 => 0xf0066664d34cc014734d500428000ffffe7800001fffe60000c0000000000ffff0ffffc000001c73ffffffe6665719655996b00000000003c3ff3ff3fc0000071ccccd96599995c6595665a80007878f3cfff0c03cf33c37fe38cccc9a6800000e69aa6695
  | 4, 13 => 0xfffe0000003ffc3000000fffe781ffffe07ffe01fffe07fff3c3f07f80fc000ff0fc0fc3ffffe003fff8007f807fff81fffcff1c66664d3400cd4000d5334a87fcffcc00199ff5fe4007fdefc01801900dffffffffffc0109e07c03f81fffffffffffe01cc
  | 4, 14 => 0x1e1e3cf00000000000f001871cfffffffffffffffffffffc0007fffffff0f0c03cf33c37e1fff333679e667df19677996af00000000000000000000000007e0ff01f8001fe1f81f87f8cc0000000000ffffffffffc03981f83fc07e0007f8000781fe33
  | 4, 15 => 0x3c3c300f3ccf0dffffffffe00000000000000000038e6666cb2fffffe32cab32d40003fffffffffffffffffffff0ff9e183cc333fe80c3c8ffbd871ccccd965ff995c6595665abc01801900d0000000000001080003c3c79e000000000000000
  | 5, 0 => 0xf001e1e0003fc003ffc00ffe187e0ff01f8000000000007f8cc3fe7fe6ff2fffffffffff32d41c7333365966665719655fffffffe1e1c30c3c3cff0c3300007800fffe001fe001ffe007ff03ff1ff99fcd00ff0fc0fc3fd6e1ffc000000007ff8007fe003c
  | 5, 1 => 0xffc1fffff03fffffffffffff9ffe0fffff81fe001ffe007ff0fc000000000fffff000003ff81fffc03ffffff80781f81e01fc0001fe03c0003fc3f03f0ff198000ffffffe01ffffffff800fc3ff8000f3c00fff000f300079e07c3ff87fff807fff87e01cc
  | 5, 2 => 0xfff9fffffcbfffebffffafffdffff0f0e1861e1e7f861987903c007ffff3cfffffffffffffffffffffffff800007fffffffff0001ffffffffc03ffffff00e78000000000000001fffff8000c38e6666cb2ffccfe3fcbf33dc1ff3ff37f9666657f9655ff6b
  | 5, 3 => 0xffe1e1fffc03ffff0fff001e7ffff0f1e78000000000000003fffe666cb2ffffffffffffffc1ff3fff7ff7ffffffffffffff0001ffffffc00003fffff00007fe0ff01f81fffe1f81f87ffcc3ff8000fff00fff000ffc00001ff3fff7ff7878601e799e1bf
  | 5, 4 => 0xf0019998003fc003ffc00ffe107e0ff01f8001fe1f81f8780cc000000000000000fc0003fc000003c0000000000000001fe03f001fffc003fc003ffc00ff018000000000001ffe001ff80003c000000000ff000fc0003ff801ff3fff7ff66665719655996a
  | 5, 5 => 0x1e1e3cf003c00003c0f0dfff1c0000001fff9c000007fff3ffffffffff00fff000fffffffe00fffffff99802fffffe008700000000003fffffffffffffe0000f0f1e79e1e18079e6786ffc007fff000ff000fff003ff861ff3ff37f97ffffff97f5ff7b
  | 5, 6 => 0xf001fffc003fc003ffc00cca1071ccccd96599995c6595665a80000000000f0f0c03cf3000001fff3337ffe6665719655997ef03e01fc0fc000000000000007fffffffffffe001ffe007fffc38e0000000ccffa00000332d01f83fc07e0007807e0781fe33
  | 5, 7 => 0xffe0003ffc03fc0003f000187fffffffffe00001fffff8000c0007ffffff0000000000000001c73fff6597e6657ff655ffeb00000000003ffffffffffffff80000000001ffffffffff8000038e67e7cf3ccccaff3cef32d40003ffffff800000000000003
  | 5, 8 => 0xffffffffcf3ffffffffccffff8000f0f1e79ffffffffffffffffff8000000f0f0c000003c3780003ffc79e787867fe799ffbf0fc1fe03f0003fc000000ff1800000f0e18600001f861980003fffffffffff0f0c03cf33fffe1f83fc3fe1807f87e1fe7fe33
  | 5, 9 => 0xf03fe1ffcffffc3c0ffcff0fffffff0f1e780000000000000003f07f80fc000f00000f03c0661f83fc07e07fff87fffe1fe33fffe1e1c30c00000000000f207ffff0f1e79e1e18079e6786fc3f00000000f0ffc000003ff780000000000007f80000000000
  | 5, 10 => 0xffffe1e3cf3ffffffffffffff8000f0f1e79e1ff9ff9fe786ffc0f80070030f00300300c0080000000000007879fe18661e400001fffffffc3c33ffffff0dffffffffffffffffffffffff8cffffffffffffffffffffffff8600000000007f8000000000000
  | 5, 11 => 0xfffffffffffffffc0f3ccfffffffffffffffe1ff9ff9fe7fefc0000000000fff0cffff300001fffffff80000000000000000000000000003fffc3ffff0000007e0f0f1e79e1ff8079e67feffffffff8ffcfffffffcff3fffffffff3f7df7fffff1f7ddffff
  | 5, 12 => 0xfffffffff03fffffffff0ffff87e0fff1ff9e1e18079e6786fc0007878000ff000fff003c307fffffffffffff867fff99fffffffffffc003fffffffffffffffffffffe001ffffe000007fff00000000000f0ffcffcff0000000000000007fffffe07e00000
  | 5, 13 => 0xffffffffffff3f3b8fbeefcffffffffffffffffe1ffff87ffcc0000000000ffffffff0000001ffffffffffffffffffffffffc00000000000000000000000007ffffffffffffffff81f87fffc0007f80000ff000fff003fc060000000000000000000000000
  | 5, 14 => 0xfc1fe03f03ffffff03f0ff19ffffff01f800000000000000000007ff8000f0000ffc003ff0600000000000000000000000000001e1e3cf3ffc33fffccf0dfff1cfffff7dfff9dffff77fffc3f07ff8ffcfffffffffffff7e1f800000007ffff800001fe30
  | 5, 15 => 0x1fffffffffffffffffffffe1bffffffe03f03ffffc00000fffe7fffffffffffffffffe007fffffffff80fc0ffffffffffffffe1f80000000000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffeaaa9453ffffd20000fffe4492aaab5d7ffffffffffaa80d5247fe6000dd550ff6503fe87124aaaad75ffffffffffeaa03d491ffdc003fd543ffd40ffa19125f0f1e79e1e184f9e6786fc0005555aeb00000b7fffc0007ffffffffffd5557c95d7f55fc
  | 0, 1 => 0x4481fe0000155543f5140ff01db2dfeffe79f5e196ffe67c7ff5247ff7000ff550fff503fe86e923fff0007eaa87ff281ffc37491fff8003f5543ff940ffe1aa485544001baaa0900007fd013f07f80fc055ff0fd4fc3fc664497c3428a7878613a281e1bf
  | 0, 2 => 0xf491fffc003fd543ffd40ffe1bffdfffdffd5155d2555f557f2adb8019fff22aaf009afc0179bb683c386187879ec18661e40d491fe88003fd543f5140ffa1aa48ffcc001baaa1feca07fd0c892f878f3cf0f0c27cf33c37fe923fff8007faa87ffa81ffc3
  | 0, 3 => 0x5491ff9800375543fd940ffa1fffffffffffffffffffffffffe2495555aebaaaaf92bafc0000a923ffb8006eaa87ffa81ff4376dbfffbcf3e3c32dfbccfaffbffd5554a29fbffc900007fff3d247fff000ff550fff503ff86edb555528a0000000000155fc
  | 0, 4 => 0x7ffaaaa9453f7ff920000fffe7fff5554a29ffffe900007fff17fe7fe6ff288aaa922aeaaaf116dc000fff81557800d7e003cfffffffffffffffffffffffffaa48ffcc0011000124400555000000000000555506d450154076cb7d3d79e7ffae37e799fbff
  | 0, 5 => 0x3e7aa8a9453f3f3900000fcfe2a48ff44000aaaa1fa8a07fd0f5247fe6000ff550ff6503fe86edb555528a0000000000155fc7491fea800155543f5140ffe1bb6df5f5e79fbeb8df9e67fffcadb8008fff00aaf000afc0179a923ffb8007faa87ffa81ff43
  | 0, 6 => 0xf491fffc003fd543ffd40ffe18f1ccccd96599995c6595665abffffffffffaaaaf92bafeabf8bff15512886effd240001ff78224be1a3cd3c3c309d3c8f0dfeffeffefff7ffffffffffffdecf0c7e7eaaafcfcee7efbbf387edb7d7d79e7ffae37e799ffff
  | 0, 7 => 0x224be1e3cf3c3c309f3ccf0dfeffeffcdfe5ffffffedfd7fdedd247faa00055550fd4503ff86bff3ff37f96effd7fb7f5ff7bf491fffc002a80024ac00aae07fff5554a29ffffe900007fff3d247fff000ff550fff503ff8712480000007ffffa40000aa00
  | 0, 8 => 0xbb7e01ffffeaaabc0aebf00fe1125f0f1e79e1e184f9e6786fdff6ffaafd455ff0fd4fc3ffff56dfebeffffd7d7dbffffe1bff6daaaa9453ffd7120000fffe05b70001ffe0155e0015f800f05046666000dd550ef650376872823bbb800550004958011140
  | 0, 9 => 0xab6fe1e3cf3ffffdbf3ccf5dfbb6d5554a29fbeb8900007fff3ff47ffffc0ffff0ffffc3ffe7a923ff30007faa87fb281ff43f490aaa8003fd54120000ffe01125f0f0a29e1e184f8a0786fd7fe7ff7ffbddffafffffffef72823bbb8007faa87ffa81bb43
  | 0, 10 => 0x1551000375543fd9405501c125aaaaa29feaa1ffea02a8ffdbfaaff53faa00f02b03eabf93e791112087ffffa40001bb68ffffffffffeaaabe4aebfaafe5da800fff815554005758007c3ffffffffffffffffffffffffe1202a805602aff87ea7e0aa03
  | 0, 11 => 0x5ff9ff9bfcb33babccbbaeebd2a48ffcc001baaa1feca07fd0d3f07f80fc055ff0fd4fc3fc67e923fd50007faa87ea281ffc3b03e01fc0fea803c0ac0f00e63ffdfffdffdfbffdffdff7fffcd047e7e000fc540e7e503f387bb6bffbd75fffffffffffff43
  | 0, 12 => 0x7ffbfffbffbf7ffbffbfeffffaed8ffcd5c5bbff5fedfd7fd0fffffffffffffffffffffffffeffa3fff7e07eff87ff7e1fff394119998003fd543ac900dda127e05500a00abfe0900007f8c0f9efe2af94fcfcee54f83f3fe4497c3c79e7878613e799e1bf
  | 0, 13 => 0xf01dc03b0157fc3f53f0dd11effcffeffe5ffff5ffffd7fdee801801900d2200500901401093e7bbbbf7dfffffffffffbb6b56d9ff9bcc377d63fdbc8ffbdfffffffffffffffffffffffffdd247afa000fd5506fc503ff8600000000002aaa836a280aa03
  | 0, 14 => 0xcfe5ff57fafffffffffffff19e37255aaa575401e05607d50c13f07f80fc000aa0900ac2a861fffd55528a5555792a28155ff5491ff9800375543fd940ffa1ffffffdca29ffffffeca07fffe5867777e38fff5cffff3376d7fffffffffffffffffffffffff
  | 0, 15 => 0x3e51f9fbe03f3f039fbe0fcf99125f0f1e79e1e184f9e6786fd7ae7fe6cb28888a9228aaaad1124aaaad75ffffffffffeaa034f81fe03b0157fc3f53f0ff11eedaffef5d7ffffffffffffd0c892f878f3cf0f0c27cf33c37f6cb7fbff9e7ffae7fff99fbff
  | 1, 0 => 0xf491ebe8003fd541bf140ffe1ffff5554a295555e00000557f02dbd555fff00aafb7fffc007e00000000000000000000000000b6e0003ffd57ffdb53ff551f9c8daa555a8abfe1fa9f82af3e5042222000ff5504800037681fffffd57ea7fffffea7e1ffff
  | 1, 1 => 0x3e7bf9fbefbf3f3b9fbeefcffbb6d5554a28aaaa0da8a07fffd12bff8003f5555ffd453ffc1efdf555528a7efef240001fffc89255556bafffffffffff5501aa48ffcc001baaa1feca07fd0f7ff7ff7ffbffffffffffffef756dfebeffffffffffffffebbf
  | 1, 2 => 0xa0060064035dd555b75455543a7e0f501e00abfe0da9e07f8cd76c7fe6ae2ddffaff6febfe873e23bbbf607fff87fffe1bb63ffffffffffeaaabe4aebfaafe6a48ffee001feaa1ffea07fd0ffffaaaa514fffff480003fff8a923ff30006eaa87fb281ff43
  | 1, 3 => 0x1411dddc00331103dfd40cca19f3dfcfca29f9f9dcfca07e7fd7ffffe6fffddfffff6ffffefebff37736d96effd759655ff7aab6ea0a1453ffffd20000f5de1125f051e29e1e184a9e0786fd3f07f80fc055ff0fd4fc3fc664004004002000000000000084
  | 1, 4 => 0xdfbdffdfbefffffffffffffb5affcffcdfe5bbff5fedfd7fdefffffffffffaaaaf92bafeabf8a923ff30006eaa87fb281ff4346c1fe03c0157d43f53c0ff19bb6dffffffe000016ffffd57fffffaaaa514fffff480003fff93e7bbbbf7dd5557c95d7f1168
  | 1, 5 => 0x5ff9ff9bfcb77febfdbfaffbdc01200aa0575401e0560780001d247efe000fd550efe503ff861683e807e02aff87ea7e1ea334feffe03ffd57ffff53ffff1fbffdff55fa9fbffdfa9f87fffffffaaaa514fffff480003fff89f83fc07e02aff87ea7e1fe33
  | 1, 6 => 0x4fc0ab554ad57fc12ac0fff1844920000001ffffe900002a803fffffaafd4ffffffd4fc3fffea923d710006eaa837a281ff433411f9f8002a00020a800a8e06ffeffefff75555f2575fd55e15247ff7000dd550fff503fe864497c1428a7878612a281e1bf
  | 1, 7 => 0x9f3ddddfbeffffff6aebfddb46a48ffee001feaa1ffea07fd0f7ff7ff7ffbffffffffffffef7602003f8005500001580001c0f491fea8003fd543f5140ffe1af5cffcd965bbbb5fedb57fdaf5247ff7000ff550fff503fe86ffb7fd57ea2aff87ea7e1ffff
  | 1, 8 => 0x9255556bac0028edffff0001fb6dffffe795541925746557f3fffaaaa514fffff480003fff92823bbb8007722079da019942dfd1ffdff03fffc3ffff0ffb9a7e0ff00a00abfe1fa8a07f8cf3f97fd5febffffffffffffc67124aaaad75ffffffffffeaa03
  | 1, 9 => 0xf491fffc003fd543ffd40ffe1ab6c5544a200000000000555e3d247fff000aa00092b002ab81607c03f81fffaafb7fa9eabcf224be1e1453c3c309f140f0dfc002aaab5d6040036ffff8000e0010001001020010010040000d7dc4447ff8055780057e44bc
  | 1, 10 => 0x4fc1fe03f0002a82402b0aa182a48ff44001baaa1fa8a07fd0c2dbd55551400aafb7f500007f124a8285147ffffb7e798aa03ffffffffffeaaabe4aebfaafe7b6dffffe79f5e196ffe67d7fd5247ee6000dd550ef6503fe87124aaaad75ffffffffffeaa03
  | 1, 11 => 0xb6e0003ffc02abc002bf001e4492aaab5d75555f2575f80003fffffffffffffffdabafffff8e923fd50007eaa87ea281ffc37efbfffbefbf7f7bffbeefffffffffffffffffffffffffffffd3607f80ac055ff0fd4fc3fc07bfa3ffbfe07fff87fffe1ff73
  | 1, 12 => 0x2b6e0023ffc02abc002bf005e7a48fffe001feaa1ffea07ff0ffffffffffffffffdabafffff9ffffffffffffffffffffffffffffeaaa9453ffffd20000fffe3eda55555d60155e0015fd5703d242aaaaebff550480affff81607ea9556a55007daa7e001cf
  | 1, 13 => 0xd491ffdc003fd543ffd40ffa1ffed5554a29ffff8900007fff0892f878514f0f0c27c503c37ffffd55528a7ffffa40001fffc00015556bad555436aebf55005e9afeff5d7fffffffffffef0f5247fa2000ff550fd4503fe870002aaa8007faa87ffa80aa03
  | 1, 14 => 0xfdb5fffebafffffffffffffe1dfbffeffffffffffffffffeffd7ffffe6fffddfffff6ffffefefff7fff7ff7e7f77bf7fdfdfffffffeabf53fffff602b0fffe6ffeff45fa1ffffffa9f87fdeed047f7f000ff550fff503f78716dc000fff81557800d7e003c
  | 1, 15 => 0x9215512b8b77febfdbfa5501d137f0fbe7ff5e1e4ffe7f86ffffffffffffffffffffffffffe16dc0007ffaafffb6a7feaa3f5ff9ffdffef77febfffffffbdffff5555fffffffe9015fffff02db800051400aaf00000000797efffbffffff7f7fbfffff9ff
  | 2, 0 => 0x1e39dddfbef3332bdffffccb5e6d2ffab5d7ffffffffffff80c000550000055550fd45015407607c03f81fd500781581e01cc1e3888890437776920000ddb40f9ceecdde5115552455d445a278e7777cb2ffddafffdab76d6c100444000000000000004480
  | 2, 1 => 0x1f7f999bfff33bbf8cbbfccbf4f9eeecdde5ffffffedfd6edad3b07f80f8055fd0fd4f83fc6600000000002aaa836a280aa03deb9ffdf2cbff76bfff6affb5ffffffddfedffffffedfd7ffffff47ffffc0ffff0ffffc3ffe73effbbbffffffffffffffbb7f
  | 2, 2 => 0x60c222204100000000000224a7edaffff5d7fffffffffffff0fdb6fffff3cfff5cffff33ffffe923fff8007d2805bfa81f5c33e7bf9fbefaa2a3a0aaaea8fe6eda0f0e1861e1e7b0619879013f07f80fc055ff0fd4fc3fc6781000c0800018080c08000600
  | 2, 3 => 0x46c1ea03c0157d41b53c0ff198f1ceecd965bbbb5fedb56edae7cf6666cb2fffffeb2cab76d4c1844440822aaa836a280ee97b03e01fc0fffd57dbfd4f55e7dfbff4f5e79ffffedf9e67effd7fe7fe6ff2ddffaff6febfef64497c3c79e7878613e799e1bf
  | 2, 4 => 0x5ff9ff9b6cb77febfdb6affbdfedaffff5d7fffffffffffff0dffefafaf3cfdffe6fcf33fffe12480000618005180006600004fc1ff57fad57fc3fffffff19fffffffffff5555f2575fd57f33f97fd5febaaaaf92bafea861e96bfff815ffaaffffa9fffc3
  | 2, 5 => 0xbf7ff9fbefbfffffbfbeefdffd81f00fe07f5401e05607807317fe6ee6db2cceeae32cabbaf43c73bbbe59666657bfed5996b5ff9bb9b6ca22aaa08a2aaabc05a00001f800154000158000c13607f8000055ff0fd4503fc07fffffffa8a7fffffffa81ffff
  | 2, 6 => 0x80040004004080040040100007fffffffffffffffb575fffff17fe7fe6ff2ddffaff6febfef7e923fff815ffaa87ffa9fffc3bf7ffdfffffebebedfffff8fffa48ffff5d7feaa1ffffffff0f3f97fd5febffffffffffffc663e73bb37796effd7fb7f5bb6b
  | 2, 7 => 0xffffffffffeaaabe4aebfaafe4f9eeeefdf7ffffffffffeedad5246ee6000dd550eb2403fe847ef7fbf7ff7efff7ff7fdfbffa0060064034880140240500422f5c5544821bbbb4900007fda13f07f80fc055ff0fd4fc3fc67727eabfd7fd5557c95d7e01cc
  | 2, 8 => 0xfffeabfd4ffffffd2ac0ffffe0fbcfecdfe5bbff5fedfd7eded3f07f80fc055ff0fd4fc3fc66edb555528a2aaa836a281ffff6fcbffe3ff3d7ff3ff3fcffdfb7e5fff1ff9415592515e556f07dfe666fffcceefe32eff32fc16dc02afff80557815d7e003c
  | 2, 9 => 0xf491fffebaffd543fffffffe1c492aaab5d7ffffffffffaa80d9b2fff8f3cf0f0cb7cf33eb7efff7f7f7df7efff77f7ddffff89255556baffffff6aebf55007a48fdfc001feaa1dfca07ff0d3f07f80fc055ff0fd4fc3fc66c186eeedf7800005bfffe4497
  | 2, 10 => 0x1e39999b2cb7776bbdb6addb58f1ccccd965bbbb5dedb56edad3f07f80fc055ff0fd4fc3fc669f83feaff5aaff87ffffffe3300015402b0000002d53f00001e0c203020820606230208818027cf6666cb2aaaaf8228aa22d1e923fff8007faa87ffa81ffc3
  | 2, 11 => 0xfffffffffffffffffffffffffeffcffeffe5ffff5ffffd7fded1207f80ac055550fd4fc3fc07fffd55528a7ffffa40001fffc4fc1fe03f0157fc3f53f0ff19fa48fffe001feaa1ffea07ff0c892f878f3cf0f0c27cf33c37e3c733336596eeed77b6d5bb6b
  | 2, 12 => 0x66cbebe3cf3d7d71bf3ccffdff063113221a4400a01202912513fbff80fff55ffffd4ffffc7e9f815402802aff836a281fe33fffeaaa9453ffffd20000fffe7fffffffffffffffb575fffff376d07820c00f0f3d800c03c80ffb555528a2aff8240001fffc
  | 2, 13 => 0xffd0aaa9403fffc120000fff82ffcffcdfe5bbff5fedfd7fdeef9eff7ffbefffdeffffbbf7ff7c73fbfe597feed7ffed5fbeb4fc1fe03f0157fc3f53f0ff19dc9f00fe1ff5415e0561f80733fffffffffffafafb7ffffebfe16dc0007ff8055780057e003c
  | 2, 14 => 0xdffdffdffefbbbbfcefbfeebd0fbfcccdb6d99ddfc6595665fbd25ffff00dff555fff517ff8ffffffffa8a7ffffed5801fffc224be1e3cf3d7d71bf3ccf5dfa7e0fd01f00abfe1da9f07f8cc0000000000000000000000001bb683c386187879ec18661e40
  | 2, 15 => 0x5ff8aa8944222aa800000aabc5fbffefffffddddfe77dff67f97ae6ee6cb2ddddaeb2cabfed5207803b81dd500781581e01487efbfffbefbf7f7bffbeeffffdfbffeffffffffffffffffeffc0928000514000000000000078bff155128866775200001dd78
  | 3, 0 => 0xb03e01fc0fea803c0ac0f00e6581f00f40795401e0500600732fdfee6edb6fffffeb2cabf7fc16dc0007ea00557800560003c8b6f5557fffffffffffff551faffcffcdfe5bbff5fedfd7fdedffeeeeedb6fdffeeb2cabfffc3e7b33377de6777f1977f996a
  | 3, 1 => 0x4d81fe02b0157fc3f53f0ff01affcffcdfe5bbff5b455d7fde078e7777efb8888a92bafe22d1e923fff8007faa87ffa81ffc39f3ddddfbefffffffffffddb5af7cffcdf65bbfb5fedf57fdecf9efe7efbefdfdeefefbbf7ff3e7bbbbf7df7777f9df7f996a
  | 3, 2 => 0xfffeaaa9453ffffd20000fffe3b6d5554a280000000000557f3ffffffffffffffffffffffffe9b03fc05602aff87ea7e1fe031e39999b2cb3332b8cb2accb57fe8fffff815554125758557c2892fd7df3cfaf0cb7ff33c37e603401500a0000000000001cc
  | 3, 3 => 0x4fe5fe03f0d57fcff53f3ff198fbfcccdfff1155f0455fc45f07dfe666fffddfffef6fff76fe4497c3ef9ff878613ff9fe1bf9f3ddddf2cbffffffff6addb59fbffcfdffff9fdfcfdfffe7fd1207f8000055550fd4503fc06bf73ff37796effd7fb7f5ff6b
  | 3, 4 => 0xfffeaaa9453ffffd20000fffe30611110208222201882019a540000000000000002545000007bff95512887ffffa40001ff787490aaa800155541b5140ffe1fb6d5554a29feaa0900007fff22495555aebffffffffffd54060002aaad75800005bfffe0003
  | 3, 5 => 0xfffffffffffffffffffffffff81250000a280000000000000f27cf7777efbfffffffffff76d73e7bbbbf7dfffffffffffbb6b1411dd9800375543fd940dda1cf9e4444821dddde80000665a0892fd7dffff0f0cb7ffffc37e3c733336596eeed77b6d5bb6b
  | 3, 6 => 0x9f3ddddd043fffffffd40ddb58fbfeeeffff99ddfeffffe65fffffffffffffffffdabafffff8810004000000000000000040076daaaa94515554120000fffe7fff5554a29ffffe900007fff3d247fff000ff550fff503ff87ff7bffff7dfffffffffffffeb
  | 3, 7 => 0xa0000064000880000240000407fff5554a29ffffe900007fff3d247fff000ff550fff503ff8656dfc3c7fff87d793e7ffe1bf1e3999df2ef3332b8ef2fccb53fff5555ffe0155e0015fd57f376d07870000f0f3d830003c80607403f01f5400701501c01cc
  | 3, 8 => 0x5ff9ff9bfcb77febfdbfaffbdaf5cffcd96599995e6595775a97fe7fe6ff2ddffafb2eebfef48903fc00000000048000154001e39999b2cb7776bacb2addb57a48fffe001feaa1b56007ff017fe7fe6ff2ddffaff6febfef7fb6bfff8007fffffffa81ffc3
  | 3, 9 => 0x4fc1fe0140157fc3f5140ff19bb6dfffde79fbeb9ffde67fffd3607f80ac055ff0fd4fc3fc073c73bbbf5d7ffef7fffddbb6b5ff9ff9bfcb73fabddbfafebdaffcfdcdf65bbff5dedf57fdeff647fffac0ffff0ffffc3ff87fffd55528a7ffffa40001fffc
  | 3, 10 => 0x7490aaa80000000000000aae027e0ff01f80abfe1fa9f87f8ce78f6677cbbeeccfe3bcbf32d5124aaaad75ffffffffffeaa0346c1fe0140155543f5140ff19c492aaab5d75555f6ffff8000e78e7777cb2eeccaf3bcab32d5fffffd528a7fffffea281ffff
  | 3, 11 => 0xcfe5fe03f03ffffff53f0ff19cf9e44448215555e00000445a000000000000000000000000017efffbffffd5557c95d7f51fcfffeaaa9453ffffd20000fffe1125f0f1e79e1e184f9e6786fc000555500000000b7f50000064497c3c28a7828013e281e1bf
  | 3, 12 => 0xcfe5ff57fafffffffffffff19d81f00fe07f5401e056078073306101810410202110104408000002aaad75800005bfffe00031e39999b2cb3332b9db6accb59125f0f1fffe1e184f9fff86fcad2fd78ffcf0facb7cff3c37e8d815402802aaa836a281fe33
  | 3, 13 => 0x224be1e3cf3c3c309f3ccf0dfd81f00ff5ff5401e0575f807337ff7ff7ffbffffffffffffef69f83fc02802aff87ea281fe33000001540ac000000ac0f00006ffeffefff7ffffffffffffdec78e6666efbccccae32eff32d5607c03f80a5500781580001cc
  | 3, 14 => 0x4fcbfe03f5157fc3f53f0ff1fffff5555fffffffe9015fffff152407870c3000009030cc28813e73bbbf797fffd7ffff5bb6bfdb5fffebafffffffffffffe1cf9eeeefdf7f5f5f6ffffec5ae801800800422005000000010816dc0007ff8055780057e003c
  | 3, 15 => 0x4fe5fe03fad57ffff53ffff19ffffffffffffffffffffffffffd247fee000ff550ff6503ff873e7bbbbf7dfffffffffffbb6bdffdfe8bf43ffffff53f0ffbdcf1ceeef9655511525715445a376d07870c30f0f3d830cc3c81e923fff8007faa87ffa81ffc3
  | 4, 0 => 0x1555412000055006ffeddcdb65fffffd65957fdebfffffff514ffffffff503fffffffd55528a7ffffa40001fffc9f3ddddfbefffffffffffddb5c5b7aaabfff5555f2575f800f3f6d7fffaebaaaaf92bafeab809f83fc07e02aff87ea7e1fe33
  | 4, 1 => 0xfffeaaa9453ffffd20000fffe7fff5554a29ffffe900007fff0ad2f878f3cf5ffc6fcf33d77e3c7f33365fe6667f1965f996e4fc1fe03f0157fc3f53f0ff19a7e0ff01fd6abfe1fa9ffff8cd3fbff80fd455ffffd4fc3fc7ffffd55528a7ffffb6a281ffff
  | 4, 2 => 0x9f3ddddfbeffbfbfdffffdcb5ffff5554a29ffffe900007fff2801801900d331150cd114450a603401500a0000000000001ccf491ffe8003fd543ff140ffe1a7e0ff01e00abfe1fa9e07f8cec0d007f02baa00f02b03c0380c597c7c79e7878613e799e5bf
  | 4, 3 => 0xfd91fffeb03fffc3ffff0ffe1fa485554001feaa0da8a07ff0d1207f8000055550fd4503fc077efd51528a7ffffa40001fbfc00015556bac00002dffff0001ffe8fffea01fffe1ffea07ffcec0f807f03faa00f02b03c03989f83fc07e02aff87ea7e1fe33
  | 4, 4 => 0xfffffeabf53ffffff53f0ffffbb6d5554a280000000000557f3d247fff000ff550fff503ff863efd11128a66777a00001997cb01a01fc0f2a80300ac0c00e63b6d5554a280000000000557f078e7777efbccccaf3beff32d5607c03f81fd500781581e01cc
  | 4, 5 => 0xb03e00a8052a803c0000000e67fff5554bafffffe90019ffff0adbf878ffff0faf27cfffc37e3c73bb3779666657bb7f5996b9f3dc9cb8e3ffffdbf3ccddb58f9ceeeddf5fbffdffdff6edaec0fd57faffaa00fb7fffc039f124aaaad75ffffffffffeaa03
  | 4, 6 => 0x5491ff9800331103cc900eea14f9eecedd75fffffdfdf76edafd247fff000ff550fff503ff877efffbffffffffffffffffbff1f79999bfcb33bab8cbbaccbd30611110208000000000011253fffffff514ffffffff503fffffffd57fa9ffffffa5581ffffc
  | 4, 7 => 0xffffffffffffffffffffffffffffffffffff5555f2575fd57f1db6aaaa51400000000002abf80002aaad75800005bfffe00033e7bfdffffff3f3bdfffffcff8f1ceeefdf799995effffe65ae7cf7722ed0ffffffd4fc376d6bff3ff37f96c7d55bb7f5f57b
  | 4, 8 => 0xdffdffdffefffffffffffffbdffedffffff9ffff9ffffe7fffc2da0000ff200aaa000ae80071dfdfffeffffffffffffffffbf60c222204100000000000224a2f7cddcdb6599995c6595775eb1207fd5000ff550fff503fc0600000005758000000057e0000
  | 4, 9 => 0x224be1e3cf2828309f3cca0dfcf1c4444821ffbb4900006eda22495555aebffffffffffd5407e923fff8007faa87ffa81ffc3224be1e3cf3c3c309f3ccf0dfe0c20100000060621000001803ffffffffffaaaaf92bafeabf816dc0007ff8055780057e003c
  | 4, 10 => 0xa24fe1e7cf7cbc349f7cdf0dfd5b7fafbffffffffffffffaefd3f07f80fc055ff0fd4fc3fc67ffffd7d79e7ffffb7e799ffffdfbdffdfbefffffffffffffb5c492aaab5d7ffffffffffaa80c0000000000555506d4501540689015400002aaa8240001fe00
  | 4, 11 => 0xf491fffc30ffd543ffd73ffe1d0a3003269a4444a0124a80250d96aa2a51400000000002a3f83c7333365966e6d7596559b6a1f39999b2cb77febacb2addb50017000007e0001e00007800333697fd5aebffffffffffffc07e923fff8007faa87ffa81ffc3
  | 4, 12 => 0xa006446493488014534d500428000aaab450000016ffe60000e2495555aebffffffffffd54063c7333365966665719655996a89255556bafffffffffff5501cf9ecccd965ddddfc6595665aa892f878f3cfff5c6fcf33d77ec184ccc9a6800000a69aa4495
  | 4, 13 => 0xfffeaaa9453ffffd20000fffe7a5ffffe07ffeabfffea7fff3d3f07f80fc055ff0fd4fc3fc67e923fff8007faa87ffa81ffc361c62220d340089400095224a2ffcffcca21bbff5feca07fdeea49d55daefffffffffffd550f727eabfd7fffffffffffeabcf
  | 4, 14 => 0x224be1e3cf3c3c309f3ccf0df8f1ceeefdf7bbbb5fffffeedac892f878f3cf0f0c27cf33c37e3e7b333679e6675f19677996af490aaa8002a800000000aae067e0ffabf81fffe1ffff87f8ce2495555aebffffffffffd54069f83fc07e02aff87ea7e1fe33
  | 4, 15 => 0x224aa0a1453c3c3095140f0dffffffffffff5555f2575fd57f27cf7777efbffffffbbeff76d40002aaad75aaaa87ffffeaa035ff9eb8bcc377fe9bd3c8ffbdcf1ccccd965ffbb5d65956eda8800800800400000000000010956dfebefffd5557c95d7f41bc
  | 5, 0 => 0xf491fffc003fd543ffd40ffe1a3605500a000000000000550c37ff7ff7ffbffffffffffffef63c7333365966665719655996addb41e1c30c3c3cf60c330f207a48fffe001feaa1ffea07ff0dbf0ff88fc455ff0fd4fc3fd6e16dc0007ff8055780057e003c
  | 5, 1 => 0xfff5fffffaffffffffffffff9ffe8fffff81fffe1ffff87ffcff6d2aaa000fffff480003ff8164fc03fa9fd500781581e01fc4fc1fe03f0157fc3f53f0ff198000aaab5d6000016ffff8000c2db8000f3c00aaf000a300079607c2bf87fd5007c9587e01cc
  | 5, 2 => 0xfff9fffffcbfffebffffafffdaa4805040000a0a09000007903ffffffffffffffffffffffffeedb7ffffff800005bffff55ff00015556bac00002dffff000180000000000000004a8a00000c78e6666cb2ccccae32cab32d4bff3ff37f96effd7fb7f5ff7b
  | 5, 3 => 0xb6e1417ffc02abe40ebf001e7ffffffffff5555f2575fd57f3ffffffffffffffffffffffffffffffffffffffffffffffffff00015556bac00002dffff0001ffe8ff55f81fffe1fa9f87ffcc2db8000fff00aaf000afc0078fff7fff7ff7c7d75bf7fdf5ff
  | 5, 4 => 0xf491fffc003fd543ffd40ffe1a7e0ff01f80abfe1fa9f87f8cd1207f8000055550fd4503fc068903d400002aaa836a281fe03f491fffc003fd543ffd40ffe1849200015d60155e0015f80003d247faa000ff550fd4503ff86fff7fff7ff7677779d77dddfe
  | 5, 5 => 0x224be0a3c5143c00953c0f0dfff7d5554a29fffbc900007fff1db6aaaa51400000000002abf9400eaaed7791002dbfffe00870000000000155541b51405501d5b7f0f1e79f5f5e4f9e6786fff6d7fff000ffffffff503ff87bffbff37f97ffffffb7f5ff7b
  | 5, 6 => 0xf491fffc003fd543ffd40ffe18f9ceecdde599dd5e65dd665aa2495555aebfafafb7fffd40063cf73336db66665719655997eb03e01fc0fea803c0ac0f00e67b6dfffea29feaa1ffea07fffc7ce2222410ddffa48000376d09f83fc07e02aff87ea7e1fe33
  | 5, 7 => 0xb6e0003ffc02abc002bf001e7ffffffffff5555f6ffffd57fc0005555aeb0000092bafc0000fd73fff6597eeed7ff6d5ffeb89255556bafffffffffff550180000000000aaaa0da8a02a80c78e6767cf3ccccaf33cef32d40000000000000000000000000
  | 5, 8 => 0xffffffffcf3ffffffffccffff9125f0f1e79ebeb8df9e67aefffffaaaa514fafaf000003ebf8cd97ffc79e7afae7fe799ffbf4fc1fe03f0157fc3602b0ff1800000a0a186000012061980001db6fafaf3cf0f0c27cf33ebfe9f83fc2fe1aaff87ebfe7fe33
  | 5, 9 => 0xb27fe1ffcffebc3c9ffcff0fffffff5f5e795555e05146557f13f07f80fc050fa0b54fc3e8679f83feafe07fff87fffe1fe3354900a0800000000000000a207ffff5f5e79f5f5e4f9e67d7fdbf2aaa8514f5ffc480003ff7812000000002aff8240000aa00
  | 5, 10 => 0xfffffffffffffffffffffffff95a5faf1ff9ebff9ff9fe7aefe40d00070030a00300300c00800000000000028282400000a00224bf5f7fffc3c32dfffff0dffffffffffffffffffffffffffffffffffffffffffffffffffff00000000007faa8240000aa00
  | 5, 11 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffe0005555a28fff5cffff315407fffffffa8a55557c9580155fc89015556b03fffc3ffff05501b7e5f5f1e79ebff8df9e67feffffffffaffcfffffffcff3fffffffff7f7df7fffff7f7ddffff
  | 5, 12 => 0xfffffffff53fffffffff0ffffb7e5fff1ff9e1f596f9fe7d6fe8007d7d000ff550fff503d707fffffffffffffffffffffffffffffffffffffffffffffffffffffffffea29fffffb56007fff02405550ae8f5ffcffcff15407124aa805607fffffea7e0aa03
  | 5, 13 => 0xffffffffffffbfbfdfffffefffffffffffffffffffffffffffe2495555000ffffffff5015407fffffffffffffffffffffffff09015402b0002a82402b000007fffffffffffffffffffffffff1207fd5000ff550fff503fc071248000000555578000000000
  | 5, 14 => 0xcfe5fe03f03ffffff53f0ff19ffffff55fa95555f20158557f19207ff8000f5550ffc503ff070002aaa800550004958000000a24bf5f7cf3ffd73fffccf5dfff7dfffff7dfffbdffff77ffffbfbfffdffffffffffffffff7f9fc95402807ffffa40001fe30
  | 5, 15 => 0x1ffffffffffffffffffffffffffffffeabf53fffff602b0fffe7fffffffffffffffffffffffffffffffffffffffffffffffffe9f81540280005500000015430
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 101 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 101 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 765 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 765 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 765 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 765 then wireAt i else 0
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
  | 5 => 18
  | 6 => 233
  | 7 => 890
  | 8 => 503
  | 9 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfd262791ce9b195ecc818e9ec782642ac151117ea57ada11a0a4ac819c382277995f173098d534f08982f77a7aadc339764d886374a0150e35de13e41e6c18bc1439b69a06dc7607
  | 6, 0 => 0x3ec517fa3d093e9e3c6da0173c637e093bc586cc3aa6155839dde4c139d3a6b03979cb6c3794270f372a7dbb36d2d65a366a9f0c359eb8623462974a33d8e6743377c0b92fe70c722fcb057b2f68287b2e8298612e32b82a2db092bb2d6f445b2ceb89012afe22fe2925bac726dfc6b126ac2c2a24d79c642264a4d9221cb35c22034e73207120d22013c4031fd500f11f4523761d087b5b1c8b9ca21b94df161ac877751ac315cd1ab6dea118b0d48117be1f98172f504a16ed646b16422b9c15c35e0014da6b6e136587f31286f7bc125e73851135b87b1119b1840d8a932a0b7a9a2609b6c20208cfdbb907fd7ac804d3840003b05eec033fbd940123acfa
  | 6, 1 => 0x8104405780e3ee328079e4b7805114827edd2d267e497ac17abadbe97a392a6879a5fa8e7989735e79092370775fed3d76e68b3f75ab413a7595133e752dc38774c3ea807437d7d072a6bb4f7131eff76da979336d92bfd56cd4e84e6b81f52b68c12fd066ac4a0765c0bd2a64642ada63c2055c6379659c6333b45e62a288d56285c9bf627109ae6217012b61d4e7266084e1805c65fcc25ba5eb755a8fa8235a76dac3586cd59f585cbb3758353748578b0515524be81352020a554f75fb3b4f2c73cc4ec4c5bb4e7082aa4de58d3b4da1b48b4c8f0c1648191d3d47d782a54732b86c469a05ec45f6e4ef457ae7c643adb50b4182ea4b417bd8193effa1b9
  | 6, 2 => 0xccfc804ecc818e9ecc660926cc4a022fcc307adaca549a3bc63b78c6c5aac72cc520c3d7c4bb4dd4bfe663bdbee1cd56be8764b1be34ffefbdbdd455bd58f4f8bd4a7aa0bc5819fcbc53fda5b878ea9bb2c13eabb2a537b4b07aad55afbe915faeed18b3aec4b88eac896b92ab992b85ab5885f1aa0902ada9b7f14aa92efbeba8ddf36da662d6c0a647fbd9a632999aa3d24446a15280b49f5518ec9ee0cf6d9e81b0af9de295f09db8fbdf9b58a68b95bfa74d94eefe0194ba5098949b343d92e92bc790f9bbb490b76cb38db615138cfb33508ca731fa8c6fb59d8ac8214c8a2d2f76893e3516879e25988601c26e8583e3f9855ba4088544427881de880c
  | 6, 3 => 0xfe62cee6fe438457fe409320fdd95365fc8134ecfb50e650faefb9eaf9c0bd78f6f5d777f4f64d75f3f65370f38d3244f2220aaeedf1c65eedd6c0a1e8c9e2d6e7df7535e3f98f72e3d217cee2091134e13b87ffe1194f81e06711b4e050451bdfe95399ded8d5f3de7afd5fddec45d7dd510cfcdbd89dc3db4414aedb2195a4da278e90d9c31b66d6c81b53d3b25371d24783b5d21db516d0578a59ce2c89c7cdc0b020
  | 7, 0 => 0x13525e14134569fd130fd46b12f79db512468c3812373fbc12344f221225f8b41217d218120d0f3e11cfb3ee11bef23910e7060f1050cf870f944e600efe9d130ddfc2d80cdaac260cd582ae0c51f0e90c33e2950af91c830ae507220a91bd830a5779500a52c2c80a4866b60a448bfe0a3ba75e0a27a3d709d4292b08ff991c08ff05a508f199e80898c72f0854b33407c3f6b607afb533076ca8b506ea8bbd06d3b6a906b831c806931115065e0f15060dadcc05f3d59704f27c6e04bc7839049c212e0488472a0469870f03f27b3a038237f1034829b8032be6350285c8da0230888001dfd2d501c8edaf019d61e4016d24be00fe0bba00eb1ce200ddacaa
  | 7, 1 => 0x251f172e24fb6460241e76af23f78d4323bd7fd623ba3a9923622185234d752522ee679722e2f89f22776461225358f3222105b121f97daf21811b9d2141864720e5525020b904b8208cfc25205b4efb20525893203fc949202c095d1f384a711f0d534a1e9c7e4d1e42d59d1cbc460c1caf01861cadccc41c1b4f211bdec9bd1b8667f21b6db82a1b69c1021b591b101b4ae3291b45f92f1ad32a771abab8251aa4a1991aa030a61a48c75219d2bfb619a37236196f8b13190d62d618b84a5018780cfb18277459178e88c9175808f0173e0bcc16f48f3c166030cc165ad6cc163d5819163044fe152e337514a2713213c0d078139f8e6f137d159a1363aba6
  | 7, 2 => 0x367e9fd23652973f35d2ac593582d5673535c06534fe19b334fde58b34d5f650336bcf10336609f732607e9c3202a67731fa49f931df1fd531b1172130e893b330d7469130cc821c30be6335301a41eb30166e862fd35c222fa364ae2f96fda92f3b37e52f30353c2eecde952e30869a2e2d98992e17c79a2df55b692dd7bb7d2dc2b55f2d7306ce2d3c4e342d36a8552cf997152cf1b2a32cbc75032c76e7bc2c46766c2b92157d2b8dda0b2b87e97329ab40a12942d9d12931c02928fb3b4428a985ec289e16f42891e9e2287f38ec28727a44283e128928370b72279f947927848d5326cf67d3268b58172636069325c134f62595279025489d9f254128a7
  | 7, 3 => 0x4bd5fcaa4af7ca634a9105ab4a80849f4a50ca294a476bf949e29aeb480d3d37474f6aeb466e980e46401453461b34f445d8022045cebaee453a4809449cab7f446036eb443990f34434ab204417dafc44046dfa43c02be1431a00594316f3cd42bf322f425cbab842281bed41f4c3ec4128b858405a00c33ff426513fbaa9753f61959f3f341a963f29a9003f0ca2f23ea0d5ee3e9706b43e60d2653e5784fc3e492b2e3d53b7463c7613233c58ab683c1464d73b8dcaae3ac8ab9f3a98b8af3a15bdcf3a13611739caa023393070e13927368d3926d0fb390a1faa389862be3804dfb937f5fb6e37ed4d1737a61aa8373c43c537364ba437246ae436e9b4de
  | 7, 4 => 0x5d2738d75cc5affb5c8581a55c75eba05c5e381e5c19f3645bfa40e15bc1c96e5ae63bb05a9eb6445a82492a5a3f1ea55a25d20559fde2ca597b1e445913de89587c4011586b5a9a5852ae155821f3d657836091571f6706571ac8f057070c4f56b3893556a319c9568b717456832d61562a450e55e79f9b55d71e3d55cf124054ff0d665482070e5463fdb55442c4755422d80d53f4d42853874a4752fb25a852f7785f529eb8125246ebc551aa5b7b5165e34b512f9fc6512a4ed8511a28bf50ffbcde505c8c795030d8994fd0fd9e4f30de944f24f7484ea8df604dd2f6ac4d9065bf4d029df44cdeec904cd089404cafc42b4bf7bf074bef3d264bda97b4
  | 7, 5 => 0x70fde92470abd6ca705baf727047e4447014f6926fe36aab6fccf5116f18b6bf6ed607c66e295eb96dff6f096de78ef06d25bd346cd6c8606c9c42da6c85ab036c543ca86c0ef7276bfb4b7e6b9f19b56b2975c86a9dabb86a73980169e6285468ca457668c9207468c73c9868c12fd06889e07368631a7e6809bf0f6770f194675cdf6966c92d0466991e53668d86cd664a0c816606f8f36602c52a64cd68a3644556d463e0daa363662833630983e062ed7ce962d1bbfe62ccf2c46257128662369c9161644d16612fa23b610e0eaf6105ed17604d690f603d677f5fd6473d5ef28c9d5e7a48b85e6eae5b5e2af37d5e0501665dfd2e695ddd122b5d2a089a
  | 7, 6 => 0x832734518269d18281d3c32f8159c9f08141899c80ffbae47fabc36e7f16c98d7f0d5c5f7eeebb767eb966ab7e2889a77dcbe3de7d6c15fc7d66ed9e7d2c5a757d033f977cee6e4c7ce243177caee35a7c8e66227bad60697b4e4f277b4e07a07b3c6fc47b2246947b0f8c157aa2ea437a9af9cf7a71e25979cd94e078af36c178975718786cfde4785591a87763229c775bb929768628ac7679e2cb7635c7567609b9cf7603029975fda0f175f169c5759330d27567283f74dd188574d73a4a74b0678274ac33e3746a552e73a5f5c373a2ad45736600f4731551ac72f8aabc729ab36a726aa55e722e46e5722a8a6e71e78f68717cb6c07168e6707145a06f
  | 7, 7 => 0x95d647c89555e7ed950e31d494e862f894be327a94b45690944921389414be2692addc809254013c923e8a8f91c827d0919a97cf91607a009113a2ba9112ac209110daea90274c788feaa4688f1371988f0e14ce8eec82708ee289038ed7b53c8eb24bdd8e70a8f48e4095808d9952318d4c72af8d31ab898d2d98b38ce6217b8c3f7de58bcf54e98b4205528b05909f8afb01f28ac96ee18ac5b7028aa2b39f8a6c67b389a81592896d434e894eb3d188eb1ddf88b31da2882df267878ee1848778908f8706894b86a4b7d6868ac88b867a87588607c49c85caad4c852c8648846045eb8422344c83f258eb83bdb7d783b60a8a83b3d10983a1def0836a57f8
  | 7, 8 => 0xa833fadca7d3d57ba6d67604a640357ba637c91aa626a7f1a5a8c2cda5285e4ba51e3323a50d1fa2a501b0aaa4f402a5a4d3afe8a4cde5cda4a1ccdca3c6529da3120dc9a2d4b0bba1d88848a17419bfa113d58ea0b572eaa02cd5ed9ff826e09fd19a899fac8b849f774de49ef5815a9ee8402f9edafe179e103f359dede79d9da51ffd9d693aad9d66ebda9d4c36309d2c109c9d1ccf2c9d1992669d16fe069d16f8909cbee8b19c5450049c1267809bab27c59a757b5a9a3a2cdd99ffa31e99eba47299d39a8b99c5c77f993a6305991a769d98f0df74987ee8d7983e43a297b63d4197acbdb1979656a29745dae5970770f096e4dc7b96908a209675137a
  | 7, 9 => 0xb9381a76b9042b79b8d73c9cb89a4bd5b88be143b7f16464b7dc52c9b7abe818b7a1f54db7a087e6b777c4cfb7599c14b739b4d9b732f888b63d3effb6223002b57b861fb55e57c8b5179399b4acccbbb3a760c3b398956eb397465bb2df2d80b2b73e45b2ab3aa7b26cad1bb21132e4b1e481e1b16bf22fb15c40dfb151df95b096b845afc067caaf842c8daf30a67baef18a41ae1e1c33adc0bf04ad87244fad3c9579ac3a708aac124d99abc4f88babc2f57aaafa63baaaf3757eaa91324faa7b3ef3aa66fef0aa0902adaa06d6bfa9d8b1f0a9ab0dcea964a337a9430d46a94040b6a93de178a93d05c2a920185fa8fc9772a8b2df49a8aa1022a85bb22f
  | 7, 10 => 0xcdf784aecdd1fc9ccdcaa175cd679067cd3d5fe9cd27f3c5cd203388cc312688cbf93ee8cbc0b069cb82671bcae3e5e9ca3e3972ca299d24c9f1aed5c9bb3a42c9b7449fc87414b8c861f688c7dde41ec73cdfefc6db6c58c6ac3bd8c639282cc61e73d1c60ba335c5c6048cc59afce5c57678aac506b13dc4dc8a9bc49e94e4c47b72c3c44606acc31dbbbfc2cd0c77c1e6d52bc1d83ae8c1ae50e5c18604b2c1816788c11c134cc0ad224fc03691f8bfcc71d9bfa849dfbf9eb5febf9a88d3bf4c849dbf0d2c90be6838b1bdc054e3bdb64b1ebdab94d2bda6d551bd67066dbd4fa6e4bd188341bd0f724abcdc24c8bc9c0c5fbc8f75a7bb907953b9b17a84
  | 7, 11 => 0xdd191330dca10135dc7605b3dc71d6f2dc3ecb7bdc1e7956dc185a64dbef145fdb8b9fa6db8828b0db640746db126aabdacbd15adac952a4da4d867dda40abe1da17b84ad98405e5d90c5cb6d8c1d1d4d7b762f6d7a57b10d786c149d74b9fccd723b091d6bf8ec1d6617c80d633f60ad6210114d4fca1f7d4f9c91cd4c3fe82d4a2d4acd42cda16d40fa247d3c8e790d3c0abc0d3984e2ad2f411f7d2a1eb78d2218c4dd1b12bfdd168923cd129873cd10f2d3ad0e5cc5ed0cf9e62d0c7976bd09f043ed02833bad01d4626cffe75a4cff37eb9cfb91ec9cf83d0f6cf8088dccf7262f4cec931e8cebd5b67ce85770ace592518ce4fd9a5ce143b7dce08cc85
  | 7, 12 => 0xef505835ee5ea42fee5c41c7ee23b6ebed828e9eed0991efecea6ecdecd489f7ec3446d8ebbf6fd7eba62559eb5b6847eab87239ea993233e9a35f3de95de944e8f0a037e8d3dd55e8bdf12de8b7d65ee835be74e8327a9ee7ff7344e7ee5fdde7e1bd1ee7c77049e776c717e6d02b6de6c04563e6bc9ed9e6af0601e6904ae3e65905a8e5eb0704e4802607e475ed45e44924d3e3e840e8e3d9d697e3ce679fe3c85480e32cc6bae287cdf2e25f5db5e2443485e243d4c0e2269ec9e20e9720e13c4d92e0f8803fe0c3e70de05786c3e02ea024e027789ee01c9ac7dfcc4edcdfb58e84df5e8ecfdf55726dde7afd5fde635fcdde1a2cf5dda7b50cdd1950de
  | 7, 13 => 0xfff9a920ffdf9f6affa51c9eff8ace07ff68985bff3d0c90ff0ccf6afee102d9feda9194fde618fefd9364acfd8d0b63fd3b8b21fcef2995fc098cb2fc09642efb48ea22fb449628fb3647f0fb1b8d44fad9257cfaa06856fa01c57bf9fde3c6f9d88315f9ceb346f9c1622cf9bc3bd3f9a9375ef91d2114f8b10098f8b0cc1bf8a2bf48f86e9ce7f84907b6f7efff24f7b1e8ddf7aedcd5f785e04af766e720f7610cd8f6bee892f6be1b59f64e45d9f6371d7cf5ef83e5f5a8419df494a606f47bcb1df3e928d1f3cf99bdf383f695f335e1abf2a4ccdef2669c4ff00646fbefc08131ef7bc3b0
  | 8, 0 => 0x182316f11795e897164f3e281526407d1472a59a1398ef5013741cbf13172ba7127e08431212504611f56dd811aa665d113370611088948f0fd78a7a0f3fa5900f3ad1d20f0eb80d0e1ba54d0dc84fe20d82bce40d1f0d050ca67d530c96cc030c8c6ab90c773f860c0d30c80bfe0a830abeb7b10ab35a530a944c7d0a7b81a90a6e173a0a4627ff0a2c15650958a757091c8009089092cb0833f081074f518406f8520306eb5efe069910f8068a0226053879fc05133d1404d9263804c06354048b09aa0449746d0437229603c5ab72033fbd94030b9f2e02b2e7c0029f3d0302364b0c01dbcf08012c9525011ae94c00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x35758c3a353ad8eb351f28e73517af45346eef69340a2dc333fa8a6f32624d2e321af59831cd2cc2315b8c382efb36e42ee480802dc2dfc42d85324f2c6412602b7606152b745f432b57d14a2adb030f2a709c152a4383fa2a03bd0c29c146902993b03c298a64c929488055292cd5a028f77bf628c111d327b71d742770017727335ae826e82b0126404a902629e4ba254a64ef252c39f924ebbc022417f12f2406283b2337f35b22e2f89f22cbe4a52272cfa3224ab55921462e59209f677720413c611f6c42e51f598dcd1e4a28f41d12c60c1cb620801c4f9d401c21cf931bfa5e071b7a5e6c1afe2ed51aea0a4d1ab270b81a0a904718f6971718d249fc
  | 8, 2 => 0x551bf51d547a381d53af9a6d5288adbf528823fa5146eedb4fb656414f47666b4f3dc68f4f23b3f54ee79c974ddd2f934d4d1ae64d1f0d0a4ceeee9e4c197ce34beff0934b8bd0864ad6c4c94982a83a48729a874824f9f147aa86504745eed14732c7a14719203d460f732745c4a49d44cc331244bce07c43ce3f714273a13c41f729fd41a5e6104127055140656172404f1c0b404bf1993f96d4a93f565a033ef803273e050c1e3dc259163d79f0be3d4653de3d421e443cecc7523cc3a4413bef7fd43bec44403b772aa23b6203c23ac240543a9b4ae03a93fdb63a3de66b39b5888337db8c59378e462f37839df3375cae673674907336650291357b3705
  | 8, 3 => 0x7680845375df2cbd75a338447583527675799391755088bc744b2fc67433b9e774202eff73f2d574731551ac722f1a60709f29e06ff842d26fdfd4706fdeeb236efb5b9c6def1a866c3fb0cc6c2af9786c21c35c6bdfc99169b05042696c7d4d687be4eb6865a0126845dcd767c38335670c27f966ef426166a83bea668492776673a3f365ac0cb8658d4dec650d018564fe0ced642c250c640b0b2163e0daa3632cf89862e4a82461cbcfb861ba2ea6611f4c9560e283725faa0f485f0070025ecd2f0b5ec4e5225d9313835d2be6265d2251fb5d17cb925c99a7b05bc117205b642e405ad971495843cc145709eed657071c3856d70d6f566fec9355802c59
  | 8, 4 => 0x969dce7695a5e4029575775e9535e3b29430861d93ed392e92e0a5cc92b76c1d92586433916cbbed90bdf752904481bd8dbb17a38d8d8c8c8d6196138d217f1f8c564a1f8c11d1b58af104c38addefd28abc432d891d8b73890a1709887d9a7e87d44ae6878f7c00878bfb7786df1b5f86a9c1b5848e7339847d64f584515c6282fcaaae82bdd06b80f8674380bf2f2980a4cea9808328c38059a2528033a9f3800163fe7fd0a08c7fc58d287f3218677eb1fcf27e22d36f7e1a41d17d7af2fe7cd1c3137cc8d37b7c5b23ec7c35fc257b34b1e67b0410d47a7d51517a72d5957a71e25979eed83c79eac4a479925e63789c2ad67703944876f5200b769239d8
  | 8, 5 => 0xbe3cff8dbe28080dbda79e73bd919daabcb2b5c1bbe65413bb314856ba9b07fdba5dd02cba193071b9a9397fb917cd8fb8d96746b89cf869b6d8d75bb68da774b5f3d32ab2716118b21132e4afe6373aafb0dd90aec60e88ae42d19aae320383acade3f4ac905a35ac88f15aac6a2aeaac0707d9ac03c689abd1ae2faa57ed2ba9dcb0daa87d0737a854886da8249728a7b45779a7325707a729c84aa6c36e48a641cd3da637c91aa624e046a51d260fa4c972f6a4219285a37e26e0a2bcd0bba1f93924a1b7ccb99f9d36f59f8dc5079f7083209ea809f79e87d3649d99e6009d5b9bb69c5f7a039c2db8489a64342499eba47299e605dd99d191d898a02c33
  | 8, 6 => 0xe1daa23be11b01c6e052c65fdd82e64bdd4e61d9dcae7700db22e5a3da3e4308d9ce1a0cd96314cbd962ace9d8a178c2d866e599d85ec19bd714b7dfd702bf77d6069045d5a17579d56e1b5dd56a2110d4faffb6d4a765cad4029aa7d3261dd9d2cc32a8d1d1994cd12c9509cfeaf2a6cfe6bf07cf3c511ccf2bfc21cdaa8891cd8669b3cd75390ecd221a8ccd087d4bccf611f9ccb1442ecba16045cb4cccc0cb0bf4d2cb078035caada87dc88e04d1c7d6cdfec7b2b977c6961c3bc665ab70c5abd254c57678aac520b378c4fea445c401c7bcc35c2706c32161ebc31a71ffc28895cfc1c961a3c1a17268c007f3c7bf932072beaa9bedbea0b357be46a967
  | 8, 7 => 0xffdc5800ff4ee851fe02d276fdcbb131fdae81a5fd7c02acfd22c8dffb7f6cb6fa8ae9a3fa15893bf7e6f7f4f7984b9cf6b1a46cf65271f2f50052a3f4ea3e47f4d53b27f4a87c20f3481209f2d2750bf2806609f1714c2bf16dda4df110d2ecf0fd7c3cf0fa02bdf0ca0198f0c94cbff02010b5efa22a00ef83ac5ced4cb68ced407379ed235708ec4d3744ec49cb77ec02065ceb693e5beb2abf7be9ece1f0e9c11186e955a311e90c618ae8a34a82e7b46f4be7919837e646e807e6004226e5b9d19ce5443967e4f1973be3693597e2b31bb3e2699555e1f7d916
  | 9, 0 => 0xfbb07c3ff98822deebbf6fd7d292fa8ecd087d4bcbc2a3a1be137c31b2f317faaa179779a31aba40a11191f49222e7707b9511f56aa6156163e0daa35e7a48b85c4f4d0e5c19f364586cdc5d3f2081f13dd5d1c1343d60ba15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1b8c0908600dc260413014c1082a98037055210c0030421286009c164143018e32a4218037098104c04242a908600dc164143016e1302098083855210c01386c0826029c164143010b0aa4218017412210c00ba6a10860084604c8300
  | 6, 0 => 0x4e0b28a18037195210c001c421026000204884300000a842100000d81048040000000001c0434843004202c0718021098048c0000421904021e210813004c1080318071188434c0000070aa4008463109300420046418036084204c002c0d10860000320d420100000420810000e210801084a01c60000000801020000c421002501a210c00002a908400003604120100024641008005904880000420144000e00884300
  | 6, 1 => 0x9108409800000000000000ca908401c4621153000001c421000001a320804004c0aa40118210553000b024421800001a320807884ca286000000000000cea284218000012150800000d10840000211082006c1084098000012210801280910860084058c83006c9b04218021002424c03184222a60000324c82010013020900f00c9320c0108c090a6000026041201001900b10080000100408002a8a84018021055300
  | 6, 2 => 0x108641008008442080000000000008426514300e01926418006484250c00006c08240200404c8201001080910021194424c0000000802040e06884300001b0209008008415480108c418a6000001884200c41086a9800018121080000641084028426012300c01088a9800019421080000c21904028405909300e032a42180000c932080400641924028465085300c29088498000119210800004290840119210c8300
  | 6, 3 => 0x2c9084a18021119250c03004212a60085058843006a9a84218003812210c00000008020518464843000013020900e2084304c00002099040200154842000d0244218045084454c0000000802040026041201ca108409802100e320c03384222a6000032084201001082a90000000000009900d108601d843484300000000000021002214c00006400c4028462416300001b02a90067084304c00004c0824020006884200
  | 6, 4 => 0x19086900a1019450c00008210840084360813006c1084098000016320804008c0aa40000460842000010840100b6084204c038064990601c0324c8300e21328a180000000000003aca1086000065484200640244218021099150c0000031084008436514300421b04298021109038c00002c82840380210c530000190091008000621080000c00aa40084604c83000003442100000d8104806120d108600842640e300
  | 6, 5 => 0xc41088a98000055210800000b1084008405894300e09b04218031180314c0000420aa40119210813004210a0718000098104804000010820400360842004e03442180000842148010a0d108600c8600c9300000b20a10080054028801080b0046000015002200000044210021002250c00000d108401812110c300e421a42180600c4314c01386a10860000210c8201420248498076406028c0312422186008426504300
  | 6, 6 => 0x108401007510d210c0000ca1084000046084200001084090000098104805b04210260000320842014e32a4218021012214c00008490840084460953008e32a42180000c8018807806499060000404c8201c29086418072519210c01084c9886000000884200001906210085884204c00004c082403c036484300e23106098027015210c013a071086000000080102000aa0b10043484430c0328ca9086008462416300
  | 6, 7 => 0x32041201001904a900b6084154c01086c12a601c0324843000019042100b6084204c0034011086000021016200
  | 7, 0 => 0x1a86a9000008415080000c0a18400000480220000000000000000000000800c222a40000000c410100000640808000000000000092124000061081200000000a0808019521080000000000000000000000000000708080000000004000000000000008842000000040080800160388000042128400000000000100310869000000000000000010144000006514200001b04090000000000000002c8144000000000000
  | 7, 1 => 0xb08000000000004008421240000000000000000020880800000384040000000000002108120000310629000000a0388000000000000002500a200001886290000098154800000b0244000046406200000044a1000001621080000c221a40000028062000002405100001814308000000000002004350c2000021a091000000221080000c2182400000000a100001b02a90000000000000002c8144000000000000
  | 7, 2 => 0x240310000016028800004c00c400000088420000000000010010d2108000000190202000481520000108641008000621480000421284000036084200000000308080000000000000b0144000021109200000000000000000000000000b0044000060115200000006408080084214800000900c400000000e10100000640808018c454800000b0044000062115200001084a10000000154400008a22a4000000084100
  | 7, 3 => 0x1084090000184204800004c80c400000588420000000000000009801880000000000000000012101000000308080000018400000001c20200460552000000060080800120588000000000000000480e200000000000000081028800000522a400002140e2000031082900000002104000000000000002100a20000000000008000000000000c418a4000000006101001a86a90000002454800000901c4000000084100
  | 7, 4 => 0x1a21080000000000020026055200000140110000184324800002ca2840000310c520000192071000010d430800006c90840000365142000000000001000842048000086a184000062416200000000708080006038800000518240000000000010000c4a90000000000000000000000000360412010002c4a10000000000000006480c4000061115200000000000100000000004004208240000000c4101
  | 7, 5 => 0x2c4090000016454800006a80c400006210d200000006408080000000004000b108400002100e200003108a900000981048040000000002000000000000000050800008431480000000142000000012101001084a100000000000040009004400004648420000000000008001a210800000b10840000260552000000000000800000484000000000000006510d2000012a071000018015480000649904000000084100
  | 7, 6 => 0x2288a9000000000000000421904000004885200001328a10000084214800000000000400058c1200001302090080000000000008c12a400006110920000000030808000e35480000000000020000000001002304a9000000000000000420aa40000000000000032a0710000000000000002a8a84000026406200000000000000000320404006c12a400000008410100000640808008403880000000000040000000000
  | 7, 7 => 0x10864100000c90488000000188202000000e10000000808808001a210800004222a400000000210000024031000000021040000001882020026041201001b2031000011815480000000000000000000000000140110000000310404000ca284000000000002001b04090000000000004000019020200000000020002c011000000e0188000000000000000000000000000090808000000000800001082020000006100
  | 7, 8 => 0x1284a90000059028800000901c4000000806200003108690000000000000000910840000000411010000442100000942548000000108202002100e200000006408080084204800006c8144000000000001000b209100000004044040000000000000000000200328869000001a210800000302440000631152000030286100000d4210800000912a400006510d2000000007080800d9450800004200c4000000114100
  | 7, 9 => 0x188314800002a8a8400000000000100004071000000000000000000000040000016101000146290000099450800000301440000048d52000002c0110000002038800006c0aa400003609520000000808800009810480000001082020002806200003088690000000000008006c0aa40000008c5200001b04a900000020188000000190202006210d2000000000000000122108000000000000006010d200
  | 7, 10 => 0x1a86a90000012038800004a00c4000000000000001086410000002210800008220a400002110120000108849000000000000000422124000000084100001084a1000000a1548000000000000002110c200003084a9000001a21080000000000000004806200002108490000019018800000501c4000061095200000042a90000000000000004212840000451152000002c0510000118254800000501c40000000c8101
  | 7, 11 => 0x4641000001631480000091084000005806200001b040900001884548000042102400000010110100000208808010d43080000c41824000005806200000000000080000000000000b1084000000000000001280710000195028800000000000200620c12000019264100000000000000000000002002100a2000000020880800c9320800004201c400000000000000000000000010441480000869084000000000001
  | 7, 12 => 0x2c2a9000001521080000c418a4000000000002003006490000094254800000500c4000036514200000146a10000016038800004c02440000000c810100102031000011501880000640144000006884200001086410000084254800006c00c400001640a2000002c07100000003204040000024200000000000000004031000001a210800004c0aa40000008d42000010840900000000000000000000002001640a200
  | 7, 13 => 0x1c6090000000310404000100c400000000a101001886290000000210404000b1084000000000001002304a9000001202880000422124000035084200000000000000006304800004219040000210c120000308609000000000000400ca9084000000016100000240510000000000000004081c400000000a101000000000000115038800000900440000610c1200001b04a90000000000000004201c4000004802200
  | 7, 14 => 0x2c0310000016350800000000000000048942000000000000000c9320800000010820200058c820000000000000000000000000012124000026514200003188a900000004044040000000000000080e200000244210000184424800000020220200631152000000000000000002104000084212400000000000000000000000000000000000000000020061095200000000308000000028404006218a4000042109200
  | 7, 15 => 0x1088490000184204800008c0aa400000004110100000208800001205880000071084000026006200002302a900000120588000000000000006510d200000000b08000000000000000002c20200211052000021a051000009901880000001082000000000000000140110000000000000000ca2840000600c5200001b040900000122108000000000002000008410000014849000010d008800004c0aa4000000000002
  | 7, 16 => 0x244210000000000000000000000000610c9200000000000080000210404000500c4000000101101000b28a10000084214800000001c2000036055200001b04a9000000000000800000000000004881200000000708000115048800000010820200008062000031086900001844548000009108400006050c200003084090000000000000004a12a4000021012200000002a0800000040440400c222a4000026006200
  | 7, 17 => 0x8088080000000004000b21a400000480220000000000000018845480000420144000000084101000002088080000210404004200c40000000000000002c0110000184254800008410840000621152000002c849000000a0388000009182400000281520000328031000000000000000001902020000000002003280910000184324800002ca28400000080e200000000000000000210404006a1aa400000000a101
  | 7, 18 => 0x3106090000006314800004219040000000c410100108429000008415480000649904000000084101000000000000000000000000001c2000015454200000000000100104414800004c00c4000021095200000000000080000000000000d108400000000a101001086a90000000320404002a8a8400000000000100130209008018443480000c0908400000000000000000200810001602880000649084000006884200
  | 7, 19 => 0x22842100000000000000086a18400000580e20000000000000008435480000000000000001855200000000508080000000000000501c40000000000000002c0a90000084214800002c81440000000000010001c6290000000104404000301c4000025095200000000000000016008800000000000400058062000000c0710000000000004004c00c400000000a10000108641000008403880000422124000021085200
  | 7, 20 => 0x1c4210000000310400000019020200048022000000442900000843108000000202202000480a200000000000000000000004000c8244000000000000000000b08080000414400000000000000610c1200003086490000000000008000002820200000c81010000000000000004204000009004400001540e20000000640808001a210800000000000000260552000000009080000c932080400000822020000000002
  | 7, 21 => 0xc9008800006c08240000000161010002c011000000000000000c418a400002604120100000000000000000000000c622a4000035006200003088690000006008800006490840000460952000019003100000000000040084212400006110d200000b205100000d9048800000901440000310c520000000090808008432080000428144000036484200000000b08000084214800002c8144000000002100
  | 7, 22 => 0x860800001231480000000000000004806200001088490000095028800000000000000000000000000062080800c9028800000900c40000210942000000c0710000114454800000000000400210122000001c6a1000000001840400091084000000000000000004208000002254800000010820000620c52000001c6410000084250800006c02440000451152000002a421000008421480000000142020002806200
  | 7, 23 => 0x132071000008402880000ca21a400000481620000000000000000000000000090aa400000000e1010002c429000018445480000000000000000000000000002a0800000030040400c2102400002100a200001a86a90000012038800004c00c4000000884200001a86a9000011815480000ca21a40000048162000002407100000003204040001108400000000610100108849000018442480000000000000000000000
  | 7, 24 => 0x1b04a9000010d01880000c41824000000041101003106090000002018800000002c202000580620000310869000001221080000421024000065084200001284a900001843248000003212400001651420000000000000000a35480000000000000026055200000000908080084204800000002c2020000000000000000000100000000004008c1084000021109200000000000000000028400000002c20200008d5200
  | 7, 25 => 0x246a10000195048800002a8a840000048c8200000140710000099048800004218a4000000084101000000000000000000000008681c400000000000000000000008019501880000070044000005895200001b28a1000000021040000c422a40000210942000000000000000004104000000108202000008410100212071000000a018800006482c4000000000000001b02a9000010421080000000000040036514200
  | 7, 26 => 0x3088490000000200404004ca284000036081200000000708000098104804000000000000324c82000031a0b100000000000000042102400000180e200001088a9000018c45480000c221240000000000020002c6a90000015018800006c0aa400000081220000208829000000004840400421904000021085200000000000000184304800004200440000460552000002c4210000016210800000900c4000061095200
  | 7, 27 => 0x2000001610000000000000008430480000050044000006514200001b040900000000184040000000002000000000000000000000001601880000c012a4000000000000001328a10000015038800000000000000620c1200000000000000000000008004c0824020000012101001302090080000000000002c0144000002812200
  | 8, 0 => 0xb08000000038400000010a200000005510000000808808000000000400000000020000000000000002a88000000018400000001c200000000a100000000000000000354400000000000200000061000000003080000000000040000000004000010d10000000420800000032040000001aa200000010110000000000008000003840000002082000000012101000000000000000000000000000c200000010c100
  | 8, 1 => 0xb0800000000000400001082000000000001000008a08000000454400000002c2020000006100000004a880000004504000000000002000000a1000000000000800000000080000202200000000000100000000000000003840000000822020000041100000000308000000320400000001c2000000109100000004288000000058400000000000200000121010000064080000000484000000000002000000e100
  | 8, 2 => 0xa880000002104000000108202000000a10000000090800000032440000000000000000084101000000308000000000004000000c20000000c91000000000000000000084000000000000000000a10100000428800000004840000000142000000101101000006208000000210400000002c2000000101101000006a0800000000840000001822000000000000000006208000000310404000002a200000000e100
  | 8, 3 => 0x2c200000001210000000030800000005840000001aa20000001151000000007080000000000000000212200000010910000000828800000000000400000000020000094100000006488000000210400000002420000000d51000000009080000000544000000128200000000e100000000a880000000000000000108200000001210000000090800000000000400000000020000016100
  | 8, 4 => 0x8208000000000004000000000200000841000000007080000000000040000208200000000a1000000000000000002104000000102200000000000000000000008000002840000000000020000041101000000b0800000010440400000042000000081100000004088000000104404000000c200000001210000000000000000002840000000000020000012100000000000000000000000000002c202000000a100
  | 8, 5 => 0xb08000000028400000001c20000000061010000000001000000384000000190200000000a1010000007080000002144000000182200000000000000000808800000002840400000000020000041100000002a880000000184000000218200000000610000000090800000031440000001aa200000008410000000000008000001840400000aa20000000c510000000648800000000000000000000020000108100
  | 8, 6 => 0x304400000000420000000161010000000000000001504000000000002000000000000000010800000005840400000a82000000101101000000708000000000000000018820000000121000000042080800004344000000000000000009510000000000008000032040400002182000000000001000000308000000210400000001c20200001141000000001080000004044040000000002000010d100
  | 8, 7 => 0x8688000000320404000012a2000000000000000000308080000104404000000000200000061000000086880000004244000000024200000000000000000000008000004840000000000020000000000000004a08000000048400000001c20000000151000000084080000002104000000108202000000a100000000000000000210400000000000200000c910000000050800000015440000001a82000000006100
  | 8, 8 => 0x4208000000000004000001c202000000e100000000000080000104400000010220000000411010000000000000000484000000024200000001610000000000008000010440000000000000000000001000000b08000000038400000000000200000000010000007080800000184000000000002000000a10000000000000000003840000002122000000105100000000b0808000041440000000242020000000001
  | 8, 9 => 0x2a88000000000004000001420000000841000000003080000000000040000000002000000a101000006a88000000028400000000420000000161000000000000800000084000000000000000010810000000000000000025040000000242000000016100000006288000000314400000010820000000161000000005080800004544000000000002000008410000000420800000041040000000000000000000000
  | 8, 10 => 0x708080000058404000002c2000000002100000000708080000058400000000c2000000054100000002a0800000000000000001082000000115100000000308000000018404000010820000001151000000003080800004504000000000002000010410000000090800000000000400000000020000016101000006a08000000000004000000000200000c8100000000708000000048404000010a2000000012100
  | 8, 11 => 0x5080000000000000000202200000010c100000004208000000018400000021820000000841000000001080000001544000000128200000010d100000000000080000048400000002a20000000841000000003080000003244000000014200000000a1000000005080000000000000000000002000000210000000000010000001840000000000040000081100000000108000000028400000000420000000c4100
  | 8, 12 => 0x4a880000000584000000000000000000210000000000000000040440400001082000000002100000008a08000000204400000002c2000000012101000000b0800000000000400000000000000012101000000b0800000005840000000142000000000001000000708000000304400000000c2000000041100000000000080000058400000001c200000010110000000000008000000000000002122000000006100
  | 8, 13 => 0x108000000000004000002420000000841000000000000800000184040000014202000000610000000000000000035040000000042000000000000000006088000000000004000000000200000d4100000006088000000000004000002420200000c5100000000000000000210404000002c2000000094100000000000080000000004000000000200000c8100000004a8800000041040000000142000000084100
  | 8, 14 => 0x310400000018a20000000000010000001080000000484000000202202000000e100000000708080000000004000001c200000010510000000090800000003840000000000020000041101000008288000000018400000010a200000000a100000004208000000454400000000c202000000610000000000008000002840000000000040000016100000004208080000048400000001c2020000000001
  | 8, 15 => 0x420400000000000200000d410000000000008000002840400002102000000084100000000b0800000000000400000000020000012100000004208080000028400000010820000000000010000007080000000000000000014200000000000100000010800000004840000000a82000000095100
  | 9, 0 => 0x80000000004000000000000000000000000000000800000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000400000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 49 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 49 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_384 : ∀ i, 384 ≤ i → i < 387 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 384 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 387 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)))))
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
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1578 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 1568 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1578 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)))))) (range_split (range_split (range_split (range_split (range_split z7_784 (range_split z7_800 z7_816)) (range_split z7_832 (range_split z7_848 z7_864))) (range_split (range_split z7_880 (range_split z7_896 z7_912)) (range_split z7_928 (range_split z7_944 z7_960)))) (range_split (range_split (range_split z7_976 (range_split z7_992 z7_1008)) (range_split z7_1024 (range_split z7_1040 z7_1056))) (range_split (range_split z7_1072 (range_split z7_1088 z7_1104)) (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 z7_1168))))) (range_split (range_split (range_split (range_split z7_1184 (range_split z7_1200 z7_1216)) (range_split z7_1232 (range_split z7_1248 z7_1264))) (range_split (range_split z7_1280 (range_split z7_1296 z7_1312)) (range_split z7_1328 (range_split z7_1344 z7_1360)))) (range_split (range_split (range_split z7_1376 (range_split z7_1392 z7_1408)) (range_split z7_1424 (range_split z7_1440 z7_1456))) (range_split (range_split z7_1472 (range_split z7_1488 z7_1504)) (range_split (range_split z7_1520 z7_1536) (range_split z7_1552 z7_1568)))))))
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
private theorem z8_752 : ∀ i, 752 ≤ i → i < 759 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 752 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 759 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split z8_336 (range_split z8_352 z8_368))))) (range_split (range_split (range_split (range_split z8_384 (range_split z8_400 z8_416)) (range_split z8_432 (range_split z8_448 z8_464))) (range_split (range_split z8_480 (range_split z8_496 z8_512)) (range_split z8_528 (range_split z8_544 z8_560)))) (range_split (range_split (range_split z8_576 (range_split z8_592 z8_608)) (range_split z8_624 (range_split z8_640 z8_656))) (range_split (range_split z8_672 (range_split z8_688 z8_704)) (range_split z8_720 (range_split z8_736 z8_752))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 40 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 40 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920566114328227335321293946880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105572__k11_aux

theorem PEqualNP.Outside.V_meta_105572__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920566114328227335321293946880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920566114328227335321293946880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105572__k11_aux.upper, PEqualNP.Outside.V_meta_105572__k11_aux.lower⟩
