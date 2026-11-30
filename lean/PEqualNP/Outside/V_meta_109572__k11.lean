import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109572__k11_aux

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

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xfaa0faa0f000f000fa00fa0000000000faa0faa0f000f000fa00fa0000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfae0fae0f000f000fac0fac000000000fae0fae0f000f000fac0fac000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffaa0fffff000ff00fa0000000000fffffaa0fffff000ff00fa0000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffff0c0fffff000ffc0f0c000000000fffff0c0fffff000ffc0f0c000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffae0fffff000ffc0fac000000000fffffae0fffff000ffc0fac000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_109
def pairsG : List (Nat × Nat) := [(9, 41), (12, 44), (12, 76), (13, 45), (13, 77), (33, 41), (36, 44), (37, 45), (37, 101), (40, 41), (40, 44), (68, 76), (69, 77), (69, 101), (72, 76), (73, 77), (73, 105), (97, 101), (97, 105), (100, 101), (100, 108), (104, 105), (104, 108)]
def r1sG : List Nat := [9, 12, 12, 13, 13, 33, 36, 37, 37, 40, 40, 68, 69, 69, 72, 73, 73, 97, 97, 100, 100, 104, 104]
def r2sG : List Nat := [41, 44, 76, 45, 77, 41, 44, 45, 101, 41, 44, 76, 77, 101, 76, 77, 105, 101, 105, 101, 108, 105, 108]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [114509807430697, 40738929069100, 110369522329957, 114509757098284, 76025439201637]
def xsM : List Nat := roots_109.map (· &&& dom_109)
def goalM : Nat := goal_109 &&& dom_109
def NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xce06159474434ece6f2d88bc5693beb325001bc8
  | 6, 0 => 0xce061594
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x44440000444400004444000044473330000000000003333000000008888000000000000888800000003300000033000000330000003300c0c00000c0c00000c0c00000c0c222200002222000022220000222200000000cccc000000000000cccf333000033330000000000000000
  | 0, 1 => 0x33000000330000003300000033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x643205632805643705643505432105
  | 6, 0, 0 => 0x643205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 110 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf09c8df81f80300d061c61f3073bc1ec6e40fc0ffff800
  | 0, 1 => 0x1e39e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa0988dfc9fad791d4f5deffb5fbbcbecee406c0a7ff914
  | 0, 1 => 0xa2100
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_109 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_109 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_109 == dom_109) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_109 goalM u ys) : RunD dom_109 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_109 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_109 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_109 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_109 roots_109 goal_109 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_109 goal_109 := by
    have h0 : isConstB dom_109 goal_109 = false := by decide +kernel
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

end S_109

theorem low_109 : Lower dom_109 roots_109 goal_109 7 := S_109.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (9, 41), (11, 43), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (33, 41), (34, 38), (35, 39), (35, 43), (36, 38), (36, 44), (37, 39), (37, 45), (37, 101), (40, 41), (40, 44), (42, 43), (42, 46), (68, 76), (69, 77), (69, 101), (70, 78), (70, 102), (71, 79), (71, 103), (72, 76), (73, 77), (73, 105), (74, 78), (75, 79), (75, 107), (97, 101), (97, 105), (98, 102), (99, 103), (99, 107), (100, 101), (100, 102), (100, 108), (104, 105), (104, 108), (106, 107), (106, 110)]
def r1sG : List Nat := [6, 7, 9, 11, 12, 12, 13, 13, 14, 14, 15, 15, 33, 34, 35, 35, 36, 36, 37, 37, 37, 40, 40, 42, 42, 68, 69, 69, 70, 70, 71, 71, 72, 73, 73, 74, 75, 75, 97, 97, 98, 99, 99, 100, 100, 100, 104, 104, 106, 106]
def r2sG : List Nat := [38, 39, 41, 43, 44, 76, 45, 77, 46, 78, 47, 79, 41, 38, 39, 43, 38, 44, 39, 45, 101, 41, 44, 43, 46, 76, 77, 101, 78, 102, 79, 103, 76, 77, 105, 78, 79, 107, 101, 105, 102, 103, 107, 101, 102, 108, 105, 108, 107, 110]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [40747550909996, 110378145621605, 46331496582185, 40987129554533, 82769978402380, 116613922245926, 110111859943781, 40747552558124, 110110333217125, 78131417655628, 108917271832105, 40738961106473, 116975118658601, 110016783459884, 82768938214988]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 5
  | 6 => 44
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa66999ab75785f8a6be7c2544f0da85a118eead1
  | 6, 0 => 0xe7b38d80dd0c2464d28dd89ccf9f697eb090f9d5ad1638eda86ccb659d880c339a9053da96330ec68a4f9f698943a9c8820ae9c280de59d27df3ccff79dccf067922afab78edba6975e6d6c473b6887472d8240e6c4e00b06a7ab3c85e249b865cd0be0a56d004d54f1df9b84b6feba849331d9148c0ecdb41bf8ff03d226d7439b2ec45391223743431c09c3092a03223410e881700baa211d6fcd10b67a0b805d3cae405052e5e03679b17027da03f
  | 7, 0 => 0xa3f1d6579ce3352698d72b3f8425b93b825c72ab796ac1ab5aa7a78357a7aa6b57517cde552177dd4ec968ed4d5615d939b575da36d61ca92e54f1832c92a79027bad6fd1c7fdeee1a971b4c0ff5fcaa
  | 8, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000ffcc0000ffcc0000ffcc0000ffccf0f00000f0f00000f0f00000f0f0ff000000ff000000ff000000ff00f0f0000000000000f0f000000000cccc0000cccc0000cccc0000ccccaaaa000000000000aaaa00000000f0f00000f0f00000000000000000
  | 0, 1 => 0xffff00000000000000000000000000ff000000ff000000ff000000ffff00000000000000ff0000000000f0f00000f0000000f0f00000f000ff000000f0000000ff000000f000ffff0000ffff0000000000000000f0c00000f0c00000f0c00000f0c0aaaa0000aaaa0000aaaa0000aaaa
  | 0, 2 => 0xffff0000fffffccc0000fccc0000fccc0000fccc0000000000000000f0f00000f0f0ffff0000f0f00000ffff0000f0f0ffff0000ffff0000ff00000000000f0f00000f0f00000f0f00000f0f00000000ffff000000000000ffffffff0000ffff0000ffff00000000
  | 0, 3 => 0xfff00000fff00000000000000000eeee0000eeee0000cccc0000ccccaaaa0000ffff0000aaaa0000ffffffaa0000ffaa000000000000000055550000ffff000055550000ffffffff0000ffff0000f0f00000f0f05555000055550000555500005555fafa000000000000fafa00000000
  | 0, 4 => 0xaa000000aa000000aa000000aa00eecc0000eecc0000eecc0000eecccfcf0000cfcf0000cfcf0000cfcf0033000000330000003300000033ffff0000f0f00000000000000000aaa00000aaa00000aaa00000aaa0fff00000fff00000fff00000fff0f0000000f0000000f0000000f000
  | 0, 5 => 0xffff0000ffff0000aaaa0000aaaaaaaa0000aaaa0000000000000000fff0000000000000fff000000000ffcc000000000000ffcc00000000ff000000ff000000ff0000000000fafa0000fafa0000000000000000cccc0000ffff0000cccc0000ffffffaa0000ffaa0000ffaa0000ffaa
  | 0, 6 => 0xffff0000aaaa0000ffff0000aaaafafa0000fafa0000fafa0000fafaffff0000ff000000ffff0000ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xd30220a500b0c220a500710920051c610504060040c20405
  | 6, 0, 0 => 0x7102652298011814220a600610521129805c7102212600711614829801c408148a600710554221801c610520061c61050c829c014220e44a601410308829801c44c5088600714220e018010221244a60101050883d801c614838a6
  | 6, 0, 1 => 0x712521229801c414890a60071050888d805c7184148600710508101801c414288a600786008829801c414274a600414308129801c414221f6007105788298010509d44a600710508871801c41426ca60171c508839801c46822006
  | 6, 0, 2 => 0x71050afb9801cb14220a60171c41426580b4414220a6007b0414829801eb14220a6007105088a9801c416920a6007a050a729801c416620a600414205129801c41426406
  | 7, 0, 0 => 0xc8710508829d41c414220a700710508801871050af20a7007184148298710508848a71c4c4508829c71050c220a71e810508829c71050889ca75c710508829c01c508838a6c0710508829c710508828f7007102212298710580220a7
  | 7, 0, 1 => 0x171c4142218710508804a71c414220ab9c710508838a7
  | 8, 0, 0 => 0x1c414220a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0007ffc003c73ff1e0efff0e003f87c3fcfc03f01e00ffc0e000007c00030738f180ef0b01b00007340003800fe000000
  | 0, 1 => 0xfff00000000003fc0fe1ff003f0000078000003800001f0ff0f000007803fc3fffffe00000000003c0003fcc06f6cc1cdcce
  | 0, 2 => 0x7ffffff0738f180effb00000007c3fcfffc0fffffff3fffffff800003c7ff01e0f00c000fff8003ffffffffffff000
  | 0, 3 => 0xfe0fff800000307fefd80ef0b01bfff8737fffc6ffcc000000fe4ffff8cbffffffffe1f0ff3fe424cf8c8cc43ec0001fd000
  | 0, 4 => 0xd800003333073ef180efcff1fffc783fc3c38c00e1f1000fff03f80000000036cc1c0ccefe0fffffc3ffc000000000ff0
  | 0, 5 => 0xffffff873733806f6cc000000fe00007fc0003c70001e0e000f00fc078000003ef6fe000000c1cfffe03bfffc6ffcdfcdffe
  | 0, 6 => 0x3fff6cdfffcce0fbdbf87f7fffffff01fffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff92a7ffd57ff7bff7efffffaed6ffd7dbfcfe4bf57ea9ffcaed02a57d954f1738f185ef0b53b9222f3513abb5bfe100aa0
  | 0, 1 => 0xfff92a04000001b40a8156003f929007aa5572bb5bff5f6ff3f92fd5faa7ff3fffffe100aa0acc6fdd3dbfcd4ef6ccbcdcce
  | 0, 2 => 0x7bfd57fb73bf7cfeffb00000053d954ffffffffffffffffffffea7ff144a400a0900c0006d58002a83ffffffffffff
  | 0, 3 => 0xffffff8402a835ffefd95ef8b53bff7af37bbbeeffde100aa0ac46ddd0caec7ffffff5f6ff3ac424cd0c8cc7ffe4a9fff55f
  | 0, 4 => 0x512d912a2733357bef5adffcfd5ef3c697fc3c084008100000ffffff8402a814ef6ccbcdcceffffffffffffea01b574a0ff0
  | 0, 5 => 0xffffffaf37bb94ef6cc100880fff92a7ffd57ff7a4a1eff55ff92fd5faa7ff3fffffe100aa0c5cefde17beafeeffdffedffe
  | 0, 6 => 0x3fff6edfffddffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 51 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 51 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 51 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 51 then wireAt i else 0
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
  | 6 => 19
  | 7 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd3ebc1eacabea4f0995f5a8e8aa193168166842f782715b471347ed75c8c93235619d6d84a9106df4a0926bb45f8dcbb38e5260334254caa1f92818f11ebe7a510cb0ff000bef7e70071c7a9
  | 7, 0 => 0xc742b862c63cd4e3b1606fc2a54a46d996692c988d034d138166842f277dd493204bc7c70bb7c113
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21000610012100c01000a1000e1005010000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x1582107f58c0408
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_109 roots_109 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 44 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 44 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 9 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 9 := S_111.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(9, 41), (12, 44), (12, 76), (13, 45), (13, 77), (16, 80), (17, 81), (20, 84), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (33, 41), (36, 44), (37, 45), (37, 101), (40, 41), (40, 44), (40, 56), (48, 56), (48, 112), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (64, 80), (65, 81), (68, 76), (68, 84), (69, 77), (69, 85), (69, 101), (72, 76), (72, 88), (73, 77), (73, 89), (73, 105), (96, 112), (97, 101), (97, 105), (97, 113), (100, 101), (100, 108), (100, 116), (104, 105), (104, 108), (104, 120)]
def r1sG : List Nat := [9, 12, 12, 13, 13, 16, 17, 20, 21, 24, 24, 25, 25, 28, 28, 29, 29, 33, 36, 37, 37, 40, 40, 40, 48, 48, 49, 49, 52, 52, 53, 53, 64, 65, 68, 68, 69, 69, 69, 72, 72, 73, 73, 73, 96, 97, 97, 97, 100, 100, 100, 104, 104, 104]
def r2sG : List Nat := [41, 44, 76, 45, 77, 80, 81, 84, 85, 56, 88, 57, 89, 60, 92, 61, 93, 41, 44, 45, 101, 41, 44, 56, 56, 112, 57, 113, 60, 116, 61, 117, 80, 81, 76, 84, 77, 85, 101, 76, 88, 77, 89, 105, 112, 101, 105, 113, 101, 108, 116, 105, 108, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [114767505468457, 76094424830053, 114578472652856, 110369522329957, 114578523181112, 114578476575020, 114474990784568, 44209782737961, 106967324765225, 53984608210217]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 5
  | 6 => 48
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd94fa538bae07684b51b81f96b67baa10a8bb397
  | 6, 0 => 0xfbe9fb57fa4610d0fa0dd59ef05f58e3e269e89cbff9652cb90aa342b71e4c67b5cae217abdaa921ab6436289cc79a9796848029959baac0954d414483743dc181c111387e417bfd7df7bdbe7d9a8d127d33b5df765548d2746d3b22731587a7715ed5e25eb15bd05dfe14075b719aa5488d192b46e102343d7c4b913cc3300e3b42634e3b2375eb3178ef1d2c07dfb329605de02516073022abcf352289c6312253daa81c6130921a3d0cf512a98a230656eec8062260c704958a0f03ba8b1f
  | 7, 0 => 0xfe062aa8f36265a2ce189fc0cccb0285bdf27411bcf88b7eaed23dd2ab927ca7a916c3b29b78a8689041d7e28bf79fb68b6345508b1f343287b8ef6b7f48a6dc73bf584e7225d74b68cbee9b66f7d17c5d899d495588ceb150560ced459f7b623979f2f7328aca9e3012a4f71a9e14f319fc30e913fcf8380fb02c82
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccccc00cc00000000030303030303030303030303030303030888888880000000088888888000000033330000333300003333000033330000cc00cc0000000000cc00cc000000000303030303000300030303030300030008888888888888888888888888888888b3333333333333330000000000000000
  | 0, 1 => 0xcccccccc00000000cccccccc000000011111111000000001111111100000000cc00cc00cc00cc00cc00cc00000000033303330000000003330333000000000c000c000c000c000c000c000c000c0033003300300030003300330030003000c0c0c0c000000000c0c0c0c0000000033003300330033003300330033003300
  | 0, 2 => 0xcccccccccccccccd111111111111111111111111111111188888888880088008888888888008803333333333333333222222222222222288888888888888880000000000000002222222233333333222222223333333300000000cccccccc00000000cccccccf3333333303030303333333330303030
  | 0, 3 => 0xcccccccc0000000000000000000000033333333000000003300330000000000ccccccccccccccccc0c0c0c0c0c0c0c30303030303030300000000000000000cc88cc8800000000cc88cc88000000033333333333333333300330033003300cc00cc00cc00cc0000000000000000011111111333333331111111133333333
  | 0, 4 => 0x888888888888888888008800880088032223222322232223222322232223222c080c080c080c080c080c080c080c08222222222020202022222222202020200c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0330033003300330033003300330033ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc33333333333333333333333300000000
  | 0, 5 => 0x808080808080808080808080808080833223322332233223322332233223322880088008800880088008800880088022222222222222222222222200000000cccccccccc00cc00cccccccccc00cc033333333222222223333333322222222c0c0c0c0c0c0c0c0c0c0c0c0000000030303030303030303000300030003000
  | 0, 6 => 0x33333000333330003333300033333000888088808880888088808880888088832323232323232323232323232323232
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4346140510c2c1014428904051081c615440c20405
  | 6, 0, 0 => 0xf1018e20184203181140700f1212c1018080420605f600421e18101803c421d05c600f10a181018011b206040600f11a18165803c420660060173c420659803c4206540600f1081944d80108192440601010824101803c42063806
  | 6, 0, 1 => 0x2b1031810180a8420614060042018d101803c4229040600f108a0101803c4185880600f1081a701805cf106062600f10898601803c42058c0600420318501805cf108063600f10894101803c4206900600f1081c605801081964406
  | 6, 0, 2 => 0xf10819201803f2206040600f1065a2018010c206040600f1085a301803c4206c40600420615101803c4230bc0601710818145803c4b86b40600f10d18101803c420204060173c42061580106062440600f1081ac01808042061406
  | 7, 0, 0 => 0x3c420650101c03c42018c0640f10818101cf10818101f73c484818101cf108189040780f10818101ea3c420604073c420604065cf108181013700f108196018f1080c604073c423018101cf10818b0407acf10818101cf1081815807
  | 7, 0, 1 => 0xf12e20604073c468818101c010818144063c420606201cf1081818c075cf10818101c03c420614060173c4206058f10874604073c420604071cf108181b4073c420604501c03c418188063c420605101cf108181bc07
  | 8, 0, 0 => 0x3c42060406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 46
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
  | 0, 0 => 0xfffffc038000007007cf01de19e0380033068000000000ff01ffe0e000000380000070000f01de01e03b9cb306e6567fffff00000000
  | 0, 1 => 0xffc003fff80003f100033e40000e03e0003800003f0000f0fc00000000000007807b8000000e1e01e1c0003c070000380f8000e1fe1f
  | 0, 2 => 0x3fffffffff118d33e466a603b803306e6067fffffcc1b995903b9c8000000000efffcc1bffff003ffc0007ffffff07cffffe19e
  | 0, 3 => 0xffc00000000003ff00000e00000ffffffc07786787007c00000000e3800333e80003fffff00e1fe1fe03e0000000003f1fff33e5ffff
  | 0, 4 => 0x3b9c8000660640ee72cc1bf95f0001c3006784780e070cc1b8118e3fe0c3f8879847f07fff1e01e0fc3ff3c3f7fe7fffffffffe0000
  | 0, 5 => 0x1c3006604638eff2ccfbff5f003800000660640ee72cc1a0000fffe03fffff87fffe72ffff99591c01f3c07000007007c0001e01e
  | 0, 6 => 0xff01fffe0039c3006664647ee7efc1ff9df
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffffd722fcf05de19e27a10330ea20264952bff81ffe0e9200157baa82d722d4f05de01e27b9cb30ee6567fffffaa1155f4
  | 0, 1 => 0xffe103fffaa82f6100033c42202e93e5157bff87ff6840f5feaa0b480a514137807ba4a9455efea1f5c8103c172802ba4f9455effe1f
  | 0, 2 => 0x157baa82f6118d33c466a627b94330ee6067fffffee3bddfd27b9ca204445409efffcc3bddfd001efc000557d3ffafcffffeb9f
  | 0, 3 => 0xffe102a8400003ff840fffeaa0bffffffe977d7f9722fca0114194efa10377faa82ffffffffffffffe93e5000055053617bf33c577f6
  | 0, 4 => 0x27b9cb30ee6565beef6dc7ff95f4c8bd3417784789ea70cc3b8919a3740c3e8879845b06baa1001e0fdbff3d7fffe7ffffffffffffff
  | 0, 5 => 0x489c300660463beff6ddffff5f21384110ae60649ee72cc3b9959ffff53fffff87fffe72ffffbb5b5c8bf3c1778679722fcf05de19e
  | 0, 6 => 0x3697bfffcdfffe25b9c310ee6465feefefc7ff9df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 51 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 51 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 51 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 51 then wireAt i else 0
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
  | 6 => 21
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfd5160f5f11d51c2e04a872ddd22299ec80ab0f5c600064cc57e3c9cc3e03a50c104253fbdc464149d952cbd85f13fbb785560126398861744bcb20b44522429411262fe20e32ba71fd7840e0afaffdf00cc62f9
  | 7, 0 => 0xf2c48082f0d71c25f0619e8fd61221bdd19c27b9cdd223a0c3e03a50a3933c6a90b8d5e982fe925762c57de8596020a74962669d2b929a81159f1e9e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x610002100121000a1000e100c010000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x4a9d1818f654c688
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_109 roots_109 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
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
private theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(6, 38), (12, 44), (12, 76), (14, 46), (14, 78), (16, 80), (18, 82), (20, 84), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 38), (36, 38), (36, 44), (40, 44), (40, 56), (42, 46), (42, 58), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (52, 54), (52, 60), (52, 116), (64, 80), (66, 82), (68, 76), (68, 84), (70, 78), (70, 86), (70, 102), (72, 76), (72, 88), (74, 78), (74, 90), (96, 112), (98, 102), (98, 114), (100, 102), (100, 108), (100, 116), (104, 108), (104, 120), (106, 110), (106, 122)]
def r1sG : List Nat := [6, 12, 12, 14, 14, 16, 18, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 34, 36, 36, 40, 40, 42, 42, 48, 48, 50, 50, 50, 52, 52, 52, 64, 66, 68, 68, 70, 70, 70, 72, 72, 74, 74, 96, 98, 98, 100, 100, 100, 104, 104, 106, 106]
def r2sG : List Nat := [38, 44, 76, 46, 78, 80, 82, 84, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 38, 38, 44, 44, 56, 46, 58, 56, 112, 54, 58, 114, 54, 60, 116, 80, 82, 76, 84, 78, 86, 102, 76, 88, 78, 90, 112, 102, 114, 102, 108, 116, 108, 120, 110, 122]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [55432027328568, 116677922934860, 110081191192108, 114573390259756, 116678258479160]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x2b0886a5
  | 6, 0 => 0xfb022fced37497c9a17fd5a88afe4f4e77c76deb4900c2cb14e06d24
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab41414141414141414141414141414142222222222222222222222222222222255555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402820282028202820282028202820282055555555555555550000000000000000
  | 0, 1 => 0x5500550055005500550055005500552222222222222222222222222222222311111110000000011111111000000002aa22aa22aa22aa22aa22aa22aa22aa200000000555555550000000055555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4365c064326b064326a064392606326580674326564326506
  | 7, 0, 0 => 0x4326506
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
  | 0, 0 => 0x7fffffffc380f9c01bc39fc1b390e61ccd67ff001fffc0000000007f80fff83c0f0001e3fc1e000380000f0c7fffffe00000000
  | 0, 1 => 0x3f0fffe1c03e13e4c6f19e3329b0600039840000f1bf90e79ffd7c00ffe0003ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x36ff5542d7a5f9c8bfc39fc3b391e63ccd67ff081fffd550ba9695ffd0fff83d0f2893f3fc1e5697a322ff0c7ffffff2402aaf4
  | 0, 1 => 0x2f0d76c0c03e13c4c6e19c3329b0e080798d1109f7bfb3effffd7c00f7e0002aaf4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
def pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (9, 41), (11, 43), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 80), (17, 81), (18, 82), (19, 83), (20, 84), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (33, 41), (34, 38), (35, 39), (35, 43), (36, 38), (36, 44), (37, 39), (37, 45), (37, 101), (40, 41), (40, 44), (40, 56), (42, 43), (42, 46), (42, 58), (48, 56), (48, 112), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (64, 80), (65, 81), (66, 82), (67, 83), (68, 76), (68, 84), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 76), (72, 88), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (75, 79), (75, 91), (75, 107), (96, 112), (97, 101), (97, 105), (97, 113), (98, 102), (98, 114), (99, 103), (99, 107), (99, 115), (100, 101), (100, 102), (100, 108), (100, 116), (104, 105), (104, 108), (104, 120), (106, 107), (106, 110), (106, 122)]
def r1sG : List Nat := [6, 7, 9, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 19, 20, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 33, 34, 35, 35, 36, 36, 37, 37, 37, 40, 40, 40, 42, 42, 42, 48, 48, 49, 49, 50, 50, 50, 51, 51, 51, 52, 52, 52, 53, 53, 53, 64, 65, 66, 67, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 73, 73, 73, 74, 74, 75, 75, 75, 96, 97, 97, 97, 98, 98, 99, 99, 99, 100, 100, 100, 100, 104, 104, 104, 106, 106, 106]
def r2sG : List Nat := [38, 39, 41, 43, 44, 76, 45, 77, 46, 78, 47, 79, 80, 81, 82, 83, 84, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 41, 38, 39, 43, 38, 44, 39, 45, 101, 41, 44, 56, 43, 46, 58, 56, 112, 57, 113, 54, 58, 114, 55, 59, 115, 54, 60, 116, 55, 61, 117, 80, 81, 82, 83, 76, 84, 77, 85, 101, 78, 86, 102, 79, 87, 103, 76, 88, 77, 89, 105, 78, 90, 79, 91, 107, 112, 101, 105, 113, 102, 114, 103, 107, 115, 101, 102, 108, 116, 105, 108, 120, 107, 110, 122]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [116768939528248, 78293483923045, 110378145621605, 116777550162985, 80389763901004, 116682570223672, 114475024470584, 78199327903820, 109174969869865, 56209502194726, 110378145818981, 46400216058921, 56209433241385, 78285632318246, 116975118658601, 58399866627625, 116777061994552, 82528655790156, 116682637529144]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 3
  | 6 => 67
  | 7 => 447
  | 8 => 351
  | 9 => 27
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xeed560efa080f2ec2820291f
  | 6, 0 => 0xf4616d0ced064c9fe8125a13e7ac0757df4548b4deff8509db0c83f8da258844d12d4ba0c89ebfc3c7edb194c5dc8637bcf39a71bc926b5bb96108cfb6f4ad39b5769492b3f00214b36cc8c7adf114dca7779726a42c5297a4272d22a1cecdb8999ef50c91fb270c914072ac90c7cc7c8ac8df447e65ac5f7131d7d3685f480867a6f63965129c2262ffa7c05be667b0594311d4591270ca5861a1a057f5aa7c5397152b50af05644f4d01084f1223674d9827f34a722e714a219f00386e5ce63752948a36a443672d16383b296bc30b1cdcd0971a5e9f78196f3dac17f6bf5a174dc63313705074133958aa12e4eed310b79fd20b2b52fe0995880a0227baa1
  | 6, 1 => 0xff2d3c8efc1fae5cfbbb7e10
  | 7, 0 => 0x25c1039625b8ea7e2561558023e7ab3f23283cb8226f8be620a3203c208cfc25203dc7d22039438d2014f6c61ed15e401df8bd821c71e4881abfa9ea1aa030a6195744361874ded017115e69166030cc15e1007b15cdc5e314e9bf2214c0bcb214a27132146ac20b137d159a122f385d11b81fcf1184775f10c2f5051097e0b310820ec2103c737d0f5ad0bb0efe9d130ebad8e80e2b22870dcbec5d0d69f8b30cd142340be626c50bda75390b37ca880b1c73410af6d4f809e8b8d70937136c092ba000090bc326089a90f107b3f6a5076ca8b5070f914506f3af7a0693111505386cf704c274a20489a5ac03037fac02f1115b02d6b59702af43b601a834d5
  | 7, 1 => 0x47eab36b46dbfe3245d98c7f452fd3f84516d8b544d8e65f4405252043ed5e42434e2aa44345d1d1428bfec14282088a427afdc5420d370441dd5056407c88213f61959f3f0ca2f23d0b30453c58ab683c2e3a943b869eb039886664380742e13720881d36ae235836a54b323652973f364a855435d37057353190ad34ee810e348dc0ab33c7430733a2557d33a1d4ea3283065332385ea931bf095030c187482fa1bc442f8cd8d72f6347442f1cdf502de920fd2dcef4e22d9ef2452cc663a72ca18c992c2916912b32fe982a994cca2a5677f529e3487529af40fd28727a442831dca62799272d274327e3267858ab266cced5265d7657261946f325c807b9
  | 7, 2 => 0x6e3e6d736e3170506e1219f96cf2899a6c8a5b1b6be8a20c6bdbbe3f6bc734426b34f9f169cebe9e68f7627768c831296884795d6810f87c6729c894655ad61764bc79c5642f99e062e9a1cf611c07ec6105ed175ff310fc5fd8f5d75f8e52905f80e1005ef6a0be5e0501665de5ef405da43b845d81b6995c38ab025b8cfa695b72c7095b0829275a9269665a0910cb59f28e5759cac03a593f69f95929a9da57896fd0575a398056ef789f54879a585476faa353fe50225397152b5302960f52bede4351f3d5ae519dff07515586d55143c95d5132a3a0510967b850c727dd4d9827f34d2560234cdeec904bf834c04a386e6c4a2d75e2496638ed48f03d51
  | 7, 3 => 0x96f5d517963681c894a1bc9892ce3a7a929de29c928f374991d10b01910866ae90faa97290e847ba908c724c8f156fc48ebddac68eaf71d78d4c72af8d47d5e18d1a424e8c4c2148895ec3a388dc4f8288856b3a884a06e787e4af5d87c77d85869d62e48698f6258611d76784443d8483fff4048395fa1283420aeb8317595481f0235a812d36fe808fa23c7eda0b387ebd748f7eb5b3787e36f1407e0913087d31c4957cb06cc97c909a017bf5e21c7b22aca079945916798cf91f78c7fc71786ac26e77823ac77703b2f7768628ac7567283f74f0820b746f70fc7165625d70f0696570833a4e70652fe07058a8d5705096566f6568216eaadb986e94f23d
  | 7, 4 => 0xc393c34cc2deab9bc24e5a2fc1ef4465c18604b2c1609695c13f4979c0c99b53c041c7febd4bc386bcb84041bc733dd3bc59c526bc4b637fbba7e2a8bace1b3bbabe8c3abaa00935ba80a4a1b9a4f6d3b9012b50b8f1c043b8326cf4b805080eb72f2cf1b720f2d4b6a0808bb69c38cdb61ca8deb5ffd66bb5a4d64fb5422f97b4f9721ab3b4a7e4b2df2d80b1d82ae6aeb1f0d4ad49e388acbb7031ac65e7a8ab8d39dcaafa63baaa8b77f5a8d2b317a8ba78a9a7dcc229a5ecd2b1a3b7d7d4a3120dc9a1cecdb8a08012299fc25e919fb676039f4387189f07a1fc9e86ebbb9e57715f9e4b06549d1992669c2486ca9b875ffd99d39a8b98df513a979656a2
  | 7, 5 => 0xe4ae3a4ae4a4eb30e485ba91e35afae6e2e37376e2465c03e2269ec9e1d46842dfc005fcdf739917df56673fdedfcd84de50faa1ddf1c139dda8da39dd5f9754db8b9fa6db8828b0dafe273ada576289d9c529f5d9616ea0d8c49050d74b9fccd72631afd6cee20ad69c2940d65bd110d6076318d4fca1f7d3d1b889d3984e2ad3628168d2b1965ad16d7dc2d0a2f2ecd0463fbbcfec4b3cceb75b5dce2a00c4ce229952cd955fcccd88a925cd2dcdf1cc88d239cc5c66e1cc493475cc057ca9cbe243f8cbe02928cabd3711c952a32ec945605bc861f688c85e1addc65cab4dc5c6048cc5786091c55a2346c543d464c506b13dc5001c98c42598aac403ad38
  | 7, 6 => 0xff8db104ff27f417febbf323feb05e48fca4eae2fc792c06fc6a6169fc699d43fbccd141fbb616dcfbaa49f4fb7b65c8fac6a98ffa73d564fa72cb88f9573119f906bdb1f905cab7f89c6d3ef85763bff7c7322ff7481018f6ee1d63f6bb2139f55b6da7f4dc82a0f48dc47df4694b06f3e928d1f3d57e77f36e7553f2a5904bf2967310f1ee5b8bf1e83668f19ff405f0c8d92df08ef13eef085ec0ee9f484bee5c41c7ee587d50edd6913fedc280a3edb1d2a7ed87eefbed10be9eecc76e41ebd00131eb9112ffeb8a2c20eab89a10ea993233e95de944e8bdf12de8773174e6e9c486e6bd7ad1e6ac7296e69c1567e603d098e6036a68e52a800e
  | 8, 0 => 0x2ee480802de250752d964cd2292cd5a028e43b1e278bc2742629e4ba2603f20d25b8ea7e23eb509b23c8f7f12227758f2197367120d53b2f20d44a1520413c611f6c42e51f233dd11f1de2f31dedaf2f1d6cc1251d29cf891cb620801b5837d81a8a871e19adf713194af0fa17d0b1b815ecdf7b14e4c638143b447a13e03d4013b9b2991398ef5013172ba7127e08431203cd3d10fb98ac0e2d22880e0815b50d82bce40d35e4690ce9471e0c96cc030af4c63f0adca4e30ab35a530a6e173a0a1fa6d609362f25090539cd07e8d25007db97c804c0635403b7b65303adfa42039fa6b50335e21d033360f9031a46c5012c952501203cb5009a68d500274461
  | 8, 1 => 0x5b104e755a659f5158e90c7558d9d417583fe4dd5709eed656f6dacc56e4d51856bc14ea561caa3e535bbafb52f4ce405259d3f6520cb61851b693ab5169f3c24fd860234f23b3f54ef8d9b44ea4dd984d625a1e4beff0934b7de2204a46c8134982a83a485d335647e83f48460f7327454ab35b451c491b44fac764435eeaeb43007ac44273a13c41cdcf104129e34b40bb73743ff68f7c3f6bf1183ea9d6383e95daab3e8e344a3ceb48163c82caf53c1a0eb13bef7fd43958a0f3392c4c5d38b5980337839df33758d8c136703f89360b263135a63ddb3517af4534f2412834ee810e340a2dc332a3cb5931579351307e3de230290db43011811f2f6adf78
  | 8, 2 => 0x85618e7785096e75848e733984554d618335bccb8245fc6c7f4e6f717f1aac2e7dbe67387d4fed507c9d6db97be06ce07b4f81ea7b0410d47a72d5957a32246e79fe75a079eac4a4796de2c7781bbe887761408c775fe21d7703944875ae762f75a33844757c98e97506df3b7432ac4a73f2d574726882b6724be98d71ed8a39705be07b6ffb47d66f18262b6efb5b9c6ecbe70b6e9f6f316def1a866ddf391b6dc9ac696d7021b16ce1db266caaddd26c21c35c6bdfc991698745fb6810f87c6722695266e9ba756633c4bb659bd6d46589e6d0655ad6176285beb26256236e619d587e61437d3a5ffebdc45fe8db155fcb7c025dfdfb1f5d220a4f5ccd1951
  | 8, 3 => 0xb5f3d32ab574d8fab38bd90ab270e6dfb1b9b89cb12b8a76b0ba412eafe6373aadeac070adb40031acd12ef0abb93d63aba938e9ab8d39dcab8343f3a8d2b317a7b6a8d1a787170ba7451c10a7325707a6c36e48a69ea38aa641cd3da22ad984a0580e3aa02f27bea01ea3699f7083209f665d639e7fde839e57715f9d9b0b2d9d7dd3be9d74f3089b2729919b2579739af4a6149a24df759a1ae87b99563c299953801d986b230f980b9786973ed5bb971b0b0c95f617029575775e9315886a92271bc392251e7692239134916cbbed9117501e90bb5efa9016997d8f07ff298eaf71d78b313f378a59084f8a31c0758a11f00d887fc317878f7c00873a7812
  | 8, 4 => 0xe4fa4eb6e48b24f7e3db6be9e02ff8c6dfdc66f4dfb16006df333469ded08536de2301cddd836026dba22175db9cc1d4da67937eda3bba91d92f797bd8a058a1d7cb2525d7202886d64c5e49d5785759d49761c3d4029aa7d3261dd9d2ef3c3dd2353266d22a196ad220727dd2093797d0a04b2cce88a557cdfdc547cd75390eccaea0ebcb1b126ccb0bf4d2caada87dcaa8a944c9eba3e0c95ae30ec93813c2c7ca2bc0c78ef939c5d12534c5c05a0ac5abd254c3c94e1ec397ce49c24a4dcbc1162fb5bf043721be9151c1be3cff8dbdbf2075bd29a123bca76cc7bc493651bb3c7291bac7e909ba6412eab873dd03b78bf1b0b7304f88b6b87180b6ad522d
  | 8, 5 => 0xff6babe3ff27f417ff1600c5fea82cddfe1aa226fc9a46a4fc1715cdfb8c9ad2f7a2ccccf6ba45b7f6968bb6f4a87c20f4873ac1f43ab31cf2301733f16dda4df1585dc2f09d6ea6f06e3af4efced22eec49cb77e9c11186e98d012ee955a311e90c618ae8bfcb30e8975068e7b46f4be6b6c017e646e807e5b3348a
  | 9, 0 => 0xf7e6f7f4f1b3c92fd54d50f2d292fa8ecd3d5fe9c439c78cb777c4cfac905a35aa83b7faa11191f4904481bd6aa615616992b6f75c4f4d0e475dbbe83dd5d1c13d421e4436c21e2331caa44b30be63352eaf124029b9032419d9378511f2fca40ebf39420c51f0e90542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffaaa0ffff0000ffffaaa0ffff0000f000f000f000f000f000f000f000f000ccccccccccccccccccccccccccccccccfffff000fffff000fffff000fffff000fff0fff000000000fff0fff000000000ffccffccffccffccffccffccffccffccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000330033ffffffff00330033ffffffffffff0000ffff0000ffff0000ffff0000ff00ff00f000f000ff00ff00f000f000f0f0f0f000000000f0f0f0f000000000aaaaaaaa00000000aaaaaaaa00000000fcccfcccfcccfcccfcccfcccfcccfccc
  | 0, 2 => 0xf0f0f0f0f000f000f0f0f0f0f000f000ff00ff0000ff00ffff00ff0000ff00ffffc0ffc000000000ffc0ffc000000000ffffffff00000000ffffffff000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0fffffffff0f0f0f0fffffffffffccffccf0c0f0c0ffccffccf0c0f0c00000000000000000ffffffffffffffff
  | 0, 3 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0fff0fff0f0f0f0f0fff0fffaaaaaaaaaa00aa00aaaaaaaaaa00aa0000ff00ffffffffff00ff00ffffffffffffccffcc00000000ffccffcc00000000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ff00ff0000000000ff00ff0000000000
  | 0, 4 => 0xf00ff00ff00ff00ff00ff00ff00ff00faaaaaaaaaa88aa88aaaaaaaaaa88aa88fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00fff0fff0ff00ff00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c000ff00ff00ff00ff00ff00ff00ff00fffaaafaaafaaafaaafaaafaaafaaafaaa00ff00ff00ff00ffff00ff00ff00ff00
  | 0, 5 => 0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa80f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f000f000f0f0f0f00000000055555555555555555555555555555555ffffffffffffffffff00ff0000000000ff00ff00f000f000ff00ff0000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa000000000ffffffffffffffff00000000
  | 0, 6 => 0xffffffff0000000000000000fffffffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f000f000fffffffff000f000ffffffffffffcfffc00000000fffcfffc0000000000ff00ff0fff0fff00ff00ff0fff0fffff00ff00ff00ff0000ff00ff00ff00ffffccffccccccccccffccffcccccccccc0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0
  | 0, 7 => 0xffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ff00ff0000000000ffffffffffffffffffccffccfcccfcccffccffccfcccfcccaaa0aaa000000000aaa0aaa0000000000fff0fff0fff0fff0fff0fff0fff0fffaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a000ff00ffff00ff0000ff00ffff00ff00
  | 0, 8 => 0xffffffffff00ff00ffffffff00000000faaafaaaf000f000faaafaaaf000f00000000000ffffffff00000000ffffffffffff0000ffff0000fffff0f0fffff0f0fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000faeafaeafaeafaeafaeafaeafaeafaeacfcfcfcfcccccccccfcfcfcfcccccccc
  | 0, 9 => 0xff00ff00ff00ff00ff00ff000000000055505550555055505550555055505550ccccccccccccccccccccccccffffffffaaaaaaaaffaaffaaaaaaaaaaffaaffaaccccccccffffffffccccccccffffffffaaaaaaaaafafafafaaaaaaaaafafafaff0f0f0f0f0f0f0f0f0f0f0f000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 0, 10 => 0xffffffffffffffffffffffff00000000ffffffff000000000000000000000000aaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0affccffccffffffffffccffccffffffffffcfffcfffcfffcfffcfffcfffcfffcf0f0f0f0f0f0f0f0ffffffffffffffffffffffffff000f000fffffffff000f000
  | 0, 11 => 0xffccffccffccffccccccccccccccccccffeeffee00000000ffeeffee000000000033003300330033003300330033003300000000ffffffffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f000300030003000300030003000300030
  | 0, 12 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00cfcfcfcfcfcfcfcfccccccccccccccccffffffffff00ff00ffffffffff00ff00fac8fac8fac8fac8fac8fac8fac8fac8f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaafafafafafafafafa03330333033303330333033303330333
  | 0, 13 => 0xfffffffff0f0f0f0fffffffff0f0f0f0ccccccccffccffccccccccccffccffcc55555555505050505555555550505050ffccffccaa88aa88ffccffccaa88aa88fffcfffcfffcfffcfffcfffcfffcfffcccccccccddddddddccccccccddddddddf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffff00000000ffccffcc00000000
  | 0, 14 => 0xaaaaaaaaaaaaaaaaaaffaaffaaffaaff00000fff00000fff00000fff00000fffffccffcccccccccccccccccccccccccc5555555555555555550055005500550055555555550055005555555555005500ffccffcceecceeccffccffcceecceeccfffff000fffff000ffff0000ffff0000000000000000000000ff00ff00ff00ff
  | 0, 15 => 0x55555555000000005555555500000000aaaaaaaaaaaaaaaaaa00aa0000000000ffeeffeeffeeffeecccccccccccccccccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfccccccccccffccffccccccccccffccfffeccfeccfeccfeccfeccfeccfeccfecccfcfcfcf00000000cfcfcfcf00000000ccccccccccccccccffccffccffccffcc
  | 1, 0 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffccffccffccffccffccffcc00000000cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdfff0fff0f0f0f0f0ff00ff0000000000000000000000000000ff00fffffffffffaaafaaafaaafaaaaaaaaaaaaaaaaaaaffffffff000f000fffffffff000f000fc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0
  | 1, 1 => 0xfffafffa00000000fffafffa00000000000000000000000000000000ffffffff00000000fff0fff000000000fff0fff0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f000000000ffaaffaaffaaffaaffaaffaaffaaffaafa00fa00fa00fa00fa00fa00fa00fa00fafafafafafafafafafafafafafafafa
  | 1, 2 => 0xf0f0f0f0f0fff0fff0f0f0f0f0fff0ffffffffffffccffccffffffffffccffcc0033003333333333003300333333333300ff00ff00ff00ff00ff00ffffffffffffccffccffccffccffccffccccccccccfffffffff0f0f0f0ffffffff00000000ffffffffffffffffffccffccffccffccffccffccffccffcc0000000000000000
  | 1, 3 => 0xcfcccfcccfcccfcccfcccfcccfcccfcc00ff00ff00ff00ffffffffffffffffff00330033003300333333333333333333aaaaaaaa00aa00aaaaaaaaaa00aa00aaccccccccfcfcfcfcccccccccfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0f000f000aaaaaaaaaaaaaaaaaa88aa88aa88aa88fcccfcccccccccccfcccfccccccccccc
  | 1, 4 => 0x330033000000000033003300000000ffccffcc00000000cccccccc000000000f0f0f0f0f0f0f0f0f0f0f0fffffffffffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0f0f0f0f0f0f000f000f0f0f0f0f000f00ffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaf
  | 1, 5 => 0xaaaaaaaafafafafaaaaaaaaafafafafaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffccffccffccffccf0c0f0c0f0c0f0c0cccccccccfcfcfcfcccccccccfcfcfcf00ff00ff00f000f000ff00ff00f000f0fcccfccc00000000fcccfccc00000000fffff000ffff0000fffff000ffff0000
  | 1, 6 => 0xff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ccccccccffffffffcccccccccccccccccccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f00f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f
  | 1, 7 => 0xffffffff00000000fff0fff000000000aaaaaaaaffffffffaaaaaaaaaaaaaaaa05550555055505550555055505550555ffccffccffccffccfcccfcccfcccfccc000f000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00ffffffffcfcfcfcfffffffffcfcfcfcffffffffff0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0
  | 1, 8 => 0xf000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000f0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c0ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000fffffffff000f000ffffffff00000000ffffffff00000000ff00ff0000000000
  | 1, 9 => 0xf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000000000000f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00aa00aa00fffffaaafffffaaafffffaaafffffaaafffffffffffffffff000f00000000000ff0fff0fff0fff0fff0fff0fff0fff0f
  | 1, 10 => 0xff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff0000000000ff00ff00ff00ff00ff00ff00000000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aff00ff00fa00fa00ff00ff00fa00fa00faaafaaaaaaaaaaafaaafaaaaaaaaaaa0000000000ff00ff0000000000ff00ff
  | 1, 11 => 0xff00ffffffffff0000000000000000ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00faaafaaa00000000faaafaaa00000000ffccffccffccffcceecceecceecceeccfcccfcccfcccfcccccccccccccccccccff00ff00ff0fff0fff00ff00ff0fff0fcccfcccfcccfcccfcccfcccfcccfcccf
  | 1, 12 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0c0f0c000000000f0c0f0c000000000aaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaaffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000
  | 1, 13 => 0xafafafafafafafafafafafafafafafaff0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaa0000000000000000fafafafaaaaaaaaafafafafaaaaaaaaaffeeffeeffeeffeeffeeffeeffeeffeef0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0
  | 1, 14 => 0xf000f00000000000f000f00000000000fff0fff0fff0fff0ff00ff00ff00ff00ff00ff00ff00ff00aa00aa00aa00aa00aaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaffaaffaaffaaffaa00000000000000000000000055555555000000005555555500000000000000005555555555555555
  | 1, 15 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0005050505050505050505050505050505fffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f000f000f000f0000000000000000000fffffffffff0fff0fffffffffff0fff0
  | 2, 0 => 0xffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa00fafafafa00000000fafafafa00000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffffff00000000f0f0f0f000000000ffffffffff00ff000000000000000000
  | 2, 1 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0fafafafafafafafaaaaaaaaaaaaaaaaafff0fff0fff0fff00000000000000000aaffaaffaaffaaffaaffaaffaaffaafffafafafafafafafa0000000000000000ffffffffffffffffffffffffaaaaaaaaffffffffff00ff00ff00ff00ff00ff0000550055005500550055005500550055
  | 2, 2 => 0xffffffff00000000aaaaaaaa00000000fffffffffffffffff000f000f000f000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0fffffffff0f0f0f00000000000000000f0f0f0f0000000000000000000000000ff00ff00ff00ff00f000f000f000f000
  | 2, 3 => 0xffaaffaa00000000ffaaffaa00000000fffafffafffafffafffafffafffafffaff00ff00000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1006080080140e030301400a040180802005
  | 6, 0, 0 => 0x3030050087400c00060681e170080180004018180a0100300018180b81438006000302e050086c00c00060681e19008018000c010602e01003000181607014020060600c2a0f0700400e000600c04060080180014060140213003000180b028042400600030220f0500400c0008030160a028058000c07838120d003000180b0501412006
  | 6, 0, 1 => 0x30040b0500400c0008030340f070258000c150280a0100300018030301452006000a0180f0701402c000a0304e05008018000c0d03c1c26003000280412820020060003030170280400c000a0304823008018000c0d03812220030001803108180a0060003006060280400c000a030400e028058000c0787c0a01003000180f028043c006
  | 6, 0, 2 => 0x3062180b80400c00060602e0504801800140603c600500b000180303014120060600c340f0700400e000a0301e23178018000c0d03c122e003000180b050140200600030302d0280400c000a0301e23148018001402094040100300018180b81458006000300606028b000c00060ac3017028058000c0d03c1c1c00300018240d03802006
  | 6, 0, 3 => 0x300605008e800c000602c14051c801800040183c0a01003000180e0280470006000301e0e028046ec000602c140516001800040c0280a010030001803040180200600050180f028046cc000600c1e23008018000c03014023500300018340788c020060004018180b81402c00060280a011980180014060380a01193000200c018180a016
  | 6, 0, 4 => 0x60f0160a008018000c018180a3b0030000e03078380a006
  | 7, 0, 0 => 0x30060f0701412007000301c4b008888a00700050180f070149400700040280c079240a01700050180f24814900070011c180f070141200700050180f230380a007000301e0e028708a00700050880f07014020070005018430280444427000501802079041c00700050180f200045c007000501831078385800700050183f028045c3e700050180e028e444007000f4280c078380a017
  | 7, 0, 1 => 0x50180f029545c007000101e0e028048a007000501802078b05c00700050180f029505c00700030a60f070048a007000501852078380200700050180f108145c00700144280c0790c0a01700140180f050140200700050184f070141200700050180f070149c00700050180f0713402007000304818070140200700050181a078045c007000301e0e029308a0070005008020783802007
  | 7, 0, 2 => 0x501831070044400700040280c078380a3970005018250301412007000301e05160b88a00700050180f02804b6007000301e0e258248a00700040280c278380a017000501803030140200700050184f070149000700050185a02804b20070015c180f0701458567000401803078380a01700050180f07004b000700050180f21814124270015c180f24814025670a0304a1a0783802008
  | 7, 0, 3 => 0x501802008b84400700050180b070140200700050180f308380a00700050180f07004c0007000301e0e028046a00700050180f2f8045c00700030bc02078380200700050180e02920440070005018021f838023e7000301e0e009748a00700040280c128180a01700040180f0712c024570015c184f070140256700170ae0c078380a0170005018180b8140200700050180f028a45c007
  | 7, 0, 4 => 0x50186c078380200700050186b0788c02007000501802078841c00700050180f071a802007000501802079a4020070015c180e0280444567000300468078380200700050180f0299c5c00700050180f0719802007000301e0b0501402007000307e0e028048a3e70019418180b8140200700050180f32038020070018c280c079880a017000501831078381200700050180f0712c58007
  | 7, 0, 5 => 0x50e20f070140200700030040f070b08a007001941818028045c007001bc18020782802007000501802078245c007000301e21070148a0070005018250788c0200700050180e02804e03e7001bc180b050140200700050180f071b80200700030340f070048a00700040280c1883c1c01700050180207838aa00700050180f07014da00700050180f0403858007000300a01170888a007
  | 7, 0, 6 => 0x15c180f0701490567000301e0e028a48a00700050180f070149800700050180f0b8145800700050180e258044400700040280c0103c022e7000301e05048b88a007000501802078385200700050180f15814022e700050180f07014e80070015c180f070141256700040280c078380a48700050180f07014e60070a030060207838020080005018720783802007000301e0e029548a007
  | 7, 0, 7 => 0x50180f3d03802007000301e0e2f8048a00700050180207838ce00700050180f168140200700050180f071e40200700050080f108380a0070005018080700444007000501878078380200700050180f07014ee007000501825040180200700040180f028045c457000501e0e02804ec00700050180f071d40200700030160e0501402007000501853078380200700050180e0280466007
  | 7, 0, 8 => 0x501817028044400700040280c078389601700050180f158380a7e700030340f070040056700030060f028045c00700050082507814020070019418020c0380200700050180f0403812007000001803030140200600050180f071f402007000301e0e0299c8a007000301e0e3e0048a007000501802078385e00700030040e008888a00700050180f071ec0200700050180f0712c12007
  | 7, 0, 9 => 0x501824030140200700050180f070140283700050180f071000200700050180f070150400700050183f278380a01700040280c078201c01700204180f0701402007000301e0e400048a00700050180f028e45c00700030060f070147600700030040f070248a007000501802078ac1c01700194180e028043600700050184f028045c0070000018180b8140200600050180e029fc44007
  | 7, 0, 10 => 0x50180f3e0b05c007000501802079240200700050180b070145800700050180f0708c580070019418180701438007000401802078380245700050180f4421c0a007000501886078380200700050180f0b81412007000500818070140200700040280c0701458227000301e4b008b88a00700050180f072140200700050182502804740070a0301e840701402008000301e2b0701402457
  | 7, 0, 11 => 0x194181a0783802007000501831078045c007000311e0f0701402007000301e0e028051c567000301e0e028051a007000306802078380200700050180f460140200700050180f4581402427000301e49028048a00700050188a448380a00700050180b050140200700040280c078380a7f700040280c0785c0a01700050180f07014aa00700050180f0508c0200700050180f108380a007
  | 7, 0, 12 => 0x309e0e028048a00700050180e11804440070005018020790c0242700050183f07014ce3e700050180f029205c007000501802078387200700050180e0280528007000501802278380200700050180b070147200700050183f0717c023e700050180f070041a007000501893078380200700248180f050140200700050189107838029070003006020783802007000402844078380a017
  | 7, 0, 13 => 0x603c300e050141200800040280c070141222700050080f070145800700030340f07028020070015c180f028045c567000301e0e4d8048a00700050180f4d01402007000301e43028048a427000501802078393200700050180f4c038020070005018250101802007000301e0e028e48a00700050187c008b84400700050180f4b8140200700258181a078380200700050180f070052a007
  | 7, 0, 14 => 0x50180f028054400700050180f072000200700050180f118040042700051420f0701402007000301c052a8888a00700050180f070154000700050180f3e0245c00700050180f4f8045c00700050080f050140200700278280c1f8380a01700050180b070141200700050180f0708c1200700050180f070053a007000304a06028048a00700050180e02a704400700050183c0583802007
  | 7, 0, 15 => 0x50080e028044400700050082503014020070005018110783802007000501802078389000700030620f070048a00700050180f028054a00700051480f070140200700050180f258045c007000301e0a028054600700040280c079f0022e700050180f070b0ba00700040280c058380a01700040280c079841c05700050180f158380a01700050180e028704400700040280c0783846017
  | 7, 1, 0 => 0x40280c078380a1c700000180b050140200600050180e028055400700050180f548380200700050181a078385800700051500f070140200700030040f008b88a00700050180f070054e00700050180f248140200700040180f07014aa457000501805160b8440070015c1802078380256700050180f0729802007000301e0e029208a00700050180f040045c00700050183f07014583e7
  | 7, 1, 1 => 0x50180f070056000700050180f07024ba00700040280c07814582e700050180f0726c02007000301e0e02abc8a00700040280c3c03c1c017000402804078380a017000301e0e028055cad700050184f0701402007001bc180f050145800700050180f072b00200700030060f0701402007000501802078640200700050180f029fc5c00700050180f072ac0200700050080f0701412007
  | 7, 1, 2 => 0x50183f07014123e7000301e0e5a8048a007000501802070b044007000301e0e259548a007001bc180f05014720070005018210701444007000501825108180a007000501893278380200700050180f0717c5800700030060f070145200700050180f072d002007000501852078045c00700050181a070044400700194182b0c0380a01700050180e0280566b2700031620f0501402007
  | 7, 1, 3 => 0x50180f5e0380200700050181a07838120070011c181807014020070005018060280576007000301c05160888a007001bc180a028044400700050183c07838020070005018ba0701402007000501805048b844007000301e08070048a00700040280c07838025d700050180f072e40200700050180207ae00200700050180f071f05800700050180e0295444007002dc280c5b0380a017
  | 7, 1, 4 => 0x40280c0d03c1c01700050180f158380a2c700050180f07310020070030c180f028058400700040280c028045c227001941818070145800700304180f070140200700030300a030140200700050180e028a4440070015c180f600380a017000317e0f070140200700050180207838fe00700050182503014520070005018020785c02007000301e0e02af88a00700050180f070157a007
  | 7, 1, 5 => 0x30060f030140200700050180e3e0044400700040280c078380a55700050180f330045c00700040280c0103c1c2c700050080f040380200700040280c078841c05700050180b028045c007001bc180f050141200700050180e2f804440070005018c8028058e00700050180f630140200700050180f070158a00700050180f118045c007000301e0e029fc8a007000301e17028048a007
  | 7, 1, 6 => 0x40280c078380a29700050180f248145800700030041a078381200700050180f0717c1200700050180f0280598427000301e180b814020070005018cb070140200700040180f070145845700040de0c078280a01700050182b07014023e7000519404078380a00700050182b278380a01700040280c07814122e700050180f0b8143800700050180f073240a01700050180e0299c44007
  | 7, 1, 7 => 0x301c05048888a00700050180f688380a00700030300e02805a000700040280c07838be01700050180f028043a00700050182b070140222700050180f028705c00700050180f070155e007000301ecf028059c00700050180f071f01200700050180f0727c02007001bc180f028042400700050180f070159a0070005018b103014020070005018020702444007000301e052a8b88a007
  | 7, 1, 8 => 0x50180f0712caa00700050080f028045c0070005018020583802007001941818070141200700050180e02805a800700050180f028b9a600700040280c078380a67700050184f070145800700040280c07838f801700050182a0701402007000501802078384c00700040280c01038022270005018d2070140200700050184f248140200700030060f07014580070014018180701402007
  | 7, 1, 9 => 0x301e0e258b08a00700030160e028048a007000501849028044400700050180f040841c00700050180f0736002007000301e0e118048a007000501831078ac1c01700050180f158380a0970005018d7070140200700050180f218145842700358180e02805aa00700030060e030140200700050180f072d40200700040180e028044445700050180f3c8045c0070019418310c03802007
  | 7, 1, 10 => 0x50180f07015c600700040280c078380ae2700050180f02805c2e0700050180f0701402df700031bc0e02805ba00700050180f6e0380a00700050180f070157c00700050180f0736c02007000501824010380200700050180f07368020070005018d9070140200700040ca0c0c0380a017000301e7c008b88a007000501825030145800700030300e0b8140200700040280c0103c1c097
  | 7, 1, 11 => 0x501802078383800700050180f0b8140200700050180f208384600700050180f248141200700050180f073a0020070039dcc0c078380a017000301e0e370048a00700030060e028044400700050180f008b8ba00700000181a0783812006000304a03030140200700050180f728140200700030040f071548a00700040180f070141245700050180f0739002007
  | 8, 0, 0 => 0x301e0e028044445004000280c078380a016a802000140603d800e02804010004b0501802078380200800050180f073b80a01004000280c07a200a0117002000140603c1ced0280401000760501802078380200800194180f070140245004000280c078380a01003ae00014060081e0e11804010000a030040f070044400800050180f750380a01004000280c078380a015700200014063a4040f07004010000a0301c05008b844008
  | 8, 0, 1 => 0x50180f0701402f0004000ae140603c1c052400200014062281e05008b8010000a0307e0f070145800800050180f028045c00214000ca0c078601c0500802000140203c1c060280401000378301e0e050140200800050180f07015de01004000280c0103c1c0a00802000140603c1c05048b80100032850180f07014380080a0301e18070140200214800ae140603c1c0504802000ec0603c1c05009140100000040280c078380a2c7
  | 8, 0, 2 => 0x50180f07014aa01004000280c07ad81c0500802000140603c1c0500b080100061850180f028045c00800050183f0701402001f4000280c078380a015d802000140603c420e02804010000a031900f070140200800050180f070140200794000280c078380a0178802000140603cb40e028040100000050180e028244400700040280c078380a01174000280c078380a01518020000c07838140500914010000815c280c078380a018
  | 8, 0, 3 => 0x1bc280c078380a2c004001ce140603c1c05008020000008050180f0701412e000603d100e028048a00800050183f07014022200400000140603cf80117001c0014060380af3008880100008051cc0c078380a01800000280c058380a0100380000140603c1c2300801c00140603c1c0500acc010000a030040f4403802008000301e18070280a01004000c6140603c1c05008020000008050180e0280444e000a0304a0f0701452008
  | 8, 0, 4 => 0x40280c07814022e004000188a078380a0122802000140603c1c0500b30010000603c1c05009140042800040280c07838c40500c000280c1f83c1c0504802000140603c1c05161140100037850180f050140200800000180f07014aa45003801e8100a0301e0e0280600014060081e0e00974010000a0301e4f07014020080005018024503c1c01004000280c078841c0602802000140603c561807014030000a030040f0700400428
  | 8, 0, 5 => 0x50180f0701402007cc000280c078601c05160020001406008340f07004010000a0301e0e028051c008003e0280c078380a01004000280c07839ee050080200014063d81e0e028040100008050183f078380a01800050180f071240a01004000280c078380a01002ca0006f0a0301e0e028e4010000a0304a0f030140200800050180f0701402c700400020140603c1c0579806000140603c1c0500bd4010000a031620f0701402008
  | 8, 0, 6 => 0x3fc280c078380a01004000280c1283c1c0516002000fe0a0301e0e02804010000a0301e0e02805fa0080005018180701402001f4000280c0790c1c051600200014060380a0111114010000a030300e030140200800000280c07814582e0038016e140603c1c0500802000140603c1c5f008007d0000a0301efc0701402008001bc280c070140222004000280c07bec1c0500802000140603c1c0500be80100000050080f0701402007
  | 8, 0, 7 => 0x40de140603c1c0500c0000014060fc1c05008f9c00570a0307e0f07014030000a030300e028044400800050180f070141245004000280c078380a2c0015a00014060941c06028040100006094060f070140200800050180f0701402008040002014060081e0e00802000000a0301e0e0097400e002b850180f028045c00800194280c0c0380a01004000de140603c1c0504802000140603c560e02804010000a0301e430701402428
  | 8, 0, 8 => 0x501831078601c010040000014060081e0e16001c000c078380a01228015b0000a0301e18070141200800050182507014022200400000140603c420e02801c00000a030340f0700400e000a030860e028044400800050180f074040a0100400020140603c1c05009160005c0a0301e0e0280401000000501805008b8440070005018910103c1c010040013c140603c1c0500802000100603c1c0500914010000a0301c0500889aa008
  | 8, 0, 9 => 0x15c280c0103c1c01004000280c0183c1c0500802000140603c860e02824010000a0301e0e028b0003e800050180f818380a0100400020140603c300e02806000000603c1c051611400e0023850180f070140200800000de0c078280a01003800280c0701402220015a00014061681c05008880100000050180f028245c007000501902078380a01004000280c078380c0516002000140603c0a0117001c100000050180f07014aa007
  | 8, 0, 10 => 0x280c07838be010038020e140603c1c05008020000c078380a01171140100008050180f218380a0180015c180f070140245004000280c0701402b311002001060a0301e0e028040100000040280c07814022e7000501905078380a0100400186140603c1c0500802000140603e080e02804010000a0301e43028040042800194280c078380a2c004000280c0103c1c011700200014060941e0e02824010000a0301e0a0301402008
  | 8, 0, 11 => 0x50180e0280444001f4000280c078380a012c802000140603c1c0a028b001000000301c05008888a00700040280c078380a012b4000280c070180a01110020000c6f03c1c05009140100000050180f071f00200700050183f07814022e0040000014060081c0111001c00140603c1c4b00914010000a0301e0e028061000800040280c1283c1c0500c000280c07815e60117002000140603c1c0516088010000a0301e0e0282400568
  | 8, 0, 12 => 0x50180f07014020085c000280c070140222002ca000140603c1c05048007d00076050180e028044400800000180f070141245003800a0140603c1c0500802000140603c1c0500b40010000a0301e0e030141200800000280c078ac1c0500b8000065060601c0500801c00650a0301c05008880100031840280c078380a01800000280c0103c1c0900380020140603d6c0e028060010a0a0301e0e02804010000a032120f0701402008
  | 8, 0, 13 => 0x301e0e028048ace004000ae140603c1c050095a000100a0301e0e028047d0000a030043f078380200800050180e050140222004000de140603c0a011700200000080301e0e028048ae000a0301e0e0280400ad80015c180f0701402002b4000280c0103c1cf300802000100a0301e0e030140300073840280c078380a01800194280c078380a09004001ac140603c1c0500802000140603c1c05860040100000040280c0103c1c017
  | 8, 0, 14 => 0x50180f070280a09004000280c0781402e1170020000c07b3c1c050091401000083b0280c078380a01800050180f07014580021400020140603c1c050088a000140603c1c058700401000060fc1e0e028048a00800050180f028045c45004000280c07a241c05008020001032850180f07014030000603c1c05798048a00800050180f0705c0a01004000280c078380a0100436000000a0301e490280400e000a0301e0e0282444008
  | 8, 0, 15 => 0x50180f02bbc022e004000000c07838960122801c006f0a030160e02804010000a031bc0f0701402008002dc20140603c1c0500c00000140603c860500909c00100a0301e0e05014030000a031100e028044400800050180f878380a01004000280c078600a0117002000140603c140500800850000a031140f440380a00800050180f07014027000400000140613c1c0500801c00140603c160e028040100000030060f0701402007
  | 8, 1, 0 => 0x50180f070140200704000280c078390e05008020006f0603c1c0500914010000a031140e0280444008000501802078380245004000280c0701402220010a00014730301e0e02804010000a0301e0e028040111800050180f040380c01004000280c0783a20050080200014060941e05008b8010000a0301e0e0280424008001bc280c0103c1c01004000280c0790c0a0117002000000a0304a060280400e000a030480f0701402008
  | 8, 1, 1 => 0x50180f071880a01004000280c0103c300e00802000140603c1c058a004010007a050180f0701402008000501913078380a01004000280c078380a090010a000140603c1c8b02804010000a0301e0e028040112800050180f071f0022e004000280c07814022e61002000510a0301e0e0280401000000501831078380200700040280c07a201c0500c000280c6403c0a01170020000c078380a0122b74010000a0301e05008b800568
  | 8, 1, 2 => 0x5018250103c1c01004000280c078180a0117002000002b8301e0e02804ace000a0301e0e02804740080005018020790c1c010040002014062281e0e02806000140603c1c058a8040100008050180f070140242800050186b0103c1c010040000014060081e0117001c000c078601c05009140100032850180f0b8140200800050180f0701402ce004000280c078380a010d8020000c078380a01571140100008050180f0701458008
  | 8, 1, 3 => 0x15c280c079240a01004000280c07814022e63802000100a0301c0500888010000a0307e0f07014023e800050180f0701402008c4000280c0103c1c010015a000650a0301e05008b801000060941e0e028048a00800050180f070140317004000280c0783a2c050080200014060081e0e00801210000603c860e028048a00800050180f678380a01004000280c07814022e000fa000000603c0a011711400e000a0301c0500888b2008
  | 8, 1, 4 => 0x50183f078380a67004000280c8d03c1c0500802000100a0301e0e028240100000050180f040380200700050180f05014022e004000180f07014aa0122802000140603c1c05160b8010006b050180e0280444008000501919078380a01004000280c070161801110020280c078601c0a028040120000050180f0712c020070015c280c078380a2c004000180f0701402450015a000ec0a0301e05008b8010000a0301e05008b844008
  | 8, 1, 5 => 0x140603c1c053f801c00000a0301e170280400e000a0301e0e02805c2008000301e0e028048a001f4000ae14060380a0111002000650a030040f07004010000a0301e0e029548a008000301e0e030140245004000280c0103c1c01000fa000140603c1c0500b740100000030040f070048a00700000280c070145822003800280c0103c1c0600802000920a0301e0e02804010002b850184f0701402008
  | 9, 0, 0 => 0xa031140f07014020080a0301e0e02804004280a0301e8807014020080a0301e0e050140200876050180f07014020080a0301e0e028044400832850180f07014020080a0301e0e02804003e8000301e0e028048a0070a0301e0e030140200800050180207838020070a0301e0e02804005680a0304a0f07014020080a0301e43070140200800050180f028045c0070a0301e180701402008
  | 9, 0, 1 => 0xa0301e0e028048a00837850180f07014020080a0307e0f07014020080a0301e0e02bcc0200800040280c078380a01700050180f070141200700050180e02804440070a0301e0e028045c0082b850180f070140200800050180f070145800708050180f0701402008
  | 10, 0, 0 => 0x50180f0701402007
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
  | 0, 0 => 0xffff0381ffffff8000000000000000000000ff00003fc380f87c1f8300fc38077878799e1600000000001fffe0003ffffffff0ffc00000000fc00ffe00000000007e1f0ffff0601f87e0efffff33ffc00e7739c72b8e300e6e66665599dffffffffffe00000000000000000
  | 0, 1 => 0xfc001ff80000000fc01fffe007fe01e00003ff87e0001f0ff00fc3fcc0f07ffffffff03c0f8fffffffffe00000000001fffe0003ffffff000fc0000000000000fc01fe00007f801e000000007e0001f0000000000000e700000038e300e68000000001c07c3e0fc1807e1c03bffc3ccffb
  | 0, 2 => 0x3c00000000fc0003e1fe00007f87e000003fff80007e000000ffc00ff00000000000003f000000000001ffffc000001fffffffc000000000ffc01fffff0fc00ffe001fff8007fe1ffffffff81fffe0ffffffffffff0f8001f8000fc3f077f80781fe600000000001fffffffffffffffff
  | 0, 3 => 0x3c01ff800ffc0003e001fe078067e1ff003ff801fffe0fff00fc3fcff0ffffffffc0ffff07807fffe01e0073b9c0001c7180737333000ccc03fffffffffffff03ffffffffffffe1f000000001f87e0e00000000000f00001f803f0000f87f80781fe7f80000000000001f800000000000
  | 0, 4 => 0x3fe00000f03ff001ffe0007ff8001cee7380471c601cdccccc2333bff007ffffc3f003ff87ffffe1fffff803ff0001f801ffc3fffc00ffc00000007e0000000001fe01e07f981fff003fffffff81ff0000ffc00c00e7739c72b8e300e6ffe6655ffc07ffc00fffe0001f803fffc00ffc
  | 0, 5 => 0x381ce71c8e38003999999946677e1ffffc00781fffe0f00ff03c0300f000000003f0000f80000000001ff8c4631c6a38e7f8c8ccccd5331fffffffffff0000fc000000000007e00000000000007e0000000000000000739c70380000e0666664199c00003fffffffffffffc000000000
  | 0, 6 => 0xffffe00000000000001fffffffff81e00003ff801fffe0f00ff03c03000ffffffffc0ffc007fffffffffffffc0000001ffe1fff800000000003fffffffffffff03fe01ffff807fe000ffc0007fff81ff0000ffc00ff0f87c1f8300fc3f077878799e17f87ffff001ff80007c3fc03f0ff3
  | 0, 7 => 0xfffffffffff0000fc01fffe007fe7e000ffc000000000000000000003f0000000003ffffffffffffffffff87c3e0fc1807e1f83bffc3ccffb00000000000e00003800000000007ffffffffffffffffff00ffffc03c00e7001c7038e300e6e60064198407fffff0001fffe07fffffc00ffc
  | 0, 8 => 0xfffffff8000fffffffe000000000001ce00000071c601cdff00003fc000007fffffc00000007ffffffffe00000000001fffe07c3ffffffff3ffffffffffffc0003e1fe01f87f981e00003ff800000000000000000000e7739ff2b8e300e6ffe67d5ffff87ffe0fc1807fff83fc3c3ccf0b
  | 0, 9 => 0xfc001ff80000000fc000000000007fe0018c7180e007e303333340cc780f87c1f8300fc38077ffffffffe0073bffe395c7180737ffff2affee03e1ffffff03f0e01dfffffffff801cefff8e7f1c601cdccffcbf3380f00001ffc3f0000f800000000000073b9ce395c7180734000000000
  | 0, 10 => 0xffffffffffffffffffe0000000007ffff00000000000000000000000000e77ffffff8e300e6fffffffffe0073b9c0015c718073403300a00cfc3e1ffffff03f0fc1dffffffffffe1ffffff0781fffe0ffffff3fffff0ffffe003ffffffffffffffffffffffc000001fffffffffc0000ff0
  | 0, 11 => 0xfc3e1fffe0c03f0e01de1e1e6785fe1fe00000071fe7fcf00000000000f0780007cff03c0f8800006600000003ffffffffffffffffffffffffc3ffff800f03fffc1e00000000001fff003fffffff81ffff00ffffcc0f00001ffc3f0000f800007e0006078000003e1f80007c0000030000
  | 0, 12 => 0x39dce71ca000000019998006667e1ffffff0781f8700ef0f0f33c2fffffffe0003fffffffffff801ff8007039cfc1007000033ff33c8fff03c00007ff0fffffffffffffffff800000000007e0001f0ff00fc3fcc00e7739c72bfe300feffe67f5ffe3f83c1f03e7f81e3fc4003c33004
  | 0, 13 => 0xffffe007ff0fffffffffe01f87f9f01f0ffff0601f8700efffff33fffff1880038c071cff1919801a0663f87c39ce01007e1f83b333308ccefffe1fffffcfff0fffdfffffe7fff01f0f8ff1e81f8700ef3f3f77cec0000001ff0380000e07f807c1fe7ffffc00000007e1f838000000000
  | 0, 14 => 0x39dce71caffff03ff9999ffe67fffffffffff80007fff000000003ff0f87c1f8300fc38077878799e17ff8c4631c6a0001f800cccc00330ffc623180001c73fc646666001987e1f0ff3f0601f87e0efcfcf33f3c00000000003fffc0007fffffe00000000000001fffe07fc0003ff003
  | 0, 15 => 0xffc620000001c73fc64000000000001cee738e5000000000000000003f0ff7ffff380fc38077878799e17f87fffffc1e07fff83fc3ffcff0fe03e1f07fff03f0e01de1e1fff85f01f0ff3f0601f8700efffcf33ffff0ff80000000ffff078000000001c07c3e0fc1807e1f83bffffccfff
  | 1, 0 => 0x71c0e0000381fe01907f97e1f0ffff0601f87e0e0000000003f0f8fc7f8340fcff077879f9be17ff80000ffe00001f80000000000000000000000ffff03fffffffffff801cee738e571c601cdcccccab33bffff800003ffffffff800001e0000000000ffe000000003fc03f0ff3
  | 1, 1 => 0xfff9c000000ff8cfffa0000000000000000000000000000fffffffffc00007ffffc000000007ffffe1ffe0780000e381f80007c3fc0320ff2ffffffffffffc0003e00000000007e1cefff8e571c67fcdffffcabff80000738000000000007fe6001ff807f3b9cfff5ff1807f7ff33fafff
  | 1, 2 => 0x3c00007ffffc0003e1fe01ffff9fffffffff067ffffffffffff33ffc0f0783e07cff03c0f887878661e807ffc00fffffffe07ffffffffffffc3e1fffe0c03f0fc1de1e1e6785fffff003ff87fffffff0000000003ffffffffffc0fc3f077ffff99ffff87c3fffc1800000000000000000
  | 1, 3 => 0xfc3e1fffe0c03f0fc1de1ffe678781fff003ffffffffffffffffffffc0f0780007cff03c7f887878661e80073800e395c718073400032a002e03e1f07ffc03f0e01dffe1fe7fd81e00003ff87e0001f0ff00003fc000e7739c7280e00006666661199dc07c3e0fc1807e1c03bc3c3ccf0b
  | 1, 4 => 0x3c1e000000fc0f03e20000000007e1f000000001f8700e0000000003f0ffffe003c0ffff07fffffffffe00000000001fffe0003fffffffff00001ff800f0000000001fe078067e1ffffc00001fffe0f00ff00003000000000003fffc0ffffffffe006007ff9ce39fc7fe073f33332fcce
  | 1, 5 => 0x39dce7ffae38c039bff99fd7fffffffffffff80000000fffffffffc00007fffffc00000000000000001f87c3fffc1800000003fc03c0ff3e03e1fffe0f03f0e01de1ffe7f8781fff003ff87fff81ff0000fc000f80f800000000fc3807000000000000000000001fffe0003ffffff000
  | 1, 6 => 0xfc001ff8000fffffffffffffffff8000000000000007e00ffff003ff380f87fffffc0fc38077878799e17c07c3e0fc1807fff83fc3ffcff0ffffffffffffffff03fe0001ff80181fff003fff800000000000000003ff00001ffc3f003ff87f807e1fe7fffffff03fffffffffc03fc3f00c
  | 1, 7 => 0xffffe000000fc00ffe0000000000001cefffffff1c601cdcccccab33bff188c638d471cff1900199aa003f87c3fffc1807e1c03bffc3ccffb003fe00000f03ff001e0000078007e000ffc00000007e00fffffffffff0ffffffffc0ffff07fffffffffe0780000ffe000000003fc03c0ff3
  | 1, 8 => 0xfc001ff80000000fc0001fe0000601e00003ff87e0001f0ffffffffffff188c638d471cff1900000000000000000fc0000000003c003c0f03fffffff800ffffffffe01fe078067e1ff00000001fffe0f0000000003ffff8000003fffffff8000000001ffffc0000000001f800000000000
  | 1, 9 => 0x3c01fffffffc0003e1fffffffff80000003ff800000000ff00fc3fcc00e7739c72b8e300e6fffffffffe0000000000007fff83c03fc0f00cfc001ff80000000fc01999800666001cee738e57fff81cdfffffffffbffffffffffc00000000000000001f87ffff001e07fff83ffffc0fffc
  | 1, 10 => 0xfc001ff80000000fc01fe00007f87ffff003fffffffffff0000ffc00c0fff8000003fffc0ff800000000007ffc00fffffffe07fc0000000000039dce71ca038c001a0198050067e000e7000000007e00ffcc003ff000e7739c72b8e300e6e66665599c0000000fffe000000000003ff003
  | 1, 11 => 0x3fffffffff000000000000000007e000ffffff80007e00fffffffffc00007fe000000000007fff801ff800738000001c7180734000000000fc3e1fffe0c03f0e01df9f9e67e7f01f0f83f0601f8700ef0f0f33c2ff0007fe003c0003f007fff81fff9c07ffe0fc1e07ffc03fc3c3cff0b
  | 1, 12 => 0xffffe000000fffffffffffffffff800000000007fffffff00000000000f00001ffc3f0000f8660064198400000000000000000000000000000039dce7fffe38c039b9999ffe67801ce00000071c601cdcccccab33bffffffffffc0ffff07807f81e019f87ffff001e00000000000000000
  | 1, 13 => 0xfc3fffff1cfe3ffff9f99ff97e6701e00003ff800000000ff00003fc00f00001c703f0000f86600641985fffff9ce395ffffffff33332accefffffce71ca0000000000000000001fcee738e57fc601fdcccccab33bf0ff7ffff3b8ff3fe7fffffddffe0000000fc0000000003c003c0f03
  | 1, 14 => 0x7fe00fffff800007e00ffff003ff3f0007fe0000000000066660019980073b9ce395ffffffffffffffffffffffffffffe38c039b9999956677e1cefff8e500000000000000000000000c638d4000000019999aa6620000000000038e7f8c8ccccd5331
  | 1, 15 => 0xffffffffffffffffffffe01f87f9fffffffffffffffffffffff003ff3f0188c6001401cff01001980a001fffffffffffff1807f7ff33fafffffffe007ff0fc0003e1fe01f87f981e00003ff8700001c0cc00c833080000000000000000000000000001fffffffffe1fffffffffffff0fff
  | 2, 0 => 0xffffffff1caffffffffffff957ff7ffffe73ffd7fffffffffccfebffffffffffffff8e33fe6ffffe55ffdf80039c00000001f803333000ccc03f9c000000ff8c03fa0000000007e1cee738e571c67fcdcccccab33bffff8000003f0000f80000000001fffffff000000000000000000000
  | 2, 1 => 0xffc01fffff0fc0003e1fe01f87f981fcee73ffd71c601cdcccccab33bff007ffffc00000000000000000007fff9cfffffffe07ff3333ffccf03f9dce7ffa000000000000000007ffffffffffffffffffcccccab33bffffffe00000003f007fff801ff8078c4001c6a38e600c80000d5001
  | 2, 2 => 0xffffe000000e38c039a0000000007ffffffffff80000000ff00003fc3f0e77ffc72b8e300e6e66665599dfffff9ce395c718073733332acceffffffffffffc00ffe1fffff87fffffff003ff80000000000000000000f00000000000000000000000001f8003ff000000000003fc0000ff0
  | 2, 3 => 0x7e1ce00000071c67fcd0000000003ffe77ffffebfe33ffeffffff5ffff800000000000000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb67dfad65afffffb79bffffffa2724800294928240024a0ff00003fc382f87c1f8309fc382f7878799e17b64a5ef6dffffffb283ffffffff0ffdad084900fdb5fffeaaaaa02affedf4ffff2e37fafefffffff33ffc91e7739c72b8e309e6e66665599dfffffffffff24940402aaaabfaa0
  | 0, 1 => 0xfd109ff92504925fd53fffe007fe25e52297ff87e4825f6ff00fc3fcc0905bdedffe4028080555557f541244a54a495fffff2003ffffff000fd1095a92504925fd53feaa007fe25e520024807e4825f6550050154c91e742104038e309e6a22220089dd37c3e5fcb8dfe1d3fbffc3ccffb
  | 0, 2 => 0x4bca452db50fc904bedfe00a07f9fe884841257a492fea95555afd573f66a4212001b6d7f7faaaaa80abfffffe109201fffffffd55554055fb6dadad6da0b5b5b6be01fff8007da1adffdb7f81b7da09aaffafeab3f6fa56bf941bfd7f7fffaaf81ffe00000000000db6bfbfd55554055f
  | 0, 3 => 0x4bca4a5490ffc904becab54a7aa9da1adad5b7801b7da09aa55ac2ab2d0d6eb492bc0dbed04807fd7e01848f3b9ca281c7184f37333100cce02ef6f7ffffb6da02ad5555ffd51fedf484240037fafeff555550157d2f2914bfd43f2412fb7f80781fe7fa212100000924bfaa555540055c
  | 0, 4 => 0x4925252925f4a4a4941fe0007ff8123cee738a471c613cdccccc2333bff6b7ffffc3f6d7ffffffffe1fffffb5bffb6a1fb6bfffffffd40fff498a052fe506c9049edfe01e07f98177b0036d7db6d01560000ffc00db5e777bcf6bae31bf6ffe6655ffc05dec00db5fb6dffea55556bf55c
  | 0, 5 => 0x2478dce71c8e384279b9999946675a1add6800781b7da0900ff03c0312f2914b6d43f2412fb7f80281fe7b70c4631c6a38e7b0c8ccccd5331fffffffffffdb6fff53ffff5fffe7e884ad49282492fea9ff55003ff09163739c70386109e6e66664199c00001ef6dfedb6bfbfffffffffff
  | 0, 6 => 0xfffff084900924a020000000000025e52297ff84892db09aa55ac2ab00094bdedbfc0928000555557f541fffda109201ffebfffd55554055f02ef6a56dafb6da02ac0155ff801fe884ffc92812480056aaaa502a8ff6fa7e1f831bfd7f7ffafaf99ebf686b75a001eddb493d956a94f553
  | 0, 7 => 0xfffffffffffdb6fff53ffff5fffe7e884ffc92800000000aaaa002a83f4424200001b6d7f7faaaaa80abffb7d3f5fcb8dfebfbffffd7ccfff2458d084100e184279a8888802275b7ffd6b6d7dbffdb5f00ffffc03c91e7529c7038e309e6e62264199c05dedefb6a16db4055aaaa940aa3
  | 0, 8 => 0xfffffffdb50fffffffffffea07ffb6bcead69a875c637edff44403ff800003dedbfc0000000555557f541244a54a495fffffb3dbffffff553ffffffffffffeda4bedff55ffff9a5e52297ff848000100aa00ac2a81b7ef77bff6bbe71bffffe67d5fffe97f7f0fc184fffe97fc3d7ccf0f
  | 0, 9 => 0xfd109ff92504925fd53fffe007fe6dc1018c7180e18ec323333340cc782f87c1f8309fc382f7878799e1648f3bffe7b5c7184f37bbbb2aeeee0be1f7feff27f0e0bdf5f5fffd5923cef7b8e7f1c613cdcceecbf3392f2914bffc3f2412fb7f807e1fe648f3b9ce395c7184f3733332acce
  | 0, 10 => 0xfffffffffffffffffffffffffffffffff84248049250100000000000091e77ffdfff8e309e6f77777fddc48f3b188215c7184f3513310a44efdbe9fffeff6ff5fdffffffffffffedfdffff2fb7fffefffffff3fffed0d6eb4003dbffff7faaffa9eabfffffeb5b6a1fffffffffd5540fff
  | 0, 11 => 0xfdbe9fffe5c27f0e0bdf5f5e67d5feffe84248077feffff555550157c0905800068e4028080000006600000001ef6dfedb6bfbfffffffffffb435bad000f036fb41201fe0780625f7b297fffff6d25f6ff00ffffcc0b29001b682d2400ab00007e00060480800034120000400000030000
  | 0, 12 => 0x2479dce71cac30c27139999156667a5fdfebf0793fd705ef0faf3fc2ffffffff6d43fffffffffffa81ffedb753bdfcb0df28dbffff33c8fff4bca452fff0fdb5fffffeabf87ff80000000000364824f6550050154c91e7739c72bbe71bffeee66d5bbe2c83c1a0347201e2c04003c33004
  | 0, 13 => 0xfffff5afff0fffffffffeabf87fff05f0fbff2e13f8705efafaf33eaf6e1884238c071cf61919889a0663fb7d39cf090dfebfbff777748ddffffedfffffcfff5fffffffffe7fff05f0f8ff1e93f8705ef2f2f77cad272914bff43b2412fb7f807c1fe7ffffe109201fffffffd55554055f
  | 0, 14 => 0x2479dce71cae79c27bf9999b5667926d68424800000135f000000003ff6fa7e1f8309fc382f7878799e17b70c4631c6a30c7b080cccc95330db862318a101c73d864666620198fedf4ff3f2637fafefffdfdf33f7f6c94bdedbfffffe4007ffffff5400000000000049200158000140003
  | 0, 15 => 0xdb8620008001c73d864222220088923cee738e561861389cccc8ab333f7ff7ffff7a9fe38af7d7d7ddf57e97f7fafc1e4fffe97fc3ffcff0fe0be1f07eaf27f0e0bde1e1fff85f6df4ff7f2e37fa76fffffcf33fffd2fec2120009fffd2fa82aa80a1fc17c3e0fc18dfebfbffd7d7ccf5f
  | 1, 0 => 0x4948452f3d0e8804bc9fe01907f97edf4ffff2e37fafefffffff33fffc2f8fc5f8349fcfc2f7879f9be17ffb5ab5ffe1b24bfea7fd56b0ffc00000000000249000ac0000a0001b6bceef79ed71c613cdeecccabbbbffffc21243ffffffffaaaaa9eabe81140a5fde04920815be803f0fa3
  | 1, 1 => 0xfffbd084900ffbdfffeaaaaa02af8000000000000000000000000000000003dedbc00000000555556154097948a5f7a1f92097dbfc0360ff3ffffffffffffeda4bedff55ffff9febcefff9ed75d6ffedffffcabff9b44277a49412411b54ffe6001ff8dff7bbdfff5ff38dfffff33fafff
  | 1, 2 => 0x4bca452fffffc904bedfe01ffff9fffffffffae7ffffffffffff33ffc090581e07ce4028080050506614005dec00db5f6db405580003ff003fdbe9fffe5c6ff5fdffffffe67fffffffad7ff87fffffffff55fc3ffffffffffffffffffffffffffffffffb7d3fffcb804800002aaaa8caa0
  | 1, 3 => 0xf4be9fd7e0c27f5f4bfe1ffe67878177b0036d7ffffffff5555ffd57c0905800068f603c7d082828660a848f3a10c315c7184f3511132a44ee0be1f2fefc27f0e0bdf5e1fe7d5a5e52297ff87e4825f6ff00fc3fcc91e7739c72b8e309e6e66665599dd37c3e0fc18dfe1d3fbd7c3ccf5b
  | 1, 4 => 0x2416000100900a02000000000007edf484240013f8705e505050142ed0d6eb4003c0dbed04807f81e019244a54a495fffff2003ffffff00000000a5000f000000000154078005a1add6800001b7da0900ff0000324894a9492bffffe42b7fffffe00648fbf9ce39fc79c4f3733332fcce
  | 1, 5 => 0x2479ddef7fae38c279bdd99dd7777ffffffffffc9250100aaaaafea8000003dedbfc0000000555557f541fb7d3fffcb8dda093dbfeabccff3e0be1f57e0f27f0e0bde1f5e7f858177b0036d05b6d01560000fc000fa6f84012001bfc3a7f2aa8280ab7b64a54a495fffffb283ffffff550
  | 1, 6 => 0xfd109ff92506db5fdfffffea07ff800000000002492fea9555500157382f87dffbfc9fc382f7d7d7fff57c17c3e0fc184febe97fc3d7ccf0ffffffffffffb6da02ad5555ffd518177b0036d7c92501000000afc003ff6b56bffc3f6d7fffffaafe1fff6cebf5a035f26df6c2403fc3f00c
  | 1, 7 => 0xfffff084900fffffffeaaaaa02af923cefffbfff1c613cdeeeeeffbba4a18884309451ce40900199aa003fb7d3fffcb8dfe1d3fbffebccffb0025200000f024a00000000078007e884ffc9282492fea9ffff003ff3d2feffffbfc9fffd2ffd7fffff5e97948a5ffe1f92097dbfc03f0ff3
  | 1, 8 => 0xb4109ad00000125b41201fe0000625e52297ff87e4825f6ff00fc3fcf6e188c638d471cf61919999aa66293140a0fc00d92093dbd403c0f53fffffad490ffffffffeabfea7aafda1ad84000001b7da090055000033ffffd6b6d43fffffffffaaa81fffffffe109201b6dffea555540055c
  | 1, 9 => 0x4bca4f7fffffc904bedff55ffff980000295b7800000000aa00ac2a8091e7739c72b8e309e6e66665599c00000000000024b682401540000cfd109ff92504925fd53fffe007fe7fbeffffbffffffffedfffffffffbfffffffffff69292d07fd557ffe1fa6b7ff24be96dffaa7fffc0fffc
  | 1, 10 => 0xfd109ff92504925fd53fffe007fe7ffff8436d7ffffffff5555ffd57c0bbd8012402db680ab000028000605dec00db5f6db405580003ff0032479dce71ca830c26131199154467e884ef49282492fea9ffdd003ff1b5e7739c72bae31bf6eee6655bbc0000000495e000000000002bf000
  | 1, 11 => 0x2ef6f7ffff924a020155555fd507e884ffdb7fa492fea9ffffaffff000003de494000000005555001540daf3a108201d718dfb555110055efdbe9fffe5c67f4e5bffdfde67f7f4df0f97f2e13f8705efaf0f33eaff4427fe497d2497f54ffff81fff9c17e7e0fc1e4ff5c17bc3c3cff0b
  | 1, 12 => 0xfffff084900fffffffeaaaaa02af8000000000036dafeff555550157d2f2914bffc3f2412fb7f807e1fe693140009000d92093d95401405532479dce75efe38c279b9999dfe67123ce84208071c613cd444440113bffffffffffe4dbed84d57fd7f559686b75a001e0494000002a80f000
  | 1, 13 => 0xb47dfef71cfe3efb79b99ff97e6725e52297ff86c0025a0ff00ac3fc12f29109e703f2412fb6e806c1ba7fffff9cf395ffffffff77776addffffffce79ca924a020111111544037fdee73ce57fce37ffddccdab77ff7ff7ffff7bbff7ffffffffddffe93140a5fca04920815be803c0fa3
  | 1, 14 => 0x4900000000048004940aa00002a87fed6fffff86c92ffa9ffffac3ff3f4427fe49410410944f777001dd848f3b9ce395df7bffff77776addfffffffffffff3ce279bdddddff777ebcefff9ed41040100aaaa8aaa8000000c618d40000000111112a440000000000001863b0c8444440111
  | 1, 15 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffe40108840014018e400001980a001fffffffffffffbcdfffffbbffffffffff5afff0feda4bedfe01f87f9a5e52297ff8784001c4ee00ec3b89240014a494000000005500001541fffffffffe1fffffffffffff0fff
  | 2, 0 => 0xffffffffbdaffffffffffffb57fffffffef7ffd7fffffffffddfebffffffffffffffefbfff6fffff7fffdfa2139c2080924bfaa7777400ddc6ffbd084900ff9c6ffeaa88a02affebcee738e575d6ffedddddcab77bffffc212403fb692fb2a80280aa7fffffffb6a124940402aaa800aa0
  | 2, 1 => 0xffdadfffff0fc904bedff55f87f9b7fdeef7ffd79c613cdeecceebbbbff6b7ffffc2400008055555615404dfff9cfbdfefbc4f7f3333ffccf6ffbddefffa9208020155115d5507fffffffffffffffffffffffffffffffffff6d436dbffd4ffff801ff8050c400184a28a400480000d5001
  | 2, 2 => 0xfffff084900f3ce279a8888802277ffffffffffed2525a0ffaaafffc3f5e77ffcf6b8e309e6f777655dddfffff9cf395e79c4f3733332accefffffffffffffffffffffffffffffffffad7ff849250100aa00ac2a812f29001240240000800000000001fa213ff24a090009283fea800ff0
  | 2, 3 => 0x7ebce84208075d6ffed555540157bffef7ffffebfef7fffffffff5ffffa21210000000000000000000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 283 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 283 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 283 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 283 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 32
  | 7 => 434
  | 8 => 509
  | 9 => 35
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfe1ea688fd1527edfbc45c8efbb616dcf1868883e706a107e2e1d854e2538373d1f6ceeacfce7589cbf7e1b2c9cf8851c5d1e4c3c0f4f264b44fa780aa9c4fc7a9e24b77a4172a5fa34ecff69d4fe2be7371b8ca52554c4d4ffb02534c270c2a4baeb6563c13f3cf202e87771e062e160d9e30670d342cc5041d93c001c349c6
  | 7, 0 => 0x2634f4c42616ccf426041914254d36b0250a1375245298f523eb509b23daaaca2378220f222cbc99220beaaf20ae554020a9d5a31f53d4e01e502afe1cb72b1e1c1b4f211bf5e1041ad7126d1aaaa2731a8ed1bd19edad7f187aa23a179f56e0175808f0168d29e0165248d9163d2d171515ef1014c20e4a13870ab2130c3d47127533381268610c10cb24df10b1f34d106f59aa0f7709dd0e9bbe830e150fb00d4eb07c0d0f2b960c51f0e90aec1de60ae6d2350990f8f609719adb0891d3ec08809e49080ed2800777873807689f9506eb86ba06702c4b05adbcb60469870f03e2399002b5072001d9bbc60187ef960150beaa00e3454100bd3370008cadbf
  | 7, 1 => 0x485aadf048471d164634331744904b14446036eb439c06ff42e9274042281bed4141bd054062af313f7e665d3f4384b93f35f06c3e87bd2c3e06d4c33d1524cf3cdba6723bb7bdcc3b56b80b3af99c2c395d73d2383e24a836c2c610366f70bd35182b3f35001e8d34dbcbf632efd1de328181fc32607e9c31cb1f3230fdb59830ce2a6530be63352fce003c2fab20bf2fa12ac32f8b44352e0e63d32dd66be52d62ead42d46e0c92d3c4e342cb24ee02b7c21eb2b6264c42b57f9062b2ee6b12b0f830c2ae907422a9d14172a84f43529ecf39b29b9032429b8cb4328e73446287f38ec282aaa3b27c49a3a278bc27427326cd626cf67d32690bff926668a43
  | 7, 2 => 0x708c04e06e872d706e1c139a6d5798886d0f56f16b7f01cc6a77f3216a7398016a24140c69968a58686eb7e967886c8367828600673ef0156730136c66dbb401668d86cd65fb578f65a550f964e4a61b63e0daa363a10d956285beb2626fbeda61b2090b60ad96c65fc444005f57bf115e7eeda35c13b8715bf9ce315bf87bce5b5bdba75b2f385c5a25d20559b96e77595931ac578f333a56fee7b256b3e7e05566d9d954ff352254ac1808545d04a75429d84b53d69f4a52f635d45283bea751bceae651b27c0b5189c438517c2291513521774f9b58fd4f2366ae4edfaee24eddeff44e04f6154c83a5fa4ac5b9a74aa16710495d7fa148eba98648d1af47
  | 7, 3 => 0x991dcefd96dbb83896c3850396306b77960ed42694a40e89945e3438940812169316a5b69117501e8faa386b8e9086588e1b7a948de4625f8d44168d8cd964bb8b09eb378ab1aaa88a9398608a11c3458a0281fc89da4aa789b5f81088cdd0f987e64047875bae1686d2dcde86a57798868e905284a63bd9847892e483d5cc5e83d55b4e83c67bf4830c633482b097ff80564e057f7740317f1aac2e7f16c98d7f0181c57e92f75d7dcbe3de7dcb65a27d87add67d4e079d7ba30c417b5f54757b205a2c7a9af9cf784311967752afe97713c9a176e2be9a76abe47e765476527646d89f75f63684758401bd7570a54973ec8ea5730835df713db18570dfdc7e
  | 7, 4 => 0xbc62989dbac6fd98ba1b9cc9b89c9b0fb89a4bd5b7c8b347b777c4cfb71603e4b5c738d6b574d8fab51290e2b363658eb34e3acdb3116145b3017fb8b2de4f3db2115aa0b1eef41cb125e16cb03607c1afae72acafa095e0ae46bcf3ad97e07ead5428b2acf5c393ac52b293ac013418abf60691ab658904ab4ccaebaa1d5a1ca9cdad30a84c7657a761974ea71d0a4ba6f2a527a6971700a6672961a54d5282a4c2c051a418a43da2ff69a9a2d4b0bba294f7bea22fb625a1f04adca11191f4a0f4b9899f3403d49f0c4dd99ee8402f9e9a6f8f9d693aad9d2587949d0baa739cde526c9c542b6c9bfa09989bab27c59b0e5f319a9a9c9d99f07409993a6305
  | 7, 5 => 0xe1923675e0cf0ae9e0183b01dea0d563de672ca2de4894d4dca64ce1dc2f9540dc203b73dc1e7956dbc2816ddb5565aedb126aabdae8fa02d8c55910d8124109d77898e0d69cffafd654ba97d63f6913d5fe0f03d5b7f70fd4a27a0dd471cf30d4550fcad40d082cd3e51f19d2178536d15ac8aad008803ecf9709a3cf007eb0ce750083cd9d19fccd3d5fe9cbedf5bbcb82671bcb03894cc946e21fc8c84686c871f6cbc7e261f9c7d6f5bac799ca83c5fce653c5ba0898c56630fac439c78cc21e179cc1bea4aac1b2fdc6c03691f8bffe1095bfee87bcbfeb7082bf964b49bf7ad17dbed35d5dbe14056cbe0edd4dbda6d551bd816734bd2d7484bd0f724a
  | 7, 6 => 0xffd52eb8ff6babe3fefc7330fee3b517fdb3b671fcaf981efb762a92fb44f4a7faebec65f8cfcea7f88a6de2f88a04c2f7aedcd5f7ae3510f766e720f73f9542f71e18f8f5ef30d3f55cc17ef55246cef40e2feef23efb04f1e5d68df0af8180f05a6807eeaa9cb3ee0f2c2aec4ed445ec3446d8ec296628ec1a55b1eb7388ebeb0a9791ea72a264ea267ae4ea010cc7e9d2a346e8e23e30e8b96856e8975068e670b23be6496543e5fce83be44858dae3d1af63e3ba8fd6e31ab5a9e316bd54e2409462e1e899f6
  | 8, 0 => 0x24582c842406283b237cdf7523511c7e224ab55921746136209f67772073dbac1f714bb31f598dcd1e4504de1d48f2521cf51ab41cca14431c4f9d401bfa5e071b2c93f61afe2ed51aea0a4d1a69146e1a19358c19056fde18d249fc17beeb921795e897168f19c1165c07191634e8be13f1825713741cbf1363b45d12dcf80211aa665d1134d98b11337061100673930fd78a7a0fc3b1df0f3fa5900f3808bd0f1efb710ea43b7c0cd5cba30c7be21b0c773f860c5d09e50c0d30c80bfe0a830a7b81a90a7084620a39349c09de22d1089092cb07c4f17b072f7f9a068a02260611f02b029f3d0302073845011ae94c00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x4719203d46710d20462a81b74299814b4210a9cf41bf3ebf41bedf38416d3a76416b83fa41579f7d40fbaa5140cb0052407127ea3f3c68383f22939f3ef803273e70b6583e26646d3d421e443cecc7523b6409d33ac240543a93fdb639b58883394fb8b438e13390375cae6736b8da2f367490733665029135d77e8e351f28e733af252d3380ffa732f7a62632ebe777326090e2321af59831e4c1ee31cd2cc2316461b02ecb0af82e5ad0f42e4d59812dbc729b2d9c2f0a2d616a342c54b4db2b7606152b6edaf12b61d0852af013f42adb030f2a709c152a4383fa298a64c928e371b928c7ba932770017726bb1858263c19f425c7729b254a64ef25050bbd
  | 8, 2 => 0x67fe436467c38335670c27f9668492776673a3f3661c891c65a3f96a657e3cb1653f8376650d0185648b31c763e0daa362e4a82461aab76f5faa0f485f42f66a5f0070025ec4e5225e7a70745e76f40d5e46c38d5e10b92b5d9313835d16d8ca5c09abb45c0969285b642e405b5f44915b0a368f5abc8ed059e10fc758afec95586cdc5d582b812f57fb0ff155432b3054faa4b6548865cf547a381d53ad0ab152d9dbb352c743405288adbf5184b15050f2b44d4fb656414f47666b4f3dc68f4eca5aec4d654bd94d1f0d0a4c197ce34b9d19a84b8bd0864a558d764974c04748c49ed04881287348729a8748262bfc47aa8650479eb2bf477d573b4729fcca
  | 8, 3 => 0x8679d8ee863e8dca85d3cf8784515c6283a2a3aa8379858d8319792382d244e082bdd06b82912c5381825f16817a4a4980bf2f2980761e008059a252800163fe7fd0a08c7f3218677e66cd0b7e439ce07e29b6107df89e587dc3de7e7cd1c3137c5139427be224367ba151157b6994847b42f7367b0689127a915ed17a73dcc5789c2ad676f5200b7646b1b37610422375835276757993917433b9e7741e585273d8428573d6544573c806ee72de8bd97265fc27722f1a60716e180b712eded3701382ee6ff842d26fdeeb236e1c139a6deb298d6ddf9bf86c7230226c2af9786b6945db6ad2bbe86990f250696c7d4d68f2e2c168cac957687be4eb686b79bd
  | 8, 4 => 0xa707e295a6132c8fa4a1cf37a4219285a381d7eaa2dc573ea23a47c4a1f93924a12276089fdffdca9f796eda9ea809f79e2ebeaa9ddc40279d99e6009d5b548d9c2db84899f3538199e605dd9980045f98a02c33988a940b9856c76d9838f144971b78fa971576b396d0746a96bfd52d961097e394964da393ef512a936e5d7d92b76c1d924c0e44919acc22913ca0a890ca03d59052b663904481bd8fd5b8278f532f108e6174548e51afca8e2a5d028d8d8c8c8d1ef3018cf9d90f8c958f378bfe1f158bf8ef468bd5dd3d8af699a08af104c38aebb8cd8abc432d8ab1aaa88a80765f891d8b7388d058168889514787d44ae6878bfb77873abcfc86ca8c49
  | 8, 5 => 0xc2838668c2797b39c2054b3fc1c961a3c1c7c6d9c1b2fdc6c01f313fbffa6377bf932072bf45b7d7bf203be4be46a967bd343ab3bceb6dddbcd86f7ebca839f7bc61b383bc358b80bbe65413bba1d803baf6b536bac266c8ba7e2584ba5dd02cba0d321fb9797ea2b94a71c2b917cd8fb91526ddb8d96746b7f3667ab6e81122b5c96880b54ee1f2b521d7e2b3a73663b36f1e86b2f97e81b2eae545b1c03c6db02a5e0aaf890e33af1e1cf4af18598aae42d19aae0204a9ade478c5ad2b887fad0ecbffacf5c393ac905a35ac857047ac0707d9ac03c689aba72f48ab658904aae6729eaaab0016aa8f5ebaa918adf2a87d0737a86d7689a854886da7d6ccb2
  | 8, 6 => 0xdf752a01df632782df3590d5df3041e7deea97d0dd4e61d9dcdb46dbdcae7700dc400327dbadbba2db22e5a3daaf06cdda3f81b9da3e4308d9d7a6ccd980a4dad94d664ed886ad6cd85ec19bd85dc771d7e537bfd7db7475d76b586dd7575791d744e4e4d70629ebd6d9413cd621e117d56e1b5dd4f48d21d3360f72d303e22ad2ef6187d18f0176d170931fd134612bd051f780d037d80ccfe6e6c3cf7e006acf2bfc21cee4c0d7cd12eb77ccf611f9cbf8a2e1cb56f0a8caff024acaea6e3dcacc134fca5fb61aca247a61c8d4d1d4c88e04d1c8056c20c7b2b977c6961c3bc665ab70c5bd75a7c57e8c6bc4c3a943c3951c46c31a71ffc319c056c28895cf
  | 8, 7 => 0xff42f187ff26a433fe2600bafdae81a5fcfd74c7fc481500fbd7cab9fba678c4fb7f6cb6fb615ed6fad91c3efa8ae9a3fa3b72c5f7e6f7f4f7e43a7df7705476f6b1a46cf6288c93f5fca222f5d284e5f589f083f4e5aef1f3f7ad9df2d80fa1f29d48ebf2721ab8f110d2ecf0cb414af0c94cbff06af465ef56e089ef463ff4ee5c5056edd61869edc89cd9ec02065ceb9a0147eb6e52dfea52f08fe905cf20e8518078e7f270b6e7919837e7489cb8e7484ecae6dd75bfe6c9add1e682d354e642a797e5ca1755e5b9d19ce5439b84e4f1973be4ee52bee2b31bb3e25122e0e1693461e144e1cae052c65fdffc3c88dff6d8e6
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47e2409462e0183b01dec9a6b6ddcd7784cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b398956eb2f317faaa179779a31aba409222e77085e9baae7be7163e7b9511f563e0daa3586cdc5d4d8b8bdc4328eb013f2081f1343d60ba2efa42272a92cbe4227957f715d593211467593813753dcd12859ef0120d0f3e0a79ceff
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2306290100115400800000501c40400400122000000c0910000195420800008220040000354d42020023001101001054108000084a10400003540a2020010a4210000000000004008a81440000068c5202000aa2a1000011545080800050244011c324c8302002108010072115400c0000c21024020046081201eaa1080180000000000039884a106050861109300e420a82180470c5400c0a38429086010c6210d302
  | 1 => 0x508080100038808002c9a84040062115200000000308000016008808000000000400000061010023042900000c53548080000108200000580a2020030a0b100000000284000080014400004551420000202051000011901880000010244040042508202002000510100184454800000b22a40000601152000000c0510000016048800000c8244040031402202000000b08080181320808000b208400000080e202
  | 2 => 0x22a03100000c54548080084a00400004140a200002080310000055048800008c0044000061109200003108a9010001610480000c020a4000005812202002120510000002028800000b18a40400059002020020009101001954308080082804400004350c2020018a8010100115028808000b202400001040a2000001c09101001802148000084804400001640a2020018a07101000d5048808002a80c400000580a200
  | 3 => 0x1b24210000016214800002080c400000281220200032091000008540080000ca814404003140a2020002c801000011504880000c01aa40400000121010010a0510000104048800008080c40000621052000030a861010000020440400c418a40400059052000000405101000c9320808002c82440400001081000010a01100000952508080082a0040000059092000022a091010001600880000c622a40400460c9202
  | 4 => 0x22a011010010504880000c021240000058d52020002c0310000059028800002a8044000042412200001aa801010011825480000ca814400001600a20000200031000011802880000c0908400003540e202000820910000188434808000002420000254942000020a0310000118204800006282440400008122000030a6410100184204800006a804404004240620000202091000000201880000c882c40000654c5202
  | 5 => 0x6088100000250408000001c20400000d510200000628810000040440000002002040000016100000000b081000002144000000102204000010010000000010800000000840800820144000005915202003008a90100059048800004282440000455002020002c2a90000115008800008c8144000041002200003084a90000055400800008a81c404000640a200000aa051000018c424808000b01c4040021406200
  | 6 => 0x2282040000109102000002a0800000043440800001a82040000094100000008408100000410400000020220400000c9102000008a881000002544080000082200000010910000000828800000043040800001022000000055100000000a881000004544000000190204000009510000000050810000005440000002282000000012102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0xc090c0b0303080404040101080a090802070401060505010403030302010000
  | 7, 0 => 0x2112201f1d1c1e1d1c1a1b181a1519181716061514130612100d1110060f0e0d
  | 7, 1 => 0x3406303837363534333231302f2e2c2a2d2c2b0b2a152629282726252423221f
  | 7, 2 => 0x60d4512440f25430f4406064323424140393f3d3c063e1b063d3c3b37123a39
  | 7, 3 => 0x39545306525106125123504f4e06063b4e4c4d0d4c4b4a491348471347064606
  | 7, 4 => 0x3f636261601b605f1b1830065e385d305c065b394e5a59585739575654552323
  | 7, 5 => 0x4006066d12390606270637316c6a060612696b6a066968066667126665616406
  | 7, 6 => 0x3879247878383b06062b1259587759587675741273063b136f7271706f526e52
  | 7, 7 => 0x69066931810680317f74120d0658397e063b6e2d067d7c62387c0e623f7b0e7a
  | 7, 8 => 0x77063789328b8a6e89704f200606708887400612871286406e234b8584748382
  | 7, 9 => 0x939206743a7b0d8d068d911f7b08167490097b388e278f178e8d74067712528c
  | 7, 10 => 0x316e26a09f9e06579d829c063e829b1c9a7f321270991e7f9897969588169412
  | 7, 11 => 0x911c06a41a272a062712503912158c44408ca3a26144746d8d0da26da10f4ea1
  | 7, 12 => 0xae3f9b609b3fadac2a881216abaa93a9881626932a8d7ba8a77b129125a606a5
  | 7, 13 => 0x74123f5206b1123c256e37066bb0af58223c
  | 8, 0 => 0x32b8068dba1206b4b9b8b5b8b7b6068db5b4b3350612323212b38d8d121238b2
  | 8, 1 => 0xc33806b9c2be32c1b3bd6eb3b812b8b2bfb312c0be32bfbe06bd39bcb4b8bb12
  | 8, 2 => 0x32b71212bdb2391232b83bb312c8b4b7bf39b73bc774c212c63bb8c6c5b474c4
  | 8, 3 => 0x3b06cab4ccbb396ecb393bb7b439b912b7b43206cac93812c0b312b312b832b7
  | 8, 4 => 0xb3ce6eb968123fc4328d3bc4c2b232b2c23932cdb8c36eb8c0bd74b7b28d32b8
  | 8, 5 => 0xbdb23f3b12bdbdbd12b8d306b8b6b2d274d139c8b7bd12c33bb43bd0cfc3b4cf
  | 8, 6 => 0xb88d8dbd123bc38d12b7c3b9b912b339cbc01206cb3b39b3c3b9c13fbb3912c3
  | 8, 7 => 0xcc3bbc1268bcc7b90632d468c78db3128d2335c8bd12b723b3b739b71212b839
  | 8, 8 => 0x328dbbd5d3b6b8c0b41239b6bac832d239cbb7c88db9b23b39b5bb3b3206c3b3
  | 8, 9 => 0xbac0bb3bb4d0d83bbdd8b40612d7b8c306c48d12c03bb8c1d6d21232c1b4b7d4
  | 8, 10 => 0xca39ccc0caccc3b2d4bb8d1206d4b912358d3bb8cd3fc012358d3906b8c02312
  | 8, 11 => 0x12d0b723c032d0c306ce1238b2cec312bdba3832c3bbc3c9ba32d7b2bd06ceb7
  | 8, 12 => 0x12b639d9bb12bcbd3f8d0612063912c312d939128dd906128dd2cccfd2b31206
  | 8, 13 => 0x12c0c568c006c53bb96e32cdbb38cd326ecd06bbbbbb3bc0cb1212b98dcf12c3
  | 8, 14 => 0xbbc0b8d1b9bdd13bbd12c9bbd73bd6b3c9c006b4d73fb723d674d506c074b8d5
  | 8, 15 => 0x32cd0632c63b8dbe23cf0606c68dd3c0bdb4c3bcd3c612d806b21239b3
  | 9, 0 => 0x606390606390639060606063912063912061239060606063939123912393939
  | 9, 1 => 0x60639
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 67 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 67 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_432 : ∀ i, 432 ≤ i → i < 447 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 432 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 447 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)))))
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
private theorem z8_336 : ∀ i, 336 ≤ i → i < 351 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 336 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 351 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 27 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 27 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282263052817331723393301759066636288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [15, 5]⟩, ⟨.or, [16, 12]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109572__k11_aux

theorem PEqualNP.Outside.V_meta_109572__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282263052817331723393301759066636288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282263052817331723393301759066636288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109572__k11_aux.upper, PEqualNP.Outside.V_meta_109572__k11_aux.lower⟩
