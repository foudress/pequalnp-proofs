import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111255__k11_aux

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

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffff88880000cccc000000000000ffffffff88880000cccc000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffffff0f00000cccc000000000000fffffffff0f00000cccc000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffff0f0f000f000000000000000fffffffff0f0f000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffffff8f80000cccc000000000000fffffffff8f80000cccc000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffaa88aa00cccc000000000000ffffffffaa88aa00cccc000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffaf0fa00f000000000000000fffffffffaf0fa00f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffff0f0f000fccc000000000000fffffffff0f0f000fccc000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffaf8fa00fccc000000000000fffffffffaf8fa00fccc000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_115
def pairsG : List (Nat × Nat) := [(18, 50), (19, 51), (19, 83), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (48, 50), (48, 112), (49, 51), (49, 113), (64, 96), (65, 97), (66, 98), (67, 83), (67, 99), (80, 112), (81, 83), (81, 113), (82, 83), (82, 114)]
def r1sG : List Nat := [18, 19, 19, 32, 33, 34, 34, 35, 35, 48, 48, 49, 49, 64, 65, 66, 67, 67, 80, 81, 81, 82, 82]
def r2sG : List Nat := [50, 51, 83, 96, 97, 50, 98, 51, 99, 50, 112, 51, 113, 96, 97, 98, 83, 99, 112, 83, 113, 83, 114]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [73817927135840, 38565640888370]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd9cb4f55
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f0000000f0000000f0000c000c000c000c000c000c000c000cf000f00000000000f000f00000000c0000000c0000000c0000000c0000a000a000a000a000a000a000a000af000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0f03e381e7003ff180001cdaccb7fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8f53eb8be7adfff7a42a9ddaccb7ff55c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_115 goal_115 := by
    have h0 : isConstB dom_115 goal_115 = false := by decide +kernel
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

end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 6 := S_115.noCircuit

namespace S_118
def pairsG : List (Nat × Nat) := [(18, 50), (20, 84), (22, 54), (22, 86), (32, 96), (34, 50), (34, 98), (36, 100), (38, 54), (38, 102), (48, 50), (48, 112), (52, 54), (52, 116), (64, 96), (66, 98), (68, 84), (68, 100), (70, 86), (70, 102), (80, 84), (80, 112), (82, 86), (82, 114)]
def r1sG : List Nat := [18, 20, 22, 22, 32, 34, 34, 36, 38, 38, 48, 48, 52, 52, 64, 66, 68, 68, 70, 70, 80, 80, 82, 82]
def r2sG : List Nat := [50, 84, 54, 86, 96, 50, 98, 100, 54, 102, 50, 112, 54, 116, 96, 98, 84, 100, 86, 102, 84, 112, 86, 114]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [77129397318240, 41877111070770, 77060944060500]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055000000000055005500000000aa000000aa000000aa000000aa000140014001400140014001400140014220022002200220022002200220022550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0f03c0f0f338ecc836dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaafff5f53d2f5f338ecc976dffeada
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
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

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 6 := S_118.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 76), (20, 84), (28, 60), (28, 92), (32, 96), (36, 100), (40, 104), (44, 60), (44, 108), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (64, 96), (68, 76), (68, 84), (68, 100), (72, 76), (72, 104), (80, 84), (80, 112), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 20, 28, 28, 32, 36, 40, 44, 44, 48, 52, 52, 56, 56, 64, 68, 68, 68, 72, 72, 80, 80, 88, 88]
def r2sG : List Nat := [76, 84, 60, 92, 96, 100, 104, 60, 108, 112, 60, 116, 60, 120, 96, 76, 84, 100, 76, 104, 84, 112, 92, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [96998015126624, 57296009584700, 74887926142028, 74956242965600, 74956645621836, 96878225809484]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x43274a1c
  | 5, 0 => 0xb2968124966cf63a883076ed7c80df846946ba640db77178
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88008800880088008800880088008c44400004444000044440000444400022002200220022002200220022002201010101010101010101010101010101088888888000000008888888800000004040000040400000404000004040000200020002000200020002000200020011111111111111110000000000000000
  | 0, 1 => 0x404040404040404040404040404040400000002222222200000000222222220000000000000001111111111111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x365a05654905836545364105364705365405
  | 6, 0, 0 => 0x365405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x33ce32f03e0ecc31cd038daf003ff0000c0e00018dffc000
  | 0, 1 => 0xfc7250ffc00f003fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x334a32f13e8eccb5cd579dafaa7ff4511c8e44958dffeb7b
  | 0, 1 => 0xa8625055800b001484
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 7 := by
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

theorem low_124 : Lower dom_124 roots_124 goal_124 7 := S_124.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(18, 50), (19, 51), (19, 83), (20, 84), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (48, 50), (48, 112), (49, 51), (49, 113), (52, 54), (52, 116), (53, 55), (53, 117), (64, 96), (65, 97), (66, 98), (67, 83), (67, 99), (68, 84), (68, 100), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (80, 84), (80, 112), (81, 83), (81, 85), (81, 113), (82, 83), (82, 86), (82, 114)]
def r1sG : List Nat := [18, 19, 19, 20, 21, 22, 22, 23, 23, 32, 33, 34, 34, 35, 35, 36, 37, 38, 38, 39, 39, 48, 48, 49, 49, 52, 52, 53, 53, 64, 65, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 80, 80, 81, 81, 81, 82, 82, 82]
def r2sG : List Nat := [50, 51, 83, 84, 85, 54, 86, 55, 87, 96, 97, 50, 98, 51, 99, 100, 101, 54, 102, 55, 103, 50, 112, 51, 113, 54, 116, 55, 117, 96, 97, 98, 83, 99, 84, 100, 85, 101, 86, 102, 87, 103, 84, 112, 83, 85, 113, 83, 86, 114]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [78233220690528, 58374264938546, 89160120808019, 90328653914162, 77129414030176, 73817992352864, 78164767432788]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x188d1fa
  | 6, 0 => 0xeda32f29d3ddc9707751cc3664980b2955bc3de24c026c320803c1fa
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00f000f000ff00ff00f000f0cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc00cc0088008800cc00cc00880088ff00ff00ff00ff0000000000000000
  | 0, 1 => 0xff00ff0000000000ff00ff0000000000000000ff00ff00ff00ffff00ff00aa00aa00ff00ff00aa00aa0000ff000000ff000000ff000000ffcc000000cc000000cc000000cc0000330033003300330033003300330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x3265d06c432656b4326064265a06432950643258067436506
  | 7, 0, 0 => 0x4326506
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff07fffffe383c3801e79e71cccd6665965800001ffffe00ff0007f8007fc03fc1e1f81f800c0c0079e61bffffe0000000
  | 0, 1 => 0xfffff800007fc00001fffffff1cccd7ffffe5803ffe01ffe00e00000000079c7c3c7fe18618
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdbffbffffffef93c38abe79e73cccd6665965a4aaafffffea3ff5547fa8a7fd27fc1e1f81f8a4e0e2af9e69ffffff555d75c
  | 0, 1 => 0x6d5540000057000000aaa28a3beeeffffffedc02aae015d600e45042aa8a79c6c3c75418618
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
  | 5 => 1
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x2de9d766
  | 6, 0 => 0xfee325e5f4c54830e1bfe3c066c2c4d160f6a6645baae8d343da4d091c990bba14650098
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x184100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x295a5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f00, 65, 73)] (by decide +kernel) (by decide +kernel) low_115

namespace S_125
def pairsG : List (Nat × Nat) := [(9, 73), (12, 76), (13, 77), (20, 84), (21, 85), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 96), (33, 97), (36, 100), (37, 101), (40, 104), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (64, 96), (65, 73), (65, 97), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (72, 73), (72, 76), (72, 104), (80, 84), (80, 112), (81, 85), (81, 89), (81, 113), (88, 89), (88, 92), (88, 120)]
def r1sG : List Nat := [9, 12, 13, 20, 21, 25, 28, 28, 29, 29, 32, 33, 36, 37, 40, 41, 44, 44, 45, 45, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 64, 65, 65, 68, 68, 68, 69, 69, 69, 72, 72, 72, 80, 80, 81, 81, 81, 88, 88, 88]
def r2sG : List Nat := [73, 76, 77, 84, 85, 89, 60, 92, 61, 93, 96, 97, 100, 101, 104, 105, 60, 108, 61, 109, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 96, 73, 97, 76, 84, 100, 77, 85, 101, 73, 76, 104, 84, 112, 85, 89, 113, 89, 92, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [75991615299668, 58400034086972, 75991749514316, 96946492361056, 97054740465996, 76060468994124, 58399832760380, 89185889050697, 62798198235196]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 6
  | 5 => 23
  | 6 => 86
  | 7 => 33
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe7f2c2f4b3dbd63b3d57c5a20a78e60d059423a1051805e9
  | 5, 0 => 0xe3da3bb6d87d00c2d31c209eb5f6dda9b2850fd5ac8bdd5fa0e45e5695c7a65290058c838cf3dcc881a67fc779acfdca74c83b5e5b67612d5726dab156fe5b404a739c6041a83dd223e89f5f230fedf81f53b658022abe250040809d
  | 6, 0 => 0xa917a3c6a418ba4da3b6c3a2a38004c09ff5a5989d952cbd9b8a75cc95fb9d5b959baac08c700fe1869180ad85f13fbb8562927681c1113880892a8a7df7bdbe7d9a8d127d6910797d33b5df742122b7731587a7731430b7715ed5e26fd08d8f6f74985a6f59a20266624956663b838f6478d9875b719aa55af7f77d5ae2ed6056afb06e530e53734faa9a7c4ebe5c544e2faf0f47b1187f45881f9e3beb15943b42634e3ab3b60935d51faa34ca3c1f345f24ad3178ef1d2c4490ab2c07dfb32bfbe48729605de0252af56625160730230fc9072253daa8208723a41877b7151835ab3a12cda163101876130a89ffb004fbbe0f04958a0f02f1bf8e00cc62f9
  | 6, 1 => 0xff39a440f67356c6f23c4207ed57d10de6ec9396e5b43da8e04a872ddad52ea2d7ca5fdacf57856ece449b52cc8fa5d9ca9b78eac63272fdc600064cbdc46414b5cae217b1657212b0f9ce72b0dc558fab643628aac8192c
  | 7, 0 => 0xf36265a2f0d71c25f0619e8fd61221bdce189fc0cdd223a0cccb0285bdf27411bcf88b7eab927ca7a916c3b2a3933c6a9edf3e569b78a86890b8d5e98b6345508b1f343282fe925773bf584e7330ab097225d74b68cbee9b66f7d17c62c57de85d899d495588ceb14962669d459f7b623d78b30f3012a4f72b929a8119fc30e913fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00c800c800cc00cc00c800c8000000000333333330000000033333333c0c00000c0c00000c0c00000c0c000001330133013301330133013301330133cccccccc00000000cccccccc0000000320032003200320032003200320032000c0ccccc0c0ccccc0c0ccccc0c0ccccf3333333333333330000000000000000
  | 0, 1 => 0x8888888888888888888888888888888b0303030303030303030303030303030cccc0000cccc0000cccc0000cccc00003030303030303030303030303030303c888c888c888c888c888c888c888c8880000000000000003333333333333333cc00cc00cc00cc00cc00cc00cc00cc033333333323232320000000000000000
  | 0, 2 => 0xc8c80000c8c80000c8c80000c8c80003232323232323232222222222222222200cc00cc00cc00cc00cc00cc00cc00cf23232323232323200000000000000000000cccc0000cccc0000cccc0000cccf3333333323232323333333332323232c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cb0303000303030003030000030300000
  | 0, 3 => 0xc8c88888c8c88888c8c88888c8c8888b3333333333300003333000033330000cccccc00cccccc00cccc0000cccc00022222222222222223333333333333333c0c0c0c000000000c0c0c0c0000000033333333303030303333333330303030cccc0000cccc0000cccc0000000000001010101010101010101010101010101
  | 0, 4 => 0xcccccccc0000000000000000000000022332233223322332233223322332233cccccccc00000000cc00cc00000000033333333333333333030303030303030c0c0c0c0c0c0c0c000000000000000033333333222222223333333322222222cccccccccccccccccc00cc00cc00cc033003300330033000000000000000000
  | 0, 5 => 0xcccc0000c0c00000cccc0000c0c000033333333222222222222222222222222cccc0c0ccccc0c0ccccc0c0ccccc0c0f3003300330033003300000033000000ccccc0c0ccccc0c0ccccc0c0ccccc0c33303330333033303330333033303330c000c000c000c000c000c000c000c0033333333333333333333333300000000
  | 0, 6 => 0xc0c0c0c0c0c0c0c0c0c0c0c0000000030303030303030303000300030003000cccccccc00000000c0c0c0c0000000033333333222222220000000000000000cccccccc00000000cccc0000000000030303000303030003030300030303000cccccccccccc0000cccccccccccc00033330000000000003333000000000000
  | 0, 7 => 0xccc00000ccc00000ccc00000ccc000032323232222222223232323222222222c0c0c0c0c0c0c0c0c0c00000c0c0000333300003333000030300000303000000000c0c00000c0c00000c0c00000c0c00000000111111110000000011111111cccccccccc00cc00cccccccccc00cc033003300000000003300330000000000
  | 0, 8 => 0xcccc0000cccc000000000000000000033332222222222223333222222222222cccccc00cccccc00cccccc00cccccc033000000330000003300000033000000cccc0000cccc0000cc000000cc0000033333333330033003300330033003300cc00cc0088008800cc00cc00880088033003300330033003300330000000000
  | 0, 9 => 0xcc88cc8888888888cc88cc888888888b3003300330033003000300030003000ccccccccc0c0c0c0c0c0c0c0c0c0c0c33333333333333333333000033330000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x140c105406242884061c2804041430040614200406080804
  | 5, 0, 0 => 0x64429500a0c4850051418d04140283043898051a0870600a0c68e080149031214028a063410e5064410500a0c10e0a0141890414028312407805063448e10a0c682180141891614028006082804
  | 5, 0, 1 => 0xc485300144910a18028312440805140c4910aa0cb821c01418d0e3802831214b005
  | 6, 0, 0 => 0x6347262a0186894a387806140c6892239818d12907a36440c6891801818d42387a060624f8e0a01818922382806067848e1e01819d12387806063448e2c018e031a247006063488e2a018d0d126c7806340c4851e01819912387806
  | 6, 0, 1 => 0x6bc48e1e01818d1238c006062488e260181890a3c6006440c48e0a01868922383006063449f1c01818d12397006063478c2a0191031a38a80606b448e1e01818d5838780606ac4851e01818d54a47806062428f008d940d12387a76
  | 6, 0, 2 => 0x6344b71e01910d1238300606344b61e0186891cd47806140c68e1e55818d12380346063448b1c0186b312387806000c6821c01418d12c87806063828f2a0198b012387806063448e4c0185031a2478c606344910a018522063448e6
  | 6, 0, 3 => 0x123828f0c0181bf12387806062470f0201818d12f8700606344bd1e01818e1e549806062473c1e0181891c3dd8061a387950c01818d1239d006140c48e0a3d81891e309806440c48e26019c8d7038780606248971c0186891e303006
  | 6, 0, 4 => 0x12387930c01818d13247806072048e1f1d81c61a247006000c4910a0141c588387806240c6891c01818d22087006062618e1e01850312387936143448e1e19818d8438780606344c11c01818d12087006063600e1e0181890aa47806
  | 6, 0, 5 => 0x63448e0051818d96247006382818d1239818d12446006063474a1e0181ad123c6006
  | 7, 0, 0 => 0x620c6891c3c0380063448f18018022063448e00c6818d12387807063448e1e013b831aa848e1e01c18d123879300e0c6891c6c7807500c6891c3c03831a2470f011dc18d123878040e0018d1244700606344b81c3c03831a247051e01c18d123948f00ee418d12387807
  | 7, 0, 1 => 0x6358091c3c0383903448e1e01c003123879300c006891c3c300607146891c3c03831a2470f2a01c18d123878c00e2818d12387807002818d12387b031a2520e1e01c1ab1a2470f00e001891c147806063448e1e011b831a2620e1e01c0031a3879500c0c6891c3c3007
  | 7, 0, 2 => 0xc6a112387807
  | 8, 0, 0 => 0x18d12387806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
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
  | 0, 0 => 0xf03f0f9fffffc00003ff000000f000f63ffffcff07c1800000fffff0000000300f83e7ffffff0fff09fffffc0000000
  | 0, 1 => 0x1c1c6ccb2acd4007e03cf33deff000ffc00fe3ff81fc30cc211c1c6ccbeafdc00003fffffffe0e00f03f0f9c707f80000000
  | 0, 2 => 0x1c000cf800fe0707fb32cab351f1ff0fc0f060707f8000000000fff003ff01c707fbfffffff1c1fecfbeeffc000003c003d8
  | 0, 3 => 0x1c1c6cfb2aff7fc003ff003f8ffe00ffc00fe07071bfffffff000000f3cc000007e3fffffdeff000ffc000038f804c104400
  | 0, 4 => 0x7c7ff3fcbf3d00000f03f0003ffffc3cf33de001f8000000007071bfffff35ffffff03f0f9f838000000000
  | 0, 5 => 0xffc00f607071b32cab35ffe07ffc33fe783803c0003e0ff1f8fffccffb83fe3fcff3ff00000003c0f1bfffffffffc00
  | 0, 6 => 0x1f80f3cc000007e000f03c6000000f3cc00070718000000000000ffc00000000003cf03deff000ffffffe000003ff00000
  | 0, 7 => 0xe0000ff000fe07071b3efbb35001f80f000f63fc0003c003d8001f8003cc01b8f8e400000cae0e00ffffff9c00003c0fc000
  | 0, 8 => 0xff000000000007071bffcab35ffe00ffff0fff80003c0003e0ff000f0000f8383803c0fc3e700000f03f0c9783803c0fc000
  | 0, 9 => 0x1c1c6fcbfacd78380000f03c6001f80f3ccf7bfffffff003f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe8e4af53f0f9db5b6800002bf450905f140f625e6d4ab07c1892925fffff501a192b54f83e7baf6fa0ebf09fffffeabafebf
  | 0, 1 => 0x3c3c6ccb2acd5157e17cf33deff090ffd40fe2ea81e830cc217c7ceddbeafdc000015450140e8e4af53f0f9fffffeabafebf
  | 0, 2 => 0x7d090df940fe1f5ffb3aebbbf171b50ac0f061f5ffa2aababf00f6f002bf01fffffffffffff7d7fedfbeeffd153617cf03de
  | 0, 3 => 0x7d3d6dfb6aff7fe6d7ffffff8ffedaffff0ffcf0f1b76dab75001205f3cc5035f7f7fffffdeff090ffd40fe20a0048104400
  | 0, 4 => 0x92925aaebf000fcfdf3bcbf3d92925fffff503ffffffffffff455f80a28ca7afaf9ffffff75fffffffffffffa392a80ac2a7
  | 0, 5 => 0xd7090ffd40f62faf9fbbeff35ffa97ffd73fe7a392bd4fc3e7ff5f8fffccffbb7febfcff3ff40448553c0f1bffffffffffff
  | 0, 6 => 0x455f85f3ccf79157e17cf33de92925fffff502faf9eabafe3592925fffff501153617cf03deff9b5ffffffe248003ff50140
  | 0, 7 => 0xed090ff140fe0f0f9b7efbb75455f85f3ccf7bfc243ff503f8005680028c01905060000008afaf6fffffff9e02003d4fc140
  | 0, 8 => 0xff090aac00ae2f8f1bffdab75ffedaffff0fffa0003d4503e0ff090ffd40fe3ebdbffffffe7a8a42f53f0d97a392bd4fc3e7
  | 0, 9 => 0xbcbc6fdbfadd7a392bd4fc3e7d7dfdffffff7bffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 76 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 76 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 76 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 76 then wireAt i else 0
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
  | 4 => 1
  | 5 => 3
  | 6 => 33
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x40809d
  | 5, 0 => 0xce449b526f74985a589c97a5
  | 6, 0 => 0xfa0dd59ee269e89cc7d0af62c54e5d6bc3e03a50c3c59946bff9652cbf61ce7abd54db6eb598b56bab69fd369aceb855954d41448e1b7a047a9f80fe746d3b226f40ec786e867880668cf68362fb93fc4feaa6fa44bcb20b4406d36a3cc3300e3c5dacc6375395193225475623d79c132034d4b71a3d0cf512a98a230d89cea40c33af11
  | 7, 0 => 0xfe062aa8f2c48082d19c27b9c3e03a50b31c75fe9041d7e28bf79fb687b8ef6b7f48a6dc5c54911350560ced3979f2f7328aca9e1a9e14f30fb02c82
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa100000384000006100000484000000000000084000080100001004020040200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x210
  | 6, 0 => 0x31844447425426438734857724645423
  | 6, 1 => 0x6
  | 7, 0 => 0x444444444444444
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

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
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 23 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 23 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 86 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 86 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 33 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 33 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(12, 76), (14, 78), (18, 50), (20, 84), (22, 54), (22, 86), (26, 58), (28, 60), (28, 92), (30, 62), (30, 94), (32, 96), (34, 50), (34, 98), (36, 100), (38, 54), (38, 102), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 50), (48, 112), (52, 54), (52, 60), (52, 116), (56, 58), (56, 60), (56, 120), (64, 96), (66, 98), (68, 76), (68, 84), (68, 100), (70, 78), (70, 86), (70, 102), (72, 76), (72, 104), (74, 78), (74, 106), (80, 84), (80, 112), (82, 86), (82, 114), (88, 92), (88, 120), (90, 94), (90, 122)]
def r1sG : List Nat := [12, 14, 18, 20, 22, 22, 26, 28, 28, 30, 30, 32, 34, 34, 36, 38, 38, 40, 42, 42, 44, 44, 46, 46, 48, 48, 52, 52, 52, 56, 56, 56, 64, 66, 68, 68, 68, 70, 70, 70, 72, 72, 74, 74, 80, 80, 82, 82, 88, 88, 90, 90]
def r2sG : List Nat := [76, 78, 50, 84, 54, 86, 58, 60, 92, 62, 94, 96, 50, 98, 100, 54, 102, 104, 58, 106, 60, 108, 62, 110, 50, 112, 54, 60, 116, 58, 60, 120, 96, 98, 76, 84, 100, 78, 86, 102, 76, 104, 78, 106, 84, 112, 86, 114, 92, 120, 94, 122]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [57304633073724, 77095439708756, 57562095181908, 46566542298208, 77164258811980, 99154794930226, 77095539332172, 61703015129148, 96946510246496]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 3
  | 6 => 55
  | 7 => 27
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x418667b90ea37545099cbb2c
  | 6, 0 => 0xfdfd1678f8bc6304f77c9c79f76ec4ddf61df846eb478e99e93d2e8ae399ed5fd53f521ecfe75956cf097fc5c7524398c5920f95be2ee76db6213bcdaffe837babe7c392aaa68ab3a44baa91a419e321a408a5609e39823793a27af190c14e078d5c9d228329b9df796520e37829dace7541fa406806fd8b63a15aab5eb6f9ee5e9aa0925de930955a484c8b589137cd5204903b412bec662f2285752e716b0e2cc3c1982a39445f29ca8cad28952cea2743674324ddc689233de51b21eb6e7b20b6c2f51e7f40b41b5ec6e9195438b60bd32a63089e33210114de3f
  | 7, 0 => 0xffa47019fb022fcef5aa3706ef1d8f74dd5a9d66ce630649caad8994c9dcc0d1c4b9451aafb03a389f0900429eb586be9ea5623e9629d1cc91edaff88a8e20287d93125077c76deb7435522363fab46e635d6ed14900c2cb45cf79b54121a499407e183834e3af2317d70c30
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a000a0a0a000a000a000a000a00155540001555400015554000155540002aaaaaaaa8282828000000000000000055555555000000005555555500000000aaaa0000a0a00000aaaa0000a0a0000140014001400140014001400140014002222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0xaaaa0000aaaa0000aaaa0000aaaa01400140014001400140014001400142aaa80002aaa80002aaa80000000000055550000555500004444000044440000aaaaaaaaaaaaaaaaaaaaaaaa0000000154015401540154015401540154015402828282828282828282828282828282855555555000000000000000000000000
  | 0, 2 => 0xa0a0a0a0a0a0a0a0000000000000000001540154015401540154015401540156aaaaaaa800000002aaa80000000000000000000000000005555555555555555aaaaaaaaaaaaaaaaaaaa0000aaaa0001555400015554000000000000000000022222aaaa2222aaaa2222aaaa2222aaad5555555555555554444444444444444
  | 0, 3 => 0xa0a0a0a0a0a0a0a0a0a0a0a00000000155555554000000011111111000000002a2a2a2a2a2a2a2a222222222222222255555555505050505555555550505050aaaaaa00aaaaaa00aa00aa00aa00aa001414141414141414141414141414141622222222aaaaaaaa22222222aaaaaaa80000000555555550000000055555555
  | 0, 4 => 0xa0a0a000a0a0a000a0a0a000a0a0a00154155415541554155415541554155416aaaaaaaaaaa80002aaa80002aaa800055555555505050505050505050505050a0a0a0a0a0a0a0a0a0a00000a0a0000141414140000000014141414000000002aaaa8282aaaa8282aaaa8282aaaa82850500000505000005050000050500000
  | 0, 5 => 0xaaaaaaaa88888888888888888888888955551111555511111111111111111112aaaaaaaaa802a802a802a802a802a8050505050505050505000500050005000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a000000000000000004444444444444446aaaaaaaaaaa80002aaaaaaaaaaa800055550000000000005555000000000000
  | 0, 6 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa0155555555540154015555555554015402aa82aa82aa82aa82aa82aa82aa82aa855555500555555005555550055555500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4187040510608115440c20405
  | 6, 0, 0 => 0x419b241018018a05a6006006289658018050418908160041820405d80106250580600654a241018050428904f60041890900180113289052600418a251018010a2503c0600418904e018010d289040600418a24c01802c62890486
  | 6, 0, 1 => 0x418a90101801062a3040601c18a8810180106802040600484a801018050418a250600418a7c10180106289045600418a25e0180103289040600624159801801062897406006242058018028904f600601c10608101805041890566
  | 6, 0, 2 => 0x418ab0101801090563c0600424204f01801062ab057600418a2590180106289a806106a0a25001c0a6828904060041816960180506289058600418205a01801062a7040600428168f018018a25060060041a605a01801252890406
  | 6, 0, 3 => 0x50418a05a600428944f0180106289bc0600418a26e018010629068060041ad24101801069890406
  | 7, 0, 0 => 0x10628904049f2106289040770418a24101c41a8289040710628988101c418a241017700628905801841b1289040711318a24101c4c0628904070141062890584846289040700418a250018418a2413c072c418a24101c418aac90407
  | 7, 0, 1 => 0x418a24168070041890560180106242040600428904f01a9106289040710628980101c418a241600700418a05a0194106289040710628904021c41b32890407
  | 8, 0, 0 => 0x1062890406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 46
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
  | 0, 0 => 0xf00783ff000ff0007fc000fc0000000000000fffff80000000ff0007b80000000f00783ccce200cdb676fffff00000000
  | 0, 1 => 0xfff00fff803000fc1c01c038ff000ff000000ff00000000674ffffffffff800f0f00e0fe07c3000fc1cf1c7bb0000000000000
  | 0, 2 => 0xfc000000000f0ff1f01f83c00000ff00000000000fffffffffffffff0007fcff00000000000ccfff00fffe77fffff00cdb676
  | 0, 3 => 0xfc1cf1c0000000000cdb000cccfe00cdb676000fcffffffbbfff00e0fe07c3fff03e30e3844fffff00cdb7fffffff000007ff
  | 0, 4 => 0x1cf007bbfff03e3fe3fc7ff000ff0007fc000fc1cf1c7bb000fc1c0007b8000001cf1c000ff0fcfff1c7ff000001c0007b8
  | 0, 5 => 0xccce200cdb676ffce200cdb676f0f00e0fe07c3000fc00f00783fffff1cf1c7bb00000ff324989ff000fffffffc00000ff000000
  | 0, 6 => 0xfffffe0fe07c3f0f00ffffffc3f0ffcfcffc7fbfff00fffe07ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5556c58f007abff048ff5497fcfffff92ab6d2baaa93fffffad4ff048ff5497fc5052448f00783ccce225cdb676fffff92ab6d2b
  | 0, 1 => 0xfb700ab6803050d81401c038ff048ff5497fcff048b744977cffffffffffffff0f24e8fe07c3555fc5cf1c7bbaaa9392ab6800
  | 0, 2 => 0x555fc10a1452b0f0db1701f83caaa93fffffad4000006d5492d4fffffffffffffff04892000528ccff725effe77fffffb7efff7f
  | 0, 3 => 0x555fc5cf1c7bbaaa93b7effa54dddfe35edf77fffffffffffffffff6cfafe07ebaaa03a30e3844dddee25cdb77f5556c0000052b
  | 0, 4 => 0x5556c5cf087bbfaf27ebfe3fc7ffadbfffffffcfffffdefbefbb555fc5cf1c7bb000905cf1c290ff5fcfff5d7ff550485c5087b8
  | 0, 5 => 0xeeef3b7effe76ffceab7cdb77efafb7faff6fc3555fc58f147abfffffdefbefbb0000048100080ffadbfffffffcaa000ff5492d4
  | 0, 6 => 0xffffffaff6febfafb7ffffffd7f5ffcfcffc7fbfff6cfffe97ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 52 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 52 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 52 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 52 then wireAt i else 0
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
  | 5 => 1
  | 6 => 41
  | 7 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x4458ab64
  | 6, 0 => 0xfa80ba8ff14685fae630d416d5a02b4fd3864eabb9965a73b43e61abae5a0ed7adb1ba19ac59e2bf995690ca941b81308870eb7687a1985282499f8a7bbcf7f878a8109f721a0e6b67d0031b672c3e166554d61060b214fe567c295551f8bd7947d0e34d449e8a5c427ffe9d365b989033afad74321fc6b129bc494728dd5a3c1f376cbd1c041e2e1756431314e06d2413cdc37211fe4a4b0b71a2b90794ed700466d66f
  | 7, 0 => 0xd37497c9ce5d6c26be7047f6a95904f9a6db6515a17fd5a88ed503766b3ea21160b05f565f44859744996c483b20f4e1313480692faee1db2ebb9d352cdfff6127880699183a16db14e06d24112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2004000002100000000040006100000000000040100000284000012100000384020040200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x79186435725278777515755756554321
  | 6, 1 => 0x778256473
  | 7, 0 => 0x55577557555555577555
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 55 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 55 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 27 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 27 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(9, 73), (11, 75), (12, 76), (13, 77), (14, 78), (15, 79), (18, 50), (19, 51), (19, 83), (20, 84), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (25, 89), (26, 58), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 50), (48, 112), (49, 51), (49, 113), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 96), (65, 73), (65, 97), (66, 98), (67, 75), (67, 83), (67, 99), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 73), (72, 76), (72, 104), (74, 75), (74, 78), (74, 106), (80, 84), (80, 112), (81, 83), (81, 85), (81, 89), (81, 113), (82, 83), (82, 86), (82, 114), (88, 89), (88, 92), (88, 120), (90, 91), (90, 94), (90, 122)]
def r1sG : List Nat := [9, 11, 12, 13, 14, 15, 18, 19, 19, 20, 21, 22, 22, 23, 23, 25, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 34, 35, 35, 36, 37, 38, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 52, 52, 52, 53, 53, 53, 56, 56, 56, 57, 57, 57, 64, 65, 65, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72, 74, 74, 74, 80, 80, 81, 81, 81, 81, 82, 82, 82, 88, 88, 88, 90, 90, 90]
def r2sG : List Nat := [73, 75, 76, 77, 78, 79, 50, 51, 83, 84, 85, 54, 86, 55, 87, 89, 58, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 97, 50, 98, 51, 99, 100, 101, 54, 102, 55, 103, 104, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 50, 112, 51, 113, 54, 60, 116, 55, 61, 117, 58, 60, 120, 59, 61, 121, 96, 73, 97, 98, 75, 83, 99, 76, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 73, 76, 104, 75, 78, 106, 84, 112, 83, 85, 89, 113, 83, 86, 114, 89, 92, 120, 91, 94, 122]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [62901160528188, 51811387138610, 89194480546387, 99158870220876, 78199345930315, 99141187875424, 58477176441148, 62806821712444, 99154811642162, 77095556175180, 58408624681010, 99154138450272, 99262353656140, 73852486308960, 78293750669396, 78164902168916, 51811387138354]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 33
  | 7 => 423
  | 8 => 321
  | 9 => 27
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfbbd806af5d78a13f42767d3ea1b5f7de131d703df4548b4d12d4ba0cc992fd2c34a0c9cb9ff4ad29e541093975c59ae8cf978fa8cdb9e19896a1809890e09fe82eb176c790245a6789ab80a7009635a594311d458c1b4b256ec540f4a219f0045dfce383701c37133dcda252f86394c272e7a4121735bec206e01051de4185f01c6b552
  | 7, 0 => 0x2409cb5223daaaca231151c222cbbd57229214d4221de1df20917237200418631ffdbfd21f83d1e61e15127d1df8bd821c71e4881bf5e1041bd8fca61a42a17d1a3cd7d119a027c118b82046185335d21815c0da175f864b1749637516aed34e15e1007b15c96317157da31b14e9bf2213cca60e133f340b10f0ded710d0e74110c2f505107ee14510042c160fc21ad20e9ae28d0e6fa2b50e3a65150e262e370e150fb00d1c85c60cf472090c774c3c0b37ca880ac3c2f009a42ae60935c21c07f0224907b3f6a507392e7e06e6a5af06d5343206a58873067fba6505566afd052e909a036ac1880217f6ea01db18260184448501701e9d00bd337000a61875
  | 7, 1 => 0x4d6c88044d32f97f4c83a5fa4c37c6724b4d97c54afb74aa49dd75b7498c6bec48471d16483633aa48171bd14800f8fb472c79c246eb99b44575c7ca45553f88442856a0436df6ca434e2aa4428bfec14283469f426d23c9426384a34234e402421a610e41ee1c4e41551bd7412de94d40e2dda1406732c93ec585cf3df1af803c09677a3af7f12a36c2c61035ad2d64352a8716347ab70e3375498133386e2b3315346132bdc41632988ce5328181fc327dfa052fa0901b2f6a5a242f54374e2f3496002e62bb862cc663a72caa9bf32c6000622b895bc02b6ded562adb17f529e34875299da084290b1ed12904cf2528557edd265d7657251ff9a0246cacb8
  | 7, 2 => 0x720bcf6a71f0a60171bb6861717a4b487170b811713c407e70607915705a60a2703d20ac6ed9ebf36e93a4626e6c0d696dd47e7a6dd475796cf2899a6c2baf5e6b7f01cc6b34f9f16af45aa56acca3e3681960256747949566e9484065f834e66566451d64271bc1637cb3906275014361e7721760c2b5c85fce97245f57bf115b2f385c5b128f205a9addfb5a18f8a05a0cd13059b96e77593190ac5843081a57b3b76857973c49572a366256522feb55e5f96d54adaf9553d021ab53b74a9a5392541d536a91e2533f520a530a146a52f73cc451faa84251bb169f5149e0dc510e3f3a502950cc4e53b6504e04f6154dcd86d54daf738d4d974eeb4d7ce0cc
  | 7, 3 => 0x96ec295d96c84868937bc7e492cbdb9a91d10b0191bbdcff917a4b4e914fc50090faa9729063591e902b9f3f8ef38f198ebddac68e8f31768e8552348e51afca8dc931fe8d3c171e8c85d2718c24ff4b8c0fcc978be6761c8a36db318a3541e588f805f5883da61f883a1e28880cee86880948ff87ef607b875cc5a7875bae168645f255861c2e0f848f9194847892e4833ce7a0828287ca8266625e82649a20821844637f570ff07ebd748f7eb5b3787e0913087d2177ed7d0d2faf7c09507f7b643d287ac9fa527a82de5e798c0a6d796f7775790245a6786ac26e770b5dba762c3d8574d11cd373dba243739859d47318b350728b6a4472562a0c721be5d9
  | 7, 4 => 0xc2a30e25c1dcdf04c17e92afc0f11e14c0c99b53bf40bc43bcf52ed7bcb49530bc7cbc86bc21c0afbbc40b66bbc3745abb34bab4baa380d7b94cd0e8b875425cb77241e9b6d3c395b6c19e31b5e996d6b5a3a737b5371cfab530286ab4b41887b4098ec8b32dd002b13fee63b1144080b0eb5c7faf9c5338af750a15aeb1f0d4ae86b496adad14daace65a85ac82173dac65e7a8ac5bd2c7aba21d90aa9420a4a9f31830a9e134e3a92d13a9a7a959eca70604ffa6eefa16a6b7216ca56f79faa4dddfcfa49337c9a3f43a8ba2feb719a1d567b1a1bba7cc9f7181e09e5a14da9e2701e89e0b91d79e0341399d12b76f9a552cae9886f9ef984822e497cf3cec
  | 7, 5 => 0xe5f107d1e5d3c32de5abbc3ae4205b86e329c42fe1e899f6e13de105e0e9f8b1e08e32fbe062fcdbe02fe6a6dfc005fcdf58acbddf358e02de50faa1de025de7dde397fcdd455094dd17d239dbbbd8b2db357291db2e107dd9c529f5d969bdaed72631afd5fe0f03d43ee6d4d3e17c61d3c5372bd39f0defd39c51fed3462c4fd295f810d275bea4d240b5b8d0f9b3c2d045cd86cf765337cf64d7cccf007eb0cefcf6b9ce4da72fce2f878cce26e691cdbd0c68cd2dcdf1ccb0237dcc9c318dcbaf31f0cb5fd5d2cb37e1d1caf61bb6c9911ba5c96a27d9c945605bc90df1b9c8c84686c7acca24c7778c84c5d810bac5687563c53154c8c4d47b91c47e3942
  | 7, 6 => 0xff3a73d5ff0e5f39fd9c6aa0fc792c06fc67ec09fc5978d2fbc92630fbc6e395fb914d86fb5e3d05fa6d2ca9fa06cc4ff9f3480af925e562f8e60afef8d54773f874c9fbf7fd7f57f7ae3510f44badfaf3a93316f264f621f2536c16f2366f09f0934123efd50b66ee573222edc8dd90edb1d2a7eca9b022ec1a5c24eb477ce2eae07d5beab89a10ea5ac554e8f75c4ae7d97a98e7ce666ee668c321
  | 8, 0 => 0x38b598033878e26b379bce513758d8c136703f89360b263135fd664934f2412834a6bbf3348ca9593380ffa732c6f131326090e23158e5f730f8a7682eeb9d9e2de250752d137bb42c54b4db2b61d0852a68cb132a23fcd82a134ad9299e18fb265163082603f20d25cf8ed224582c8422643afd20d53b2f20d44a151fdcceb81f1de2f31b5611741a80a4a91a69146e19cec221191da05117beeb92179e92531783eafc168f19c1166078f415ecdf7b14e4c638144d75e4143b447a13e03d4013d5d67113b0aa6913525e1410cf47f7100ddd370e5087eb0c3965cf0b060931090539cd0703f3cf0455b239040b5797039fa6b501701e9d0163536b01203cb5
  | 8, 1 => 0x698745fb679d2e7c66a00faf6633c4bb65a3f96a65a07173648b31c76256236e6252acaa619d587e61437d3a5ffebdc45fe8db155ed814615e46c38d5e10b92b5d220a4f5cd9d4965b77f64b5b104e755b03cc9f5aec5f875ad63cb15abc8ed0595bcad858afec9556bc14ea53580fea5320374052f4ce404fd860234fd261444ef8d9b44d7b386b4d6518eb4d2c78994c976bcf4bda97b44b8cf7014b7de22049d14abc48c49ed048812873485d335648262bfc4747e7a8454ab35b451c491b451304ac431145a441bedf3841579f7d4129e34b40bb73743fb6052e3fa2db913f3c68383ea9d6383e70b6583c72e43a3c47a3c839a231d3394fb8b438fa1ff6
  | 8, 2 => 0x9d5b548d9c8471599c702a6a9ac5a49b9a24df759a1ae87b999d40fd99563c299953801d9749932f973ed5bb971b78fa93ef512a90f3b9b09016997d8fd5b8278fb8059a8e9eb3de8e51afca8cf5db518ca08ee28c2c63ac8bd5dd3d8a4cadd08a31c075890870db873abcfc873a781287229b29846c584a84554d618379858d8335bccb815e91d77f4e6f717e29734e7dbe67387caee35a7b71e4607b6994847b4f81ea796de2c778684b4e781bbe8877d546257761408c7656ba3b75ae762f7432ac4a73d6544573c806ee71d18b37712eded371246430702538916dc9ac696d7021b16c7230226be59fe46bc50eb06ba5f3e66ba28d866b6945db69f7689d
  | 8, 3 => 0xc9a9074bc95ae30ec93813c2c8056c20c78ef939c74fc98cc749d4ecc4c3a943c34e16adc25b793ec24a4dcbc2054b3fc1c7c6d9c1162fb5c01f313fbfa849dfbe9151c1bcfc50b1bcfa3e40bceb6dddbcb47917bca76cc7ba7e2584b8a6039ab816bc4ab7f3667ab7687b7fb7304f88b6e81122b3a73663b3294770b2eae545b2de2e72b270e6dfb1c7f7b8b1b9b89cb1835a13b12b8a76b0ba412eafdf0f0dae97cbcaaba938e9aba72f48aa8f5ebaaa2928b5a9167427a7451c10a6ccf1cda6132c8fa53e5d47a5131d6fa4dddfcfa44f8f04a2dc573ea2856c09a22ad984a1227608a0580e3aa01ea3699fdffdca9e80c2f39e57715f9d7dd3be9d74f308
  | 8, 4 => 0xfc53be82fbb7c077fba678c4faea3f8cf88aecd1f8213c27f7e6fda7f7705476f5fca222f5d284e5f589f083f43ab31cf2d80fa1f2301733efd70c9eef56e089eee682d4ee573222ee4e9137ee43f5cfeb96dffcea5ac554e7a23e5ee6c9add1e6b6c017e60659a2e591dc4ae548998ee5439b84e4fa4eb6e4ee52bee3db6be9dfdbee33df7e4a35df333469deea97d0ded08536db9cc1d4dacbd15ada67937eda117184d92f797bd909a4cbd8bf007fd7575791d64c5e49d4f48d21d4289873d33a43c5d303e22ad2ef3c3dd2e7ae7fd170931fd157a9bfd134612bd0a58c92cf7e006acf2a06eacdfdc547cd1d64afcb56f0a8caa8a944ca30b375ca247a61
  | 8, 5 => 0xfe1aa226
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6d54d50f2cd3d5fe9c2f82f95b777c4cfac905a35aa83b7faa4f402a5904481bd867a87587be7163e6992b6f74d8b8bdc475dbbe836c21e2330be63352a92cbe4227957f719d93785120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa00fa00fa00fa00fa00fa00fa00fa00ffffffffffffffff0000000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffafafafa0000000000000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffffffaaaaaaaa0000000000000000ffffffff00000000ffffffff00000000ffff0000fafa0000ffff0000fafa0000
  | 0, 2 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0fafafafafafafafa0000000000000000ffffffff00000000ffff000000000000ffffff00ffffff000000000000000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f00000000ffffffff00000000ffffffffffff0000ffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
  | 0, 3 => 0x5050505ffffffffffffffffff00ff00ff00ff00ff000000ff000000ffff0000ffff00000000000000000000fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a00000ffffffff00000000ffffffff000000000000ffffffffffffffff00000000
  | 0, 4 => 0xffffffff0000000000000000fffffffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f00ff00ff00ff00ff00ff00ff00ff00fff0f0f0f0f0f0f0f0f0f0f0f000000000fffffffffafafafaffffffff00000000f0f00000f0f00000f0f00000f0f00000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff
  | 0, 5 => 0xffffffffffffffffffffffff000000000000000000000000ffffffffffffffff050505050505050505050505050505050000ffff0000ffffffff0000ffff0000fffffffffafafafaf0f0f0f0f0f0f0f0ff00ff00fa00fa00ff00ff00fa00fa00ffffffffaaaaaaaaf0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f00000000000000000
  | 0, 6 => 0xccccffffccccffffccccffffccccfffffafafafaaaaaaaaa0000000000000000fffffffffafafafafffffffffafafafafafafafa00000000fafafafa00000000ffffffffffffffffffff0000ffff0000ff00ff00ff00ff00f000f000f000f000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffff00ff00ff00ff00ff00ff00
  | 0, 7 => 0x555555550000000055555555fafafafafafafafafafafafafafafafafffffafaaaaaaaaafffffafaaaaaaaaafffffffffafafafafafafafafafafafaffffffff00000000ffffffff0000fffffffffafafffffafafffffafafffffafafafa0000fafa0000fafa0000fafa0000fafaaaaafafaaaaafafaaaaafafaaaaa
  | 0, 8 => 0xff0fff0fff00ff00ff0fff0fff00ff00ffff0000cccc0000cccc0000cccc0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaf0f0f000f0f0f000f0f0f000f0f0f0000000000055555555fffffffffffffffffafafafafafafafafafafafa00000000f0f0fffff0f0fffff0f0fffff0f0ffffccccccccccccccccccccccccffffffff
  | 0, 9 => 0xfafafafaaaaaaaaafafafafaaaaaaaaa0f0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0f000f000f000f000fafaaaaafafaaaaa0000000000000000f0f0f0f0f0f0f0f0f0f00000f0f00000ffffffffffff0000ffff0000ffff0000fffffffffffffffff0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000
  | 0, 10 => 0xffffffff00000000ffffff0000000000ffffffffffff0000ffffffffffff000000000000ffffffffffffffffffffffff0505050505050505ffffffffffffffffffffffffaaaaaaaaffaaffaaaaaaaaaa05050505050505050000000000000000ffffffffffff00000000000000000000ffffffffffffffffffff000000000000
  | 0, 11 => 0xccccccccddddddddccccccccddddddddf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaa0000f0f00000f0f00000f0f00000f0f0ffffaaaaaaaaaaaa000000000000000003030303030303033333333333333333
  | 0, 12 => 0xfffffffffafafafaaaaaaaaaaaaaaaaaff05ff05ff05ff05ff05ff05ff05ff05fcfcfcfcfcfcfcfcccccccccccccccccf000f000ff00ff00f000f000ff00ff00fafafafafafafafaffffffffffffffff050505055555555505050505555555550f0f0f0f0f0f0f0f0f0f00000f0f0000ffffffffcccccccccccccccccccccccc
  | 0, 13 => 0xaaaaaaaaaaaaaaaaaaffaaffaaffaaff000000000f0f0f0f0f0f0f0f0f0f0f0fff000000ff00ff00ff000000ff00ff00fafafafafafafafafafa0000fafa000000000000ffffffff00000000ffff0000ccccccccccccccccccccffffccccffff0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a00000000ffffffff0000ffffffffffff
  | 0, 14 => 0x555555555555555555555555000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000cccccfcfcccccfcfcccccfcfcccccfcfffffffaaaaaaaaaaffffffaaaaaaaaaaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000
  | 0, 15 => 0xffff0000ffff0000ffff0000ccccffffccccccccccccffffccccccccfcfc0000fcfc0000cccc0000cccc0000ffff0000ffff0000ffff0000f0f000000000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaaccccffffccccffffcccccccccccccccc
  | 1, 0 => 0xfafafafafafafafafa00fa00fa00fa00aaaaaaaaaaaaaaaaffffaaaaffffaaaafafafafafafafafaaaaaaaaaaaaaaaaaccccfcfcccccfcfcccccfcfcccccfcfcfffff0f0fffff0f0fffff0f0fffff0f0ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffff00aaaaaa00ffffff00aaaaaa00ffff000000000000ffff000000000000
  | 1, 1 => 0xffffffff0f0f00000f0f00000f0f00000f0f0000ffff0000ffff0000ffff0000ff000000ffff0000ffff0000ffff0000aaaa0000afafafafaaaaaaaaafafafafaaaaaaaaf000f000f0f0f0f0f000f000f0f0f0f0ffffffff0000ffff0000ffff0000ffffffffffffaaaaaaaaffffaaaaaaaaaaaa
  | 1, 2 => 0xfffffffffafaaaaafffffffffafaaaaa00000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 1, 3 => 0xffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffaaaafafaaaaaffffaaaafafaaaaaffffffffffffffffff00ff00ff00ff00ffffffffff00ff000000000000000000ccccccccfcfcfcfcccccccccfcfcfcfcffffffffaaaaaaaaff00ff00aa00aa0000000000fafafafa00000000fafafafa
  | 1, 4 => 0xffffffffff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000aaaaaaaaaaaaaaaafafafafafafafafaff00ffffff00ff00ff00ffffff00ff00f0f00000f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f0fff0fff0fff0ffffffffff00000000f0f0f0f000000000f0f0f0fff0f0f0fff0f0f0fff0f0f0ff
  | 1, 5 => 0xf0f0fffff0f0f0f0f0f0fffff0f0f0f000000000555555550000000000000000aaaafafaaaaafafaaaaafafaaaaafafaffffffff00000000fffff0f0000000000000ffff0000ffff0000ffffffffffffffff0000ffff0000ffff0000ffffffff05050505050505055555555555555555000000000f0f0f0f000000000f0f0f0f
  | 1, 6 => 0xff00ff00ff00ff00ff00ffffff00ffffffffffffffccffcccccccccccccccccc00fa00fa00fa00fa00fa00fa00fa00faaaaaaaaafafafafaaaaaaaaafafafafaffffffffffffffffffffffffaaaaaaaaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaa
  | 1, 7 => 0xff00ff00ff00ff00ff0fff0fff0fff0fffffffffaaaaaaaaffff0000aaaa0000fafafa00fafafa00fafafa00fafafa00ffffffff05050505ffffffff0505050505055555050555550505555505055555ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa00005555555555550000555555555555ff00ff00ff00ff00ff00ff00ffffffff
  | 1, 8 => 0xffffffffffffff0000000000000000000000ffff0000ffffffffffffffffffffffffffffffffff00ffff0000ffff00000000000005050505000000000505050500ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffffff00ffffff00ffffff00ffffff00f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 1, 9 => 0xf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0fffffffffafafafaffffffffaaaaaaaaffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f500000000000000000f0f0f0f0f0f0f0f
  | 1, 10 => 0xffff0000aaaa0000ffff0000aaaa00000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000fffffffffcfcfcfccccccccccccccccc000000003333333333333333333333330000ffffffffffff0000ffffffffffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf
  | 1, 11 => 0xffffffff00000000000000000000ffff000000000000ffffff00ff00ff00ff00ff00ff00aa00aa00fffffffffffffffffafafafafafafafaffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00fffffafafafafafafffffafafafafafaffffffffffffaaaaffffffffffffaaaa
  | 1, 12 => 0xfff0fff0fff0fff0fff0fff0fff0fff0fffafffafffafffafffafffafffafffaff00ffffff00ffffff00ffffff00ffff0f0f0f0f000000000f0f0f0f0000000000ff00ff00ff00ff00f000f000f000f0ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff
  | 1, 13 => 0xffffff00ffffff00ff00ff00ff00ff00fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff0ffff0000ff000000ffff0000ff000000
  | 1, 14 => 0xffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00fffffff0f000000000fffff0f000000000ff00ff00ffffffffff00ff00fffffffffffffffffffffffff0f00000f0f000000f0f0f0f0f0f0f0f0000000000000000000000ff000000ff000000ff000000fffffff0f0ffff0000fffff0f0ffff0000
  | 1, 15 => 0xffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00000000000000000000ff00ff00ff00ffffff0000000000000000000000000000fffffff0fffffff0fffffff0fffffff0ffffffffffaaffaaffffffffffaaffaafffffffff0f00000fffffffff0f00000
  | 2, 0 => 0xfffffffffffff0f0fffffffffffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000ffff0000f0f00000ffff0000f0f00000fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ffffff0000000000ffffff0000000000
  | 2, 1 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x48341803010398120d06068040e60600c04010c8198300d0600c040160483418170105982a0c01808021460683026020081981a0c01808240e604830060200845812080600c040e6048340e03010398120c01808200e6048341802078398120d0602c040a6048200e030101980a040180802006
  | 6, 0, 1 => 0x48b01803010058120d060ac04286048205403010198120d060a4042860683006020089d8120d0600802266048340602128398120d06090040a6048341817010398460d0600c04006048341822010398120c10808020661003006020081983e0906830060260a8780602008758380d0606c040e6
  | 6, 0, 2 => 0x120d1500c040e6
  | 7, 0, 0 => 0x247a0d0600c04067000b8120d0609004017000241a0c1e00c04067000ec1a0c018080206700070120d0600c040e700024740c1c80c0406700034183801808240670003006370084024067000241a0c018080c367000d41a0c1a00c04067000c412330600c041d70003406320100424067000c418030104024067000241a300180802067000bc0a0c0180802007000b8120d0600c042d7
  | 7, 0, 1 => 0xbc1a0c1200802007000241803010407e067000241a470180802067000241a0c0191802067000b812450683006027000b8120d0611004017000b8120d0605c040170010c120d0600c040670002404010789420067000241a0c2100c04067000c41a150600c04067000241a0c1f10404067000241a0c0190002067000241a0c0103c7e067000247c070180820067000c4120d1500c04067
  | 7, 0, 2 => 0x241a530600c04067000241a0c018080c527000341803010480c0a700024660c018080251700024a00c01808021d7000bc1a0c1f00c04007000bc1a0c0b8080200700034184f0180824067000241a0c010049c06700024184d0100420067000241a0c018080c4c7000b8120d0200c0401700024184b0100420067000d4120d018084a067000c4124a0600c04067000241a0c2480802487
  | 7, 0, 3 => 0xc4120d1800c04067000b8120c010041e10700024184101004b4067000241a0c018080c59700070120d1900802067000241a0c01804b006700024660c1f00c041d70015c1a0c0180802067000307c030104024067001582a0c0180802067000c4120d0602c04067000bc1a040180802007001545e0d0600c0401700070181b010042006700150120d0600c0406700034183e0103c24067
  | 7, 0, 4 => 0x18c5c090683006027000241a03010940c1670003404010789424067000b8120d060f844027000241a0c01808c4067000241a0c01004c2067000342a0c1f00c04067001705c090600c04107000bc1a03010044a007000c4120d0600cc0067000241a0c0197c7e067000b86a090683006027000347c07018082406700178120d0617404017001705c0906830040f70016c120d0600c04067
  | 7, 0, 5 => 0x241a0c018080c0e7000241a0c019a802067000240a0c010041e067000241a0c0103cd206700034180301004d006700034184d0100424067000241a0c01808ce067000241a66018085a067000246603010044a1d7000241a0c1b8041e06700024180332804200670000c0401128402406700034184b0100424067000340664010042406700024940c1f00c0406700024940c0b80802067
  | 7, 0, 6 => 0xb8120d0600c04167000b862090680c04257000241a0c01808de067000b81a0c010041e127000241a301f00c04067000241a300b80802067000d4120d1500c04067000241a0c01004dc06700034da030100424067000249403010044a067000c412080600c04067000241a0c3600c04067000241a661f00c0406700034180301004d6067000241a0c018a404067000342a03010044a067
  | 7, 0, 7 => 0x241a0c3c80c04067000c4120d0600cbe06700024182401004200670002418033c00420067000241a0c01808ee06700024180301004ec067001d4180301004e8067001705c0d0600c04127000b818030100420127000241a0c1e05c04067000241a0c1f00cc0067000241a0c0b98002067000241a0c019cc0206700024e40d0600c04067000241803010b420067001c4180301004e0067
  | 7, 0, 8 => 0x15862800600c04067000248a0c018082006700024184401004200670002418170100420067000c4120d0600c040e700024fe0c0180802067000241a0c1580c040670003418033280424067000241a0c019f802067000c4120d0f00c04067000241a0c019f40206700024f80c0180802067000241a07018085a067000248a0d060081e067000241a0301004f6067001e85c090683006027
  | 7, 0, 9 => 0x1418030100424067000c4120c018dc20067000241a03300044a067002201a150600c04067000241a0c4380c040670002408030100420067000b812860683006027000b8120d0600c04857000b8124a0600c04017000c4120d018c8040670003418031b8042406700024180342004200670020c18220100424067000241a0c0b8090406700025020d0600c04067000b81a150600c04017
  | 7, 0, 10 => 0x251a0c01808020670003418240100424067000c4128c0600c04067000b8120d1800c04017000d4120d060081e067000241a03012084a06700170120d018084a067000cc2a0c01808021d7000241a0c0122c1e067000341803010b42406700034188a01004240670002418030100512067000b8120d1f00c04257000bc940c018080200700024100c1f00c040670002418490100420287
  | 7, 0, 11 => 0x159000c1f00c040670003418440100424067000341817010042406700024183e1100820067000241a0c1f00c040e7000241a0c018092a067000b8120d0600cc0017000241a0c0100528067000241a0c010052606700034a00c0180802007000241a0c0180924067000241a0c01a4402067000d4120c0180820067000241a0c4800802067000341803010051e007000241a0c1f0091c067
  | 7, 0, 12 => 0x3418030104930067000241a390380c04067000d412080600c0406700024183e018dc20067000bc1a0c019800200700000120d0600c040e6000340803010042406700024660c0180802147000d4120d0380c04067001282a0c0180802067000bc1a3001808020070025c120d0600c04067000241822010052c0670008c120d0600c04067001588a800600c04067001141a0c0180824067
  | 7, 0, 13 => 0x129000c0180802067000bc1a0c0180904007001590003010044a067000bc18030100420007000241a0c0103c0c167000c4120d0103c4a067000541803010040c1d70027c129e0600c04017000253a0d0600c04067000241a9c01808029b7000bc1a0c010041e0070003418034d004240670003418490100424287000141803010040c007000b8120d0600c04827000241a0c4c80c04067
  | 7, 0, 14 => 0xb8b6090683006027000241a0c01808d2067000d41a0c0180824067000d4120d0600c040e700024063700894200670002494300180802067000c4120d06134040670003418a30100424067000241803010400c167000c412030109420067000c4120d0612c04067000241a0c5100802067000701a0c508080206700024660c010041e1d7000241a0c50008020670003004010784024067
  | 7, 0, 15 => 0xb8120d0f00c0401700024940c010041e0670002418030100556067000342a0c010041e06700025540c0180802067000241a0c018095206700024940c0198002067000241a07018080c16700034181b010055006700070620d0606c0406700034183e11008240670029c1aa60180802067000b8120d06294060270002548030100420067000241a0c0180814287000240a0c0180802067
  | 7, 1, 0 => 0x241a0c0b80802067000241a300198002067000241803012b420067000b8120d060e006027000b8120c018dc02107002b01a0c0180802067000241a03010940c0a7000b8120d018c80401700024940c0180904067000241a0c019e002067000b862090600c041070002418030121420067000b8ac800600c040170005418030100420067000b8620906830040f704834183e018080c9b8
  | 7, 1, 1 => 0x241a0c0180930067538241a0c018080c168000c4120d0600c6e067002cc120d0600c040a70003418030100564b17000cc180301004241d7000c412830608804067000241803012c0200670002418af0100420067000241a30010041e06700024661e01808021d7000341803010480c167000c4120d0600cca067000c41a030109424067000247c030109420067000241a0c018080cae7
  | 7, 1, 2 => 0x241a0c01ad802067000241a0c0198104067000b8120d060f8040f7000241a03010947e067000241a0c110085a067000b8120d0600c040a700024180330004200670029c120d2680802067000342a1e0180802067000b8120d0613c06027000241a300180904067000241a3e018096a067000c412050600c040670002460030100420067000241a0c300041e067000341803012d024067
  | 7, 1, 3 => 0x241a0c2480c04167000241803012082006700170120c0180820067000c4120d0609004067000241ab80180802067000d4120d0606804067000241a0c0180916067000b8620d0600c04127000b8120c1f00c04107000241a0c012081e067000341803012142406700170120d060081e067001281803010042406700024183e2080820067000241ab70180802067000241a47010041e067
  | 7, 1, 4 => 0xb8120d0600c043f7000241a0c1f00c6e067000241abe0600c04067000241a0c5e80c04067000d4380d0606c04067002f0120d0600c04067000b8120d010041e257000241a0c0180976067000240a0c1200802067000c4120d0611004067000c4120d0605c040670018c120d0600c04067000347c030109424067000241a0c0180974067000b8120d1f01c06027000241a0c0180972067
  | 7, 1, 5 => 0x241a0c0180988067000241a030100586067000241a0c01b0802067000b8120d0613404017001705c090680c04257000bc120d0600c040a7000240a0c1f00c04067000b81203010044a107000b8120d0612c040170003460030100424067003042a0c0180802067000c4120d0200c04067000241a0c0180800167000241a0c6000802067002001803010040c517000241abf0180802067
  | 7, 1, 6 => 0x241a031b8044a067000241a0c6500802067000c4120c0103c20067000243c030100420067000241a0c6480c04067000b81a0c1f00c04127000241a0c010059028700159000c010041e067000b8380d0606c04017000240a040180802067000241a0c0180802c770003418033000424067000c4120d061240428700025100d0600c040670031812330600c04017000258a0c0180802067
  | 7, 1, 7 => 0x241a0c1f05c0406700024180301005a21d7000241a0c01809a0067001e8120d0600c040670002406320100420067000240a03010044a06700024660c25808021d70002418370083c200670003418030120824067000241aa40180802067001701a0c01808240670003418cf010059c06700334120d0600c0406700331000c0180802067000241a0c0180996067000d4120d0608804067
  | 7, 1, 8 => 0x241ada018080206700025b20d0600c04067000250c0d0600c0406700024940c0180802067000b8120d0600cca017000b81a03010044a1270036012d70600c04067000342a0c258080206700024180301005ac067000241a03010b44a067000241a0301005aa067000342a0c0180802067000241a0c01b5002067000241a0c01805a6067000241838018082006700158180301005a4067
  | 7, 1, 9 => 0x241a0c578080206700024183e0103c20067000c4120d6e80c04067000343c030100424067000241803010400c0a7000241a0c6e00c04167000241a0c110080c167000c45e0d0600c04007000248a0d018084a067000241a17010044a06700024184f0180820067000b812050600c04017000241a0c0103c0c0a7000b8120d0600c6e017000b812830608804017000241a0c01b6c02067
  | 7, 1, 10 => 0x2418033f00420067000241a0301005c606700024180301005c4e1700381be0d0600c04017000241a0c018096006700200180301005bc067000c41a0c0103c24067
  | 8, 0, 0 => 0x2b035000c0180802068000241a0c018090406700170120d0600c0406704834180301005a20680e0241a0c1100802068000b8120d060f806027048cc1a0c258080206804830060200840e80680483418a60180802068000241a0c0198002067049141a800600c0406804835000c1f00c040685383418030100424068000241a300180802067188241a0c018080c1d80483418030100564068
  | 8, 0, 1 => 0x4834180301005c80680483418031b80420068188241a0c01808240684183418030100424068048308203010042006804834180301005c4068048300602008400c288048341803010040c518188241a0c0180820068048350003010044a06804835380c1f00c04068170241a0c01808020f804834180301005500680e0c4120d0600c0406806830061b0100424068170bc120d0600c04018
  | 8, 0, 2 => 0x700241a0c018080206818824660d0600c04068170241a800600c040184f8b8120d0600c0401804835cc0c1f00c04068660241a0c01808020682b0241803010042006804b9418030100420068188241a0c018680406817025be0d0600c04018188241a0c018080c0a82b0241a0c010041e068538241a9c01808020682f0241a0c0180802068000b8120d018080225704834183e018080c1d8
  | 8, 0, 3 => 0x170241a0c010041e0680002418031b80420067048341803010052c0680483418030100590068068300602008480c288170241a0c019740401804834183e01808200680e0241a0c0d80802068000c4120c0180820067188241ae70600c04068170241a9e0600c040180e0241a0c1f00c04068048340602008940c1d8188241a0c2480c0406800159000c0180802067000c4120d060081e067
  | 8, 0, 4 => 0x188241a0c018880406804834a00c018080206804834180375808020680483418ea0180802068048341803010051e068748241a0c01808020682e0b8120d0600c040682b024660c018080206804835d00c0180802068170241a9c0600c040181702418030100420068188241a0c018080c008188241a0c018087e068000241a0c1c00c0406706830060200848e006804834183e0180824068
  | 8, 0, 5 => 0x768241a0c01808020681a870120d0600c04068000241a0c1f0081e06718825820d0600c0406804830060200840b4068000241a0c018080c0a7048cc1a0c1f00c040680483406020089424068000241a0c2780c040672b034180301004240680483406020089420068760241a0c0180802068170241a0c01808021d804834180301005bc0680e0241a03010044a0680483418170180802068
  | 8, 0, 6 => 0x170341803010042406804834180301004e8068000241a3e0380c0406717070120d0600c0401804a001803010040c1d804834183e018080c008048341817010040c0080483006020083c20068538c4120d0600c040681782418030100420068048341803010040c9b8000c41a0c018082406700024183e0180820067178241a0c010041e068770241a0c018080206804834183e2480c04068
  | 8, 0, 7 => 0x483418020083c0cf28000241a0c268080206704834180301005e2068068300602008480cb180002406020089420067000241a0c258080206704bc01a0c0180802068048349203010044a068000241a0c018087e0670483418035080802068170241a0c01808021282a8241a0c0180802068000241a020083c4a06704835de0c0180802068170241a0c0180802108048cc1a03010044a068
  | 8, 0, 8 => 0x48341849010040c28817024660d0600c040180483418020083d1c06800034183e0180824067048340a0c018080206804a001803010042006818825060d0600c04068000701a0c0d80802067048340602008940c00804834180301004e006804a0c1a0c110080206804b041a0c220080206804b041a0c1f00c04068048341841018080206804835000c010041e068188241a0c0186c04068
  | 8, 0, 9 => 0x170241a0c01808020086c0c4120d0600c0406806bd018030100424068048341803798080206804835380c010041e068001705c09068300602704835ca0c0180802068000b8120c0180802107170241ae70600c040180683006020083c2406804834180301005a4068170241a0c2480c04018538241a0c1f00c040681783418030100424068048341803010040c148000b8120d06008020f7
  | 8, 0, 10 => 0x4834183e018085a06804a0c1a0c1f00c04068000240a0c0180802067048300602008400c1d804bd41a0c0180802068188241a0c018080c288170241a0c0188804018000241a0c018dc020672f0b8120d0600c0401800025060c11008020670483418020083c0c1d804834600c01808020680483418dc1f00c04068000241a0c0199402067000340602008942406704a7018030100420068
  | 8, 0, 11 => 0x483418020083c200687c8c4120d0600c04068048300602008400ce187c0241a0c01808020680e0241a0c010041e068000b81a0c01808021271a8c4120d0600c04068048341803010040cb18178341803010040c008000241a0c018085a067700b8120d0600c040187b8241a0c018080206817025820d0600c04018198342a0c018080206804834180301005ec06806a0018030100424068
  | 8, 0, 12 => 0x483006020084024068000248a0d0600c04067000241a0c2200802067000241a0c0b80802067049281803010040c00804be81a0c0180802068048cc1803010040c1d806a701803010042406804a0c1a03010044a0680483418020083c240681729c120d0600c040180e024180301004200682b0c4120d0600c04068000241a0c1200802067068300602008499c068178241a0c0180802008
  | 8, 0, 13 => 0x170c4120d0600c0406804835e80c018080206806a001803010040c008760b8120d0600c04018048342a0c0180802068000241a0c2480802287170241a0c0186c0401804834183e1a00c04068188241ad70600c0406804834180301005f8068068300602008480c1d8048341803010040cfb8598c4120d0600c040683a82418030100420068068319e03010042406804b05000c0180802068
  | 8, 0, 14 => 0xe03418030100424068048341803300040c0082b0241a0c1f00c04068048309203010042006804834183e1c80c0406804b7c1a0c01808020680002418020083c20067048cc180301004200681a8241a0c1f00c0406804bf81a0c0180802068048346003010040c008048341849010041e06817025060d0600c04018388341803010042406804bf41a0c0180802068048cc1a0c010041e068
  | 8, 0, 15 => 0x48341803012080c0080483418038080802068048341803010040c488048300602008400c0080483418020083dc806804c001a0c018080206804830060200b88200687f8241a0c0180802068000241a0c1f08804067048cc1a0c01808021d80483418020083c0c0084f8241a0c01808020680683006020084024068048341803010040cf2804b9c18030100420068000d4120d0600c04067
  | 8, 1, 0 => 0x4834183e018080c16804b041a0c010041e068170241a0c0180802288630241a0c018080206804836060c0180802068170241a0c1f00c04068049281a0c018080206804830062201004200682b0241a03010044a068188241a0c018081e06806830060200ac824068188bc120d0600c04068048341803010051c06804836040c0180802068048e81a0c1f00c04068048353c0c0180802068
  | 8, 1, 1 => 0x48349203190080206800024660c01808021d7538241a0c010041e068000300602008402406706b9c180301004240680683092030100424068000241a0c018080c1670483418cf0180802068000c4120d018084a0670003418020083c2406704835380c268080206804b04180301004200681983418030100424068000bc1a0c0180802007178240a0c0180802068048cc1a1e0180802068
  | 8, 1, 2 => 0x241a0c018090a06700024940c018080206704b04660c0180802068048341803010040ce18178241a0c1f00c04068000342a0c01808020670483419060180802068049c41a0c0180802068068300602008480c00804c141a0c0180802068188241a800600c04068048341803010040d04817158120d0600c04018178241a0c12008020685382418030100420068170241a03010044a068
  | 8, 1, 3 => 0xe0241a0c248080206804a0c1803010042006804c281a0c01808020683a8241a0c0180802068000241a3e018084a0672b025000c0180802068188241a9c0600c04068608341803010042406804a0c1a0c010041e06804c241a0c018080206804830061b0100420068840241a0c0180802068838241a0c0180802068178241a040180802068000b8620906830060270683006220100424068
  | 8, 1, 4 => 0x178241a03010044a068
  | 9, 0, 0 => 0x170241a0c0180802068000c4120d0600c040672b0241a0c0180802068048341803010040c28804a0c1a0c01808020680483418030d80802068538241a0c0180802068000341803010042406704b041a0c01808020680483418031100802068048341803010040c008000241803010042006704835ce0c01808020680483418490180802068000241a0c010041e067048cc1a0c0180802068
  | 9, 0, 1 => 0x48341803010042406804834180301004200680e0241a0c0180802068048341803010040c1d804835380c0180802068000b8120d0600c0401704835000c0180802068000241a03010044a067048341803010041e068178241a0c0180802068000241a0c1f00c04067
  | 10, 0, 0 => 0x241a0c0180802067
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 58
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
  | 0, 0 => 0xe000ffc8003ff401fffffffffff800000000000000003fff8000003fffc0000000000001f803f00001f801fff8000000000000007ff8003f0ff03f03fc3f1e71c0e3f03c00007879e79e1de7c801e01c71db8e33332cb2ccdcb56000000000000000000000000000
  | 0, 1 => 0xfffff8007ffc0f00fc0fc03c0e1803c03fffb000000000000000003fff8000003fffc000000fffff81f803f00001f801fff8007ff803f000007ff8003f0ff03f03303214003c038e3b0000000000000000000000000003ffffffffff000000000f0000001fffe0000007feff80
  | 0, 2 => 0x7ff8003f0ff03f03fc3f1e003c03fffb0000000000000000000000000003fffc0000000000001fffff0000000000000000000000fffff8007f03f0ff03f0003c0e1ffffffffff80000000001ffffffffff80000000003ffffff000007e0003fffffe0001ffffff800003f
  | 0, 3 => 0xff87f80009ffffffffffffffffffe00fc00007e000000001ffe0003fff80000000000000000000000000000fff01ffffffffffff87e3c000000000003f0ff03f000000000000038e0001f87f81f8198190a3fff80000000003fffffffffff81ffffffffffffffffffff8000000
  | 0, 4 => 0x3ffffff800003ffc07e07807e07e01e070c0ff81ffffc0ffc000fff000ff8000000fff0007e1fe07e00000000007807fff6ffffffffffc000000000000000001f80000001fe1f8000007e001fc0fc003f03fff0fc060003fffffffffe000000000003f
  | 0, 5 => 0xffffffffffffffffffffc00000000000000007ffffffffffffffffffe1fe00024700c00d00d00200800003fffffffffe0000007ffffc0007807fff603f0ff03f03fc3f1e00000000007e007ffe001ffa00fc01e01c71d80fc3fc0fc0cc0c85000000fff0000000000000000000
  | 0, 6 => 0xe381ffffff0000fffffffc3bcff803c038e3b00000000000000000001e01fffdbffffffffffffdff7e0000000001c7f9ff97f90000000ffffffffffffff0000003ffffe07e00fc000000007f80001fe000f001e01c71dbffffffffffccdcb57f803f00001f801fff8007ff803f
  | 0, 7 => 0xff87f8e38900000000000cc8d2a003c03fffb71fe7fe5fe5ffbfefc01e01c71dbffffff2ff2ccdcb5600f00fffedc7f9ff97f97feffbf0000000000ffffffffffc00001fffff03fffb7fffffe5fe5ffffffc01e00000038ff0000000ffdff0000f00e38edc7f99996597feffab
  | 0, 8 => 0xfc01f80000fc0ffffc0ffffc01ff1c000000000000000001e1de70001e01c71dbffff332cb2ccdcb56000000000007e1fe00007f87e3cff87f8e389fffffffffffffffff803c03fffb71fe7fe5fe400000000007fffffc0fc3ffffffff0fc7fc7038fc0f00001e1e79e7ffffff
  | 0, 9 => 0x78071c76e3fcffcbfcb3372d5fffffc003ffe07807e07e000000000001ffe000003fc0000ff0007800f00e38ec00000000000000000000007ff8003f00000003fc3f007fff0000007fff8000001fffff03fffffffffc0fc3fc0fc0ff0fc7800000fff0000000000000000000
  | 0, 10 => 0xfffffffc0000000007fff0000007fffffffffffffff03fffffffffffffffffffffffffffff0ff00013fffffffffffffffff0078071c76ff8cffff2cb3372d5ffc3fc0004800000000000000003fff800000000000000000000001fffffffffffffe0000000000000
  | 0, 11 => 0xff87ffe3f90000f0f3cf3cfbdfb000003ffc07ffffffffffffffffc00000000000fc3fc0fc0ff0fc7800f00e38edfffffffffffffffff0078071c76fffffffffff3372d5800003ffc000007f81f8000000f001e01c71d80000000000000000038fc70000ffffe1e1861878860d
  | 0, 12 => 0x7807fff6e38ccccb2cb3372d5ffc3fc0004fe01fffe01bffe01ff8e071fffe00003c3cf3cf0ef3e5f803f000000001fe00007ff803f007807fff6fffffffffffffffffffc3fc71c48e01801a01a6646953ffffe001fff03c00000000f0381c7038fc0f00001e1e79e78779f2
  | 0, 13 => 0x78071c76e3ffcccbfff337ff5fffffc003ffe07807e07e01e070ff007e00003f000000000fff007e00f00fffedc7f80000007feff80ffffffffff00000000003ffffe071c0e3f03c00007ffffffe1de7fc01e00001dbf03c03f03f00d0307fffffffffe0001fffffffffffff
  | 0, 14 => 0xff87f8e3891c733334d34cc8d2a0000ffffff80007fffffe00000fc0007ffffffffffffffff000007e00000000000001ffffff8000000e381ffe07f0000f0ffcffc3bcf9803c038e3b7fffffff96599b96affffffffffffffc000000ffffffffffc00000000000000007ffffc0
  | 0, 15 => 0xfffe000000ffff0000003ffffe071c0e3f03c00007ffffffe1de7cb8e000000000000000000f0ef381fffc000001fffe0000007f87e0003fe07ffff03ff0003ffc003fe0003c038e3b7ffffffffffffffffc01e01c71db8ff3ff2ff2ccdcb57c703fffffe0001e1e79e78779f2
  | 1, 0 => 0x7807fff6e000ffc8003ff401f803c038e3b7fffe665965fffffac01e01fffdb8e33332cb2ccdcb57c7038ffff00001ffe7fe78779fefffe07ff80ffffff03f03fffffe003c038e3b71c6666596599b96ac01e0000003fffffff000ccdcb560000000001fffe0000000000000
  | 1, 1 => 0x3ffffffffff0000007e07800000001e0703fff8000003fffc000000fff0001fffc000001fffe000000666e5800078071c76ff8fccff2ff3372d5800003ffc000007f80001fe1f8f00007fffffc0003ffffff000007e00f00e38edffff999659666e5ab
  | 1, 2 => 0x78071c76fffffffffffff7fd58000fc003f8000007e07e000000c01e01fffff8e33332fffccdcb57fffff00001f81e01f80000781c3fffff8007ffc0000fc00003c001803c038e3b71c67ffffff99b96ff8e071ffffc0003c3cffff0ef3e400000fff0007e1fe07e07f87e3c
  | 1, 3 => 0xfffe000000fffffffffffffffff80000000007fff8000001fffff0001e01c71dbffff332cb2ffdff57fffffffffff801fff8007ff803ffc01f800000000000000000000071c0e3fffc00007879e79ffdfff801e01c71dbf003fff000ccd005600f00fffec00000000007feffbf
  | 1, 4 => 0xfc01f80000fffffffffffffc01f80000000007e007ffe000000000001e01c71db8ff3ff2ff2ffdff7ff803f00001f801fffffffff803f000007ff8003f00000003fc3f1e000003ffc001ffff81ffffe1fff000000000000fc3fc0fc0000000000000ffffe07e1fe07ffff87e3c
  | 1, 5 => 0x7ff8003f0ffffffffc3f1e7fc3fc71c480000000000000000001e01fffdb8e33ff2ff2ccdcb7e0000000001fffffe07e000000000001ffffff0000fffffffffffffffff0000007fff8000001ffffffffe1fe0002471ccccd34d33234a9fffff000fe000000000000781c3
  | 1, 6 => 0xfc01f80000fc00fffffffffc01fffc0fff03c00007879e79e1de7c801e01fffd80ff0000ff2000ff0000f00fffedc7199996597feffbffffffffffffffffffffff3372d5ffffffffff80000000001ffffffffffffffffc0000000000000000000f00e38edc719ffffffe66e5ab
  | 1, 7 => 0xfc01f80000fc0ffffc0ffffc0ff803c038e3b7fff800000199b960001e00000038ff3ff2000ffdff7fff0ff00013ffffffffff8010040ff87f8e3891c033334d3400802a003c038e3b71c6666596599b96affe1fe38e240000ccd34d33234a9f803f00001f801fff8007ffffff
  | 1, 8 => 0xfffff80000000000000000000000000ffffffffffffffffffffffffffffe00003fffc000000fffff81ff0ff000120000000000001004003fe07ffff03ff0000000003fe071c0ffffff80007879e79e1de7ffffffe00003fffffff000ffffffe00000fff0007e1fe07e07ffffff
  | 1, 9 => 0xffffffffff03f0ff03f03ffffff800003ffc000000000001fe1f8f001e01fffdbffffffffffccdcb57fffc000001ffffffffff80000000078071c76e38ccccb2cbffffff800003ffc001f87fffffffe1f8fffe1ffffe240fc3fc0fc0ff2fcf80000000001f81e01f81f80781c3
  | 1, 10 => 0x78000000ffff00000033372c00000ffffff80007fffffe00000000ff81ffffc0ffc000fff0000001c7038ffff00001e1e79e78779f21c7e381f87ffff0f0c30c3c4306ffffffffff80007ffffffffffffc00000000000003ffffff000007e00f00e38edff1f99fe5fe67e5eb
  | 1, 11 => 0xffffffffffc0000000000ffffff8000000000000000fff007e00003f003fff000ccd0057ffffffffffc7f9ff97f97feffbfe381c7e0780000f0f3cf3c3bcf97e00fc00007e007ffe001ffe00fc01e01fffdbffffff2ff2ffdff7ffffc0e38edfffffffffffffffeb
  | 1, 12 => 0xfc01ffff80fff0fffff03ffff1ffe3cfffffb7ffe7ffffe5ffffefff007fffffff003fffffffff007e0000000001f81e01f81f800000003fe07ffff03f00003f00003f007fffffffff80007fffffe00000fc0007fffffc000000000000000000000000001fffffffffffffffff
  | 1, 13 => 0xfffff80000fc00fffc003ffc01fffffffffffffffffffffffe1f8f3fffffffffffffffffffffff007ff803f00001ffffffffffffffffffffe00000003f00000003fc3f007fff0000007e000000001ffe0003f007fffe03ffffffffffffffc7ff800000001fffe0000007ff8000
  | 1, 14 => 0xfffff80000fffffffffffffffff81ff03ffff80000000000001ff000000000003fffffc0fc00000001fffffffffff801fff8007ffffffffffffffff03f00000003fc3f007ffffc003f80000000000000000000001ffffc0000000fff0000001fffc000001fffffe07e07ffffc0
  | 1, 15 => 0xfffffffffffffffffffffffffe07fffffffffffffff81f81ffffff3f007e00003fffffff000fff007e000000000007fe0007ff8007fc00000000000000000000000000007fffffffc07ffffffff81ffffffff1e7fc71dbfffffffffffffcb7e0000000001ffffffffffff87e00
  | 2, 0 => 0xfffe07ff80ffffffffffffffffe7fff03ffc001f87f81f81fe1f8f000001ffe03fffffc0fc0ff0fc79fffc0fff00000000000000000000000000000ffff0000003fc3f007ffffffffffff87ffff81ffff8fffffffffffc0fc3fc0fc000000000000000001fffffff8000000000
  | 2, 1 => 0x7fff03ffc07fff8000001fffff03fffffffffffffffff000ffffffe00000fff01ffffffffff8000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6c20d92492e920ffc8003ff401fffffffffffc92555575d75535cfffff8092483fffd554514fffff81f843f24925fa41fff8007ff803f491297ff804bf0ff03f03fc3f1e71c4e3f03c124af879e79e1de7c893e13c71db8e33332cb2ccdcb57248a49249b2495555d758000000
  | 0, 1 => 0xb6ed68007fb40f00fc0fc03c0e1ffffffffffc92555575d75535cfffff8092483fffd554514fffff81f843f24925fa41fff8007ff803f491297ff804bf0ff03f03fc3f1e5b7eb7cf3fc92555575d711314ae4914924937ffffffffff5565181fffc049241fffeaaa28a7ffffc0
  | 0, 2 => 0xdb57b7ffcddbfaffaffaffc3f1e36fd6ffffb412455455c55535cfe4914924937ffffffffff5565181fffff6db652495555800554d73f24a84c92324bf0ff03f01565481b6dd6db6d9000000000015535cfffff80924824928000000aa9ae000003fb6dbe0001555d75800003f
  | 0, 3 => 0x6db555514515594607e10fc92497e907ffe001ffe00fffff80924824928000000aa9ae01b6af6fff9bffffffffffffb7efc00000492004bf0ff03f01541400000803cf0025f87f81f81ba1b0a1b6ec9b6db40002aabaebaa9ae00db75b6db64db6aaaa28a7ffffff
  | 0, 4 => 0x924524924d924aaaaebac00000024894bffc01322d5295a954d5bf00f781b6db40b7c000fff000ff8092252fff0097e1fe07e07f87e3cfffffffffffffffffffffffffffa48901248025f82a80a01fe1f801244da9257d2fc156b52bff0fc072489b24925fffeaaa28a2ab28ff
  | 0, 5 => 0xfffffffffffffffffffffffffff800000000036daaaa8a28aaca3024814800024500c00d00d00200800003fb6dbedb6bffffffaab28ffffffffffffdbfaffaffaffe7f9ffe10fc92497e907ffe001ffe00fedbf5be79ff6febfebfebdd9da5692252fff000481540560550563c
  | 0, 6 => 0xe389fff6ff2495fafffffc3bcff927c27cf3b412455455c511314afffffffffffffffffffffffffffe0080092489d7f9ff97f92aa2880ffffffffffffffffffffffffffffe10fc92496c907fd6001ff200fedbf5be79ffffffffffffddfdbd7fccbfb6dbffed5fffd75fff803f
  | 0, 7 => 0x49029061800000000000088090a36fd6ffffb75fe7fe5fe5ffbfefedbf13e79dbffffff6ff6ddfdbd7fffffffffff7fdffdffdffeffbf924524924dffffffffffd5594607fff6ffffb7fffffedfedffffffdb7e8092483aff1550510ffdff00dbf49ebaedd7f9bb96d97feffab
  | 0, 8 => 0xfe65f924dffd2ffffc0ffffc07ff9e60120105b6fa828a29e1de702dbf13c71dbffff776db6ddfdbd6922526db0097e1fe02807f87e3c49029061806db55551451dd9d6a36fd6ffffb75fe7fe5fe5ffbfefd244fffff7d2fc3febfebff0fc7fc7138fc0f0492be1e79e78779f2
  | 0, 9 => 0x24f84f9e76ebfcffcbfcb7776d5db76b4003fda07807e07e01e070d244a5ffe012d83fc0ac0ff0ac78dbf49ebaed0491111451554d72b491297ff804bf0ff03f03fc3f1e7fff936db6ffffffffffffffff03ffffffffff6febfebfebff9fe7fb6af6fff9b2495555d75d50563c
  | 0, 10 => 0x924524924dffffffffffd5594607fff936db6ffffffffffffffff01b6eb6db6c9b6d5554514fffffff240a400012fb6eaaea8eaab28c0b6fd6f9e7fffeeffffbef77f2d5c902900004880100120120000003fffc9b6db6492aaabaebaa9ae01fffffffffffffffffffffffffff
  | 0, 11 => 0xeb8bd7e1f82495f0f3cf3cbbdfb24894bffc037faffa9fa9fedfbf0000000000126c1540500550500049f09e38eddf7bbbb6db6efedeb24f84f1c76efbddddb6db77f6f580004adb400000550158000000f2dbf13c71da492a2228a28898a5628c850000fb2540a18018288001
  | 0, 12 => 0xfffffffffff3ceeeefbefbb7bdfff12fc924dfe91fffe01bffe01ffae6f5fffe09b57ebcffcfaefffcd841b249249241fe00007fc803f6dfadffff6effdffdbfdbffffffed83d830c48a01801a01a4444952dbb5a001fed03c03f03f00f0387e79bcfe4fb6dbff5fffff8779f2
  | 0, 13 => 0x24f84f1c76e39dcccb6db3376f592542400191202802802801e070ff08364924bf481554000fff007edbf5bfffedd7f9ff97f97feffbf6dbadb6db200000000002aa6b9ff1c4e3f03c124af879e79e1de7cadbb5a001fed03c03f03f00f0386db75b6db640000000000554d73f
  | 0, 14 => 0x49029061800c311110410cc8d2a00006c92490000000000000000fe4917f6db7fffffffffff55651fe000249249a0001555d758000000e389efe07f2495f0ffcffc3bcf9db7eb78e3b7fffffffb6dbbfb7affffb6db6cbfffd554514ffffffedb740492400000000000554d700
  | 0, 15 => 0x6dba0249206db55551453ffffe071c4f3f93e924afd7ffffe1de7cbae680924809b55414514faeff81fffc049241fffeaaa28a7ffffc0019a02492000950001450003fe05b7eb7cf3ffffffffffffbbfb7aedbf5be79ffeffbffbffbddddb57c713ffedfe492bf5fffff8779ff
  | 1, 0 => 0x6dfadffff6eb68ffcab8bff6b9f927c278e3b77deeeedb6dbbfb7adb7eb7fffdb8f33bb2ef2eedef7fc713afedf0492bf5e7fe78779fefffe97ffa0ffffff53f53fffffe5b7eb7cf3ff9e77777df799b96aedbf5ac30cbfffffff514ddfdbd72488000001fffeaaa28a2ab28c0
  | 1, 1 => 0x5b760000105a07802802801e0703fff8092483fffd554514fffff81fffc049241fffeaaa28a7ffffc0b6fd6f1c7ff78fccff2ff33f2f5a48949b6c024907f80001fe158f24917f6db7e492aaabaeb000007f6dfadf3cffffffffffffeefedeb
  | 1, 2 => 0xffff6fdf7fffffffffffffffff58000b4002f80000056056000000c93e13e79ff8e33332efbccdcb576ddad00065681e01f80a00781c3b6ed68007fb40a00fc0ac03c081927c278e3b71c6666596599b96af8e271fc9f49257c3cffff0ef3e5b6ad2fff01b7f5fe07e07f87e3c
  | 1, 3 => 0xfffe024920ffff5551453ffffe0000000000036daaaa8a28aaca303fff93d75dbffff776db6fffffd7fffffffffffed5fffd75fffd73ffe65fdb6df924aaaaebaeaa401ff5cdebf6fc124af879e79f5dfffadbf5be79fffdabfffaebddf8a56db75b6db640000000000554d73f
  | 1, 4 => 0xfe65fdb6dffffffffffffffd47fc922924926ffb57fff5d6aac000093e13c71dbaef3772db2ddddb57f843fb6dbffa41fffd75fff803f4912936d804bf05501403fc3f1e24894bffc025faff81fa9fe1fbf249149249376febfebfeb550500092252fff9a97e1fe07f5ff87e3c
  | 1, 5 => 0x4913b7ffcd4bf0ffaffaffc3f1e24814830c000000000000440485093e37efbdb8e33bb2ef2ccdcb7f248a49249bffffffffffaab28c00001fdb6df0000aaaebac00001fffff0124907fffaaa8a29fffff02481480002470cc44d10d1121080495090006400000000000048103
  | 1, 6 => 0xfc21f92492fd20fffc003ffc01ffff6fffb7fdb6ffd7fffff5fe7fc07681b6d900b70000ff2000ff00dbf5befbedc719999659776f7bffffffffffffffffffffffffffffffffffffffc92555575d75535cfdb6eb6db6c80000000000aa9ae7e49f2df3cffc719dddf7de66e5ab
  | 1, 7 => 0xfc21f92492fd25fffc053ffc07fdb7eb7cf3ffffffffffffbbfb7adb7eb6db6cbaff3ff2510ffdff7f248a49249bffffffffffaab28c09205b0a2891403223493400802a5b7e278e3b79e7666596599b96ad240ec38e2400008892492202429f843f24925fa41fff8007ff803f
  | 1, 8 => 0xffffffffff924aaaaebaeaa6b9f8000fedb6fb6daffffffeaaca3ffffffffffffffffffffffffffffe00000000000000000000000000003de06db6d02df0003ffc003fe071c4eff27d124af879e79e1de7ffffffedb6cbfffffff514ffffffe92252fff0097e1fe07e07f87e3c
  | 1, 9 => 0x6dbadfffb24bf0ff03f03fe7f9fa48949b6c00000000000154158f3ffffffffffffffffffffffffffffffe4db6dbfffffffffffffffc024f84f1c76e38ccccb2cb3372d5a4894bffc025f87f81f81fe1f8f1244a5ffe012fc3fc0fc0ff0fc780000000000480a00a00a00300c0
  | 1, 10 => 0xb6fc020820ffff555145377f6e00000fedb6f800055575d600000fc0f781b6db40b7c000fff000ff81f7bfeffffb6dbff5fffffd77ffe0c32180d82492005000003c4306b6ddffffff800055575d75535cfc00000000000000000000000000049f09e38edcf1b99b65b667e5eb
  | 1, 11 => 0x6db5555145155946000006c92490000000000000000fff087e4924bf483fff000fff007ffffffffffff7fdffdffdffeffbff3cdc7e078b6dff0f3cf3c3bcf97f32fc92497fb57ffe001ffe00fffffb7fffdbffffff6ff6ffffffffffedfbefffffffffffffffffeb
  | 1, 12 => 0xfd33ffff92fff0fffff03ffff1ffefdfffffb7ffe7ffffe5ffffefff087f6db7ff483fffaebfff007f248a40009b681e01f81f80300c003de06db6d02da0003fac003f807fffffffffc92555575d75535cfc0007f6db7c0002aabaeb000007f248a49249bffffffffffaab28c0
  | 1, 13 => 0xfffffb6db2ff6afffc003ffeb9fffffffffffffffffffffffffffffffffffffffffffffffffffffffff843f24925fb6bfffa8a7ffa8fffffe024920dbfa5501403fe7f807fff0124907fb52aa8001fff5c03fddfffff7fffffffffffffffdfffcc8000001fffeaaa28a7ffa8c0
  | 1, 14 => 0xfffffffffffffffffffffffffff80cd012490000000000000015c024910124803fffffd4fd45565181fb77f6db65fa41fff8007ffd73fffffffffffdbfaffaffaffe7f9fdb76b4003fc8050056056012040c00001249340000000aeb0000001fffc0db641fffffea7ea7ffffc0
  | 1, 15 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff997e4924bfffffff514fff51fe0000000000012a00028a00028c09244000000924a00000000000007fffffffd97ffffffffa9ffffffffbf7fefbfffffffffffffffdbffb6ae4db69bffffffffffffb7ec0
  | 2, 0 => 0xffffb7ffedffffffffffffffffe7fff4bffd06dfd7f81f81ff3fcf36d5a5ffe03fffffd4fd4ff6fdf9fffd2fff412495540560554d73cdb56024900ffff5551453fdbf607ffffffffffffd7ffffd7ffffcffffffffffff6febfebfebff9fe7f248a400001fffffffa8a2ab28c0
  | 2, 1 => 0x7fff4bffd07fffffa9fa9ffffff3fffffffffffffffffffffffffffb6af6fff9bffffffffffffb7efc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 267 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 267 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 267 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 267 then wireAt i else 0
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
  | 5 => 1
  | 6 => 14
  | 7 => 507
  | 8 => 523
  | 9 => 34
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe145ff9e
  | 6, 0 => 0xff8d4d27faccbc65e234567ada15452fc8ba0071c4b3a042c1229f1bab29dd55a5c91a9f9872dbd277612473769441e3430f8b5227ec03d7
  | 7, 0 => 0x208cfc25202c095d2014f6c61caf01861c9de1971c1b4f211bad57cd1b8667f21b5a390f1b1e071b1ad056141931313f191409ee190d62d619011df918fa9369179f56e017219a4d16e500d9166030cc14a2713213db80c4137d159a13525e141305d17812f79db512344f22120d0f3e11cfb3ee1164664f10b7f35f1090d4930f944e600f6004aa0e02eb100d69f8b30d4473ee0d4096dc0d37bc9d0c51f0e90c451f2e0bb16cc90b4e86960a35e04f09ab03ee0975d7d208ff991c08ff05a50891d3ec07c8a3540792a653076ca8b506d8467d069e1f0705f64e740593684104c274a203e90c91039d8bc80313334202d6b5970285c8da01d9bbc600e34541
  | 7, 1 => 0x3ed3e4373ea0d5ee3e9e3d9f3e0eeced3d6d90453c3132a73b8dcaae3b175ce43a12801f395f52c1395d73d239408679393070e13927368d3878e26b37235dc336e9b4de3652973f35d2ac5933a2557d32607e9c30c1874830be633530b1fb2c30166e862f4f3ae72f3605002f30353c2ea2529b2e36f3962e2d98992cdd6e902c7c665d2c46766c2b87e9732a838c252a6230c029ffda8d29d8b8d129c92c4f2931c02928e7344628da5ab3289e16f428727a44283e128927af3d69278b7ca5274327e326a7a47a268b5817264359e626041914259602d125771f2b2551c1ca24a7126b23bd7fd622e2f89f2248501021811b9d2141864720ae55402095c482
  | 7, 2 => 0x666906cc6602c52a65a0717364e9940364e4a61b63e0daa363686534630a18df62d1bbfe62ccf2c462c30789616d90ec5fd6473d5ec9c80b5e21f32a5e0842b65e0501665ddd122b5dd98a345dbf7c615c9648195c8581a55c6f06355c19f3645bb272975ba40c035a3f1ea559f7832759091d725821f3d657105f8756b3e7e054c5c3a15463fdb55432c21153fe502253ba1c825127d96850ffbcde4fdc9dd44ea8df604deb255e4d9b1f0e4cdeec904bda97b44af7ca634a1e2fb0494dc8ea491384b74842a79c474f6aeb471f10cd467018b64434ab2043c02be143438258427d6d004172c09e40777f624019330d3fbaa9753f8ec7693f61959f3f002887
  | 7, 3 => 0x868ac88b867a8758857a9b808550838c845e76be8422344c83bdb7d783b60a8a8395fa128285c69182483f678141899c80b06233809a2239801ee4e37fe70c397fbbfeb07f34ac6f7f16c98d7ea358697e59516f7e36f1407cff4c067cf068a87caee35a7ca5710b7c8e66227b87862a7b2246947b205a2c7a5563907a2bede479d20a5378a16cad78975718776d562d76981fb57679e2cb7610b79675a999bc7567283f753cd87c744c28c073fad5ba73a2ad457378819a731dec59731551ac718fe5f470b0f993708c04e0705096566f640dca6ea2cc196e295eb96df22b9e6de78ef06d25bd346bc734426a5d6d8d69944ca76889e073679e92206770f194
  | 7, 4 => 0xa454e127a30fcab5a2d7f20ba2d4b0bba2d128c4a2754b28a20951b7a113d58ea0fc03179fd19a899f73db939ecfa8da9e9860309e57715f9e5494c79e3579fd9dd8ccc79d693aad9d6834e89d4c36309d1cd3b69d1992669d16f8909cb6c4159b92527f9b78c7539b69b2ca9a9081629a71029c99d39a8b999572f699890587981dae729757991a97457b0a969f2afe96908a209464037593da54a19329b468928f3749926ace639267466c9254013c919a97cf91607a0090a7af9c901afeaa8f212ce38f1981a38efcaa9c8d391bff8d32f1478cafb00e8c3f7de58ba885288ba4d5568b41456d8afb01f28a6c67b38a4cadd089a815928959ec9e883ecb44
  | 7, 5 => 0xc67ed741c639282cc57f804cc57678aac56630fac4c92326c4106828c34e16adc19d0f9bc1894602c18604b2c1609695c11c134cc03691f8bfa849dfbf4c849dbd816734bd67066dbd57b953bd492427bc9c0c5fbc8a20bebb3418a8bb1884c3bace1b3bb9375b9fb9042b79b89a4bd5b88be143b846c6edb7abe818b78e6097b777c4cfb754e947b6223002b5cf45d4b55bb435b5582c3eb50ca888b2df2d80b2b73e45b20a6775b1c24a7fb1a32fb5b11c225aafbc9eafafa095e0aedcd46bae5f719fadcaebecac9d4b7eab2fb116aafa63baaa7b3ef3aa5056b2a975b853a964a337a9430d46a8b0567ea830697da6b39975a637c91aa4f402a5a4cde5cd
  | 7, 6 => 0xe0f8803fe0c3e70de05786c3dfcc4edcdf6a9961dedfcd84de6f68a2de096a95ddf25f6fdd6ea5dadd426d0adc9f5b07dc71d6f2dc4ef789dc185a64db8828b0db57c61adb126aabdacbd15ad9ec8cf9d9521e35d8c02ba6d8b3a6c1d860e58bd8034276d7b762f6d74b9fccd7244ef1d723b091d682427ad600ba5dd5bf832dd4eaadffd40fa247d40d082cd2f411f7d2a1eb78d2053240d202a09cd1d9f268d1b7081dd1a4b4c8d168923cd10f2d3ad0dc7e4fcfcce651ce9ae0cdce85770acdf784aecdb98a2acd3d5fe9cc669e25cc478247cc446739cb84bd7ecb82671bcb214f4fcb1e4658ca1b98ddc952a32ec77d6521c6e1bd74c6db6c58c6ac3bd8
  | 7, 7 => 0xffdf9f6affa51c9eff3d0c90fe6a0aaffb48ea22fa01c57bf9fde3c6f9ceb346f9a9375ef905cab7f8aa079bf8a2bf48f85763bff7aedcd5f766e720f6be1b59f5ef30d3f4f61812f4cad83af4959a9af48dc47df39c01f6f2426102f23eb278f1ee5b8bf0b3f493f014eba6efc08131ef55f99cee9f484bee5ea42fee5c41c7ee0f2c2aeda63b9ded853575ed145c1aed0991efeca061deec6f1ed8eab87239e9d2a346e9608915e95de944e8b96856e87e4c4ee776c717e744fa7de7014dfae6904ae3e6264571e603d098e592816be580e850e485ba91e3ce679fe293de15e243d4c0e2134819e20e9720
  | 8, 0 => 0x1d29cf891cf51ab41c4f9d401c4397801c21cf931bfa5e071b5837d81ab270b819056fde18d249fc1795e897165c07191398ef5013741cbf13172ba712afea60127e0843121250461203cd3d12034bf411aa665d1134d98b10fb98ac100673930f3fa5900f3ad1d20f0eb80d0e1ba54d0e0815b50d82bce40c773f860c5d09e50c0d30c80bfe0a830b907baf0ab35a530a7b81a90a6e173a0a4627ff0a2c15650a1fa6d6091c8009089092cb07db97c8072f7f9a06f85203069910f8068a02260681adb405dedabf04d9263804c06354048b09aa02b2e7c002364b0c021425eb0207384501dbcf08012c9525011ae94c00ddf2a3006724390028e6e600274461
  | 8, 1 => 0x3a9b4ae03a93fdb63a3de66b3918c5e237839df3375cae673740a3f8367490733665029135758c3a351f4ba5351f28e73517af4534fd8f943415ef49340a2dc333fa8a6f3271372f321af59831cd2cc2316461b0315793512efb36e42ee480802ecb0af82e8161812e5ad0f42d8fa4172d4e2c012b7606152b6edaf12adb030f2a709c1529cf964b29c14690298a64c92946da27292cd5a028f77bf628e43b1e28d33cda27dc96a02770017726be79642629e4ba254a64ef25050bbd24adcced2406283b23d66c0123d4433c22e2f89f22cbe4a521b11340209f67772073dbac1f6c42e51f598dcd1f233dd11ee09f861e7a9e281e4a28f41dedaf2f1d6cc125
  | 8, 2 => 0x5759a0dd5709eed656f6dacc56d70d6f547a381d5464510053af9a6d5398c6f2536d36bc530624a652d9dbb352c743405288adbf5259d3f651e8ca485193eedc5169f3c25148bef55146eedb4f47666b4f402cf04f3dc68f4f23b3f54d654bd94d1f0d0a4d0926484beff0934b8bd0864982a83a48729a8747aa8650479eb2bf4729fcca4719203d46a00c7e465611ed460f732745c4a49d455186bb44cc331244bce07c44a1f91243007ac44210a9cf416b83fa40fbaa51404f1c0b3ff68f7c3f96d4a93f6bf1183ef803273ed3e4373eb9d19d3e95daab3d4653de3d421e443cecc7523cc3a4413c82caf53c1a0eb13bef7fd43bec44403b860e3b3b7a38d3
  | 8, 3 => 0x742490e174202eff73f2d574739aba4d737e3fee731551ac72ddcc4d723112c2709007b3700d6a296ffb47d66ff842d26fe334a96fdeeb236fc23a426e9f6f316def1a866ddf9bf86ce1db266c6fb5386c62fde76c3fb0cc6aad1ab569a020e96990f250687be4eb686b79bd67c38335670c27f9668492776673a3f365c297b66589e6d0650d018564fe0ced63e0daa3638c7ff96388f31c62e4a82461cbcfb861c4ca0961ba2ea661aab76f611f4c9560e2837260de9ed75fdbcaf95faa0f485f9c88fb5f42f66a5f0070025ec4e5225e76f40d5d9313835d85382e5d2251fb5ccd19515c99a7b05c09abb45b642e405ab1743c5a659f515a3189ca5843cc14
  | 8, 4 => 0x92251e76916cbbed904481bd903fd50c8d6196138d2ca4e58bf9ac1f8b313f378af104c38abc432d8a80765f8a59084f8a1e349e891d8b73887fc317887d9a7e8870e3ea87eccaff878f7c00869920c38679d8ee863e8dca85d2e5c4848e733984515c62843c1303841082cd82912c5380f8674380bf2f2980761e008033a9f3800163fe7fd0a08c7f3218677e5546467e439ce07e29b6107e1a41d17cd1c3137c35fc257be224367bc5fc4b7b34b1e67b0410d47aa961167a915ed17a73dcc57a71e2597a5260d57a4a86af79eed83c79eac4a4789c2ad6775fe21d7703944876f5200b769239d87610422375a33844757c98e975799391755088bc7433b9e7
  | 8, 5 => 0xb917cd8fb91526ddb873dd03b6b87180b6ad522db5f3d32ab36f1e86b359fd8cb3415c51afe6373aafb0dd90aec60e88ae42d19aadb40031acd12ef0ac905a35ac857047ac03c689ab8d39dcab8343f3aaab0016aaa5def9a9dcb0daa8adeb37a8836763a87d0737a854886da7b45779a787170ba7325707a6c36e48a69ea38aa641cd3da637c91aa4c972f6a4219285a3bc95ada2bcd0bba1f939249f7083209f665d639ea809f79e7fde839e6b37349ddc40279d99e6009d4346a79c2db8489b2729919af4a61499f3538199e605dd98a02c33988a940b9856c76d980b978697a08bf0971576b396598bf095a5e402943c37c09422854892b76c1d924c0e44
  | 8, 6 => 0xda3e4308da3bba91d9ce1a0cd980a4dad9572f2ed8a058a1d85ec19bd76b586dd74a8cf3d744e4e4d7202886d702bf77d6324223d56e1b5dd513ef94d4029aa7d2cc32a8d220727dd1bad79ed12c9509d0a04b2ccf2bfc21cee4c0d7cd8669b3cd75390eccf611f9ccb1442eccaea0ebcb9ed109cb0bf4d2caea6e3dcaada87dca6f605dc88e04d1c7b2b977c6fce2b0c6961c3bc665ab70c5d12534c5abd254c57678aac401c7bcc3c94e1ec397ce49c32161ebc28895cfc1c961a3c1a17268c0b1d38bbffa6377beaa9bedbe46a967bd29a123bd0b56b6bc61b383bc493651bbe65413bb73ec4ebb314856baf6b536bac7e909ba6412eaba193071b94a71c2
  | 8, 7 => 0xfa3b72c5fa0434e2f83aaf27f7e6f7f4f6ba45b7f6b1a46cf65a6128f4ea3e47f4e5aef1f4d53b27f4abbd70f4a87c20f4985f28f16dda4df1551f9cf110d2ecf0fd7c3cf0cb414af02010b5efced22eefbf048eefac982cefa22a00ef463ff4ee9ef714eda38237ed4cb68ced235708ec49cb77ec02065ceb9a0147eb6e52dfeb693e5beb5d2db6eb2abf7be9ece1f0e9c11186e98d012ee955a311e90c618ae8083267e7b46f4be7919837e646e807e5b9d19ce5b3348ae4f1973be48b24f7e43e99c8e2b31bb3e2699555e1b418c1e1424fc0e052c65fe02ff8c6dffc3c88dff6d8e6dfdc66f4df632782dd4e61d9dd2676c2dcdb46dbdcae7700db22e5a3
  | 8, 8 => 0xff4ee851ff1600c5fea82cddfe02d276fdae81a5fcfd74c7fc481500fbd7cab9fb8c9ad2fb7f6cb6fa8ae9a3
  | 9, 0 => 0xfbb07c3ff98822deddcd7784d292fa8ecd087d4bcbc2a3a1c56e85b2be137c31b398956eb2f317faaa179779a31aba40a11191f49222e77090a7af9c85e9baae7b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d4328eb013f2081f13dd5d1c13d421e44343d60ba31caa44b2efa42272eaf124015d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc903880000000180e20000000d9450800000000000004000000000000c0000354d42030000000038404000060505200000019410480000006111520300001010288000000360412000000006048800000032406200000000000000800004551420000000000284040000000000000000115028800000015454200003101a104c0001d46150130000104c4048c0000d8260413000046498104c0001d4605053000072185404c0001c8605053000005841310c0000c4650413000070505310c0311d460505400
  | 1 => 0x9501880c00000001210100000c901880c0000610d5200000018d40480000001040a200000010d018800000000006103000018105880000004540a203000000005840400000590120000000191508000000631052000000181430800000006841200000001602880c0000059152000000118354800000062115203000011835480c000045514203000000005840c00000381220300000000000040000314c4200000001604880c0000404c5200000004131080000000181220300000d5350800000003812200
  | 2 => 0x40440400000580a200000009504880c00000011410300000c904880c00004350c200000010d0488000000404d5200000001945080c00000651420000000c502880000000000e100000009945080c00003540e203000001610480000001040620000000c404880000006540e203000001645480c000035406203000001903880c000000012103000009945080000002540e203000004131480000003240e20300000d945080c00004340e20000000c904880000004350c203000018540480000000180e203
  | 3 => 0x11503880c000045412200000019440480000000585520300000d5028800000060504200000011501880c000065501200000001603880c000063115200000018c40480000000580620300000d90488000000604c4200000010541080c0000104d5200000005502880c00004040e200000018425480c000000148101000000a03880c0000610d5203000005515080c00004540e2000000101018800000035412203000010531080000000180a203000018835480c0000454062000000016314800000016412203
  | 4 => 0xa04880000000580e2000000016018800000065006203000019404880c00004050d20000000410488000000610c920000000413248000000610c9203000005945080c000041504200000011504880c00003140e2000000184254800000031406200000000a03880000000690120000001013108000000058d5200000000602880000003605520000000d8254800000026041200000018c45480c0000314c4203000010104880000001040e2000000101324800000000081101000001915080c000002812203
  | 5 => 0x19504880c0000620d52000000119104800000026412203000001625480c0000058c9203000001643480000000010910100000d502880c000026055203000005504880c0000000541030000189404800000063416200000001631080000003540e2000000059450800000040515200000010d028800000035406200000018445480000000581220000000d904880c0000058c920000000d91048000000000c4103000000041440c00001540e2030000041434800000031412200000005501880c0000000c8101
  | 6 => 0x1544000000000d5100000000042440c000000006100000000032440c00000011410000000004144000000000d4103000000045440c00000010c100000000025440c0000000c9100000000005840000000008510000000003504000000000851030000000028400000000055103000000002840c000000041100000000035440c000000095100000000003840c0000001041030000000048400000000101100000000043040c000065105203000001635480c00006211520000000d5048800000010515200
  | 7 => 0x45440000000005410000000002504040000000c51000000000434400000000104100000000043440c0000000c4100000000031440c000000109100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 50 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xb060a0906080607060504030201
  | 7, 0 => 0x2518241c231c232221201f1e1d1c1b1a191817161514131211110e100f0e0d0c
  | 7, 1 => 0x361b351a34283322321d311c302f0f1c2e2d11222c2b2a29231b1b281b271c26
  | 7, 2 => 0x4746451744430e15421341403f1b112b3e233d11103c3b3a391b38371b28101c
  | 7, 3 => 0x5453331d3e1c52512d50194f1b4e4b1c1b4d4c0f0e35284b0e11214a2049481c
  | 7, 4 => 0x61281c111c496027225f5e5d5c5b275a593a220e58570e151118563738342a55
  | 7, 5 => 0x72711c70191b56376f1b276e6d1c6c512f6b6a5a1769681b671c666534646362
  | 7, 6 => 0x117d7c7b7a64114b7927781c771c1c4a76335e1c7511421c740e1c19731b1c0e
  | 7, 7 => 0x871b27546e1b6d383e4b11865a278584830e0e67821c5f11298180277f7e3a50
  | 7, 8 => 0x671c1c1c1691905f1c8f3c25291b0e516a8e8d118c8b748a37891b1b4b1b7288
  | 7, 9 => 0x1c85846b6a9d1c9c119b219a991c98976e1b11965064950e7d821c941193927a
  | 7, 10 => 0x80910e268f3c7d74408ea0829f6c8b1c275f1988710e2d37690e1c9e1c1b1b6d
  | 7, 11 => 0xa8861c299da730a6819980110e1ba59694a41ca34a856c7635111b771ba2a127
  | 7, 12 => 0x841b9f1b1b31b0981caf2240aead412a1b1c2537ac828e879eab1c1c4baaa980
  | 7, 13 => 0xb71bb61b1c1c1c760c118811251cb516271bb4355f2676b3111a250e28b211b1
  | 7, 14 => 0x22c027bf69ab54bebdbc11180eaa1cbbab82ba1e30451c11b9b83e742b961c95
  | 7, 15 => 0x291b57c41b881b80531ca01b3e4087c3c23198af35991c1c11c123
  | 8, 0 => 0xec7d14ac929c9d03ec60e1ccfcec9cdcc1c0e3838cb0ecac7c9c8c738c6c511
  | 8, 1 => 0x11d329b8c6d81ca6cfc90e1cd7d338d6d55c1cd4cdd327c70e1bc9cc1c3829d2
  | 8, 2 => 0x4ad6c91b1c4a4a27d15f29cccd4acac7380ed438db54cfda4acd27ccd9c61c27
  | 8, 3 => 0xcc384adc4a1bde1bd31b5f294a275429cbc6c91bcf27dda5d3d1dc271cdb27cb
  | 8, 4 => 0xd3dcda82cee11cdb1b5427e0d9dcc927c8111b54d21c0ecd0ecc272729ccdf1c
  | 8, 5 => 0xd45c27c6cd5fc9822711cfc7dc2754c61c5fc9cfe2c9d027cfa0ce38384acbc7
  | 8, 6 => 0x27d31b1b1ce0d3b454c6d2c91be55fa627e44ae3df1bc70e27c5dc382727de54
  | 8, 7 => 0xe4e3dd54d94a82e227cc114a1c1b82354adc27e2e2c9e619da1b1cdbcd381bc6
  | 8, 8 => 0x1b4a2982df271b290e35275438a6d3271be6d4c9ddd327a5c70e11d51cdccc38
  | 8, 9 => 0x27cd29e01bcc54274ae111271ce135291c1cd7dee0dce2c81bccd4cf54c9c7cc
  | 8, 10 => 0xb41b38dc54d7dc4a1c0e111ce8d3e60e3511cac74adcd3355fe4e80ee5e7cfc7
  | 8, 11 => 0xe3271c2711381927c6cdcd1b0e0f1c38d3cd2727c71c54e5c6d329541c29b435
  | 8, 12 => 0xdec70ecc1bc71c2929c91c3e380e29c9191c1b3811d3271c3827c50f2711cee8
  | 8, 13 => 0x380f1bcfdc270edce9d90fd8c6c7e6290e3ecc0e1ccdc7d5291bc61ce55c1c29
  | 8, 14 => 0xee8cca53827d0cdc6d7dc38cd0f290fcf4a5427824a27d319273e0e5419dccf
  | 8, 15 => 0xe9d31c4a27cd27c9e91bcccd1cd5541ba61c4a1cd6c6c6d3111c54c94ac9dc19
  | 8, 16 => 0xe1c3ed8cfe9dcc73e290e
  | 9, 0 => 0xe1b0e1b0e1b0e1b0e1b1b1b0e0e1b1b1b1b1b1b0e0e1b270e270e271b1b2727
  | 9, 1 => 0xe0e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 2 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 4 => checkCutEntry dom_123 roots_123 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 33 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 33 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_416 : ∀ i, 416 ≤ i → i < 423 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 416 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 423 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)))))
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
private theorem z8_320 : ∀ i, 320 ≤ i → i < 321 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 320 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 321 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320)))))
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

def target (x : Fin 7 → Bool) : Bool := (340282366919382547617547617058856894464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [15, 6]⟩, ⟨.or, [16, 13]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_111255__k11_aux

theorem PEqualNP.Outside.V_meta_111255__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919382547617547617058856894464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919382547617547617058856894464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111255__k11_aux.upper, PEqualNP.Outside.V_meta_111255__k11_aux.lower⟩
