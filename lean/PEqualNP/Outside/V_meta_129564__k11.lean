import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129564__k11_aux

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

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0x50fa50fa50fa50fa50fa50fa50fa50fa50fa50fa50fa50fa50fa50fa50fa50fa
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0xccccf0f0ccccf0f0ccccf0f0ccccf0f0ccccf0f0ccccf0f0ccccf0f0ccccf0f0
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0xa0afafa0a0afafa0a0afafa0a0afafa0a0afafa0a0afafa0a0afafa0a0afafa
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xcecefafacecefafacecefafacecefafacecefafacecefafacecefafacecefafa
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x500a50fa500a50fa500a50fa500a50fa500a50fa500a50fa500a50fa500a50fa
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xfcccf0f0fcccf0f0fcccf0f0fcccf0f0fcccf0f0fcccf0f0fcccf0f0fcccf0f0
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xdcce50fadcce50fadcce50fadcce50fadcce50fadcce50fadcce50fadcce50fa
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xdcdc5050cecefafadcdc5050cecefafadcdc5050cecefafadcdc5050cecefafa
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xdcdc5050dcce50fadcdc5050dcce50fadcdc5050dcce50fadcdc5050dcce50fa
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_13
def pairsG : List (Nat × Nat) := [(0, 1), (0, 4), (9, 1), (13, 5), (8, 12), (13, 12)]
def r1sG : List Nat := [0, 0, 9, 13, 8, 13]
def r2sG : List Nat := [1, 4, 1, 5, 12, 12]
def mpG : Nat := 0x3f
def pool6G : List Nat := [14349703905537]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300c0c2222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ca2c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x30e8d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_13 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_13 goalM u ys) : RunD dom_13 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_13 goal_13 := by
    have h0 : isConstB dom_13 goal_13 = false := by decide +kernel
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

end S_13

theorem low_13 : Lower dom_13 roots_13 goal_13 4 := S_13.noCircuit

namespace S_22
def pairsG : List (Nat × Nat) := [(0, 4), (2, 6), (2, 18), (20, 4), (16, 18), (20, 22)]
def r1sG : List Nat := [0, 2, 2, 20, 16, 20]
def r2sG : List Nat := [4, 6, 18, 4, 18, 22]
def mpG : Nat := 0x3f
def pool6G : List Nat := [22076467708932]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154000280028440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 23 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38a06
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x34af6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_22 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_22 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_22 roots_22 goal_22 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_22 goal_22 := by
    have h0 : isConstB dom_22 goal_22 = false := by decide +kernel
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

end S_22

theorem low_22 : Lower dom_22 roots_22 goal_22 4 := S_22.noCircuit

def isoMv_21 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_21 : Lower dom_21 roots_21 goal_21 4 :=
  lower_iso isoMv_21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13

namespace S_23
def pairsG : List (Nat × Nat) := [(0, 1), (0, 4), (2, 3), (2, 6), (2, 18), (20, 4), (21, 5), (16, 17), (16, 18), (21, 17), (20, 22), (21, 23)]
def r1sG : List Nat := [0, 0, 2, 2, 2, 20, 21, 16, 16, 21, 20, 21]
def r2sG : List Nat := [1, 4, 3, 6, 18, 4, 5, 17, 18, 17, 22, 23]
def mpG : Nat := 0xfff
def pool6G : List Nat := [23180290883841]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdbf58b338a1670c0435130c2
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa00faff00000f000ff000f0cc00ccaa00aa0000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xb9a4a8c46884
  | 5, 0, 0 => 0xad14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe60fe019fe6001ca4001f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xeeff90395c6ad1cac506f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcb852236b98739f5a7c90e0587f6a35c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 4 s ws hint
  | 1 => checkCutEntry dom_21 roots_21 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 6 := S_23.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(0, 1), (0, 4), (9, 1), (20, 4), (13, 5), (21, 5), (8, 12), (13, 12), (16, 17), (21, 17), (25, 17), (20, 28), (24, 28), (29, 28)]
def r1sG : List Nat := [0, 0, 9, 20, 13, 21, 8, 13, 16, 21, 25, 20, 24, 29]
def r2sG : List Nat := [1, 4, 1, 4, 5, 5, 12, 12, 17, 17, 17, 28, 28, 28]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [32010877862145]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 21
  | 5 => 16
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xffd2784afee28888e41c5aaad7564fbbd33d0093d10bfb52b25d3a2cade290bda89ed4e6a4e6fa879fa33eb09b89ef888cd79fbf8793e3e85eb4483a5b6aff4a4ea4f45b2d9855e71fed798607a7b25403022fce
  | 5, 0 => 0xdc9a0b92d7564fbba05e836f9655067c95e37367931e10558ff037468c6034cc872b0d7a865805667f3a6b5974bc402657a08a914ea4f45b369599930a23838c
  | 6, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0003333c8c8c8cb0300000cc00cc030303030c0c0c0022222222
  | 0, 1 => 0xce0202020cccc0c0f3303300cccccc033330000444444440330033
  | 0, 2 => 0x33303330cccc888b3333030cc88cc880003030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1880f450cae4101064189264500e8450d27468c07411008418889460c40458c07450c074509284180e64194804188204
  | 4, 0, 1 => 0x18810419007458c49450c49468c404
  | 5, 0, 0 => 0x284042014312516a1880aa1880e5550620281631011432880aa18809550c403a814310126a1880b250c40500c4032014301d00311008a88c405
  | 6, 0, 0 => 0x50c404
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x551c0d7baf2a28d352ab8aae26b4
  | 0, 1 => 0xe2b0fdbfefcfff3f28652cb2b
  | 0, 2 => 0x3efcfef3fb8dbd0090
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1c140ffffff800e3038fae300735
  | 0, 1 => 0xfc030fc178c0ff03f00e32873f
  | 0, 2 => 0x38fafcd7ffaffd40fa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 18
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xecbbbbbeec73bb34e9601681e8a74740de9ba60edc9a0b92da8a0e89b6fa207d931e10558ca66711865805667a4535ac7184a9af57a08a913c88588736959993159ce3aa0873600e
  | 5, 0 => 0xdf04d5e29d29867a6b7d44eb68219fae64e0fdab43d60cad2e4aa4b6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x12517
  | 5, 0 => 0x46
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 1 => checkCutEntry dom_13 roots_13 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 7 := S_29.noCircuit

theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55005500, 20, 28)] (by decide +kernel) (by decide +kernel) low_22

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 1), (0, 4), (9, 1), (2, 3), (2, 6), (2, 18), (11, 3), (20, 4), (13, 5), (21, 5), (15, 7), (8, 12), (10, 14), (10, 26), (11, 27), (13, 12), (15, 14), (15, 31), (16, 17), (16, 18), (21, 17), (25, 17), (20, 22), (20, 28), (21, 23), (24, 26), (24, 28), (25, 27), (29, 28), (29, 31)]
def r1sG : List Nat := [0, 0, 9, 2, 2, 2, 11, 20, 13, 21, 15, 8, 10, 10, 11, 13, 15, 15, 16, 16, 21, 25, 20, 20, 21, 24, 24, 25, 29, 29]
def r2sG : List Nat := [1, 4, 1, 3, 6, 18, 3, 4, 5, 5, 7, 12, 14, 26, 27, 12, 14, 31, 17, 18, 17, 17, 22, 28, 23, 26, 28, 27, 28, 31]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 47
  | 5 => 765
  | 6 => 1789
  | 7 => 485
  | 8 => 27
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd35b4d9fb4bc04af6e77bc0f68ee12ef4aab05fe3ed1107d9f06228d964ca10d519c998d383ffedce8d6f13ca595ee6c6c5b62fb3f6ef27b2281c99ad7cf623a770d989a56eac67a04c9b779507132590c05541905167e08ad25a837e6eb0f47ba7ea46792ac2607830b0367212bb846ee9a08866667be66081090a5b92313057c2fb0857b5aaca4f174d434b596fc543ea741d428fbbad3ca56cef364de3722f8c3b671a73d06c0db586ae09e8e6d108a4f363080a0a080478f36f
  | 5, 0 => 0x13f3514f13c71fb313b1f4da137692ce1308848d1278d2a51181560e115068d21148f9b010c051bb103f1e520fe1b2df0f6f52de0f381cf40efba3fb0ee9ff420e6643080e2932040dd5186e0d6ee01b0c5feb820c1345c70bcd4ee60bb535ff0ba250530b90a8400b332d240b26b99e0b23c34d0ad184750964c2780960217d094f5829093ec4be087ecf2c086ae9ce080a0a08073cc75e073bf2160717744606f3916906378890059dcdec0588ced1045632e104298f1e03fe57ff03f4796203bef123038ee03e03840a19032d700f030610f002b8873e0277a1c50255ed2c02540486024a361e021deda7019b442f0190c67400f200fc00da79d0000d9543
  | 5, 1 => 0x28ab9c702894245b2885774526b5479226a7cb0925f1a8ef25e05932255937eb252227b52515df97249b183d24855d5024561a6824511771242a6619232430f9226dd3b521dfffe02197667c2119fdf020d08b5f20a768e82092f8681fdc9b511fb5ca211f16c0261e6b90af1e21cb701d7fe32c1d63fe3d1d3c46b51d2275031b8521741b423d031b28fcef1b28b53f1b1f5f971ae126f51a57c3231a1fd7d41a166b8119d31ea71992a77e197324ea1808b74c17ecc48d17ab73291780e7431717da86169bd2bd1683eee8167fa05e1672b046166b61fe1592b94a1587627b1581117f15556f9715525a291522d70d150f8b9514ec003c14a22a651459bd4b
  | 5, 2 => 0x4278dac44250a9cd423e160641d238bc418ba082405b3cd4400c56d1400ad2203ff2bd143fd8b3f43fb3130d3ee297bb3eab0ec43ea0fd6a3e7856213e44a2c83d6e617a3c5b39773bc378143b602b753b51b00c3b3f91c139c0a457391f0df6391d6e2238dc9ae438dc3cfc38b7948137c0319437bbec96378c1b0b3704dea136ec37133647a9b7358d9817357d78d935780b17343a82f43435e00033ecb4c733112f4c32c418de317c0cbe3107877c30c8b6e62f3c7e9f2e8ad30a2dc7b2da2db9676b2d5762692d4aed592d2d935b2d0a17ab2cc8f33e2c4ab7982c126c032b4eb6922b19c61e2a8d530c2a419e8729989caa292a229828d5807e28bf11b6
  | 5, 3 => 0x5a23ed0e59dd4154591e4dce58c9fa8a5859df62580ab8e456a0500e566609fb56143a705612f83e560ad31955d40c205553e03c549c1d265463dcd953e168c253d400f452b11cf45231df1451b41f6751460dd9505cba9a4ff29a624fd642c14fc7e1b54faf070a4fa569b24f6731104ec2b80f4e6d9e304df92f054d341c6e4c72cea84c3224834c3151594c06f15e4bf731a54bb15fa64ad8c72c4a8ff5764a58383349f2723249e7cbaf49b56d2e49b173bc49a896b147f5dd5b47d666e446ed470746d857ee46c07aba4628e44e45bde1c045b8dec945ac6b4345744a634570b11044f1175843e253b843d509ce43c476634344a0804300cf7c42f47a14
  | 5, 4 => 0x70ccd64a7056c65e6ffdbcbc6f7eee606f4268d16f23e7886ef8b0696e78f2566e7347406e52b9ad6e31eacb6dfadde86de48cdf6d80cfc16d792cf06bc19bad6b6137156a943b576a13a2326a0382f46933e9346907727868e638f968550e5f682842126827ab4367b9313167774632675a18bc674a22f966c6b33166ac8af066174fb465d4683765c6e9d264ef2ee66353067062dc35b762cf5e0962bbb68c6218cd6e613af937611f571260f78d9a6013e9926008c4c25fdee9905fceca525fae663c5ed628d25e8731795e70b7c25e4d11c55e4ac6625e08b9965d4294b25ce5d5965c7ea9de5b6773a75b563d045ab174105a7bec765a3b7bc65a2c4704
  | 5, 5 => 0x84b029ac84931e3b846d7d548437256183f2b5fa83d721b683835ee88354490d82aca67e81f5065881c71242818dadec81589830813992ac81162d94810bd66d80b8aaf2809b275d807d3bc0807a336f804cb2938035679c801aaf1b7fff06a57f95d5887ed94e5b7eaf2d6c7eaa5c0a7e7b0e9e7e72e25f7df200e27da3e7347d8d03ee7d385bc17cd1dee37c7bae787c7a9bdb7c7656dd7c5ccf197c2d2d187c2ab3557ba260237a9608fc7a32755e79772173796bf54278e5d41878c91c8277856de7764929b97648831e763c43c87618c1107569191b75611ce67513bf9074391d2872d66d717246f5d67211ccb071f46b9571c481f271c442fe71835d85
  | 5, 6 => 0x9d39a6639cd8699c9c70c2c29c05ce629c01dfe69bc211d69b3779419a6a558f9a5327d099ba161a98c498b998bb559d98a40b269838f87b975b94c296966e0a950713259445492693a5f4da935c32ed934848c693378a7291ed047191cd274491b7bcc9914c22ae9028a79b8ffd6eca8feb91488f7596f38ee5c27a8ee574dc8ee01fa78e8d52a28e7f07338df840438d2a0fe58cfa2e2a8ca2a0338c91bee68c8a2f2a8c4ddff88be0e7d78b58921f8b16f8948b0f419c8addaa108acfdfff8a5e3c728a2b1b5789debab5889e633e88974bf287cae34a875839088714730c86f8804d86ce30bd86c2a6288665757d8656418f850912198502f7c284ddc648
  | 5, 7 => 0xb02bfc53b00ebe32afe6ce8bafbd5845af8f8683af1c1317aec5531eaebececdae53f6e5ae310336adee537badb5a750ad6e6fc9acb1d505abc603caab75fb26ab66f537ab3db8faab2bd1a8aafb34fcaadcb08baacb84e8aa8b7b4caa6e3679a9efa973a9e72701a9a9992da843525ba7f09757a7be08e7a6c65d3fa68b6779a676b680a6561068a5c0e79aa4e75a75a4e09b55a4d82e24a4ae1f1ea3dd0af1a2fefc71a2ccc811a2cc2e25a2825281a1e68f7da1cfd49ea14070aba11d53f1a08cc1d1a02c6134a004dc7c9ffd09e99fbcb6859f74e08b9f40a7809ef4cfa09eb332a99e5b2c2c9e36c7f79e0b87b69dcd318e9dc496719d80c56d9d6d196d
  | 5, 8 => 0xc3efd066c3c464e5c3c17596c3a5add0c3890437c34ce748c322008ec31cfd97c2cfb463c2b00334c22cd881c1da0eadc134c6e3c1103d6cc0f01cf8c0ce648ac06f16f2c0545e28bfa4d19cbf7e3ae5bef02a58bedbc12cbd0b9a43bc9b8d81bc3fd82ebaffe514baf6ae0fba8676c9ba4ec043ba1b872db9e08ee4b99fe0b0b93713f3b9337483b8f3876fb7a5560bb78a7be3b751ec20b74270eab72b1eeab6e54a9bb6d49d72b676c2b5b5d632f5b5213178b5003d8ab4bb71b7b46a0951b469d263b3d68d38b39a2220b34743a8b3335c9db31b89dab2fe1068b2f5c4e7b2c79f6ab2780afdb25b7b42b25abc9cb125ec66b0d0df91b0b33733b08ac90a
  | 5, 9 => 0xd8c9961dd87b282bd7f1f4b9d7cc9c2ed7cbcd18d7a11a85d687d2bcd55fca90d4b8baa3d392fbf9d354336ad34f66c9d2d1f7b4d2a22cb1d28a21bad20b94b4d1d41b05d1938d8bd0d4d667d055214ed054d8f1cf9f5304cf93b581cf38e708cf34a042cf18a6b9cef2570ecead46cace8e918fce1c5171cdd7bbaccd56b930ccc9b89acc9550efcc91c2a1cc854d91cc546fb5cbf5e3bacbaf6331cb031d2ccb02cb72caca33aeca7db2adca59421ac9ad2faac9abd8c1c97f2c39c91aae27c91a7ac5c8ed4b0bc8e507bec8cca2d5c8ab600cc8848031c86482d0c7d96873c78af7dcc7720693c74b698ec717708bc6e7692ac6af709fc588cabac478c67a
  | 5, 10 => 0xec1085feec0e4c9febdedac5eb366f15eb2fc006eaf95f0fead18594eabac898ea551263ea132764e9cb65cce9a4b474e9a1c4bce98d9436e8fefd24e8b330e6e8850d4ce7b966b8e71966b8e6ff1759e5b92d2de5906166e58c60e0e55797bee551368de5295faee4d6d31ee4b4aea0e46cd8a6e46c5984e4251acae3f13229e346af2ae3119fe0e2d4a5fce2c1c7c6e28cb20ae23d09c6e178763ee1607c2ce0d5c46ee0c038a9e046be8adfa32022df6ffbd2df58db94def088b3deed7345de61ce18de0354d9dd7f0300dd6ce390dd5e756ddcfb84f1dc3a47a0dbd50c59dba30596db705ae5db22310adacdbff8da79f1f9d9e0d7fcd988faa5d943ef6d
  | 5, 11 => 0xff3fa190ff2e150fff1949c8ff092a8afedf6901fea3bdfdfe7a4c62fe6dc03dfe568b57fdddea48fd5df93bfc5fc052fc0e7ad8fbaf5b95fb9012a5fb4bc04af8d8e1a2f858ae06f8290d25f7fc69eef7f48694f795ed2df72cb33ef6d69f0af6c8ac77f6a5c12ef61150fef5c5698cf4fc35e0f404343cf3b25c2bf3991ae2f37fbd65f22f3d77f228da10f17c41b5f0c30e92f0bacec3f0806e11f046b8eaf03458f2f0198eb6f0150e22ef85ef2fef8018adef317dcbef28a0c0eeed0e64eea19148ee25eacbee2106d3edfd1847edcfa220eda95144ed8d6668ed83c20ded398456ed1501b1ecc1a277ec4a8144ec215ecd
  | 6, 0 => 0xa232dad0a191dda09f7608009f00a0d09a0ff5b097ba03d0965a49c093ec4be0931c3b80915bc0308f30ec908d8769f08beeedb0891ef21082f08e208265544080ea58f07c8b25707685c720752e6ef072fb00806e6a5d106c052ef0696a89d067df88f0663b02406525fae063034fb06289bd1060de897058920430578eca7057047e90566110605414a8e05346cec051c014404c01d7304a0b5f2049871030496729d045268b8043c24ca042f0bce04255d1f03c88ca103c6217203c1d05603bef1230371216d035f4dfa033350e5025ffa9d025dc5c701eff17a01c0ae8f01b7415d019c5a75017db7bb0145c582010b57ac00e9e49100da79d000a4bc75
  | 6, 1 => 0x12ffbc4a12f835ef12ec640d12b9fd4d12b8615112a8ee771286439112564ce21226d3f21217c97f11d18ee211b0f68811ac64ea11a013d9119299121171800011427c76111ab2191100917710f82fb010ec3fbf10e9d43d10d02a8710bb40041085d3c310273c720fe263470fd2868e0f690af50f4735f20f38d8d30f0e4fc70f0d163e0f0a69570f054af30ee251b70e97e0e60e2dfebe0e2932040df4d7b40dd9bcb30da5da0f0d94723f0d7021030d6be9a80d5e3aea0d47e7920d02b7ca0cc8408d0c94b33f0c5fb18f0c57b3560c52a6490c3ac9150c14f5d50beb50910b4b2d6b0b26b99e0b065d900b04c0d00af8c57c0aea6c850ad9dba80ac433dc
  | 6, 2 => 0x1b8521741b793f451b792f7c1b6f9ca41b4ac88a1b3ab03e1b12d3491ae126f51ad11bdb1aa6397b1a7ccf611a6c6a671a4a54ff1a166b811a0e1e0119e98d6119cce36a19bcad5319956997197bee94197507f61971cfcd194e4f4f1943591218ec160a18e7cd6b18e61e4318dce77e18afffba189066991813da52180e40ae17e28e2a17d8bf0b17972aae1792c8a71791d09916f24c1216dbe4e816c05c3416ba8e6c1698d232162a946a1605a75e15d708f515b4877f15b1772f1585c5021560a95e1542f2b8153979721501ca0a14e17f6b1434b78c1434993814334030141be86d141bd57513f6e81613f09929139bd2e7137692ce13737d601359a394
  | 6, 3 => 0x243c5d7924360279241cb7b2240d8b8823d2dba623c760202346e14722f7a82222f6327922e05a1222d6efac22c71ad722c5a1b522a99ccf2251485d221a68b12200a8ef21fd217121c6893b2180da6d215f04ed214bc1e1212704b42115b8de21109d8a2104986a20fd10f420d08b5f20a768e82092a6e42075e4d5205f4d0c20462c59200ba569200ae3ce1fc5c33c1fb5ca211f8726571f578faf1f55dfec1f33bf081f3338981ef2cb391ebd8cb71e8bef141e60d15c1e50a10f1d8a038e1d85073f1d7d509c1d58128c1d39514a1d153ea81ceeb5ef1cebad9e1ca642361c9ff0f71c9469691c6b95021c2455471be11d8c1bde9b1f1b9dc5711b8933b4
  | 6, 4 => 0x2e46c0d32e440af22e307bf72e143e5a2dbe63ba2da2906d2d7ff8962d56fdb32d2a35522cd9fd672c9a21ca2c4aca1d2c3561912be711222be5b4f82ba71cdc2b8bef982b5199d62b4eb6922b25634e2b0f472d2aeb8bb02ae745dd2adaea472ab1f8be2aab4cad2a7947692a4be9df2a0db92029dd6fcd29a3fa6029219af729215307291f354b29141a62290e10e228c0a7b628a8ac5c28945ace285262062806214e27bebc3027ba270627a809952788eb8b27187daf26d4a99926b54792269c9586267c5f242627e4cb261ab9cd25e1205725bdec5625825556254918ad2515df9724e9217024e1035c24df474624cb56f3249b183d24818a182442023a
  | 6, 5 => 0x391c7cb838e9325f38584ab238386ec038338c05382d3c103827b2ba3824e1f737d3d8fe378c1b0b37892bca377fa5fb37540943373ed04d373e915936fdabe03691b31d3673b3243646b8aa3628c2c03625859835f5a7f435b5e6c5359c7ee435780b173515855534e36e3934d8e9653482e162346a6f5334542b6534333bdf34304f9f34073bd233eec38a33be143a339fd5cb33752c43336caaf7335edb3a3315315032f3ca5832d0437e32c91370325ff70832519b953235091b320ffb4d31f5e56f31efdee7319d99df313b98a830c40dcb30ba677330adda623057c0012feec0c22fa473fc2f587c532f0b3d8d2ec602422eb3570b2e9aa8242e71161b
  | 6, 6 => 0x42ec4d2342e8a1c54244a0e2423eedb741f4ea3641f0a53841d8989441ae5c734188c1e541736cc14172ab2640dadc7f409afff040715aac406e59363fd9bb9f3fd684e43fd137863fc898b43f9cf6c73f779d883f7076a03f40ca6a3f3e42403f0f42f83f04b6753ee601e03eb4bd733eaa30213e7614283e67f4813df8dc6a3dc91b5e3dbe02223dacf2873daaf50d3da4bff73da0d34f3d8ece203d7199d43d5453633d1eaeed3ce5d9513cbda1333cb171303ca4834a3c9cfad33c94afaa3c7656ab3c5ca76f3bf165523bc2d1793bb685e83bb221af3b6583fa3b0cbf523acca65b3aa316733a33b4c03a2882943a0388bb39ab2092395e67b739589ce0
  | 6, 7 => 0x4cfc48ec4ccbed3d4c932dca4c8ec1674c8880ec4c72cea84c6898454c5fb0ae4c5353084c4e72ea4c2ed2744c25c57e4c17dab44c079e4e4c06f15e4bd22be64bb056664b36cd4d4b0b41fd4af9d0e34aa9d8a94a891a5f4a0d6c9649f33c6049e7cbaf4985108148fdad4348fa91e048e61d3f48dfc76648b79b02489b10c64889b41948795b6a482544d747f930a847ad376f473cff1747324908470d064d468606aa466123a24632f94d46261df445ca2aa34590710a456bffb4453ec324452a050e4489945a4480a84f44686d62445f6f7a445df9d14426b100441f3da143f55cf943dfabe243951abd4393205943664e29435ad26e433e56724319edeb
  | 6, 8 => 0x56d233c656cb950156832b8c566609fb564c935655fce6bd55dd411155b299f755a81a555598a5ec554f6acd5547573b550d7fce54ae9da654206d4c541ed8c053f9558e53f2884953c3664f53be982853ad8950538c6ae15382dcac53478b6e534617a15334a87753322eb45316b39f531539a852e83ce4523afdea521df873520444a35200147151f95b0e51be297251aefe8d5171b7b9512422d950c9518450b0460f50a60a2b507304e5506f222b505e32f45051f0284fb8bdd74faf070a4fabd24a4fa569b24fa4d6cc4f673f164f6731104f1b7b1b4f1921214efe760e4ebb23634e94281c4e52ed854e18b1994df92f054dc7e76c4d88207f4d0299cc
  | 6, 9 => 0x5fa419185f95e9465f681a325f60a3c25f4013645f25078f5ef01b2a5ed25ea95ed199525eb2aebf5eabd1f45e81a1185e10735c5dfd86045df753aa5db524615d91efa65d8a2b5c5d6197275d5fd87d5d2650f05ce091215cce308e5c865a945c48d24e5c2e13b05befb5145be3b72f5b94dce95b921d9d5b80af095b7ac67b5b0f668c5ae5dcc15ae4feb15adf94395a288e6659f6b9fb59f696eb59e8fc7159ce329359c0120a599be9b2595e5af25920724f5920433558fa5a8e58f770b158ef21d358d652b458c2679458b1525d588fe458588eb700585aac37582b701f580fb53357c0103057a41dad57a2a2bc579754e8577b86cb57715f435731a6be
  | 6, 10 => 0x68d4455768cb0d7368c5e9e468bbea1b68aa5f78688d45ed6874cda568650c7168281ba967dcaf5867d54c5367d1900067b21269677445a167674e6b6764071666f5d4c366d4d2f866c44bd666c290d066bb133666b42c9866756468664208c6662bd7b865f0a66865c9958b65b193486594f8d2658bf4f465868292657b65a5656c93bf6568c27d655e10cb6501c49264d5fcff64a6390c63fc720b63db7e1d6395b1f46352a3c0633877d862b6f13062446dd5623f718661e9703961e8526361d8d64f61d0f77461cc5aa061b03f6d61af84596169b13061534b9060fdee8060e3049660c0382e60a891c260439dfb5ff03dda5fecd8325fd200bc5fb4c41f
  | 6, 11 => 0x735aedcc734be3597331ef827316c80a7308fdf972f94ceb727696507234ab517217d8af71ede9d371e4d2ad717242037128548e70e1439270dd6c9770b54f406fc5ad996f71e89e6f2ed5236f23e7886f0dd68d6eeed1cc6eca9dac6e9e93776e97da146e89188d6e708f1a6e6c3f6f6e3765ca6de7fdbd6dd999856dc7af426db906d06d39f33e6d1f6a6b6cb199c76ca34cf36c51f2806c4f30ed6c26ca016c12b7dc6c10cd336b9f7b706b4d37b46b36c96b6b2c2df86afab7366acf0ae56a694e416a6259386a4fc4256a4e82cf6a3262896a13a2326a12f3c86a0382f469ea225669e3119969c608fb698d0c2f693a597a6937535968f6c7c068ecf1f0
  | 6, 12 => 0x7c7bae787c5d3adb7c43110c7c0e738a7be04e037ba6faa57b6fff137afe53b77af0c72d7ad3bdc97ac6224a7abf87967a7c5f5e7a56e92b7a32755e7a26226b79deb1d779cfef9c799dd880798ca74e79772173796a729a792fe1c6792c581c7924d99a790fcc1b790be50578adaaf87824af4278147fc577e0dc8977d4865677ccec0c7733173c771a614f770d0514770aa11376f5879e76ee757676e31f02769c8163767716f7767260c5765e9110762d858e7627cb1775fa74d475a40bc0757e6a6475611ce6752a84957525a76174ae343974833b717480d3d0743e165d74391d28741a05d173ed673373eb4b3a73e5e82373a7b608736c0bfb7368a1d6
  | 6, 13 => 0x869c57708642b3f2863508a886202099860be58985fd3bc785d5d25f8572c45d856a29328508766b84e3e5cb843bd4ea842ae0e783fb34b18370973b83409da7833d4ca783311a81832b4f9e832851d28320c26b82fada9482c7a15782abb2fc827ee24d8261afec8227ff8681f6ad4781f04f2081d69f5c81c2b0bc81ba268981a0439881990d4581549f8a814d648681484d4d811c8b778117467280ffffc880ddd3b380abcf99807d3bc08070fc6a7fc4196b7fb829597f95d5887f19283b7ef39ffb7ed609b17ec4255a7eab3e337e6dd5ca7e4e035f7e006d167dd934a47db5bc987da83ecc7da39ca67d7ddd9e7d3134ca7d2de5647d12b4f97cad4956
  | 6, 14 => 0x8ff137948fd3bdbe8f9570a78f8ba20a8f83c5848f7dc7218f3c5aa48e91f7428e8731c38e7130608e6481688e3f7ac88ddc18d18dc8b3d88da3f5398d19ced28ccffa6f8cb4ff0c8cabab228c8fd1b38c6e88258c5695ee8c461a4b8bf7695e8ba6bf108ba1c1528b8d50d28b8cff4e8b53ba8a8b2dd0538b2aefdc8b1189a78afd054c8adc2a548acfdfff8aa5ce2c8a9281028a23523589f8d20d89e73abf89c874a889aafe85897914a3896ca201891a9e158919d9c18915e10888ee81b488c1c1b288bd056588af4c39887fc6ce8868df9e8861c4d588526af6883dfa7687dd2bc08781dacf878089a38720ad668703813086ee49ea86ed849386e0acd4
  | 6, 15 => 0x98163417980a584998047015978ad15f9785e30f97723ccf9716b1ad96ec568f96e9d2bd96d2e5c896ba7eb896a08266966c79cc960b80a895e579eb95d4f21195c3d849959e892d9578d28c9572b4e8956469799546acf8953c154d95298c72950771c094d78f7b94c2b52494b3aab19492f5149483b4029461285e942d19c8940dab1c9408694c93fd2d4a93de5da8939c72a993800c33936bf54b9348193993173b5d931595fd92eaf62692d31be0929d9840929678d7924fe6649223d5e391ff9bec91ee814d91b2ef0f91ad2c76917ff443914d98119108dd3190df6b8590b151ce908c962d907cecb490759de5906ac0ad9031bdab902dcbfa900a9511
  | 6, 16 => 0xa1ff370ba1a57486a1997a9fa0d7fc9ba0b35420a0acd41ca096d74e9ff071979fee74229f66b86a9f28d5439f1172df9ee91bf49ee863539ebbb04d9eb86ca49eafe0af9e8f67d69e7a7c519e612fc29e37399c9e19f32b9e1510ae9e13164a9d8340fb9d7cd1db9d7373099d6c43149d5a4f729d4bf3ff9d4921479d3ca2d59d012b5e9ce1902a9c9edf3e9c8c6f529c7f0f729c6f21de9c588e859c35f1129c2be3c29bfaa1d09bec4d679be1e5189bc5fa859bb4bfdd9bb4ab1b9bafa85c9bac9a199b5c9c6e9a59b1909a567ad59a0a004399fb6a8c99a901a8997d9f7d995bcc949934b3649928568698f1d36a98c20b4498b3bfd5989ecf0c982aeafe
  | 6, 17 => 0xac7950ffac2a2110abc03602abb16684abb03f0aab6b2204ab68b1a0ab303c00ab06af3baa61bf93aa4acf07aa2eda8caa24ccbdaa226dcaaa187b12aa0f5366a9e72701a9e39ea7a9e05a4aa9839c6ca96de4dda94d20c1a9495b66a9462b81a8fc8faca8d25e3aa8c9fb9ba89d62efa8363514a802226fa7e004aca7a82baba78f0814a742fea4a6f93009a6a6ce63a6406267a6319f7ca5d19baca5d11e0ba5c28b0ca5c0d258a5bc125ba5b4c229a59d6edda562fc09a5239999a51e45d4a4e4dd69a4c68ab7a4943875a479261ca46ad70ea3ae418da38c0399a3650b98a2f9515ba2f36650a2dee3f7a2d8c3c8a27861ada24aecb9a231298da20ef659
  | 6, 18 => 0xb41bdfa3b3b209c1b3848d44b381053cb36f17c4b36b98bbb34b1311b33fcc0eb32af961b31a485ab3116ecfb3009db2b2f11a8db2780afdb214bd4eb207fa7fb1f8dcaab1f45d85b1d1db1cb1b84a33b19878c7b194ffe4b15229b7b143bae8b138a4adb1223308b0f079f8b0cb377ab0c3d634b0b83a2ab0b33733b0b0bd70b084cadfb07d5c4bb07cdcaeb0717212b05d3702b059e5b7b0328fe8b002d1d9afe6983fafc415d6afb5ba63af621250af59c7e4af58523baf1c1317aebc3a59ae83f61bae81962aae77d74fadf59f28adf1bda0adebc5d9ade2fa2fadc1e8b4adba73dfad99ae17ad8eaf9ead68e3cead63e0d7ad33b513ad18f2d0ace23b4d
  | 6, 19 => 0xbc50ed65bc0693bebc053770bb6d5d4fbb36063cbb332932bb0f72afbb02a347baecf2ccbadd0adebac393ecbab98381bab02339baa62ab4ba240f09ba1b872dba13798bb9ec8cdfb9c3fe32b9b88c03b9b34a3fb99cf09cb99bdf84b98e8086b95bbb56b8fa0bc0b8f3876fb864cac8b81a0551b81747b6b8064da0b803f3d9b7c8edd9b7b3b732b7ae5bedb7a3286bb79d9c70b793f47db790d9c6b74dab72b7310097b7065085b6cc30d1b6c68947b6ae09a1b60a4000b5fd69edb5fabc6cb5f80412b5f5b0b8b5f4294db5a43113b5860177b564f4a2b5624765b545393bb526a223b5213178b5003d8ab4eee7b7b4cb9a4db4b10ff1b4a2ef1bb48a7366
  | 6, 20 => 0xc41e0c58c3d0ab1ec36bcc95c3515e62c34c6869c30d3bdec306ddf2c305114ec2e817d0c2c539c5c2b303c3c2adf22bc251d361c232085ac1eb9f11c1e81418c1da0eadc1c38e48c1c2189fc1a8b600c1a38aa1c1a21ea2c1659eacc15dd4f2c1570373c13b0927c12d900bc11dcf80c0fb41e9c0baba4dc0b5dda2c057416cc056389cc04cc093c026438ac01c7639c0067883c005b32cc004eb12bfb5baf2bf8e2810bf81ba83bf55ea1abed78b8fbed6c9f4bec30c54bec1868fbebff4acbe517a0fbe24dce1be09b4eabdff1ebebdcd39d9bdb6cc26bdb4f801bdb4a4bcbd629839bd2cb782bd047297bcc463c6bcbf8980bc9688f7bc85077dbc7024fa
  | 6, 21 => 0xcdc2b693cdac7337cd3a3115cd39339bcd1c2f1ccd0ff118cd0485f0ccf44fc5cc75139ecc6e2d00cc6047d2cc0324bfcbb28be9cb975ab3cb8cd0f8cb795abacb621b9ccb370373cb0dc3f6cb031d2ccafd1207caef72efcaa7c88dca60e90cca5afc2cca52abf7ca4256e5ca210bcaca10c0f8c9f619c8c9d0813cc9b771d6c93a6d6dc936b8d6c9192637c917d005c909662dc8f6e205c8bc31c7c82593c0c7ed392dc7ce52e1c7ca89f1c79a72c0c791f98ec734a526c71c8981c7026426c6e9ec34c6cbcbf0c6a4dd9cc66432ecc64bf349c5fd9e63c5cc6c5ac5cbfa1bc5c6ff0bc5b6bf5cc5876883c57cf72ec50f97f7c4abb28fc48378e5c45b51bc
  | 6, 22 => 0xd71220f7d68e697bd671629bd627bf71d61e0092d6089645d5e24e13d5d34023d5a5dbc9d5908825d54e1fabd50d4c32d5065664d4fa7943d4f07d9cd4b26b4fd4811c31d47d451ed4460c51d431abc3d40eb823d3e09163d3b08606d3a4cf8bd377850fd37658d0d36f260fd34f66c9d3229a7cd32203add2ccdcd4d2c3a9b8d2a2a0b3d25e5f80d1d7174cd1c6b230d1bfb07ed1ace1fed0cac924d0bf6d1ed0aa9e98d095f729d08b4785d058c2fdd0331386d02401b1d0087832cfe24645cfd34420cfd2ad51cfcbf3eecfbd835ccfa901b3cf82a97bcf6bbfd2ceed20aaceddbc7ccea1a506ce9f394dce705a22ce5cfd57ce32d042ce03a998cdd723b3
  | 6, 23 => 0xe01fffcbe0120207dfeda4b3df821d39df66f12adefe8a3edefb7597deed7345decda510de982a44de8c3212de666465de4442bdde0cb090dd93eb79dd9154b5dd53e30ddd32d779dce55545dcccb703dcc4c290dcbeda5cdc7dd100dc4a2e23dc333da7dc203989dc121738dc056396db71ee7edb5aecaddb2bc58adb1c88f3db13ea21dacfd239dacfbdf2da89d9f0da58f374da250c32d9d43574d9d40ba6d9c0029dd99584f7d96f8400d96e14f8d96d9faad96697d9d95e321cd908a030d8f0e129d8c1dd77d898c7efd8344ba8d829a178d828268bd8239297d7f97c5bd7e00117d7d9ff22d7d1a5a4d7d09b3dd7b7651fd792aaead76592c4d72430d8
  | 6, 24 => 0xe8bf70b9e8a49d1ee8a2cb88e8a29736e868abd4e80a975fe7fcf376e7c67806e709ec39e7016fa5e6f376d0e6f2b535e6f12afde6d18551e6a8545de6a6de37e6775f4fe66fe3d7e61b09ffe61a10e0e6100aade5d8ec73e5d3b07be5c6c961e57e7cefe556e9ace5514195e54d7817e548a2c3e5307e86e5059a75e50174b2e4f5e479e4e4698be4d98690e48154ffe46ce6ace46cd8a6e464cb04e447e113e42122b1e415909ee402c21ee3ee4215e349d21de2f1a3e3e2d45d72e29a5e7de21a3f52e214b9b9e1e46545e1e22b3fe1d4951de1a48a4fe16d7a84e11d824ae116bb79e0f83345e0ef2bcbe0c63a42e0bc8b5ee06fd294e05b7550e04683fd
  | 6, 25 => 0xf054e802f009246eefcacb4eefa98263ef96ad97ef96982cef85ef2fef85aec2ef800749ef4cd18bef317dcbef1032abeeeea407eea19148ee8b9605ee7932cbee3f979aee25eacbee259996edb6f9f3eda2a1ffed7f6f3fed7a9ed4ed6aec17ece2f8ceecc16aacec4ef7f4ec47bcf0ec3698d3ec16e3e1ec1085feebf3701bebe2276febd942f1ebcd8e02eb9be386eb88d322eb633606eb5aa78deb523aeceb4987d9eb3170c3eb2cebe7eaec09c3eaeab69eeaad2e7dea9e120cea712d85e9edf865e9e36613e9df7989e9de03e0e9ca96f4e9b3e61fe9a5969de9a4b474e99f47b0e99d8a4ce99cf978e9721450e9371a0ce9148542e8c43fbee8c12fa2
  | 6, 26 => 0xf77033caf74a156bf748ff19f6f65b19f6ed66a5f6dc3d9df6c3ddf8f6bee1d4f6b5e703f6ab19b3f6a1177af68c4563f67ac6d2f67003d3f6430541f63058a7f62828bdf5f30ef4f5e8ac2cf5d07524f58854ecf58640ecf535d4def52bdc59f517a149f489cb05f47e801df4621271f449afd7f4209027f414322bf3d1b21af3801733f372e982f36a77b0f338b215f333b5c6f3331f2ef30c7d86f2d7842af2c5b2b4f2c53bb4f2b5ba17f2b559e1f2b40e1df284726df27c52fbf25dd225f2544bc2f230784ef217995cf1e8a254f1d35d17f1c88927f1c55a6bf156cc1ef13b3dadf13a74a9f137e23bf133bb46f10dbaf2f0d02ac9f09a22ddf0985d58
  | 6, 27 => 0xffff9b07ffe3fa89ffc8065dffbf9deeffbd0d8effa89875ffa4ad34ff95499cff8c1e54ff66e384ff401c19ff2e3ab3ff0e6f6bff080386fef91c0dfef4b794fed8b612fec9255efec2dfb9feb8be58fe96cb13fe930854fe80aa45fe568b57fe400110fe31e2dcfe0bf98afdbc0150fd90d141fd6ab407fd1e2e4dfcf3f22cfce8d9b7fcd46f98fc8563c1fc2b0dabfbd848e7fbc0baccfb6ff64ffaf7c734fae231f1fa706788fa3008b4f9ff83f0f9fc6be8f9fa532cf9d2e8e6f99168d0f93e7223f9386295f9269971f8c02d75f8a656a9f8584b56f8514c68f82a4118f8070586f7eae06cf7c91738f7bb07f9f7af5776
  | 7, 0 => 0x24daf21d2311a02022fed1a022f48f8c22474c8e2200a8ef21c6893b21a8620b20f514d6205f4d0c1fe940211fc249c41e69702e1e50a10f1e2ba0b81e2551cb1ceeb5ef1c4c82211b8aa26a1b7735181b578f6c1b2ce8521b25f3a91b0173181ad5fb6f1a79258e19ef57cd199f5f93197bee94184e1a8e1843313c1773a9691701e541162c9838162a946a151f252714e17f6b13737d6013622b7012d00b3f105d54731058cbbe0fec26080fb522fd0f837eb50e5a15c10d0dfe170b9f98b20a03e2b509e2bbbd0974d4bb090f6918090d6eb408088c37078efde60752e6ef0728aace06257e5f0550d33f042f0bce03732ac50325436800dfd255001d64ce
  | 7, 1 => 0x46261df445f78a1b4543d86944e04f8d4490575344686d624428d30543932059431efabb431deb0143184892428d03544207508d41fd8d2041cff5134188c1e54119170640b192b84043c9fd3fdbc0b63fd137863facc3b93f4a3df73f1826db3e9f27f53c94afaa3b1e5a1b38df2825372727c73412286f33445ff732ab71923216e1eb31c1c2363161aefe30b117c62fe39c9c2f96325f2ec78b8f2e71161b2e0794482d2c60c42cde55712c5545952c4f21532c3561912b7ff88c2b00d0ed2a7c12ed2a4d930029bbdef92941749e29014be228b679ec289999ce281e720c280cbdec27bebc3027b9bfe1274b45cf266c889d25bdec56251e67732515df97
  | 7, 2 => 0x69676b8f690651f468b659ba6894e69f66bb133665894a34656abff2648bc13a6432baff63f4caac63bbb514636bbcda62f7203662c36fa262446dd561b03f6d6011f9b35f84236f5f247df25ef517795e5072d55e2e0e305dd68d6a5cc2a3575c5b1f095c34cd135c2e13b05b4f406c5b21c40c5aa3dacd5a9c45fa599be9b25915558a58debd5458c267945876b19f58654481584d6a3b5767f31d56c7e66c56832b8c564c93565606e48855e50f08556b85ef551e732d53b9c92351db39285171b7b9513ae4334f6731104ea7eb694e94281c4e0ae47e4dc3a3e64cee56dd4c6898454c67d2ee4c17dab449a52f424975830c47dfadaf472264c6471a91f3
  | 7, 3 => 0x8bf7695e894af97988a81302887f5fa987cc21bc8765ed6c863508a885a091e58508766b839f2b3c82dce6948215fd6d8140b06480abcf998033d1dc7f95d5887f5bec7e7f162ddf7e6dd5ca7e190e847e17e89f7d809bfb7d5c793d7d2e058d7ce14cc37cb1f2f17cab4ef27bec58c87b72526d7ab5bcec7a04c1c179cc812e79238a6e78a547bc7891b3b877a09d66778f0ba9776eabe0770f4e3f764585d575ff193a75d434127560e69a74efc037736c0bfb7308fdf9712a8d65704feb47701649ba6f92c96d6f54f8096f367d346e312aad6e1e5c2d6d5a53076c18702d6c05b0166be726d86be43cfb6b17bd386ae1d4516add4a6469f37477696d3037
  | 7, 4 => 0xa9e72701a99b710ca8c42078a86bf23ea84eabcda7d24483a7b7f99da78f0814a5a6b4aca468a341a45b0436a385b72da2ce3168a25fa3a0a23f10eba23928b7a1cb2f68a18c6593a15a2756a0d53b08a096d74e9fd341cf9fcc52739f4e83cf9ee863539eb86ca49ea754479e13164a9d7cd1db9d5a4f729d4bf3ff9cf4740b9b6916489a7d73b99a2d7b7f99dba3bb99c05aac990f53ed989ce8d7981c81d197d8addb964b5a8895d2cc11959813a09546424994c2c69794580ad7941bf36193b7475f93788b2f92b47f7092967d77925b8bc49241ef5391863ebb91223d3590a071369069c14a8fe463b18fd54a878f9570a78dd2e6d98d14c11b8c461a4b
  | 7, 5 => 0xcc603af1cbf846eacba2ea2ccaea9644ca5afc2cca3a6bcec9ea7394c9ccb713c9b67325c7c55438c70ba5d0c6adaa0ac685a607c5375be9c4ba6a74c4821a33c41b66cbc24ebdf3c13b0927c0049087bf55ea1abec2c28cbdd900b0bd355654bd32e713bd299b96bc666fa9bc20aa84bc0693bebb6d5d4fbaa62ab4ba91efa4b9f8ce78b98e8086b8ac05aeb7f6a156b7eab974b762f0afb74dab72b6ae09a1b5e349fcb58372c9b4ae3198b41bdfa3b366aacdb331484eb1734439b1419ff1b066581eaf69b01eaf59c7e4af58523baf19960bae36bc5dae051815ade2fa2fad5db9eeace40d3fac6dc52bac6d0390ab95585aaacb8ff0aac2f11eaa213212
  | 7, 6 => 0xee994bf8ee3af611ee32119cee22fab7ed2257f0ec4ef7f4ec16e3e1eba23326eb6ff03deb523aecea902df2ea5995a1ea290f74e95dcf15e8df144be88e01bae8416932e7c60b1de6a1530fe67ee6c5e631ca24e5c07ab4e5514195e4fb2e48e4063d6fe2f6cc52e269044ae214b9b9e20eb7c4e201eb39e158e97ae05b7550df155b97dec5635dde666465dc6c9a6ddc66beb4dc0e4c9adb2a61e6d96ae784d946d8ecd8f0e129d8d3f1efd8344ba8d6950074d55cb1a2d4876499d36f260fd1cf2b62d122345cd0acc847d080abebcfb7b15bcf291408cecfcd40ce900a5ece7fd506ce6c23d6ce52c4facd96d6cdcd39c9f0cd3587facd2be1a2cce2aacd
  | 7, 7 => 0xffbd0d8effae031bfed8b612fe96cb13fd9f3052fd6f68affcf9f456fc6db732fb6ff64ffb43d8d8f9818a2df96e2178f93a33a8f8267fbaf80397ccf7af5776f760da4af75132b1f62828bdf53a7fdff4d2caaef414f67ff414322bf3d9f264f2d7842af1e8a254f12017d5f114d409f1063df3f0c4dbcff0bec9aaef882dceef362d54eefb8f7eeeac7819eea19148ee9983a6
  | 8, 0 => 0xea902df2e39fa026e269044ad5d7a2ceceef2316b98e8086b762f0afb41bdfa3aacb8ff0a78f0814974979bd92b4184b8fd54a8762f72036599be9b2569c8b90564c935634b0cb8f317ffe712c356191258c480e21a8620b1f16380d14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00f0faaaaaaaa33333333ccccccccff00ff00f0f0f0f0ccccddddaaaa5555
  | 0, 1 => 0xf0f0f0fafa5afa5aa55aa555a5a5a5affff0000cccc0000a5a5a5a5ff00aa00
  | 0, 2 => 0xff00ff55555555f00ff00f0000ffffff0000ffcccccc00ff05ff055555aaaa
  | 0, 3 => 0xf0ff0f0ff00ff55cccccfcfccccc0c0fa00fa00ff00ffffcccc00ffccccccff
  | 0, 4 => 0xccccffff33330000f0f0f000fa00aa00f0f00000cccc8888a00aa00acccc00f0
  | 0, 5 => 0xeeee0000000000ffccccfffcffffaaaaaaaa000000000ffffafa0000afaaafaa
  | 0, 6 => 0xf000f000aafaaafafcfcfcfcc0c0f0f0faf0faf0ccccccddccccccfcffcc0000
  | 0, 7 => 0x55550000fffffff0ff000000ffff0a0acccc8080fafafafacccccc0cfff0fff0
  | 0, 8 => 0x50f050ffefefafafcfc0000aafaaaaaffffffaaaaaaaa00aa0aaa0affff5555
  | 0, 9 => 0xf0f0ffff0000fafaccccfcfcafafafaf8a8a8a8afe00fe0000ff00aa0000f0f0
  | 0, 10 => 0xfcfc33332200ffffff00aaa0aaa005050505ff00af00cccccdcdaf0faf0f
  | 0, 11 => 0xfffc33333030ffccffcccc00ff00f0f0fafaaaaaaa0a000055550f0fffff
  | 0, 12 => 0xa0a0a0a0aa00aa0000550055fff0ff0033333300cccc4400ffff0f0f0f0f0000
  | 0, 13 => 0x333322220303ffff0a0a0a0a00f00000ccccc000fffff0f0aaaaffff0000aaaa
  | 0, 14 => 0xccccff00cccc0808f0f0faf0cccc0c0cf0f0505000fa00fa55f555f533330303
  | 0, 15 => 0x33331111ffffaa000f0a0f0affff000fccccc8c85f5f5f5fcccc8c8ccccceeee
  | 1, 0 => 0xf0fafafffaaffaaccccf0f0fffffaf0faf00000cccccc883333323255055505
  | 1, 1 => 0xaaaaaafafefc000050505050ff00ff11fffc0000fefe0000cfcfcfcfaf00af00
  | 1, 2 => 0xcccc0c00ccfc0000000f000fa8a8a8a8f8f8fafaffff550000000f0fff00ee00
  | 1, 3 => 0xccccdfdf00ff000000aa00aacccc444405ff05ff0000fefeff0fff0f0f000f00
  | 1, 4 => 0xfff0cccccffffe00aa00ff55ff55550055000f0f0505ccccfefeccccecec
  | 1, 5 => 0xcccceeccfff000005555ffffcccc5555000000f0ccccffcccfcf0000f5f5f5f5
  | 1, 6 => 0xcccc8800000055ffffa0ff00ffff030300ff00ee0000ff00ff00fa0055445544
  | 1, 7 => 0xffff0101ccccaaaaccccffeeff00f000faf8faf8af8faf8fff01ff01fffaff00
  | 1, 8 => 0xccccccc0ff00fff00000eeeeffff0505fffffafaaaaaa0a0f000f0f0ccccfccc
  | 1, 9 => 0xff55ff50555055ffffff0ffaf0aa0033333330ffff0f00cccc4040ffff00aa
  | 1, 10 => 0xfafafa00fffff000ff05ff55ccccdcdcfaf0fafaa0a0aaaa00ff00fabb00aa00
  | 1, 11 => 0x33333322ffa0ffa0ccccddff05070507f0f0a0a0ff0aff0aff00ff0533330033
  | 1, 12 => 0xcccc0f0f000f00ff00fa00aa00fe00feaf05af0533332020f0f0a00033333000
  | 1, 13 => 0xffff5050cccccccf0000ffcc5f555f55aabaaabaf0faf0fa00f000f0ff00ff50
  | 1, 14 => 0xffaaaaaaf5f50000ffff0003aa8aaa8aaaffaaaaeeeeeeee8888aaaa0f0f0fff
  | 1, 15 => 0xf0c0f0c0ffffa0a0fffcf0f0fefefefea000a0000303030300ff00f0f5f5f0f0
  | 2, 0 => 0xfffafffafffffefefffefffeafafaaaaffffffa0ececececf0f0f0c0fffcfffc
  | 2, 1 => 0xf050f0500f0c0f0cfffffccce0e0e0e0fafaaaaaffffeeeefff0ffa0fff0f0f0
  | 2, 2 => 0xffeeffeeee00ee00dddddddd55555050fc00fc00ffffccccfafafaaa00005050
  | 2, 3 => 0x11111111ff03ff03eecceeccf0a0f0a0aaafaaaff0fff0f000110011ff550000
  | 2, 4 => 0xddccddcca0a0f0f000fc00fccceeccee0000aa00faaafaaacccfcccffefef0f0
  | 2, 5 => 0x303fafaf0f000ee00eeafaf0000ffffffccff00ffaaeeeceeecfff0ffc0
  | 2, 6 => 0xffccccccdcdcdcdcffffafafff000f00aa88aa88aa00aaaacececece0f0f5f5f
  | 2, 7 => 0xfffffffafefcfefc003300330a0a0000aaaaaaff00003333aaaafafafeeefeee
  | 2, 8 => 0xffcfffcf0e0e0e0efffffcfcaaaa8888fcecfcecccfcccfc0000000fefefefef
  | 2, 9 => 0x55554444aaaa0a0a00000505cf00cf00fffff0c0fcccfccc000000555050f0f0
  | 2, 10 => 0xfffaf0f0fcfccccceeeeccccffaaff00fffcff00ffffeeccff50ff500f0f0c0c
  | 2, 11 => 0xfffaaaaaf0f0c0c00000a0a0a0a0000055555500ffffe0e0ff0f0f0f0f0f0a0a
  | 2, 12 => 0x111100000033ffffaaa0fefefcfcf5f0f5f0f0e0f0e01f1f1f1f0000ffaa
  | 2, 13 => 0xffeeffccffafffafff33ff0050500000eee0eee0ff0f0000fcfcececafaf0f0f
  | 2, 14 => 0xff00ccdddd000000050005fffaffaafcfcfc00f000ff00aaaaffaa0000f000
  | 2, 15 => 0xff55ff00fffafafa0f0f0f00cfcccfcc00500050f0f0f5f5ff0fff00ffffcfcf
  | 3, 0 => 0xff00cc00eeeee0e0fefeaaaa1313131300003030ffe0ffe0fefeeeeeaa00ff00
  | 3, 1 => 0xeeeeeeccffff00f0fff0aaa010101010000f0f0fff00ff0ffffafff0ffffffee
  | 3, 2 => 0xffeeff00aaaaafaf54545454fffffffc05050f0fababababffeeaaaad0d0d0d0
  | 3, 3 => 0xeeeeececf0f0e0e00030003000030003ffff11110a000a00ffffececffeeeeee
  | 3, 4 => 0xccffccccfafaf8f8f0f0f0ffff11ff11fafaeaeafffcfcfcfcfcfccc01010101
  | 3, 5 => 0xf3f3f0f0fffcffcccdcdcdcdddddccccbbbbaaaaffffa8a8ffaa0000f0f0fff0
  | 3, 6 => 0xf0f0f0a0eeeeee00cfcfcccc00005f5f55505550ffffaa88ffecffecfaeafaea
  | 3, 7 => 0xfafafaf0fffff0a0fffffaaaf1f1f1f105055555fcfca8a8
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x980808164058540c054010101a1440980824064058440809401810200f401810000f40580c080e4058081a0540580c140c401808140040580c1409404008080040181c0c05401808080040180802004
  | 4, 0, 1 => 0x181c3a0640181c140640181c38064098100c0f40181c080640580c1805401810121440181c081640586c0809401808000540a8100c14409808140640d008320640580c120540980830064038100c174
  | 4, 0, 2 => 0x58101a0f40580c0809401808440040585414064018102c1f405854082140585408164098080c05405808140d401010001740180840064020183e17405810121740f008080040181018144
  | 5, 0, 0 => 0x580c04220b282c06021901941603010c40ca30010100c2e5058083a060ba8b0042f0205d4040a0305c5ca0b018085a0651600c442b07a80c040a030a940629010282ca0b01828500f50586c042703282c04161305d40602128280ca240108c14065
  | 5, 0, 1 => 0x1e00c040a03280c04270b051416031d8181ea0b018e8080950000c0404002008460a0b05d416031c8181ea030e8181e1451c0dc14060a282c06020c81941608010882ca0b0f0100c0f5058106c0f0ba844040403051406351a01828a03198102c145
  | 5, 0, 2 => 0x58480c0f0ba80c660403051416040303c92a02050182e4850580c0c0523a80c8c450201941602021102ea03010640c2e50586c041602a90c060205109406020210428a0b010184c1752000c043f02a8f806250501940003010102083d010280c2e5
  | 5, 0, 3 => 0x58880c0f0ba82c06042a14d41624020181ea2c01810560f505948080607a82c060228819406042801828a0b0180802165018e84a0a03282c0602050d94064f020189ca0b018089a1650108c38060ba80c0c2607851416030213096a4a010100c145
  | 5, 0, 4 => 0x180808062fa82c06020b1794ba022e01828a03118280c5350196c08160a282c06042d03d40602110acb2a0205018b01750580c04180b28b010041583d410021381828a03010102c5752a8c0080607a82c06020315941613010100ca55050181e175
  | 5, 0, 5 => 0x580c04010329547a0a0303d416043394c2ea0b01028cc6553200814060ba82c08160785d4060226818aea13010100c2e50580c044d03282c06020203148a02020582ea270303c2e1451600856050ba82c04063185d41603011882ca6102018c0175
  | 5, 0, 6 => 0x580c087107a8e8460a0305d40602031c028a0b018082c6f50580c04062f280cb60403051406330501828a03020181e6e50580c041803282c0604281b54040a0305cd8a0b01808d61653500c0e0403282c1002008194065b021a4d0a000580c080c4
  | 5, 0, 7 => 0x19e00c0f0a2820040415965406023b81828a0301010565950580cec0607a80cea040305145803050ac1ea0b01808e8165058e8360a33a82c08060785d4063a0219c28a380d8100c1450580ce61602a82c06410283d416040303ce4a030100456595
  | 5, 0, 8 => 0x30141e170a282c06020e8594160a0b03c2ea0b040080c6f50d80808160a280c040a0b0b94f803010280ca0b01808f61650580c040637a82c063a051e9416033c8181ea0b018e8080c5040080c050a282c1002050594064502018a6a6a0188c2c055
  | 5, 0, 9 => 0x18090a060a2a10068302019416740303c2ea0b0e0181e1750580c041613282c06820303d48a3a020182ea0b018080c8150196c14060a282c04044005d47a040303c5ca0301018fe1453f00c140607a82c0604261f541603398180aa03020188e145
  | 5, 0, 10 => 0x58086c050baa2804040305d40645012240ca03128280c0f505a18088807a82c06040b21d40602118702ca03010285659516020042f0229a90c230219941603020d81ea0b018482c0f50180814162429547a020b01541603010740ca031d028ce145
  | 5, 0, 11 => 0x3506c460403280d1c33020194160301058c6a61018102c60505820040613280c460a0b23550c020519828a0b460080806501808380624280c040a0b16141602138582ea8b010100c1752a80c141607a82c3c0203015416031d0eccea0b018882c0f5
  | 5, 0, 12 => 0x58080c0524a80c520a0303d41686330141ea920180814165019cc08160a280c084107851416061303c2ea0b018100c8753200c040a0b288c08060ba4541603038100ca3c018280c0f50189c2c0f0a282c08660799541690020181ea0b01808088f5
  | 5, 0, 13 => 0x580c040631a82c06970303d4063a118282ca61018100c605118280c0f0ba8092c040305d41637020592aa03118280c8d505820440607a80c8a3a0225141602138182ea0b01010ce7250180808280a286c040a03051416034989c0ca080108c14065
  | 5, 0, 14 => 0x580d381607a80c8a040b235416040303d36a1a010280c2e505820081607a82c36060283d406730201828a03010280c4e50180808064d282c06043394d4c803010280ca0b018102c0f505a6408164c28b0100215815406270303c28a1a010280c175
  | 5, 0, 15 => 0x58e8086739280c08060795d416030205944a0b01809420650181c460403280c2c0507851406025001828a031d08c140650580c049f0329910c020501941603008181ea1e010102c145010280c9e4ea82c064d0303d4063a118700ca381b89c0c145
  | 5, 1, 0 => 0x580c980536a80808360b851406451d0102ca61018280c605228100c0f0baa948a0202019416034e0181ea0b010180a72501914080646a984067403181416a40102946a0b01818bc0f50196cf0060a280c740a03161416030c0181ea082280808065
  | 5, 1, 1 => 0x580c740a2a282c06063783d40013010100c80b08808081650580c080651282c066b0303d41603140141ea0b01aa0148d50580c146729a80c082b0796540602050194ea0b018094c0653200c740a032878040403051416033a0581ea0b018702c0f5
  | 5, 1, 2 => 0x5a6414064c28f40406028b9416033a0181ea0b018700c0f54580c04040b280c040a032ad404120305c28a02020189214543010cc0f0a28e06e0602851416381b8282ca0b1b8280c9550580d540607a82c0602022014c203548100ca034500808165
  | 5, 1, 3 => 0x580cf60607a80c460a26019416030b0981ea03012bc0c1450188c081648a82c220202019416031a8d00ca02050582e9e5010880c170a2ab8040a0305d448020201828a2c018115a0f505820140607a80c6627030514163a0519c2ea0b0180958065
  | 5, 1, 4 => 0xd00c040a0b280c8a890303d40623050581ea1a010102cb250580d5004262984064f02019404040b05c28a0b588100c0f50580c04270b282d4802022c141603021402ca0b018740c0f50580c043602a86c08060785145803178101ea03050181e2e5
  | 5, 1, 5 => 0x18100c5848a82c0404032cd4063a14828cea0b01810a0065018280c0f2429547a060283d4160233014caa0b021041e17501010d2173429840623050194044d0305c28a0b018184c0f50188c080648a9a8482302019416031d048cea0301010002b5
  | 5, 1, 6 => 0x5ad4080607a9a846040b05d40623050181ea61010280c17505820042703280830060b851416381b8184ca032d89c0c145010100c170a2954063a0519d4060213818aea0202018e41450188c380607a82c063a1119d56802020182ea03498100c145
  | 5, 1, 7 => 0x5ae4040403280c14062c03d416270303c2ea03020a01e145018e84e670a2a2c063a02019416a40228c1eab8018081406501914084c03282c06025b859406330301428a0b08808140650580c660a0b280c04045696540604261b428a03010280cb65
  | 5, 1, 8 => 0x5820041602a990060a0303d406230e01922a03228102c0f50580c040a20a80814160b8514d403020183ea2c018ac0a0f50580c0c6307a80d76040305141603022e80ca38118dc14065058e8366702a82c3604032554060217810b2a2c0f008082b5
  | 5, 1, 9 => 0x1809820a03282c06040b11d416160283c2ea61019140806516008082b24aa180427330514d403128280ca0b018080c7050180980060a282c063a3d015406230501922abf0180808065018097c060a280c04bd0305147cbc118100ca6a118100c175
  | 5, 1, 10 => 0xc0e0403200cb60602851416033c0181ea03010106c14516008442b0ba80c04120b051406230e81922a0b018082c7f5018080e040328cc36040305158803010280ca020e0182e1456180c46046128a43602050194d404031602ea0b01828a0065
  | 5, 1, 11 => 0x3508c14060ba82c06026485959002020193ca0b018098e1650580c04063fab180602050194d4230e0182ea030109c0cc550180856052ca82c063303099406021105828a38228dc080655700c040a0b280c746702851406021681828a1b0109c0c145
  | 5, 1, 12 => 0x580c084c20a8080c260b85140633118280ca0b018e83867505844086729a82c22040b03d406cc010280ca4001808086950580c040665ab28060a0303d406450201922a0b0196c140650580c080604a808086632851520020201828a0b4c8cc08065
  | 5, 1, 13 => 0x580808364ea80c04010b0514063a0225028a03011342c14505809a006132820042203051416040303d9ea2c01808081050180814164f299004370501941603023381ea2c01808080050580c048503282c06044003d50c023301428acd0180814065
  | 5, 1, 14 => 0x1a28080607a82c06026a01941603050188ea03698100c1450d8080c050a2984060205059406020201800a0b0d808141652000c040a1fa80c04040b05141611020181eab40180808165018e808d20a28e8360433851416031d1eccea0b010100cd15
  | 5, 1, 15 => 0x580c746713282d320420a61408160785c28a036b808140653511408060ba80c044d030515ac03010282ca0b0189c2c0f50180938160a282d321b0201951603020181ea031d010f41452a8f404120b280808064d851410020205828a0b6a80808065
  | 5, 2, 0 => 0x6180db60415aa2c703702019416da0181098aae018e814065050181e174f29288a02020194c203010700ca1a010280c66505b640404032ad0060202019406024281890a03228cc08065018080cd80a280808063705d41603021041ea03010040c145
  | 5, 2, 1 => 0x3500c08162c282d0c023309941603138181ea03012a82c14505810986d0ba955bc020501941603013740ca0b018100cdc50580c04040028b0040a1585d4063a11828cea0301018bc1453500c46040b2984060205019406020c01828a0b250100c0f5
  | 5, 2, 2 => 0x1809c20a03280c0406378514c20303014c0a860108c146650580c040670282c70371381941699020188ea0b52009460550d00c140607a98414060785d434040303d64a0b018080cdf50180838160a28100c0f0b8514161e010880ca023c0182e145
  | 5, 2, 3 => 0x580d508d02a82c06021d8594160301011c6a0b0a8100c9550580c040671282c06670294d41603398282ca0b01828820f50586c0406132800160202035016021101892a03012a80c1453502046040329a8062303179458030102884a0b0f00808165
  | 5, 2, 4 => 0xd808460a03282c70370b01541602020d8e4a03228e808675058dc0c054aa82c06040494d410020501828a0b010100ce453500c460a0b282c3c0200819416031d1500aa0b01818e00f505a64740433282c06b70303d4d403118702ca0b4c81110065
  | 5, 2, 5 => 0x5ba0040403282d320602a61406020e81828a0a0303c2e1450109414060ba82c0602738195144a010100ca0b0f008080650180814067328f87a2502019406020b09828a0b010100ce5516020042215a82c04120b05d4063a11828cca0b010102c495
  | 5, 2, 6 => 0x43114040433282c06047603d4160302250a6a5518008081650580c040475a954040a0b05d562020201828a0b010882c17505844040433a82c10060283d4aa3d010600ca0b1d19c0a17505ba8080674a82c70150201949e040305c90a0b019cc14065
  | 5, 2, 7 => 0x580c087a29a82c063313819406120303c28a29010280c1753500c461d03280c0e04032454aa3d010282ca2c01808022b50109c2c170a282c06042810540633418280ca0b010100c4950586c086729a8780404159654161b020581ea40018107e0f5
  | 5, 2, 8 => 0x580c04ee032a90040451851406220303c28a0b0f008140655700c140607a80d26270305141602050d82ea03228e8086656680c140607a9143602020194060202058dca6a5888c08065018100c870a29a80645020594741b118280ca030109c0ced5
  | 5, 2, 9 => 0x1c2b86e0a03295406020c81958603118700ca0b088080c0550580c661602a82c220202199406020318c28a03450e808675058082a0403282c06c70303d47a02090185ca0b088e808675058080816392bbc062302059458041583c2ea02138182e145
  | 5, 2, 10 => 0x1809e4f10a280c140607a79416031d010a0a0b010040c17505808140624a82c044d0305d41686051981ea03540111a1453080c141607a8b00602159bd58603118280ca030219ca6145018102c0f0a280c040a033c14000b0a8100c803011e02c145
  | 5, 2, 11 => 0x580c084c36a9f806020505948a3a0d8100ca03021a41e6850580830060ba82c065b13819404040305caea03011e0d26851c0dc08160a28dc08064a85141603011040aa0b010100c725019340c0f0a2bbc062302019404160285c28a031d010a8145
  | 5, 2, 12 => 0x580c082807a82c360a0303d416031d09ccea03020181e14501808f0060a28e0062505019532040326028a03012840c1450580808f34ea8f95c37020194c2030e0181ea2c04008142b50188c0c0548a8f404040b0b941602031782ea5b020182e145
  | 5, 2, 13 => 0x4506c040403282c220202131406f6010282cad6018280c0f50101056172ca9547a120303d4aa13010100ca0b010702c1757a80c04040328200806078514060202000b2a0b01811e80f50580ca00602a8e808670b8514c203050181ea0b0180904165
  | 5, 2, 14 => 0x2a8f4040631a80c04040307d4000b01810128c3018a408675018100ca20a280c9e040b121416030101012a0b430084e6651e8083006172b0c0645020194060a0b03c28a0b01018de175018084a0a0b282c06025f0194063a02018dca0b6d010cc0f5
  | 5, 2, 15 => 0xb0196c0c055010100ccf0a280ce806078514061c0303c28a00018100c1f42a8f4081607a82c060a261b54d423030142ea0b01808083650580c080933a80c9e4d03121406aa0303c28a0b010280c725
  | 6, 0, 0 => 0x2c06021105941638018102c8d60580c0489033e98000b018e8ce0552000c04040b05180003278100c4853500c46040324581602020182ef9601809e427030518d40b018cc080660580df00202019816f701809e40460000c140607851406040303d301460000c042505019416035400814066
  | 6, 0, 1 => 0x580dfe040303d9fc0b01808760660580c742305019816fd01808080666402c060202019816031b8180a0f61602c04040333d806fc010100c146058100c0f0ba5581603050182c0f6018100c66078518860b018080806600154060205059416031d00808fb60180808065185181603010040c596
  | 6, 0, 2 => 0x3500808060b851816031a8e8086762a82cba040303d81603010100c5961602c1002790118d40b018084e0660580c044d02019816031d36c080661602c060a0303d8160301404080663f02c060203015a0003010100c1460580c7a040b03d8860b04008080662a8f404040303d81603010100cab6
  | 6, 0, 3 => 0x2a82c0602138198163a010280c17605c140602020198163a020182ee960580c040482019a060b0180808066058e8661b02019800030109c2c1450582004040316581603810100c0f6018084e060a2c9800551e8100c0f50002c040433195416030136c140660580c04010201980645010100c176
  | 6, 0, 4 => 0x580c46042601988003010100c1460580c041802019a0c0b01808080660000c5202050194000b43008cc055010100c174e85181602050182ee962a80808060b8518000b010184c175018d48a040303d94803010102c1460580c04120319d81602020582e9e6018cc040403051816ae010100c176
  | 6, 0, 5 => 0x58e008060785d8060202018ca1460580c740403255a1a0b01808080660580a18040305d816642e808080660000c66040305141603020181e2e60580e16020501981638018100c8d6850b00602020ad8170901808080660580c74020225181708018080c0560580c04041b3a581707010100c176
  | 6, 0, 6 => 0x58e006020505981603030141e1460580c040a032558d40b018082c0562a80c040a0319d81603010940c05605a186a02021998000b018e8089450580c04220319d8580301010560f605a1808060785d8000b0400844065058e836020219d81638018e8081660582004f20201987c0b0180824066
  | 6, 0, 7 => 0x580e2202020198c8030108c140660580c74023301581603118102c0f60002c741b0219d41603010100d1064300c04060285181603030141e6d60580c1406079818168601808141660580c0866079b587003010180a1460580c050f0205981602021300c1760580c080607c3980002118280c175
  | 6, 0, 8 => 0x580c7402021e981708018d4080665200c04040305187c5501808140660002c0602020594aa0b018082c0560188c08060798180713010100c1460180808160a1a180602020198414605868060202059a240b018102c0f61602c0633020198002c01810560f50000c042703051416f2020181e176
  | 6, 0, 9 => 0x10100c160b8518171801808081660580c8a3a020198171701458080660580808160785d816038a8102c0f60580c04040b4518000b04008081650580c0427030598860b01808140660580c04040b2358060213818ce1460002c36020301541603010102cfa601810980607851816031d00824066
  | 6, 0, 10 => 0x5c6804040305d81603010280c5960580d12042601981638018e808066058e006020e0198063a14808140660002c06024e059416031d0a4086760580c0806079218d4ae01808080661602c0602138198d40b018d4081660002c063a021e941603010100d1963082c0623020198d40b018e808676
  | 6, 0, 11 => 0x2c0602008194aa031d008140660580c051c050198160301012360662a82c063a0219d80602020587e1460580c7402110198000b020581e1750580c6a3a0219980602020ac2c1460580d52040303d816350d8080806605a1806020e0198000b018089a0651600808060b8518ba030109c0c146
  | 6, 0, 12 => 0xc04160285141603010100cb660196c040403051806020301428b261602c06020247d81603118100c0f63082c04040305d8171e01808080660580c08160794d81630018100c0f60180a3a04030518aaae01808080660580c050f0201981603050181e1760186c04040305187c0b0180808166
  | 6, 0, 13 => 0x580c08062a03d81603910080c05605b78060203015816b801808080660002c06020c01941603448102c0f60000c04040315d4d403118100cc268502c04040305d81603010180a9d60580c0521020198160390008080660580d50040b03d8160301018f40560180808060a1a1816990180808166
  | 6, 0, 14 => 0x580c7402020599fc0b010100c1760580808060785d81602118180a17605c5c04040305d8063a01010ce1460580e2a040303d8d40b43008086660580c0404034518160302018b00f63080c0806078518000b018080c5e50000cb604030514063a0109c0c1460180808060a48d81603010100c8d6
  | 6, 0, 15 => 0x580808160b8518160301074080660580c040403495a240b1c0dc080660580c04040b3a580045010100c1750580c084c079b58580b018082c056058e836020301581699010100c956058e0463702019816031e8280c0f60580c05240201980602021a42c14601c2c04230501980635010102c146
  | 6, 1, 0 => 0x599006040303da560b0180808166018dc080607851a5403010100c1460580c05290201987c0b01808080661600c04f2178118000b01808381650002c08060785d4172801808080663082c06890201981603020195a0f6058e804040326d800031d010ce1450580c052702059806020201a4c146
  | 6, 1, 1 => 0x5bdc06020301581603278100c0f63502c0625020198060213818cc1460580d50040303d81603178100c0f60580c040a0b23581603118100c9160580c0404034b58169901808080663f00c040403051816040319c1e1760580814060ba7981603024b00c0f60580c08060794d800030101056595
  | 6, 1, 2 => 0x597408060785d8160301304080660002c0602031bd5860b018e8086763518406020201981603970080c056162b8060202019816351d06c080663502c360202019968031a8080806605a18060203099806020319c0a1461602c063a0219d8160301028ce166058e00602030998aa03010480c146
  | 6, 1, 3 => 0x580c04270305d9860b018080c0560180808067d851816081d0080806605a6408060785d8008601010cc14501808080699051816384c808080660580808060ba4581603988100c0f66202c06020201981603010100d3060580c740202019816290d80808066058e0063a0501981603010100d2f6
  | 6, 1, 4 => 0x9a82c06040303d8aa0b018098e0660580e68040303d806040303c289164300c0423050198060205018286860580db6040303d816031d0100cfa61c00c0423050198d4030108c0c0560580c460a0303d8580b040080c0568400c0404030518d40b018098e0660580c08069983d81602020182e146
  | 6, 1, 5 => 0x580814060785d816040303c2ee96010100c170a0b9806040303cda146058e00404033a58002c0180808ad5058e00604260198000b04008140651602d0c02021998006a0188c0c0550580c6b2e0201981603010280c8d63500c04040b05180602128100c146058e808060785d81603010700c676
  | 6, 1, 6 => 0x58084e040305d8160301012720660580c0404033e59860b018d4080661f02c06020e01981603858100c0f60580e7002020198aa03010102c1460002c06020b099416ae018080816605cdc0602020598063a010180a1460580c9e0403245816031d00814166018e804043305181603014d808166
  | 6, 1, 7 => 0x580c080607a558160301430081660580c04160285d81603010127606605b1806020201981699018e8080661f02c06020501981603020181f3a60180808064a0518000b018083a0653500c6a23020198000b050181e17505c1c0602020598001b010100c145000b006021781140003010280c2e5
  | 6, 1, 8 => 0x580c66230201981611010100c5360580c040426059800030108c141650580e7c02020198160366008080660580c080607cf5816fc010100c1766502c06040303d80627020181e14605a1806040b03d816990180814066018080806690518d40b118100c176058e006040b03d81603020181f3c6
  | 6, 1, 9 => 0x6182c360202019816030109c0c4868902c06330201981603790102c0f6058e0063a02151a7e0b01808080666682c06020201985803010880c146018080c6602851a140b48008080660580c040a33059806351d0100c1461602c36020201981700010100c1760580c74020e0198d403010100c146
  | 6, 1, 10 => 0x1602c06f20203d8aa03010100c1460180808063d05181603010480c0f60580c04271a01981603010102c9e60580c7a020b01581664010dc080660580c75020219d816381b8100c956010100c170a1218860b018100c0f60580c054002019816031d0100ce960580c05360201981603030ac0a0f6
  | 6, 1, 11 => 0x2c06120303d40423020182e1461c00c8a02020198160301018ce2660000c040a03121400551e8080c0550580c08060796581603228100c0f605c1c06020201980722010100c1466f00c04040305181602050182e1460180808064e85181603010280ce96018084e5c0305181603040100c0f6
  | 6, 1, 12 => 0x580c04220303d816030201a880f60580c740a0319d81686018100c0f61600c04040b0518741b010100c1460580c09040303da2402020182e1460000c04230e01941603a1808080660580e38040303d81638018100c0f60580c74023d81981602a10100c1760580c04040350590c032280808066
  | 6, 1, 13 => 0x1808460a0319d8000b018880c0f5058e004060285d81603010100d46605ac47402020198c20b01808081660580e16027901181603010180a2e62a8f46a02020198800b01808083f60002d6a02020194160301010980660580c0478020198aa03010280c0f6a280c0404030519080b018cc08066
  | 6, 1, 14 => 0x5c5c0602020599ac0b01808081662a9a8062302019806021b89c0c146018084e06078519ee03010100c1460000c040a0316141603010100d4960002c04270305d6140b01808081660002d48020228d41686010180a1760580c04040352180055018280c0f53080c040403181817470180808066
  | 6, 1, 15 => 0x3500c041c03051816031d0080c266059740404330598002c01808560552a8f40425020198000b018080c6350180808060b0518160301010ce53601cb80404030519fc0b01808081660580dae020201981604260181e1760580c04040b03d81603021300c67600184060403181416030108c2c056
  | 6, 2, 0 => 0x6180c040403051800640180814065058100c0f0ba798161a010100c6660002c06040b03d41603020181eb262780808060b8518d403010280c1460580c04120310985803010100c1460580e3402020198000322808081650000c4e0607851416381bbc80806605a18040a031998160354008088d6
  | 6, 2, 1 => 0x580c04060292181638010dc081660580c08670b03d816021b8100c9560580808161f85d8c20b01808080661600c6a02020ad816037e008089460580c08164683da8a6a0188c080661602004040305181603a5008081660580c7402021518000b01aa0088d505ab8063a020198000b01810ce535
  | 6, 2, 2 => 0x2c04160285d4170701808140662a82dbc0202019816030109c0cf160002c063a02151416031d4300806605844060202019a960b01808080661602c04041585d8160302018820f6018080869031a18063a0108c140660580c04f202165816031d08c086762a80c040a03051816990181098066
  | 6, 2, 3 => 0x5a18060a0303d8aa6a1e808080667f02c060202019800031d08c140650580c04040303d81638018280c0f60597406040b03d8d40b018180a0f605a64040403261a140b04008080660002c7037020594160301018cc2660002c6e04032554aa03010280c4260580e98040303da240b018e808676
  | 6, 2, 4 => 0x2a82c06060283d806040303c286860580c04040b0518161a018100c0f60580c040a2601981635010102c17601808f0060a1a181608010100c0f605a6406040b03d8163a01010ce1760580d50020b0158d403118100c1660580c0806a703d81603010102c9163082c08060785d81603010100d4d6
  | 6, 2, 5 => 0x2c74043385d5866a0188c080660580c08064683d80645010100c6760180a2c040305181603020181f5060580c04040b53d816031a8100c486350b006230201980602020582e1460002c06040303d4160301018a8056019140404033e98000b01808f006505a640404031998000b4c8100c985
  | 6, 2, 6 => 0xa902c06020201980635010100c6e61602c0602021099163801808080668902d0c02021998160301384080660580c74043394d816031d0102c0f63500c6a45020198160302018ce0f605a1804230219981602020187e17605d4406020205980602118280c6660580e16020219d8000b040100c0f5
  | 6, 2, 7 => 0x580c08068f83d8aa0b010480c1760580c04043314d80604030ac1e146018086e06028518068a013c808066018080c050785180602050182c1460580c043705059816031d008093366b02c06023581981603010282c0f60580aaa040305d81638aa008080660580c044d03051817530180808066
  | 6, 2, 8 => 0x580d5002030158000b018282c0f505d5c06020201981603010100c9160580c081607a618d42c01808082b65a02c06020201985803010280c1460580c042702059816020319c0a176018f404040b05187c0b018100c0f601809fe040305181603010180a53605d5804040305d81664018080c056
  | 6, 2, 9 => 0x19147402020198175901808080660580df8020205981603021982c0f6058200404030518aa2c01808082b63502c0623020598c20b01808140660180a04040305181602021a40c1760180808060a15d81603010100d58605a6406040303d80003030141e1453082c06023a0198aa5d010100c146
  | 6, 2, 10 => 0x5c0006020205980635020181e1460580c04740303da240b0d808080660580c74040303d81603010700c0f60580c742303015816da018100c0f61f02c703702019816031d08c0866605d440602020198170701808085463518406040303d8161b0108c080660580c0c160283d8580b0f00808066
  | 6, 2, 11 => 0x3502c04040b05d8aa2c1e80808066058084a040305d80003228e80806505a1806020223581603020181ee960180808060a0b981638018084e0660592804f202019816384c8100c0f66b02c060205019816031a8100c5361602c06060283d81603010100ce660580c66f20201980604348181e146
  | 6, 2, 12 => 0x580c0806ae03d90c02020182e1461600c0422030ad81603010102d5b6058100c0f3685d8000b019d00c0f501809e4040a1a18000b018700c0f5ad02c0602020199ac030108c080660580c04db0301587002020182e14605a18060213819806020205828486058100c0f0b8519fc0b0180814066
  | 6, 2, 13 => 0x580814061585d80602118102c146058080c050bba581603013c84e066058e074370201981602020d80c1760580abc040305d816ea010100c1760180808060a5758aa0b010102c1760580c6602020598163a010180a1769582c06040303d81603010282c1467f00c042302019817540180814066
  | 6, 2, 14 => 0x580c6683020198161b010100c5363500c46040305d8000b08808080650580e1602030158000b018cc081650180808060a58181638010dc140660580c14063383d8160385808086668900c04040b05180602268182848605d7c06020201980645010100c666013c808060b8518580b010100c496
  | 6, 2, 15 => 0x580c0c050798181686018082c056058d474040305d87c0b5e008080663502c04040305d8aa0b1e80808166058e006020b01581603010180a9560580c041c032458000b1c0dc140650580c040403585806028a8102c1461600e5c02020ad8000345008080650580c04042614d81603012a80c146
  | 6, 3, 0 => 0x580ec6020205980002020582e1450180808ad0b05180602020d00c14605a64060a0303d81603010100d5b6618b00602020ad81629010100c1760002c06021385941603010280c9160580c0427032c9a1403010bc080661602c04220305d8160301588080660180808060a1218008b0180808065
  | 6, 3, 1 => 0x2182c06020301581603010dc0c2663500c0806078518580b0180808c260580c04040359981603010282ca36b282c06020201981603010184c0f60580c040a031b581603021302c0f60580ec8020201980602050182e1460002c06020210540602118100c916058e83623020198168602018cc0f6
  | 6, 3, 2 => 0x45974060202019816ae018100c0f605cdc06040303d81638018e8086760000c4604032454064f010102c1460580e80040303d8160301010a00660580c740a0303d81603010100d67601aa004040b05180002050182e9e56182c06020230999a0b018100c0f60580c05420201981603010280c426
  | 6, 3, 3 => 0x2c0604280194168601808146760584474020201981707018100c0f6a282c04040305d806028a8100c1460580c0404b40198d40b01a24080660580c0406029658580b010102c1760180808062a051816031a8091206605976a802020198aa03020181e1460002c06061303d41603010740c916
  | 6, 3, 4 => 0x180808060a3158169901808084160580ed2020201983402020182e1460002c06021381941603050181e98601a28740202019816031d3c8086762182d0c02021998060213818286860580e18040303d80602118dc140660580c051d0205980602118280c0f60580c0c050785d81603014700c056
  | 6, 3, 5 => 0x580c14063303d81700018e808066018080806298518060202018284e66182c0623020198c803010100c14605da806040303d816030109c0c6760580c0404033c181603021300c0f60000c460a0303d4001a010100cb252002c06020505981638570dc080660000808060b8514aa03010280c2b6
  | 6, 3, 6 => 0x3080c0806079818176e018080806605db406020309981602020182e49605d1c06040303d81603010102d6c605cb804040305d8aa3d010100c2e60580c080607d198d4031480808066010100c670b851817071c0dc080663502c06db0201981603015ac080663082c06040b03d8001a0180814065
  | 6, 3, 7 => 0x580c042509019816031d0cc080660580c04040b0fd9860b010100c1762e80808060b8518176f01808080660180814060a1218d40b010280c1762a82c0602410198580b010100c1760597406021381980602448100c1460580c080607a79816031e8180a0f63502c041c0305d806a8010100c146
  | 6, 3, 8 => 0x180808060a5c181602030142e9e62a82c040a0305d8fc0b018080816605a900602050598160301554081660580cb60202019816031980814066018e84604030518165d010100c4263500846040305d81717010100c6660592874020201980604030581e1460580c6e040b03d81686013c808666
  | 6, 3, 9 => 0x580c7402022358065b0201828686001a846040305d40602b90100c146058e006250201981603ab008081662002c0602050198aa0b01808241660580c0416468158580b04008082b60580814060ba758060202019e21460180808069985185803020181e14601808097103051816031a8e808946
  | 6, 3, 10 => 0x1c2b806020501987402020182e14605dd00602020198aa0301094140660580c040a031958d4640188c080660580c74020219d8c20b018100c0f6018d40427030518000b0196c080650002c063305019416031d0084e0660580d78040303d806026d8100c1460580ee60202019816030119c2c056
  | 6, 3, 11 => 0x6b02c06040303d80645010dc080660002c063a0219d4170801808081660191404040303d81603010700cc260580c04040349981603021300c6d6010100c17748518168601808084c60580c04040b2c1a140b018100c0f61600c040a030ad81602138182e1460580c04043485981638018e80c056
  | 6, 3, 12 => 0x814060b8514060203014286860580c08280303d816031a8102c8d60580c040a033098165d02018cc0f67f02c06040303d8d40b01808240660580808063005d81603118180a0f60586c04f2020198070b010100c14605c5c06040303d81638018098e06605a64080607a61816037b00808166
  | 6, 3, 13 => 0x18e89e0403051816030109c0c6660580c04064681587003010102c1460180808064a8518169902018cc0f60580c05760205981603020581e1460580c04250205981603051300c0f605d5006040303d80003228100c0f505a90060205019806020201828a760580c0404035d5806020205828596
  | 6, 3, 14 => 0x580e7c3302019816031d0082c0566180c52020201981603010100c476058080c050785d81602050182c1760580808060bddd81603a50100c0f66182c06db020198d40b01c7008066018100c0f3005190c03010102c1460002c10020301541603020581e6d61600c5202020198580b0180904066
  | 6, 3, 15 => 0x59754802020598160301028561660002c36020205940635010100c576001000602020fd4580b010280c1761f2b8060202019aa60322808080660580df90c020198aa6a0180814066058e06e040303d8160301578081663502c0602110198165d018e8086760180808069e85181604030ac1e176
  | 6, 4, 0 => 0x580ef4020201981699018080c0560182004040305185803013c8081460580a04040305d8177901808080662a82c06021101981602020182e7261f02c06020301588603010100c146058206a0202019af00b01808080660002c06040311d4000b030141e1750580c040a0b0fd80602790102c146
  | 6, 4, 1 => 0x580c0478030518177e0180808066058e0741b0201981603010100d7d6058900423020198c20b019d00c0f60180808060a16581603020181e9160580ef8040303d86a45010100c1763500c042703051816031a8100c8d6018089a040305181603010280c6860580c0404035ed8d4038588c08066
  | 6, 4, 2 => 0x580c74020519d816031480808166018100c0f0b8518c20b018280c0f61602c06021105981603011982c0560180a38040305187003010100c1460580c6a3a0205981603020181e14605dfc06020205980003010480c1453502c060202059816030109408066058d408060785d81603020181f586
  | 6, 4, 3 => 0x2c063a0519d41603010180ae9605c1c06020219d81603010106c0660580c0412030598160375008080662a82c0602020598160302018840f605d6406040303d806020205828b262a80c0427030518160302059460f60580808060b8b990c03010100c1460580c0404030a981603020181e6d6
  | 6, 4, 4 => 0x8902c04040b05d81603ab0e808066058e0072e020198168601810ce0f6000b004041585d41602118102c1760580c6e0a0303d816381b8100c1460000c0422030514580b48008080661602c060209019800ae01808140650580f0202020198165d5200808066018080806c005181602030142e146
  | 6, 4, 5 => 0x3502c06020201987c0b01894080660580c0404036118aa03010280c1660580c042203059a8a0b0180808166058f40404030b981603010100d83605e080602020198780b018080806605a18740202199816031d018ce0560580c4e040303d8063d020181e146058e83602020598fc0b0180814066
  | 6, 4, 6 => 0xc04040b0514160301618080660580808060b9219860b01808440663502c1002020198d4380188c080663502c0602031798160302019460f60d00c04040b0518aa2c018081406601bf08a020201981603c2808080662a82c0404034f58860b01808084262002c06040b03d8177f0180808066
  | 6, 4, 7 => 0x180808670b051817080180814066018084e060b0518d40b018100cfa605c0006040303d8aa0b01808300660580c04272e01980602020591a1460002d0c02051996000322808080661602c10021101981708018e808066010100c174f0518d4860188c080660580df8040303d81603c38100c0f6
  | 6, 4, 8 => 0x1809540403051870031d0100c14605e24060202019b100b0180808066018100c0f0a121858030109c0c1460580846040305d8d40b01808381660580c7425020198d40311bc8080663502c08060785d81603011cc081660580c04042083d80003010280c9e50580e5c020205987c0b018098e066
  | 6, 4, 9 => 0x5a9006040b03d8178a01808080661c00c040a030519860b01808081662e80c04040b05181603198100c0f63500c040602851858030136c082b60580c1406078518d40b01808141660580c0425050198161e01808080661602c0602020598163a0d808080660000c044d030514168601018cc056
  | 6, 4, 10 => 0x580808062c05d80623020181e1463500c042302059816031d0081466605c00703702019816040303c2e9d64300c040a03051816031d578080661602c10020205981603050181e6d62000c0404031658aa0b020181e1760580c7402021318000b019cc081650002c06042083d4000301010d2685
  | 6, 4, 11 => 0xc04040305141603021400c0f60580808f30305d8178d01808080662a80c040602851886551e808080665a00c0404033e98161e010100c5968900c08060785181603010100d8c60580c04040362d8aa0b01808141660580c46040314d800b401808080652002c06040303d81707018e808676
  | 6, 4, 12 => 0x1600c08061583d81603025a00c0f60580c043713819816030109c0c0f605c2c48020201980602020191a1460580c058f02019816031aa240c0f605c1c0602030158006a0188c08165001840602050194060202019f41463f02cba0202019b1c0b010100c1760002c36020501941603020181e656
  | 6, 4, 13 => 0x580808062985d8aa0b1e8100c0f60580c040403125800551e808240650580c0473020198179101808080660599004040305d816039700808066058e006060283d8063a010102c146010100c0f0b8518160301640081660180808063385180604031601e1461602c06020081980008010100c145
  | 6, 4, 14 => 0x593c04040305d81603010100d9360580c044c030158160301013240660580e26040303d81602178100c1760580c08066103d8580b018080806605a6406042083d800d601808140650002c06270303d4064589808080660580c04270b0518d4031a8100c14605a1806060283d8d403010100c486
  | 6, 4, 15 => 0xc040a0b0514d4030108c080660180814060a2c98580b0400808066ca02c0602020198aa0b018083806605c1d0c020219981603010102c6060002c06730201941602020182e6c61f00c040403051816a4018100c0f60580912040305d9860b01808080660180808068f851800040303c2e145
  | 6, 5, 0 => 0x58e846040305d8064f020181e146218b00602020ad81603010280c9d60180808060a3b58176e018100c0f605e5c06020201981603010132c066058100c160785d81603010280c7a60580c66040305193203010100c1460580c0412030b98aa3d013c8080666182c10020201981603010102d956
  | 6, 5, 1 => 0x5e6006020201981602118280c1760580c082b0b03d8d403010100c586018080c160285181603010dc2c0563502c06020e81981603010580a0f61602c08060785d80602021982c146001a806230201941603910081406605b7806020501981603540100c53601a240806078518d40b01808f6066
  | 6, 5, 2 => 0xc04aa030514580b0180814166058e8360205019816031a810980660580c08062583d816026d8100c17605974740202199806fc4500808066cc82c0602020198063a010100c1461600c040415965816030d8100c0f60580c05900201981603020587e0f60580c04ff0205980602608100c146
  | 6, 5, 3 => 0x1547a020205941603020181e686001a80604031614800b01809e4046018084e060b8518060202019d21463502d6202020198000b018580a0f5160e00602020ad81603020181f9a62a80c040a030b98aa0b2e808081661602c06041583d85803010180a1460580e3a040303d8d403118100c676
  | 6, 5, 4 => 0x5c2c04040305d816031d010ce0f60580c040403655806020201930146018d48a020205987c6a0188c080660580c0404036718d45d0188c080661602c0602031bda5603010100c146cd82c060202019a008b01808080663082c060203015817070d808080660000c041c03051416030140808166
  | 6, 5, 5 => 0x580c04040b0b98060202018565960580808060bce98060205018ce1466b02c0602030158168601810980f63e02c0602020198d40b018080c26605bdc0602050198002c01808442b50580c041c03059816031a8102c0f67782c06020205985803013c8082b6018e80806338519fc0b018e808676
  | 6, 5, 6 => 0x2a82c060203099816040303cc01766182c06020e0198000b0f008080652a80c042f0201981603020187e0f60580c059e02019816fc25008080660580c08061583d81638010102c1760580c0404036759fc0b018080c0560580808060ba558580b01808380660002c04041b05d416039700814066
  | 6, 5, 7 => 0x580c0404036818165d010100c9d63f02c06040303d98c03010100c1460580eaa040303d9860b01808140668902d2002020198c20b018d4080663500c7423020198d4030108c380660580c04160285181754018080c0562e80808060a2c980427020182e1460580c059f0201980602024e40c146
  | 6, 5, 8 => 0x5a1804043303d81638010dc0c0560580c0c670283d8006a0188c380652182c04040305d816032d8100c14605c5d0c020219981602030ac0a1760580eac040303d8aa0b018480c0f605809e4040b05d8d4030108c140660580f42020201981603010100c5760580c0404031c98580b0400814066
  | 6, 5, 9 => 0x591404040305d81603021a40c0f66182c06023d8199de0b0180808066001a80623050194aa030108c140661602c04f20205d8580b01808f60660580f4a02020199900b010100c1760580c043b0319d817a401808080660580f46020201990c0202018cc1460580c740202109817a20180808066
  | 6, 5, 10 => 0x5de406040303d80602138d00c14605c2006040303d81603010102c4860580c0418030b98000b010480c1750580c08067d83d8063a010280c146bc02c06040303d816031d010ce1460580c0404030b98000b010100c4950002d0c043303d4000b1c0dc0c0550580808060b965806021381828486
  | 6, 5, 11 => 0x580c080607df5a0e03010100c14601ea00404030518160202019d29d66182d62020201981602d38100c17605a6406060283d81603d3008080660580c7404031818160301010565960580c040602a4581603013c8086861602d62020201987c551e808080663500c46040319980003010184c145
  | 6, 5, 12 => 0xb00602020ad41602020d82ee961c00c080607851816030108c081660580c0416518158aa0b018080c6360180a18040305181603010182c2663502c06040b03d8163001808081660580c4a040303d81603010180a6d6058e06a370201980602030142e1460580c08880303d81603010282c176
  | 6, 5, 13 => 0x580c087a0b03d806023c0100c146000b01002020ad4005518008080650580c74060283d8580b018080c2660580c74043303d80055010280c1751600c042f0201981638018100c5360586c04040303d90c03020181e1460002c04220305d41603011340c4860580c74020228d816030101884056
  | 6, 5, 14 => 0x580c08064a03d816031a8100c91601bc808060785181603118102c8d60580c14061583d8000b0d8100c0f505a1804043305181603010102c586d502c0602020198060205018cc14605ea406040303d80645010100c9462a8f474020201981603af0100c0f601808084c030518aa0b018102c0f6
  | 6, 5, 15 => 0x580c04041a019816037e0e808676959547a020201981603030141e986161740602020ad816031d4080806605a9006020223580002138182e1452182c0602410198580b0180a2a0460580c05ab0309981603010100c48601808460a03059816031e808141660580c0404349658168601808ce056
  | 6, 6, 0 => 0x580c04040b14d8d40b018100c0f60580c0806079f581664018080816601e148a020201981602020591a176018086e040b05180602020581e14601808085c030518800b018082c056018d48a3a020198d4032280808066001547a0205019458030108c140660002c04040b05d4780b018100c0f6
  | 6, 6, 1 => 0x58e074040305d81603016b4080660580c05ac020598168601809040660d00808063305180003020581e1450580c9e0202059816080108c08066018100c0f0a2c98006a01914080652a80c8a020201981603010bc081660580c52040303d8580b018880c0f60580c0c660283d9240b0180808166
  | 6, 6, 2 => 0x3080c04040305181603d8008080660580c080607a758161b010100c1461600c7402020ad81603010280c2e601af004040305181603d78080c2668902c10020201980003010100c6e52a82c06040303d817ae01808080660580c08063d03d8c203010100c9160580c04db11019816030122408166
  | 6, 6, 3 => 0x8500c040403051b640b01808080660580c742302059816030109c0c6860588c08060785d8160301011e60663502c70370201981686010280c176018080c050a12181603118100c8d60580e44040303d816de018100c0f6058e0040a0305d8165d010102c17605ec40602020198d40b010180a176
  | 6, 6, 4 => 0x580c0404033158aa0b010180a1761602c06040b03d8163a0d8100c0f6010100c170a1a1816031d00808c260586804040305d8000b010100c7258902c08060785da8a03228080806605a9006020b01581603198080c056c702c0602020198068a1a80808066018084e06788518160301010986d6
  | 6, 6, 5 => 0x580c04041403d81602020191a1762e808080633051916031a808080667f00c0404030518160202019f4176000b00602050ad40602020181e1460580c74042603d9080b01808080662002c060203015a8a0b018100c0f68b80c04040305181602030142e9d60580c0423050599ac03010100c146
  | 6, 6, 6 => 0x580a48040305d80003011e00c145058680404030b983403020181e1460580c0406029958860b0180824066058e804040b05daa803010100c14605c022602020198000b018cc0c0550580c04040314d81603010100c4e63080c040a0303d8166401808080660002c0604261b5416030136c08166
  | 6, 6, 7 => 0x10100c2b0b851816f7018100c0f60580c04040b6cd8074a010100c1460580808060bc9581603021300c60600184060a0303d41603010184c1760580c66040311d81602020582ee960002c06041403d458030101856056018d408060a12180003020181e1453502c6a040305d816035d80808066
  | 6, 6, 8 => 0x580c0531020198160302018ce536059286a020201981603020182c0f60580e5c040303d8000b01aec080650580808064f275816031a8cc080660580e160202059870021b8100c1461f02c04040305d806040319c1e1463500d78230201981603010280c48601914040403059816020201a3e176
  | 6, 6, 9 => 0x580808060bcb58865501808140660580c04040b4e981699010100c176000080c050b8514168601808240662182c060211019816031d08c080661600c8a02020198000b010282c17505bf036020201981603010100db460580c0406610158166443008080663502c061c0303d816380180824066
  | 6, 6, 10 => 0x580c04db020198580b040100c0f6018084e040b05180602118280c1760580c0816079818165d010100c2e605a2408060785d9860b018100c0f62e80c080607851800381b8100c1453502c060a0303d81603010102c9560580c98060283d81603da8100c0f61602c06040303d816a4018080c056
  | 6, 6, 11 => 0x9a82c06020201993203020181e1460580df002020598003d010100c2e50580c7404031618d403118dc08066058e80404031c981690013c8080660180808060a24581603010102d3d60580c6a02138198d403118100c0f6058080c160285d816035400814166001f806020501941603010880c596
  | 6, 6, 12 => 0x2182c06020205981603010587e0560180808165185181603010ac2c056018080806368518aa86018081406605a180602110198580b010180a17601010d2060b8518aa3801808140660580c040a03151816080136c08066058e006021101986a02020182e1462a82c060a0303d8163a010100c176
  | 6, 6, 13 => 0x1c00c04270305181603010102c5960580c8a020205981603010180a6860580c4e060785181664018e8080669582c04040305d81603016dc08066018e80806078518160385808080660002c041c0305d4c20b018100c6060180808062105181603016d8080660580c0404036cd8580b1c0dc08066
  | 6, 6, 14 => 0x580c744f0201990c0301010ce1460580f7402020198163801808081660580c0867079b581603010100db960580c040a0314d81603010100c9560580f7002020198166401808140660002c0602020d950c030109c0c1460002c060209059406021b8280c1460180814060785181603010100ca76
  | 6, 6, 15 => 0x1603014540d1f60580c7402338158fc0b018096e0660580f7a020201981603020181e6060580e2c040303d816031d224080663082c06060283d8160205018ce176de02c06020201981603020581e176dd82c0602020198064f010100c486
  | 7, 0, 0 => 0x2c06020201a88c0005a180602020198000b018100c0f0bb000160301470080660002c7003010100cc0b018d40404030adcd40b0180808066138001603010100c5960002c0645010100cc0b0180808060785dc002c0580c04f2023000860b01808080660002c0602030ac0ac000580c04f2020598000b0180808069eb0000602138100c146
  | 7, 0, 1 => 0x5a18063a010100ce0b1c00c740202019c000b01808081646b0001602020182e9e6000001603010102ca000000c04270305141603013c808068fb82c0602020182e1470002c063d020181ec0b2ea18060202019c1603013c8080633b8f816380180808067058e0ba03010100ce0000154060205019416031e808080607b82c7003010100c677
  | 7, 0, 2 => 0x2c0623020181ec0005a180602050198aa0b01808080615b800163801808140660002cba03010102cc003502c060203015a240b018086e0403382c0635010100c9478902c0602020181ee0b018e804f202019c16030108c6e0403382c0602118100c0f70002c70031d0100cc6a0580c0404030ade15120580c0404033800160301010ce166
  | 7, 0, 3 => 0xc0404030ac28c003502c0635020198aa0b018d4040403382c0602790100c6670580c04040305090e000580c7402020598000b010100c0f0bb0001603010100c676000001608010100ca000580c0404032358000b0180808067d31a816031a80808067001541603010180ac000180808060a1a18000b0d00c0404033002240b018100c0f6
  | 7, 0, 4 => 0x2c0602021982cc2c0580c0404030adc000b01a24080607b02c70ae01808080672a82c0602128100ce0b0180808060b0fde8a0b018d4040403382cba03010100c6770580e5c020201856e0005a6406020201980000018080c050a2800000b01808141650580c0489020181ee001f02c0602020198000b0180808068fb000000b020181e175
  | 7, 0, 5 => 0x2c063a02018cec2c0580c6a0202019c1603013ca1804033802560b01808080660002c06020201ab8c0b018d4040403059c16031d008080633b8001602020182e1460002c060202019d2c001602c0602030158000301010d2060a302e0e8601808080670000c6a020201828c000580c740202019817071c00c04040338001603010182c056
  | 7, 0, 6 => 0x5a180602020181ee0b8ba18060202019c163801808080607b9a81603010100c1670015406020201828c000002c0602030994000b5700c0404033000173701808080660002c063a010280cc003500c0404030518000b430080806333514d40b01808080679582cba03010100ce000580c040a0319d8aa6a0580c040403382cba031d00808067
  | 7, 0, 7 => 0x2c0602021300cc000000c0423050194aa2c0580c040403382c06021bbc8080670580c04f2020181ee0005a1806040303d8171701809e4040338001638018100c0f6619a81603010100ce000580c050c020198aa0b0180808060b38001603010180a176350b01603010100cf0a0580c04f202019c16031d008080633380017070180808066
  | 7, 0, 8 => 0x1841603010100cc0b01809e40403051c00000580c081607a82e0e031d00808067000b006020201828c0b018f46a0202019c16860180808060a382c7003010100c1470000c04040305828c000580c0437020598000b01808081607b0001603010100c9e60002c063d010180ac000580de4040303d816031a80808060bb8001603010280c666
  | 7, 0, 9 => 0x7f02c060202018cee0b0180808063383dc000b0180808160a302c06020201828b270002ea803010100cc000000c8a02020194d40b0180808060bb800165d010100c666003f81603010100cc000580c04040303d8000b01808460602b00017170180808066003581603010100ccc31602c060202019c010a0580c04040330b01603010100c167
  | 7, 0, 10 => 0x2cba03020181ec000002c7037020194aa0b01808080617382d3203010100c0f73502c063d010100ce000002c04060285d416037e009e40403382cba03010100c0f705c5cba03010100ce00058e00437020198000b018100c6707b0001602020185617605c007003010100ce000580e940202019816031a8084604033800000b018100c0f5
  | 7, 0, 11 => 0x1602c0602020182ee000580c0437050198000b01808140607b02c0602020181e9870002c063a020181ec0b01808080633851c000b0180808062130001603010102ca360002c060202018dac000180808060b851816031d0086e0403382c063a010100c0f70002c06020201828c00058d404040305d8000b4c80c080607b0001603010100c916
  | 7, 0, 12 => 0x580c74020201828e000580df802020198ab120580c0404033800160302018cc0f6001a81603118100cc550580c042302019c00400580c04040b31aa240b0180808067000001603050181ea0b0180808063303dc000b018100c0f4c300016030109c080663502c0602118100ce00018f40404030518000b4300c040433b02cba03010100c147
  | 7, 0, 13 => 0x1603198100ca008900c04040305181603010100c660a382e005d0180808067001001603010100cc00018084604030518000b010100c174eb000aa0b010100c1760002d4803010102cc000580c6602020198000b0180814060a3516240b01808080670000c04040305090c003502c04040305d8000b8000c04040330b016031e80808067
  | 7, 0, 14 => 0x580c6a45010100ce000580c040403309800000580c042703282c0602790100c2b7890b01603010100ce0005a180602030158160301010980607b800aa0b1e808080661602c0602118100ce0b01bf0740202019c000b1c00c040602b4481603010100c167000b006020201856c0b01808460403059c000b01808080632b02c7003010100c2b7
  | 7, 0, 15 => 0x1841603020181ec000580c0404031a18c20b01808080607b800000b018082c055000b016030101056c000580c051d020198000b0180808161fb00016030101056166000b01602020182ec000193c0404030518000b010100c160bb02d0c031a80808067058e00635010100ce000580c084c0303d8000b5200c04040330000002020182e145
  | 7, 1, 0 => 0x580c741b010100cf120580c04040305dc007e0580c0404033000160301554080663502d0c03010100ce0b0180846040305dcd40b1c00c040403380016031b8100c0f61602c06026d8100ce000580c0404030fd886550580c04040338001603010100c2b60000016031d010cea0b018086e040303dc000b018d404040b300016031d00808676
  | 7, 1, 1 => 0x580c04040303cdae0b018086e0403051c1603010100c0f0a382c0635010100c6770002e1003010100cc550580c04f202019c000005a18040433282c0635010100cfa70002c0602021a40cc0b2e80c0404030adcd40b01809e404033954168601808080670002c06020319c0ac55058e0060202019c000b01d580404033000aa0b0180824066
  | 7, 1, 2 => 0x1602c060202018b2e0005ea4060202019816380180808060b380016030157808066001541603010102cc000580c7402030158580b01820040403380016031d008086660021806020201828c000580c0806079b58862c0580c04040338007003010100c1460002c06040303c28c003502c0602020598000b018084a0403302c063a010100c2b7
  | 7, 1, 3 => 0x6020205828a000180808060a2c98000b018a40404033000580b01808440660002c0602031980ac2c0580c04f202019c000b018d47404033000d40b01808080660580c04f2020182ce0b018d4740202019c580b4300c04040338b0163801808080670002c06020201928c0001809e404030518000b01808140615b000000b0d80808065
  | 7, 1, 4 => 0x5141603010100cc0b3200c042302019c002c0580c04040b3000163a0d80808066004481602020182ec3e3502c060202019cd40b2e80c04040338001602118100c1762a82c060202018cee0b018d4040403199c000b01c88040403300016de01808080660002c0602020193ac002a82c0602020198000b0180808063d31a81603010100c677
  | 7, 1, 5 => 0x1a81603010280cc001602c06020201981603010100c1646b800d40b01808380662a82c063a010100ce000580c0404030598000b01cb80404033000060202018ce1460580c7429010100ce0005bdc0602020198d40b018e804040338000003010100c1450580c04f28b0100ce000d00c04040305187c550580c0404033954165d0180808067
  | 7, 1, 6 => 0x580c7a02790100ce000580c042703051800031d00808060a30b0165d018080806700000d403118100ca0b01c2c042302019c165d0180808060b3800aa0b01808140660580c04f2020182ee6a0580c040403199e56550580c04040338b01603010100c677001a80602118100cc001602c100202019800c30580c0404033000ba03010100c146
  | 7, 1, 7 => 0x58e00602118100ce001602c0602050198000b018f404040b30001603013fc080660002c0604030ac1ec000580c0437030158000b018080c0507b0001603010280c1660000c04040319828cc30580c740202019c1603010100c2b07b8b016031d008080670000006020501828a000580c0404031818000b0180808160bb02c063a010100c167
  | 7, 1, 8 => 0x2c0635020181ec0b0180a04040319dc16030108de40403380006352280808066058e0060202018a8e2c0580c040403199c16031a8086e04033800160301408080660580c6a02020181ef1205a18060202019c00002a8f40404032c4816380180808067000001603030141ea0b4300c042302019c1603010100c14343800aa0b2e80808066
  | 7, 1, 9 => 0x3502c06021b8100ce6a0580c04040303dc000b018080806243000160301454081660580c04f2178100ce0b018e804040305dc16031a80808060a3802240b01808081663502c06bc010100ce00000b00602020ad4000b013c808060bb00016030108c081660002c06020301428c0005a1804040305d8000b1c00808060bb0001603010100c2e6
  | 7, 1, 10 => 0x2c063d010280cc0b01bf06a0202019c000b0180a2a040330001603010100c5868902c060202018cee000580c040403151800550580c080607b02c0602118100c6770002c06a8010102cc0b018f4740202019c000b018084604033000d40b018100c0f60002c6003010100cc550580c04040303dc000b0180814060bb000000b010102c175
  | 7, 1, 11 => 0x580c0404030581ee000580d500202019a142c0580c04040338001603010bc080660002c04040319c2ec000580c04040314d8000b3200c040403300006021b8100c1463502c06020201828e0001808080607851800000580808060ba8001603010100cad63502c06020201922e0b8000c6a0202019c165d01808460403382c7003010100c957
  | 7, 1, 12 => 0x2c06020201a66c001602c06040303d816384300c040403380016031d08c080660002c0604030581ec550580c040403109c580b018086e04033800165d010100c1761602c0602020181ef120580c740202019c16031d0084604033800160301224080662182d0c03010100ce550580c040403051c0000018100c0f0a280016032780808066
  | 7, 1, 13 => 0x1602c06020201828e000002c040a0305d41603010100c0f303800160385808080660580c04040305828e000580808060bba5816031d008080629bc481603010100c66705a180602790100ce0b01808460403199c000b1d00808060bb02c06358980808067058e00602790100ce000580c04db02019a57120580c040403380016030108c14066
  | 7, 1, 14 => 0x1603020181e6060002d0c03010102cc00058e00602020598000b0180808064ab0001603010100d3a6
  | 8, 0, 0 => 0x2c06020301541603010100c2b60580c0404030518000b018100c0f50580c04370201981603010100c0f60580c0404031998000b01808140650580c7402020198165d01808080660580c04040319d8000b01808080650002c06020205941603013c80806605a18060202019816380180808066
  | 8, 0, 1 => 0xb010100c1758902c060202019816030108c080660580c7a020201981603010100c1761602c06020201981603010100c1660000c0404030514aa0b01808080663502c060202019816031a80808066
  | 9, 0, 0 => 0xb0180808065
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc741ebff933c744fff22e1c0037478f88ff5131d38780000df1ef9303a3b
  | 0, 1 => 0x38b1e1fff3fff7fe3bf17fc8e040c4fff00a000000000dc7efcefe23c544
  | 0, 2 => 0x7700aec6cc38bbc03e14ec003fd7ff88000ec0037440f8bff5fc6cfc5c4
  | 0, 3 => 0x38be1403e23fd7f000df1fc0030400e08f1513e23fd7f000000ec003747b
  | 0, 4 => 0xff5ffffc0280c74e1e03823c544c7400a000034440c00e14000000000
  | 0, 5 => 0xe4c00800000003b000ff5f3fffc7c4e4c00800000787fe7c00a03f33ff44
  | 0, 6 => 0xc00e14039f3c7c4c74fdfe00038500e7cf1f10003747b000dd1e3e200000
  | 0, 7 => 0x1b300203fffffc4f8800003ffc42c4000c10039f3c7c4000dd1e3ff3ffc4
  | 0, 8 => 0x1830e0ef9f3c7c4c7400a039f3c7c4ffffff13933c744e08f1513ffc3abb
  | 0, 9 => 0xc74ffffc003c544000fd5e3f3fff7f208d1113823f54407700a000038500
  | 0, 10 => 0xfd5e3ffc8384ffffff13933c7441830e0efe23fd44000df1efe2ffd7f
  | 0, 11 => 0xff5f3ffc8380f88ff5f0003fd44c74f1f13933c7440000e0ece2ffd7f
  | 0, 12 => 0xc44e1c03823c544033002efff3ffc4fff22e100003000fff1ebfce2c0000
  | 0, 13 => 0xfff20e10e2ffd7f208101101d00280000c1003fff8780e4cffdfc003c544
  | 0, 14 => 0xff5100004040c74f1f100007078c7400a001d002801f70eaefffc0a87
  | 0, 15 => 0xfff02a0ffffc7c43881e113ffc02bb000d1100eec78ff000dd1e0003f57c
  | 1, 0 => 0x38bff5fff33ff44000e1403fffc7c4e7c00a000037440fff20e1060c383b
  | 1, 1 => 0xe4cf1d139f0028003000203e23fd47ffc00a039f0028038bdf1ffe23fd44
  | 1, 2 => 0x1c1001d00280003000ef113c740c74f1f13ffc3a800001e1ffe23f544
  | 1, 3 => 0xdf1fc1dc02800440080000030381f70eaec003f57cf8bff5fce207844
  | 1, 4 => 0xff5100037c7fe08f1513eeffdff1800e000e2c383b000fd5f0003f578
  | 1, 5 => 0xfd5f3ff002801b3ff7fc000383b00000000003fd7c38b000037dfbfbb
  | 1, 6 => 0xd1100000383bfccffd13ffc0a8707700ae0003fd44f88f15106003838
  | 1, 7 => 0xfff02a0c003c544000ff5f3e238500e7cf1f13e2ffd7ff8bff51fff3ffc4
  | 1, 8 => 0xdd103e23fd44000fd5f3ffc3abbffff1f139338700c00e1400003f578
  | 1, 9 => 0x770eaec0cc00bbffffffff9f3c7c4fff22e13ffc7ac400000003ffc0280
  | 1, 10 => 0xe7cf1f13fff8780f8bff5fc0037478e7cf1f13113c74407700a03e23c544
  | 1, 11 => 0xfff22e13f33ff44000df1ec60c383bc74e1e03e23fd44f88ff5ffffc0283
  | 1, 12 => 0x1e1fc00c003b07400a001d002b8f8bff5ffffc8380c74e1e03ffc8380
  | 1, 13 => 0xfff00a00003747b000ff5f0eec78ffe7cf1f131d3878007400a03e23fd44
  | 1, 14 => 0xfccf1d137dc0280fff00a0f823c544e7ff1f13933f77c000f1510e2c787f
  | 1, 15 => 0xc00e1403fff8780ffce1e039f3f7fcc00e1400e2c080707700a037df8780
  | 2, 0 => 0xffcfff13ffff7fcffcffff3f3fc744ffffff13113f778c74e1e03ff3fffc
  | 2, 1 => 0xc30e1600e20787cffffdfe31138700e7cf1f13ffff7fcffcfff13ff38780
  | 2, 2 => 0xfccffdf3823f5441b3df3ec6cc0080c00fd503fff76f8e7cf1f100000000
  | 2, 3 => 0x1b30220fe2ffd47e08fd5f31138700e4ff1dff1df87800330020feec0080
  | 2, 4 => 0x180df1e3113870007400ae01137678000f1513933c744003dd1ef9f38780
  | 2, 5 => 0x201f9f38780044008e3f3c0200fffffff3e23fd44e4cfddf3ff3ffc4
  | 2, 6 => 0xf88dd1e00c374f8ffffffffe207844e08f1513823c544208dd1f0e2c787f
  | 2, 7 => 0xffffff139f3f7fc07700a0c8200000e4cf1dfc0008907e4cf1d13933f77c
  | 2, 8 => 0xf8bff5fc820707cffffdfe39334640c44fdde01d376f8000000eff3fff7f
  | 2, 9 => 0x1b30c2e393042440000e0ece237c44fffe1e03003f578000000ec0c38580
  | 2, 10 => 0xffce1e031d376f8e4cdd9e3f33ff44ffcfff13ffff7fcfb8ff710e2c7078
  | 2, 11 => 0xffcf1f131d30680000e140311002001b30e203fff8780f8b1e1fce2c4044
  | 2, 12 => 0x200c0000003ffff1f139f3f7f8df4efe0311387003bb1e3fc003fd44
  | 2, 13 => 0xfccffdf3f3fff7fffffff100c00080e4cfdd13e2c0000c74fdfe3f3c7a7f
  | 2, 14 => 0x7700ae06cc0080003000efff3ffc4c74fdf03003fd44e4cffd100038500
  | 2, 15 => 0xfbbff713ff3c7c438b1e110e237c7c030002031d3bfbbf8bff513fff7eff
  | 3, 0 => 0xf88dd1039338700e7cf1f10eec088700020403f33ff44e7cfdff3823fd44
  | 3, 1 => 0xe4cfddf3ffc0280ffcf1f100c000800031e1ffe23fd7fffcfff13ffffffc
  | 3, 2 => 0xfccffd13933ff7f0300c2e3ffffffc1831e1fff3fcf47fccf1d100c30480
  | 3, 3 => 0xe4cfdde31d3878007400a0000c0003fff02a0c8204044ffffdfe3f33f77c
  | 3, 4 => 0x77ddbe39f3c7c0c74e1eefeeffdc7e7cf1f13ff3f7f8c74fdfe060c0803
  | 3, 5 => 0xfffe1e03ff3fffc183df1ec6cf74f8ffff1f13fffc7c0fcc008031d3ffc4
  | 3, 6 => 0xc74e1e03933f74438bdd1e0000787f1b00e203fffc7c4fccffdf3933c744
  | 3, 7 => 0xe7cf1f13fff8780ffff1f137df8f831830e0ef1d3c7c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd7080136936474d52d22e1eb4b7478fa0fe0035c39f92ad2ff3ea937d892
  | 0, 1 => 0x28f181b6b0a6720a12902c9cf5d8dffff98082b4a60208c289c83e826000
  | 0, 2 => 0x5f01ffd6c9b8b2d2fe61b40019fdffa099f7eb4b7020fa2fe0816c8276d
  | 0, 3 => 0x28f7fecbe83f892ad2dd1f6b4b7430f20f6003e83ffdfad299ffeb4b77ff
  | 0, 4 => 0xad2ffffd4b40000d70e6003c824000d7080002b4a646880d80136b4a67b2
  | 0, 5 => 0xadf9808000007dfad2fffebffe676da4d9000000007dff7d90002b36674d
  | 0, 6 => 0xd20e600297647dfff2fffea1439f92f70f7e4ab4b74faad2ddfebfca6020
  | 0, 7 => 0x5b208083fffffb2fa098003ffe606dad299083df7dfdfad2dc1a3fc3ff92
  | 0, 8 => 0x8f081b7fffffffff298082976474dfffffdb69364000a0d90137ffff8b2
  | 0, 9 => 0xd70e7f7c0019fdfad2fffeab3e676da4d91137e83f80005f01db40019f92
  | 0, 10 => 0x67f694b40000ffffe082902470008208083e826000ad2dd1e2a3e606d
  | 0, 11 => 0x67f694b48b82ff2ff1e2a03f800d70e7f7e936404d00066248a3dffff
  | 0, 12 => 0x84081c028024000012002cbfc3f80052d22002b4b7020fff981b4a3c6020
  | 0, 13 => 0x52d00c140359fdf20d101341400000ad2dc083fffffb2a4df7f7c000074d
  | 0, 14 => 0xad2fe082b4a6068d70e7e4ab4a6068d70e624817407df5f26fec94b40005
  | 0, 15 => 0x52d2220bffe602028d18137ffe606dad2dd1e1efdf8ffad2991a2b4b777d
  | 1, 0 => 0x28f19db7fb7ff4dad2ffecbfffffb2f7090002b4b746852d22e1d689b820
  | 1, 1 => 0xa4d91f7ffca60205306624be83f882ff298083ffe6020adfdd1f6a026000
  | 1, 2 => 0xad298082b4a602000f001b69024748f70f7f7fffff82000000137e837000
  | 1, 3 => 0xad2ff3fc17c002004d01d36b4b70300df09ffc0019fdffaffe1b4a006000
  | 1, 4 => 0x67e4ab4b77fffa098003ecbf8b25a06e000a3c6020ad2ffffeb4b7778
  | 1, 5 => 0xad2dd1e3fc260005b26fffeb4bf8b200001e4ab4bfc78adf980837cbbfb2
  | 1, 6 => 0xad2980800019fdffe0fe003ffe602505f01df40019800fa0fe0016c9b830
  | 1, 7 => 0xfff98082b4a676dad2ffdf7e83f800f70f7f6ab3e646dfa0fe003ff7f800
  | 1, 8 => 0xad2dd0c3e83ff9200045d77ffe6020fffffffe9364700d20e7e4ab4bfc78
  | 1, 9 => 0x5f67ffd4c998b2ffffe1b7dc2400052d22e0bffe6020ad2dc0c3ffe676d
  | 1, 10 => 0xf7df6003ffff820fa2fe2cab4bfcfaf70f7f7e102074d05f01fffc824000
  | 1, 11 => 0x52d22c17f83ff00ad2ffffc23c2025d7081c03eb7f84dfa0fe0014b40387
  | 1, 12 => 0xad2981b403c07ff05d01d3417c07ffa82980814b40300d70800014b48800
  | 1, 13 => 0xffffe2cab4b747d00067161ec9f8b2a4d91f3f5f79fdf05001e4be83f892
  | 1, 14 => 0xfed99d377ca2020fff98096936444da5f91db6b7f777da4091d34a3c67ff
  | 1, 15 => 0xd70e7043ffe6720ff2ffecbfffffff80080000034000505f01ecb7cbbfb2
  | 2, 0 => 0xffdfff7fffffffffffffffeb3e676dfffffc82b4b7778d70e7043fcbfffa
  | 2, 1 => 0xd30e6248a086068fffff1e21431710f7d91d37fff777dff0ffc03fc3ff92
  | 2, 2 => 0xfffffdf6a037000ff2ff3e96c9b8b2fa0fe003fff7478f7df7d340019892
  | 2, 3 => 0x5202220beb7f805ad2dd1e35839f00a4f91db75ff9fb20000020beca6020
  | 2, 4 => 0xff2ff1e21039f9205201feab7f777d00000003db7df4dadfdd1f7fffffb2
  | 2, 5 => 0x17df7df9205f01df6b3e6020fffff1e3e83ff4dad2ddde3fc3fc10
  | 2, 6 => 0xff2dd1e3fcbfcfafff99db7e826000a4091122802474dadfdd1f4a3df8ff
  | 2, 7 => 0xfffffffffcbfffa00d00e1c8344000a4d91f7c0008b87a4df7f7ffffff7d
  | 2, 8 => 0xfffff1f4a3c606dffffffea9364448ff2ffde2b4b77fa00000136b7f777d
  | 2, 9 => 0x5b24c0c2936404d00000002a037000fffff0c3fcbfc78000002494c19f92
  | 2, 10 => 0xffdffe4bfcb7478adfdd1e3fb7f800ff2fe083fff7478fb0fe248a3c6068
  | 2, 11 => 0xffd99d375c3141000001c0210200005b26e083fff7730faf981b4a3c606d
  | 2, 12 => 0x222080000387fff99c83ffffffadf0efe4b5c39f107af3a3bc0019f4d
  | 2, 13 => 0xfffff1e3fbfff6dfadfe0014c00000ad0ddc43ebe6020ff2ddde2b3e606d
  | 2, 14 => 0x5f011e3fca602000200083ff7ff4dff2fe0834839800a4df7d340019800
  | 2, 15 => 0xfb2fe083ff7ffdf28f18082b4b74780100024b5c39f92faffe083fff747d
  | 3, 0 => 0xfa0dc002b7f7730fff99db54b4888700022e0bfc3ff10fffdddf6803d800
  | 3, 1 => 0xadfdd1e3ffe67b2ff099c01480888200f001b7e83f84dffdffe4bfffff7d
  | 3, 2 => 0xffffe082936474d5b26e2cbffffffa082081b6936474dfff99db75c39c92
  | 3, 3 => 0xadfddde35c3171000000e080340005fffba2888004000fffddde3fff777d
  | 3, 4 => 0xadfdd1e3df7dfdad70e7f7fe83f882f7dd5d77fcbfffaff2ff1e00000000
  | 3, 5 => 0xd7de7e4bfcbfc78ad2dd1e3fcb7478f6d91d37ffe6768fed980035c39f92
  | 3, 6 => 0xd70e7c02b7f7020adfdd1e000198df5b06e24bffe6468ff2ffde3df7df5d
  | 3, 7 => 0xf7df7e4bfffff20fffffdb75c39f920826e2cbfca6768
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 446 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 446 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 446 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 446 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 16
  | 5 => 977
  | 6 => 2105
  | 7 => 360
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfedf6901f8423430e89c6ae8d4deb85dc1fc036fb9ad7183a04565ad7d02a2b6727d493f2ffca0e71e489d4d1d2275031c77b5a00f4702430b439f410964c278
  | 5, 0 => 0x1038f28a10332667101f18a510085b2d0fee3ac90fd2868e0eb0417c0e5a15c10df3a9c50d7774cd0d45a3d50d24d1e90cacef4a0c94a4800c52a6490c39d32b0c2915ab0bdfbb5a0bc4bae50baf0e790a5079270a457847095fa3dc09312cdc092bf4ae08ecf12b08d8769f08d8015408b8020508970ccf088a6ca8087b1dd70873633a08669b7e08551088079b1bed0670fc1e06666ee2065f83d30639dce405d140a205bc3f24056d263a0556c63a0514019c04324f8b04255d1f040ce332038bc538033350e5031d95f802fd3c3002ed1cf202d39cd5026b1b4b025dc5c70208c12901f6885101c11a8a01ab02b8010b57ac00cbfe67005de643000f134a
  | 5, 1 => 0x20f794a420f514d620dd1566205747042048fdb92032a1b22016caa11f87dcae1f578faf1f277f351f16380d1ead87d71eabb4a01e20c3791d9e8ce81d85073f1d6fa8d21cfb4ef21c8854931be5fdb61be4fbee1be39a931bd52de11bcbe60d1bab6e4d1b6667421aececef1ab1e66a1a5497fb19e4b1e419cd8883195ecc8b18faad0318afffba185a201e17f8b54a17ac2d6f17934c5b1762f94a16c05c3416032cd515d708f515a186661528e7a4151f8c4b14e17f6b14d240b914c78c2b1490f3f61485fcff13ff38a713eadcaf13737d6013459e7e13391e1812eaefc112e55df312b8615111be07ae1180bba5117180001119cc7d10bb400410b8581b
  | 5, 2 => 0x31eb832831c15613317ffe71315cae1830930bc13082d596305955492f9954132f9229b52f8df08d2f7dd14f2e84b78e2e0451772dc74a1d2daa62b72da2906d2d3c1d562d24ee4e2cd467172ca7ac082c123da02aaf37bc2a3521c52a15f3d329d994b8296b7fa32910894828568412282f4d01280bc1a527b9bfe1278d35fe274b45cf2701a7d126ae5021267d724526625e24263c77fc261c03112615eb3b25e942c72570493a254918ad252ff263251faf6a25139434249a391a244e9dae2403169523f5406423c760202386ad3b238307f1234f3b6723250668227a29fa22529dfb223ee21f2207df4f220296452154a44c21316cc0212f66902124e3bf
  | 5, 3 => 0x4393fe1242f79b5f42ec4d2341f4ea3641a77b73419dcdac410485a640e4823a40def64140af1fc64094f0644041f0c9400610f13ff2d7df3fe8c90b3facc3b93f85b4863f66498d3ef3e01a3ee9727e3ed1fd943e96721c3d88b0413cce0fbc3bfe40ab3bc2d1793b402e9a3b27f2453b14a74e3b0b79223a8e0deb3a82c7723a68c7b13a521e1339fae14239971c1638487ee63826016e377fa5fb373ed04d371478753709acd337060ae036fdabe036846ebd367a6724364724a5363a888936312684360838433599dd0c35757f033554090c3487ea6633a02fbf33752c43335edb3a335c9dce32fe338a32fd538332f3ca5832f1e27a326c424d31f59ebe
  | 5, 4 => 0x51befa8351b389c4510c506d5108ab2f50ecb8d55051f0285041d6d2500fca3e4f6aadd44eeb8a934ed383dc4ec801234e6195274e27ba2e4e18b1994dfdaec34d91b8a94d2dcd814d030b484cf7d44f4cca23734c8ec1674c3322ef4bae31344aff9d854af5a72d4af4472b4ad692724a2790814a0d6c9649a857bd495b7c08490d02c048dfc76648dbfde848d486e0488108c748795b6a4844fb3a480b3f7447f5a45d47ab44614748ee62472adbf346a8cf6a46980d4b467a3911466e343e46656cff464e21974632f94d46116cd945f78a1b45def2a7455d87c3455692b7451c49c7449d8053443d9fe343f55cf943ce883c43c8f62143ba04cf43ae859c
  | 5, 5 => 0x60a97014608277fd5ff3b4d75fe07aa85fdc06f45fb9937c5f84236f5f80e6155f4048c95eb92aab5e9f1c2b5e2e0e305e0bbb295d90cacb5d4762405d229e705cbdd6b25ca0a4555c13d1d35bf4ae215bb2f1755b94d9475b7ac67b5b0f668c599be9b259212d8f592043355914c6bd5905df315901d3af58f770b158f4c9ea589cbfb15876e494584d6a3b57f3885f57dc09e257b370dc57af030f576fff9b576b2377571bb737570746b756f8fd8156cf8b6356a7664756a1792d566ff5cf55d85dbb55a77a0e557713f1554f6acd550d7fce5498d82d548a17d253f9558e53ec068053ad8950537f65b6536691df52fb530652f19aca52b9fb6452000e1c
  | 5, 6 => 0x71bc848f71b47ce9717fc771717a67e7711f100f70f715c170e4b86d70e143927090d91e705f695e70388d5370217c576fee37606febbcb16fe45b566fc9b60b6fb0650b6faf9f0a6f455aaa6eeed1cc6ebb94b86ea735646e82bfdb6e1c53df6e0711636c05b0166af6e2436a4ed8c06a286d796a1351d969f235f569d705ff69af313d69552d9768bbea1b68b5037d68afaaab68ad106b687803d3686768226800fc266797e2ab6714db34668c22b0668425db667c214a66481b766579caf46566696565036800643c0129643a7d4263b122cd62ffd8f462fec51d62cc413c62868bef6246bd99623f718661f99b7e61d0f77461b563846150906360ed7638
  | 5, 7 => 0x8666e8b185d2683a854afd188547d22b847401a584592042834b09f6830481e7823715b181ed4c4881bc74f081ba2689819b5f23817e4752816d08b081680b44813c596b8127076a80faa43380e8cc31803769c1802117767f4c6f1c7f3ee2277ec351887e8c38287e6dd5ca7c9233dd7c32300f7c1ddc427c0902707b9d17f17b34d16b7b25b07f7b0267377a93284b7a88e64b79e457ac79bf60d57946e10979238a6e7920072278adaaf8785e46d878025d0f777f1efa772328e076b126e5767a5f40762d858e75fba60575ada3ea75486227752a10f1751afa7f74eb79d174d0f927745f33c1737a7e427368a1d67358b0df733b82197270d78872044f29
  | 5, 8 => 0x9973136c9953b3ea993f6c979910841a98b3bfd5989ce8d7980470159790e2489785e30f9765405e971bec2b970c960a96ef975f96c320a595e511e8949b604c9492f514943bae2393de30ae937fcfaf93221df592f56fed92dac2ce92d31be092c4cf86928b14ee9216d4e691ff9bec917d066b91744d7091169a6f90cde7828f9570a78f90fcb98f7fb5ba8eba78e58e2f2b748e089bc38d5404928d1575518c29befa8ba1c1528b8d50d28b898c288b55957e8b4a0dad8b3123778afac18d8a0ae4f5898b23b08980f73e8979090089288fa6887f5fa98877a741886f892d886bff57882b660987e0c68b87afe2ce879c1159877a5a8f87771e30869c056e
  | 5, 9 => 0xa941d0dfa9048219a8f15e3ca8cf2e14a8a64d8ba8537a75a8381612a7f66c60a7e4ae55a7a69316a75d1efea7130c81a70d223ea70c652da6e9870aa6d4e7afa6d3b7ada68cb6eda63a8704a6203435a57d1fdca53ce244a50e0bf3a4bccfb2a4a78672a48506e9a46ad70ea4599ddaa41a7f71a3f1c699a30267d7a2f9515ba2d8c3c8a2c62570a24f5adfa23928b7a1ff370ba1e97c1ea1b0c633a1747a59a13b7858a0e562f0a0d696a6a0cbb0b99eb8c31a9e9f57e19e50a36d9d9640259d7814f79d6c43149caf54c09c36bbe99bf2b2f39bd2f0649bd118ea9bb367c89b48673a9b2ab72e9b1c401c9ac1e6ba9aa111cb9a790a079a72cdd09a2038ee
  | 5, 10 => 0xb96a154fb921b422b8fa0bc0b8bdc1cdb888af87b8642f77b8524019b83b6091b8359f63b7f5ec11b7f3b464b7db8021b7ad5e91b7a507f8b7a29461b7285fd4b6d6113fb63bb47ab5fabc6cb5aea74db5571292b4bfe053b4abcc26b4a2ef1bb479db4eb41bdfa3b3ca5a79b38f7a6bb36217f5b340ec13b33998dfb2a0c1f9b1ec84c1b1c9bcb1b1304947b12f1888b11c096fb112f804b0b83a2ab0b0bd70b06d764cb0276fffafe190e9afbf1576af803e3daec5d283aebd4df4ae40d9d7ae335bd2ae2bee29ad881b03ad33b513ac92ff75ac81694dac80040dac1f6d67ac06fbd8abea8af4ab108899ab0d4685aadc7197aa9f6695aa288c0ea9a705d9
  | 5, 11 => 0xc80dccb9c7ffc392c7ce52e1c7beec2ec729a6b7c6f83debc6d4ae5bc685a607c67c6622c649b516c64817b9c52ec734c523a2ffc4e1d161c4c6c0e4c4939823c48378e5c4718a67c41e0c58c413fe83c3f10316c3da3d61c36bcc95c360868dc346a26fc33a39f0c32fa09cc31a83d4c30c5d61c305114ec2b58e7bc272c970c26a5805c255c6f3c241449ac216302bc1bcfb26c1b691d7c170b0cac143aa32c1207577c0b4d6c1c0a3a6a5bfb61603bf96e840bf835df1bf77f505bf55ea1abf0cfe34bede6bc9bdff131bbd8b7666bd778242bd5c2ba8bd427f0cbd3036b2bc50ed65bc47760cbc284803baecf2ccbaab73b0ba7c979ab9d0d98bb9812f91
  | 5, 12 => 0xd8f0e129d894d366d882d2e8d84a96b6d7685ae1d759b13fd6d079fad686d6b2d646e336d5ea29d0d5dcec0ed5d592f9d5b4c75cd4d41e69d4b26b4fd4afbb24d4a8200cd464e5acd3f1aa0dd3ebdf9fd3d365d7d3229a7cd2d6ad88d251ed1bd19247afd1363509d1250926d1133626d0fe2d1bd0e71c1fd02d99dbcfddb6becfdb4f3ecfbd835ccf86d917cf307268cef78a93cec54f3cceab7b37cea64309ce52c4face1239f6cdf91d87cda7cf9acd77456fcd4a6f6bcd39c9f0cd304142ccb64071cc5f7504cc5f4e86cc4ae8cdcc40ac2ecb895779cb64ae5ecb4ccc3bca5116a1c9e997f4c9d0813cc97c87f8c8a57adec89c49d0c87bbc3dc83fd585
  | 5, 13 => 0xe9140821e8e9d742e8c6519de843576ce7e82210e793d085e76bcf69e7068214e6a87266e69bbe4ee61bce54e5d979d1e5a2138ae5833eb5e556e9ace4c84534e47f23d0e4379b89e429f59fe270a931e2473d8ae17e53dce0d37177e0608acde05b7550dfec75c6dfc89a27dfc7c81cdfaadc67df2d3817defc5a3bdeba5e3cdeb4af31de9d0435de6f5371de5f53d8ddc64db7dd8aea58dcbeda5cdc59ca59dc3535e9dbe88b6bdbe5b059db59c1c8db38a0e3db32e5bddb1bd4c1db0e9551dacfbdf2daa335ffda9926e4da632f59da45e790da351340da164a40d9d40ba6d9bed818d9a327e9d96d9faad9652b0ad9557d02d9434779d92c4335d8fb9e0a
  | 5, 14 => 0xfb93ae18fb878682fb07e672faf7c734fa6e6886fa2f0837f9bd65a7f9b4d14ff9876cd5f967f722f8ca9b1ef821e20af821316ef7fbdfb9f7b144ccf7704fa4f762a8f3f7588f8ff6f65b19f67f5702f6430541f6025f42f55d5b73f4dbf5d7f489cb05f47d29e0f468b707f45cdffff40edca8f3d433fcf333b5c6f2c53bb4f2a54108f21efcbcf211c276f1d1cca8f1c88927f1879c22f1431696f0c1661ff021cdc1f007a167efebacb3ef93606beee950a6eebba414eeb975adee8d04caedd2958bedb1d806ecfdbca2ecf3a054ecc16aacec9ed9a4ec7bf62cec221964ebf878ccebe969a3ebcef16eeb960999ea902df2ea7486b4ea639046e9587a6b
  | 5, 15 => 0xffecdcf4ff77041bff10981ffeef2228fed3b5edfe99b028fe466535fe41156bfe3d3118fe31e2dcfdcdd384fcf9f456fc80593bfc5ed108fc467b18fb9d5ba7fb97f14e
  | 6, 0 => 0x87b1dd70871e9ba086945a308669b7e07f5eb1507f0b9cb07c0faa80728aace070c614a06fbe1ef06eb4e7b06e8a75906ca58fd067ebce30642b82606345db50618b57305f836bd05df0b8505bfe30f05920706056d263a055409fa0550d33f052d69fd0517f4bd04ef4e1e04e68f9104d8e251048f49570480d40c0463c0d9044f36280407a18803e68ba703d5f5b003d1223d03732ac5037004570336d2430325436803110f5002ff8ff602ed9b7902b3f8ad029a86610292e66d02929a920280f063027fa2cf025bfe2e01fab9ea01cccbde019ff3b8019d2ee60179d1140132efe501034a0a00f7b9a500ec9e3600b2a159008cc11b00548321001d64ce
  | 6, 1 => 0x1201859111f3001b11c48365117fcf9b11704310108c470f107734ac1070a54c106e9586105d5473102cef5f1008f6b60fa1dedc0f67519f0f666dd70f0ed4fc0f0bfb1b0ef61f850edcab7f0e5bc2b20e5a15c10e4cd1600e1bf3d40df3a9c50de461a70ddb4a700dc07dda0d6038d30d59fc0a0d4871600d40b0f40d2b81f70cd5b6210cc8b49f0c7e7de50c3b303a0bdd98c30bc198860ba611140b768e190afd82840aec4b7d0ae321810ade87150addd8b70abb181c0a921cc00a8ea0600a71277e0a6110d40a60b3610a2eeead0a09a3300a03e2b509e2bbbd09c39a7809aa0cfb097b66250974d4bb095bfb5109310dc6090f6918090d6eb408e4a383
  | 6, 2 => 0x18aef6d2189da5cf18907b541867c24b1866fd73184a452f183acace17e1c8d317bdd05e17ba99a317ac2d6f1794e3431773a969174f57d6173153cf17279dc9171bb45e16e00480167f9671166c11a6160cc7a115fd83de15fb06b415b85b3815942b83158f09cc152a45d1151f252715006b8014ef78f114d7b51a14d025c214b338b414a74cdf1495c976148d04a914731b461469b9c61463a74f144dd2371424f7351406f3c513f52d3d13c5f32c13834a29137112781365c668134ce743134a5622134998b91337f34113195c2512fd38ce12f83b3112c5061812b1852b12a81bdc129487d81288ee2a1288e60b12872b32123fed9d123408da1233ad23
  | 6, 3 => 0x1e939a471e69702e1e59afd71e33f1491e2ba0b81e29e5df1e2551cb1dee9d271dedd7871dd985731dc1954c1da84a361d7f95801d6dd6ba1d6c0d851d484d791d1b180c1d11a3431cec3c2a1cddd1841cd6d2541cd1c9521cc7e2d71cc108601c6da9191c6200b61c57d3141c4c82211c47feca1c37d7fb1c27b8bd1c204c9e1c0c14c41bd0cad71bb5ea671ba036781b7735181b716d8c1b6fba831b6e5ef41b6957791b578f6c1b55d9db1b4229b81b2ce8521b21c8691b13165d1ae9aed11ae49aed1abdfbec1a75c3231a686c951a048a061a017b3719c0731a19a4f5a7199abba719927132197de8f8197d0790197366b71949af15191b5bbf19142d20
  | 6, 4 => 0x2611cae625d2f9d425b95ee125aee3fa25a6262e258c480e256f68e02554d964254f218d253c725e24daf21d24d52ca624d2033e249be68624683b752460e841245240ba243665a424298d6924196a862404385c23ff41f723f4a94323df3a6623c3c58623a7934e238e3d4723873ed4238307f1236f8275235ed6af2338e883232d18582311a02022f10c1322e6ff3422de71be22b77649229ceccb22888f8c227174792243e269220e9c1f220d77ad21ed36e921a8620b20f514d620e57bd420b3f07a204e41f8202fbf562020313a2008c2a81ff4f57a1fc3c26e1fbc84251faa77581f9db1c61f86e7691f7108561f16380d1eed030f1eae7a981ea51859
  | 6, 5 => 0x2e0b8d202e09fcdc2e0794482dee809a2dc155d02d5ca2672d49553e2d2c60c42d20a0642ce584b82cde55712ccea50d2c9d616b2c56ab272c4f21532c4520992c374ee72c0c064a2bf1e0f12bee805f2be4164f2bbc57212b60431a2b42ebdb2b00d0ed2ad10e492ac7ba1e2a91ee712a8af6112a7db65b2a7c12ed2a51d5e529d57b0529c3318f29bbdef929a354c3299b1a33295db26d2947426228fc757728e7f88b28c79243289e87ba289c95072877e84c286cb8e72856841227e2294927b9bfe1279c250d279535542780e5cb276b24d7274b45cf2729d2b426ff8fda26cf288c267fe36326550540264f9a5c2640cd66262f66e0262e6616261dd0b2
  | 6, 6 => 0x34608360343b4e18342a19cf3414ebf13412286f340a509433fd0e36337939623361118e3343e39a33318efb32fcf47f32f3a6de32d7035d32d3405c32a50cd232a171893289e92932530685321b70b33216e1eb31faa9a731a9efca31949a02317ffe71315e8b563152f94b31255c9e3100485330e9a17930e4b5d730c1ffdc30b117c6309f44673095671c308f182f3084056f3071309e301dfb693014fc943005b71f2fe4f52f2fe39c9c2fd29bb12facb0e42f9634912f90b5d52f8df08d2f7e5ff32f7e16752f7dd14f2f61f1a42f541d1e2f4c3cfd2f2115aa2efbc28d2ed1494c2ed06dfa2eb518e42e9ed1a42e9a8ca62e6b1e462e2fcfe22e29f906
  | 6, 7 => 0x3acc6e253abfd7ba3ab073193aa6b79b3a8e0deb3a85e1593a4b07763a3a53b33a0e2e943a0754533a01d00539ae5ff1398e074e396c74f2396a40383938a8d538e7d91338d53c2738d448ec3899dbd33830ff1d37d83cb637cd358f379c315d37882dd7376c07f4375e32e03759a6f03758a0b83744b8813705acea36b7540436ace45336920d29368fa858365f06c836574049364af261364724a5363254cb362339013618cef13609956235f3e15035dae29e3589aed4357b66843574b175356d6a5c352f408b352f2a30352342d83515593b34fa32fb34e3f05e34cfa3e034b5192234b0cb8f34a462df34a009073497bce4348047d93465002634637c9f
  | 6, 8 => 0x4309018e42f73de342f19a6e429af6de42973adb428d0354424d6300422dea9c41ef7a9641caecdf41c0a2074198f2d14182a54841790f1f4169a659414e29f7411a2d8d40a33cfc40808b0b407e1a0540521c7c3ff7a8783fe00d1e3fd749383fcdcd153fb4d4913facc3b93f6e5bb03f5d635b3f4a3df73f481bd53f1d5b413f1826db3f11d7743efa01d13eb8e7b73e9f27f53e8876823e4f75373e49a4933e0d4ad33de06abd3dc9c80e3d8944ba3d867f143d67fb903d5665d53d3d24ed3d1225923cf96d553cb1320b3c6008eb3c4f51203c27e7bf3c25a55d3c22e08b3bfb0d3c3b49ff043b2e37d43b2c09193b27f2453b1e5a1b3b0397a63afb3b9e
  | 6, 9 => 0x4b9420f54b64397b4ad7f59e4ac220864aa78e7f4a9023c44a50a71f4a4e74df4a27908149c04ff549a52f42498f2390493b3e5348fce799488542c248618ed74818da8f4813009347f71c9347f5801447dfadaf4788d3004728325f4719465e4710e0c4470e2943470a925a47043b7046f2fd0b46ec485246d83a2546995043469194cd46912e38466d2e50466697ff465fe3ec4656db68463eadf045f78a1b45e0694445ccacdf457eb7a64579fd48456d0ba0453969144535ec66451864d144ce56ea44b93082449d80534478d074444a20b3443d9fe34436478f441e8c2943f9deaf43e3189343c851ba43bcbfaf4325e968431deb01431ade2a430ff169
  | 6, 10 => 0x53bd633d53b9c923538d03785383a22e5382c70552dfe35152964779524d9331522a38b6521213c051ebccc751d491ee51b4045b518b59705181ed3f511a87ca50ff824c50ce08e55080b85950663f6650321f92500a7aab4fe384424faa3bda4f887b6f4f774ac54ee958f44edb48364ecdcc364eb239ba4e8867bc4e7adee24e54ed4b4e4baecb4e308bdf4df312124df121634dd79d914dc0d3ee4db2e8ee4d9f0dca4d89c0dc4d86df324d8640f64d5e02cc4d513a794d2fc3374d23afea4d08c7c24cf0c5dc4cedcc664cd3ac924c9f68ef4c7b51494c7936224c71d22d4c7126934c6d9a1c4c67d2ee4c52d1e34c4783a74c1113e34bb75dea4badc7c1
  | 6, 11 => 0x5aa3dacd5a87ab0d5a84738e5a6ef1c65a52c6e95a4974135a3f334d5a3d037f5a2e418e5a1cc70359fe025d59bc7fc259b5fc7e59b520e4596861d95966f184595f618958fe586858fdc3c458fa937858f75aed58e6f25c58c905b058c15e0c58af9784587b68595865448158618538584d6a3b581fdb7857f58c9057b46a9a57a841e2579c512c57889aaf57791dc557647bd95761180d570257cd57005ddc56c4eeaa56bd89a056ad6a62569c8b9056664a68564cdef7562e52ec5606e48855f5284855e50f0855c6356e55ac98025587b165556b85ef554c2562551ce11a550b4b1454ea5b3954c4ef5e549851575487e91c544d4f7b53ec6bac53db913b
  | 6, 12 => 0x63534e516337cf49632c138f631ac11562ffb6df62f7203662ef09f862d40d9262c36fa262ab9d366294660f623763e462164d6d620b966a61c0daf561add6676154184f6135a227612db6236119b3ab60a495d3609daab8609a907560627d45603fd9006029e0ea6011f9b35ff5b7315fd924e85f9423af5f8bfe035f84236f5f7866335f5c46da5f4332a65f3ff98c5f12d6095ef024185ec37a3c5e97d1415e434cd05e2e75555e2e0e305e21244e5df775df5d51b01d5d3e4bb25d0ca01c5d0363f15cf6ce0f5ce473a75cc8b9795c9c331a5c56672d5c4f4d8a5c3d6f005c34cd135c2dad305c0ef5a65bb39c3c5ba44ac45b4f406c5b3607505ab570fb
  | 6, 13 => 0x6c6d183a6c1a4ba76c05b0166bef31f66be961486be43cfb6b9a82906b8784d76b6e814a6b1cb35a6b17bd386add4a646ad94e756ac879b46ab7309f6a83b4256a286d796a14ae5169f3747769bbe99a69762fd4693f61486931acd068dd3e2768b659ba686a785568548ee6684ed56c684073cb67b2d6bd679d2b4c670424d266d7558c669f7d9c6695dfaa667e68fe666183d766238f8765fb51eb65fa337065e0e92a65d90366656abff2655792666554e91f654f3c7a653a50916516f50d650a0f8a64ecbd9864cff18e64bfffb664a41e316493ff1a648bc13a6464de7f6442206a6432baff642b4f8d6421cea56420fcd363f4caac63f00e1e63da2739
  | 6, 14 => 0x74a13adf747db29374656a02741c310f740bbea173deaade73c8a1b273bb450c73aae876735eb978733cc63a731dd7b3731d9bc07298aff87293a74e727bc017725f7d9572470d2871d8028271c722eb71b0f96c71982fad717627b5713d99cb713d10907130a46c712a8d6570bc684570a8eaa67053c539700d93e16ffb054f6fe9a6886fd0091f6f92c96d6f89a1c16f7717e56f367d346f20099f6f137aa86f0c402c6ec079dc6e9a9d966e640df76e5dbf0a6e48274d6e312aad6e0e11286dfd2ce96dccef076db314ae6dae51176da3b4166d5a53076d58f2016d27232e6d0da1316d065b786d017e506cda959d6cda53ae6cbf40b06cbd8a686c84ff45
  | 6, 15 => 0x7c6365397bfde6a97bfbdb8d7bd1b70d7bb5b46c7b848e5b7b72526d7b4ee99d7b19710f7b0042dd7aeca21a7ae0cda07ad7c9307ac68b0c7ab1216a7a776b9d7a6c2fa37a61f4577a61aa097a3d11b77a04c1c179f82a8c79e457ac79d9cce87925adf879238a6e78f1ea3878eeb37d78d3a66878cf563878ae8ddc78a547bc789b15007842c9ca78373840781a12ed77e7bb1077e6f97577d957d077ca1ab377b5d474778f0ba9776eabe077145f5a770f4e3f76fde26376c323a676a9937476a966e376a7fdce764585d5763ce703761754db75ff193a75efb07475d434127560e69a752d360675294717751566f174f8dff874f479e974e8015f74e1753d
  | 6, 16 => 0x8328a24d82dce69482ccbb3b82b2d6b1829619e282941f7e8270e16c8243af01822f41f28209a74381fe2b0181fc8fd181da549f81c7eef281b3d79c81788a91813cdc82812a40408128ddf88118530b80fd68ae80e9850580af5cd1809af1118099dd2e8060f1568033d1dc7fa7a65c7f999a6f7f875d137f5f3d377f2e133d7f2d989a7f1640d77f162ddf7ecb07137eb4797a7eb2bc3f7ea9835a7e98c3ef7e667ce37e6481407df7cdf77defce0b7dbbf3e27da3714c7da1c2f37d833e757d8277927d81839c7d809bfb7d692b8c7d674b5a7d512f367d4710c87d4314d97d2e058d7d1a010c7cfbddfb7cab4ef27c8480f57c7b8a2f7c746d857c6ca7c6
  | 6, 17 => 0x8bae48e48b967e3e8b703d3f8b4d05908a8d54ac8a84cfe28a51f6aa8a404ee78a31b18c8a162a828a0bf74c89f056ad89d8724489ad985389a9734e89a0e2df89651a83894af97989360db78924a1b688c9cc3288c0f0ca88a1d736887f5fa988625c368860987f88406b9d883f88208833a9b487cc21bc87c94b2f87c655a587bee9158765ed6c873d1d23871dd8fc86be98d286b135a986b042d186a1606886981ddb868d5771867efea98671d6e2863d0f8f8626eb7585a091e5855da74385505a078526880984fcb60b84c7e0ed84c5da1d8489654e8485e9b58474a79384328fda83df523383c113ff83b67d78839f2b3c839a8d86839453c9838dabe2
  | 6, 18 => 0x927b3e35923bd706922ade199227074a922202d1921641fa91ea2d7e91c980f691c3320991b4275091a8a88b91a5913791223d359115123790b3b74b90aef7f0909cdcb59069c14a902695cb901e47c78fd54a878fcf85108fb24bea8fa338c98f97cbf18f82ab368f7fb5ba8f65a45f8f5b40ab8ef61bbf8ef56faa8ee298fd8edce8648ec76cc58ebe1df08eaa0fc08ea94a698ea91e798e878f0f8e66ee7e8e59522f8e4314e28d7d06828d56f94e8d393a898d2f93368d296d798d14c11b8d05ac678d0173dd8cfceeaf8cba55748cafea5b8ca5e5938ca00cef8c9510d28c6754258c4efcb68c44f81c8c35f32e8c305f5e8c29befa8bf12d928bdf792b
  | 6, 19 => 0x98bc47b198a6d5f3989ce8d7989978c698993a0a987a51009878d25b98599435981e4080981aaee397d8addb97d2673b97b096a997aa50c997855c6d9757acf19752602697509669974979bd971ce01197109229970c960a96b4274f96af805e96a2d67c969ae38d968d987296648c299608f1a095d9715195c75f9895bfd2c395b461b3956a02a7954642499536819f9530690a952bac7c952a9fee94e2be2394cc472194935c3994588b6194580ad7943f9d9794322a3f941bf361940192f093c603a793bb1a5c9398e0249387205f936ca401930355a692f0d13192ed4ba092e46e7292dc2d1392d27d9992b47f7092b4184b92a4d7e892967d77928f8dbe
  | 6, 20 => 0xa14cd689a1454acba127e454a0d53b08a0c5401fa0990c23a08e387ca07c35afa062d536a05eb50ba03ce3c9a034879d9fed01919fd341cf9f7e877f9f6b3a419f5f58909f5dd5099f4e83cf9f12f8d89f098a4b9db788b79da0aded9d7a49429d59bf379d2f1c9e9cdfe11f9cc58c569c98b5679c4c4a2b9c43ad669c2e52649c2602879c18e8c29c021d8f9bd872909bd58d479b63c69c9b5736bf9b383dea9b2f12d59b11c62f9b03df0f9ab5ad989aaf928f9a9aa99e9a7b68d69a754b229a41f0529a3f4db39a35e82099dd9c8199d5469599cfb3d099c3d14f99c05aac99c03c8199b6702099b4522e99a6e387992ad461991a09359901e43f98d8949f
  | 6, 21 => 0xa859dc9fa8528ed9a82fb4a8a81f03bba7ee977ea7e69052a7d3c90ba7b89cd3a7b7f99da7b6aa4fa7b112ffa7a3a5dba798fb65a77f607fa75eb3a0a7061d52a6f4b12fa6c1d13ba681c759a677c3b4a63e9811a63a8704a5a3f32ea57d1fdca55f001aa5300429a50886fea50043dba4fde125a4fc6b94a4ce50bca4cb52b5a4a78672a450d0d5a44ef804a44d0fd9a4343ebda3cd4050a3bb3444a3817cdaa352b000a34fdd95a3368cc4a32fb45aa30d4d41a2df275aa2d387aea2ce3168a2b11961a26a994aa25fa3a0a254e4faa23f864ca23f10eba23928b7a2390c89a2384aeea22dc980a2003086a1db5db7a1aa24f8a18c6593a18718c8a1609fb8
  | 6, 22 => 0xb2b60719b2b1ba1eb2b16c8fb21b48f4b20ce5c9b20881adb202e6e6b1eb62f1b1c91ef4b157e592b152d1e4b13a7099b139065ab12d6053b0d6726db0d538cdb0a9ddf1b06bd633b06936f8b066581eb02b5c02afaef8bcaf8ce8a0af803354af5b5c79af4e0784af19960baf059accae8e567cae08a91fadb5d25ead88ada9ad6508b7ace52f3aacd1de4baccc3ad3acba9654acaa6cb9ac6dc52bac6d0390ac63fec3abcfd18eaba932fbab95585aab949ac5ab4eba27ab40601fab00ae4aab00695baacb8ff0aac3c736aac2f11eaa42743faa1a2755a9b34021a9acbe1da99b710ca985995fa91e6979a8fad4d3a8c42078a8af38b8a87d017ca86bf23e
  | 6, 23 => 0xb9f8ce78b9f85c24b9e3b15eb9df50e9b9cddc46b9b4ebf6b9ac9224b99ade82b9968efbb982c026b941cd78b91f48aab89531e7b8754f88b8752a0bb849fba1b83e9019b8312347b7f6a156b7db4d7db7d3bc39b7cbaa7fb7818fa0b780f8d1b762f0afb7624f92b759a016b71c290bb70b8c48b6cf437bb6ce7e24b6bbcb3fb6b69c95b67e85eab63bb47ab6330e3eb617019cb600566cb5d38b86b5affb01b58372c9b539d295b537f7ccb53566ecb4c96a04b4beab5eb4a1e423b4830305b4783a4fb456dbe7b3f62bf7b3ebbbb7b3d47379b3bb5f17b3834afcb36e810bb34153fdb33f016cb33cb148b331484eb32f8d75b2e81e35b2d15bf1b2c87b6f
  | 6, 24 => 0xc2449abac2006321c1affff0c190763ec18dc033c1835c6fc15c52bdc135f476c10578c8c0cdf160c08a78d1c06f7163bfcbeb1bbf9be436bf8eec64bf8267b0bf7ac9e5bf49d619bf2eb316bf1b01a9bf0b9b5abee8cf14beb7bba7bea0830dbe94372fbe79597ebe6997ecbe3d997ebe3300cabe2acbcbbe074fe5be04fe4bbdff131bbdcc94cebdbe2cbebda339adbd983225bd8b3859bd430f80bd355654bd3202dcbd2f2bccbce62531bcdb8370bccee9c3bcc7f0f6bc676acabc55e187bc4daddcbc168481bb858af9bb7fb67bbb7d8dedbb502a77bb3170febb2de6dcbb11a04bbaee2e2ebaafbcbfbaa304f5ba91efa4ba250151ba21c001b9ff81bd
  | 6, 25 => 0xca34e821c9f1bfa7c9eb647cc9ea7394c9e0f250c9ccb713c9c7b516c9c21f68c9b67325c9ad9785c98c361dc982ef46c9267799c91a9387c90c8f71c90c7cb5c9061393c8fb9271c8d65271c8baece1c845fac1c83c42f8c803a936c7e20960c79aa72cc76d40f8c761404bc757a961c71bc42ac6c74799c685a607c6800d57c67df314c664e11fc663499dc6302838c6178718c5c818f4c5c0278fc59b0eb2c5920f26c5820377c5375be9c522e6d0c51e5e0fc51b8082c4e94432c4ba6a74c4b76331c4b51486c46be923c451e493c44373b9c3e14ac6c3cb479dc3bd64d9c3790ddec35504a1c32912cac2d01e82c2779b01c26a5805c25ddb93c24ebdf3
  | 6, 26 => 0xd2c803f1d27d11ded27a3f17d24f744dd1cf2b62d159016ad1467602d125a026d11a8567d0e4eef8d0cdffdfd09b624ed080abebd05e7cabd04335e9d0234ea9cfc4bc01cfa6f5fecf6c4c43cf4feb95cf07779bceef2316ceb7fad4cea64309ce900a5ece8acc57ce68029ace52c4face46469cce41bb0bce1e91c9ce0eeab3ce0cd204cdf91d87cd8f3d05cd695c6dcd6672cccd411603cd39c9f0cd38c51ecd05eed4ccfbb608ccf6f564ccf6b593ccf00397cce2aacdccac53a3cc6477a9cc59c83acc4ae8cdcc49174dcbf846eacbec868acbeb4a79cbb967bbcba2ea2ccb90755ccb6a665dcb63b748cb3968f0cb28e097cb27f900caea9644ca65c6aa
  | 6, 27 => 0xdb0c07e3db07ec4bdae275f7dabf0a27da7a3d0ada2f8293da246ceeda157a7bda0a6872d9e50a35d9c4f616d9bf7c3ad9b091b4d9aee793d998bfc3d96b521ad96ae784d9652b0ad94fc849d92c4335d8e8c029d8e0780cd8d3f1efd87e4608d8534a6bd80a6b6cd8048efbd7fce579d7c9f8c1d7b67f97d7a1224dd74bdd3dd72006f9d70d1046d70ce76dd704caf4d6c6499dd6b5503cd6950074d67e7f7ad671f4bfd6614fe0d5f69d87d5d7a2ced5ccf633d5996700d57dd89ad55cb1a2d4c8d4fbd496048bd4895efdd4876499d4698a68d44fe58dd4201d1ed41dce71d3e33b88d3c7c128d3afd9f1d35b303bd34f4c29d34339c5d2f4ab19d2e37dda
  | 6, 28 => 0xe2506cd6e20eb7c4e1f683a1e1cf0aebe1a66e70e175e6cde174fc99e158e97ae14a65e5e122397de0ffe9f1e0f9d0c2e0ea08dee0bd0580e0a5703ce059f5b9e0448a96e024dcffe00fbf5bdff71dbcdfdd9d34df9bc6eddf7ade99df6f2322df56bc58df4c7131df3178fbdf232f78deb59d76deaad6d8de95aa1ade93520ade7b2aa2de772eb3de6f5347de43642ade17f42ade0676fcddc4ca0edda96389dda8a1eedd799bc0dd545ca8dd128ee9dce83e3cdcd8aac7dcc3a4f2dcb37b25dc8e7a96dc6c9a6ddc2fd69ddc16885adbd74a58dbcafc70dba8b14adb9cd32adb8bc212db830b27db655a49db59c1c8db55503ddb32cb6bdb1bd4c1db128f7a
  | 6, 29 => 0xeb397b52eb1943d4eb0c8c1eeb06b406eadbca4aea902df2ea5995a1ea0d902ce9eefb46e9e29ce8e9e03ddde9be45b8e9b5a24ce9a3dbc4e8d0ff89e8af1290e89ea8cae88eeaf7e83b2f9ee82cfae1e80ce7c8e7bfa2fae7a1aea2e73aa1c6e73776aae72fe04ce7033271e6de4c6ee6bf1127e6a1530fe67ee6c5e670d4d0e66e899ae65eb8bde63f3c10e619d1ece5c07ab4e567d70be50745d4e4f3c2c9e4f282f6e4d5abeee4c86da3e4907816e48cdc77e4704c9ee45460a0e449875ae438f1c6e40a1b75e4063d6fe39fa026e330a9abe2ffaa39e2f6c8f9e2edd61be2ed9f4ee2ececafe2ea724fe2d84ec9e2c67b84e26c3903e269044ae25e5a1a
  | 6, 30 => 0xf16c2f4cf1625da8f14dfb11f12278bdf10da847f0fb9201f0cf448df0cbe5cbf099be39f0805f43f06caa73f068d891f05d80aff015dc6bf0073d1befdd3853efbb1891ef9c8fadef6faf88ef6314f9ef5ae4dcef362d54ef2ce844ef0e3f32ef08b4aaeedc8d8ceed660d1ee9983a6ee908421ee8b74abee858bd8ee573519ee54b3c8ee3af611ee22fab7ee1c9916edb53f1aed84613eed4391caed376bc3ed3243dded2257f0ed1de3ffecfb3426ecdbb08decda12fbecb15418eca0f1a5ec92cc0aec8e4245ec8e3352ec7bf62cec73071aec6a236fec4327faec289e7cebd4ade8ebc152bdeba9b53beba23326eb8fa3feeb71da3aeb60e8c7eb3db853
  | 6, 31 => 0xf8f724bcf8e8ad29f8e4b083f881c38ef843de63f8246ba4f8055e75f7e690a8f7daeb27f7d0dc11f7bcdf4af76bd6d6f7687644f7552a2bf73d0b7af7304b98f717e83af7175675f7071100f6e9dcbbf6c3666cf6aa5f7bf686436ef66e2e7af65e095df655f61bf62efa94f6056820f5f608d2f5d682bef5a02696f53d8cc4f52f8880f51bd128f51082ecf4d2caaef4c13847f491a599f4787e28f474bd4ff466fa6bf43243c9f4317bb2f42e44f7f421ee51f414f67ff40871cbf4073968f3bc1a1cf38b728bf353cf42f3536250f34cf41af326cbe4f30e038af2d3616cf2d09d8cf2c3a399f2aa3b38f275e22ef21f72fef20fcc9df19b3f5ff16fe0c6
  | 6, 32 => 0xffdef60bffcf2a13ffae031bff9461efff8ee1d6ff52034afedf6b98fedab076fed2eb3bfebee044febcb6b9feb572c6fea975f1fe66fc6bfe65df6dfe4d3641fe1b676efd90d7d0fd2acb00fd253683fd187cf4fcfb229dfcf9f456fcefdd24fcde888afcd8813bfcc35c05fcb8f4dcfc9dd9befc7c6dfcfc467b18fc376dc2fc2634a2fbe1bdd3fb9b8740fb760a2cfb6a01fafb5d9281fb5d4ea8fb1f5158fb03fd2ffb03cdaafadeaafcfa9d9133fa6e628cfa6a6548fa4e230ffa35fe19f9f0ab88f9d19cfaf9b4d14ff9991583f9818a2df95bd630f93d6d4cf90b1973f8fc8db7
  | 7, 0 => 0x2a49f71c2982f0a9292bcfa3282203292780884f26a5cf572649ec73264668cd258c480e24f2b48e249ff5e022c1e9542216817521c99be520bc0fdd202fbf561fc3c26e1f7d4f3f1f16380d1ea802361e3bac671e29e5df1c27b8bd19d6483219b88af718808a7e17aab85b16eb4bab1600da7615fb06b41495c9761463a74f13f52d3d13d00c0b13195c25129dfe450fdbc44b0fa1dedc0eb58cae0e8cab400e7383530df3a9c50debe53a0d5df6510d59fc0a0c74e5bb0c6da9dc0b13579c0afc43060ae759fb0a26f5fd08f6698f08669b7e08211c8607d6cfc007c232ef0755e2560713412c070d327e06757699055409fa03558ff1019d2ee6002ac174
  | 7, 1 => 0x57b612d957aad71457661a9f57647bd9573d80645722f6e6569c8b905660260a55b0396255604128548f0387545eb2a0532816c452b9fb64522a38b650ce08e55081c56d4f96a2a94f6aa5084f3843994da683cf4c5a1acd4bb75dea4ad7f59e47bdfd5c472e25f74696b54843e767d243e3189342b0cbf641690f40415bb2804093c2374093bf6a3fae35903f63e2d23e49a4933c148c763b26db903845e13f37f60e723742f58d36892dda36233901361f6a7a361a516835ca52d834b0cb8f34a05d4034868e873414ebf1341309da33d80d6533c4796132d3405c32a17189327a6bcf3275c69a317ffe71315e8b562f7dd14f2f36eac22d4ee8da2b490f63
  | 7, 2 => 0x8c115cc38b6ec794889a1c76886ab2df87d829ee87c4cf6d8734170386b042d186981ddb8687aeb385d40fba85b08dd7858d3dba840e858a81f029b780f7dc4880c5dacf7f5dffb97f482aa17f2d989a7eee0bb17cfbddfb7aa2b5877aa1ce377842c9ca75c4746c7529471773ba35cf6f89a1c16ec079dc6e245b706da1c3b66c44dd8a6c371f126c0ce20a6bf2120f6ad94e756a2a83696955366069478eab673bdbb865d90366655ea32164d145716410a77f625700df620c88e1620ace08618cfab1612065036029e0ea5e59933f5e21244e5d129b915c2e03685bd2e1d65b6e43635b18a81b5ab570fb5aa47af9592eb58e58e6f25c58af978457f58c90
  | 7, 3 => 0xb2250ec3b20881adb1ed5575aeff2d8eaef8a561aec567e3aeadce76ae64744fadd8816dad551b1cabe51739aaecc24aa9df3dc2a9d1b302a9b34021a9850e5aa8a88f5da84f12f2a6f26c63a6a2b5e6a56fde09a4a088c4a443a8c7a252f922a22f745fa15198b3a1454acba1451a55a0a2af16a05fc2c49ff48b659f9ebb499f5f58909dcd98c69dbf89be9d0080ee9bd674b99bbcfe5f9a610ae7992ad461992a6f0b992a284c9863010697ab739f974979bd9731a751965d278f9515d9ac94f8933b93e250f59398e0249345e14992b4184b92677485922a2e5090eed1d090b3b74b8f5b40ab8ee8f8598ebe1df08cf1d9728ce78f538c7d293d8c58e943
  | 7, 4 => 0xde17f42adde07f51dc4db2cfdbb99604d9f44d75d97bde48d869ccccd8534a6bd6f12a17d6965d35d5d7a2ced5653317d553ec49d503f40fd4eb50a0d3b632b0d33acc35d1e36423d1814d14d160a645d100744ad0e8f364d0b127e4d008aa5fceef2316ce8d4acece02d0e8ccfd8431cb3a316aca575ac7c92456fbc75b9e0ac67374c4c522e6d0c459b9f3c3e14ac6c33ee7e2c276e94ec228986bc0a4267ec0662372bfe4b3a3bfced975beb7bba7bce62531bc767064baa807cfb9f51aadb9e3b15eb9bba6c6b9ac9224b982c026b8e659bdb8a22e58b87c77f8b799c159b6e4533cb6945b02b6769e81b6166fd6b53566ecb3682c48b32f8d75b2b1ba1e
  | 7, 5 => 0xfe66fc6bfde5dfd5fb679e49fb17a60ffb03fd2ffa9d9133fa8b0680f9a4682af97e1a4bf93d6d4cf85151b8f7914169f609668af5ee16f0f5d9919cf51082ecf3dbecc8f33668d9f2c3a399f16c2f4cf10913a9f01d1233eee94432ecfb3426eba9b53beb723650ea15b027e9a3dbc4e884c7c5e5fc240ae4b9276fe489b698e3f418aee39fa026e3828b93e2b34df8e251e373e1ae80efe17cb21ce0ea08de
  | 8, 0 => 0xc3e14ac69dcd98c67f5dffb9202fbf561e29e5df
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x68004408d02148100405102104c420484182408c4018811a020902310022046481440800000010040710234480204001882045120081192011020080620420880408d10188118a031021040a204480824080003840992641020000000562804408060388100c05102000061040000000400000000000000080000003
  | 1 => 0x809884089100881182031023040e204608044080002440922621021040220460814408c80088120003102340062040501c408c41048118a62102344842046281c4081231081000010810000610242908408c901881188051022048020460014409043248102464902344022046098040850038811a0051020000a102
  | 2 => 0x80208900188100040882000c810440804408003144100040082000c110400082208003104100005082000c010464192408400388108207102104062046481c408c43148100007082214c42044801c4081101881000648823000620448004408c410081020071023200620400004208c502881000408812440e204
  | 3 => 0x10003102244062044281c4081002881180071022040a2042881c4084001881108071020400620440004408810388102207102144022044280c4084000881108031023100e2042800440840028811000710220406204428044085002881180011023200e2044200440885028810004288200084104
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x408081060808204081800608080
  | 5, 0 => 0x3a58e1b34644982e58a942648880203c40e1a3058214244070c0c284
  | 5, 1 => 0x109c3024c6c4252c048a4048c10f2e58b95042110e0c8500f3e08f03
  | 5, 2 => 0x5c00a16060812d06b028e4a54e023400ea004ac880420551b52087a8
  | 5, 3 => 0x40d931220d1314404b02605809548085144004101406410e1661781
  | 5, 4 => 0x2aa8326004518e70043b7040c08202d94b52c4c7b404cc115140c121
  | 5, 5 => 0x4c88b0836380987458b094ce410a04e01b32a4178858201165c0599e
  | 5, 6 => 0x5a48b21042028a52087250444b0b52b0b1b0270680260003b6238d19
  | 5, 7 => 0x661952202e4502585843d5e416162e0811a020848200601032ef0186
  | 5, 8 => 0x36a9c9380f4082400c43f046c1091a20025520810f2c0c1b17af87a2
  | 5, 9 => 0x10011a21e014ab10003131024c162615608108ca231e20d180c0919a
  | 5, 10 => 0x4754aa00c4b0a5204995424c025064042d406c11d040002b4408b2a
  | 5, 11 => 0x84600a3805c19606e4d332a0c5058294094106d0010cb8025106d02e
  | 5, 12 => 0x2470e31886c793108a1a6020961c24a901c440412d3a28323200852d
  | 5, 13 => 0x7221bbb04148028c1a2b34a204135c04b001c4d53d2c19522065d311
  | 5, 14 => 0x5470198040c10206090968e4148284001207220b01560d8820421819
  | 5, 15 => 0x278085263cc9d2c4cc02060c02e046cf01043c14840b41080258e16
  | 5, 16 => 0x68182144c5232c004084220b0722214295055c8e000498a5620100
  | 5, 17 => 0x100989b0a0d6ab00a58431080b0358f40881c8811a16081b31004440
  | 5, 18 => 0x418b031e2149824bc10726090cb5c092b10005d86204e53c2524ab3
  | 5, 19 => 0x2040004ac082368a0022c780810a0cb1a08698809a6409d4530002
  | 5, 20 => 0x3c58910103c0022c558ae00b209604205a12cea7ce5a0cb014609431
  | 5, 21 => 0x1058450043812c5a5d02c1e09996600c500722019306ccc02022d988
  | 5, 22 => 0x60412d26607b928a102b473d8823c2588144080882a84080402c100
  | 5, 23 => 0x600918536810330600108a239002045568e0424129405a7825a40988
  | 5, 24 => 0x58c40ad02a8b4d0608b0e02083412cb69035004a82161a0a326f0f00
  | 5, 25 => 0xc41ad250808204085829e4e68300501b3048108020dc8194874529
  | 5, 26 => 0x26c09a1105501c02a40040459996023928216845977829b832428182
  | 5, 27 => 0xa58102000201e10747232c0810132c408222098a802081332619308
  | 5, 28 => 0x4880820000520045a9a904f13206460709108679650809886664082
  | 5, 29 => 0x10ec4424660e16044d0880445982626c5311080b0314c4081040999d
  | 5, 30 => 0x2c2edc0961c04e15220998e580cb0c
  | 6, 0 => 0x560ab13a952a828608102040aad417556029212aa01e0a683875004d
  | 6, 1 => 0x734e96ad52d562d5408005666d46290184470c1d8275e688060a1d6
  | 6, 2 => 0x2c20083260c002920cb16aa4c1820806f15bb5019d017100000041db
  | 6, 3 => 0x141c7960008096ac80b4d2c081822d0cb3e923eb16b9542022d36d03
  | 6, 4 => 0x2c041cdac5a6cd870e1d4060c0021156a965807003aa4cb029a06f82
  | 6, 5 => 0x14b01000cb2d11601c300053969a0eedfad36182030c1032cb0b49
  | 6, 6 => 0x8556c20105d070eb80b50c0c3ab0eb030126c020758093b25904d
  | 6, 7 => 0x2d24b5504582121008b5a2d24216920008aac08b57a80ab5d0658b00
  | 6, 8 => 0xad68b49c556a818208d829a001830420b023724b02b4c41822c0c183
  | 6, 9 => 0x140e9000058159c36410204585b306042d6b40c98114944012ccc1cd
  | 6, 10 => 0x2c20243aa081839a20a830460b009a0a286070c088045802c0014083
  | 6, 11 => 0x35818386b50585858116045a6969a5902d0006eac8608081c2596e3
  | 6, 12 => 0x92c41045924b025a0c00002a81968620b03020aa88020cb22120e696
  | 6, 13 => 0x1f58243be5a4da06581962c82682ac202080176c042c0d4e10400081
  | 6, 14 => 0x6081c31544b56aa02e1604aad02020a1bd013424f2c0f216044c502
  | 6, 15 => 0xac0105906040960400b2d8682b2302080832c0808387550169a08b2e
  | 6, 16 => 0xb80404daf80b1662a0143baa1057ab0f081720c2200204002060c1c9
  | 6, 17 => 0x208b56b15415fba00120ca04503c2764d801541590160b01020812d
  | 6, 18 => 0x55b0662c041562600088090e18810581d7040c1d6a80c455bf7e49c
  | 6, 19 => 0x12ead50604182097c196080e18100581ad085b0080536a8b9a04201
  | 6, 20 => 0xa8000dc0534ad7d058080005b385860c0009a0eb5505596cd040cb01
  | 6, 21 => 0xd6025f9a0c080060c502040ee01040c803ad0c016ab643091054510
  | 6, 22 => 0x46580012d5ad000438683064ecd65b76a5cbe0efc9ad34080595e183
  | 6, 23 => 0xc00ab0400121822c080022d7cb56d2581830136484080c0d5ac0cb00
  | 6, 24 => 0x9541833b26b2b060ea96040ee932c080d9405820307a815a3004004
  | 6, 25 => 0x8620003040a084ab55002020aa0300226925aac1829a0c216ae58103
  | 6, 26 => 0x410259600832c58021020c1835800503aa4d680ae001166228180
  | 6, 27 => 0xd81022cc082b43aa0a68a0706b020774082d786c83088acdd9b64408
  | 6, 28 => 0x2c06bdc0480b60da0c84008041439b56c022c0031ac004181ac32c81
  | 6, 29 => 0x15415c920d64d2c08b0967589842c0818083540009a5b0c9400c116
  | 6, 30 => 0xac589600606e040600102065a182860018104005039b5618a02ac000
  | 6, 31 => 0x22805800080160858b032d59616040411202081c3040c4582c40b4d
  | 6, 32 => 0xc000000c009982021018246b6a02ab36e81aa04113060c1e12cb6c80
  | 6, 33 => 0x404fc3020c004400eed7be0021636230da07259822d500000734103
  | 6, 34 => 0x2d64b00057c180072770a9058005867419606b41cd04080c30403082
  | 6, 35 => 0x560182051c4600b3cb04050c0800400b00020eb4310081831008503
  | 6, 36 => 0x1241cdc03e182081818aaa080c3065a1d6400d441ae0c102065ab03
  | 6, 37 => 0xd0e684088378208042024004b0f060818800080bc0478193aa021c9
  | 6, 38 => 0x58dafc3140d6d92c0ed56920a483060a1840c081552c080032d36a16
  | 6, 39 => 0x86101801000102876812b50581810010b2d710eada1536b08040d6c3
  | 6, 40 => 0x4289d5b2064d5000e6c9400da0326081210766f8306a0196064c470
  | 6, 41 => 0x16589d6060000200681589b5e196060a0830404102086c182015c102
  | 6, 42 => 0x9b5e4890016682177ebc92c5815fbe06696c35018102101f11c04000
  | 6, 43 => 0xac0a07286061c3ae00b3306580d40558184045980440001540023081
  | 6, 44 => 0x8610059920c181060eb0310040952c0c4000560b161580115040d6d8
  | 6, 45 => 0xb80d6810058000260ea0104bc10306081da0040b0100b6a82aa58088
  | 6, 46 => 0x4101c9ba080c30606fcd9a5a0904658158044c1c39b580029a0b004
  | 6, 47 => 0xb53424908061825a0c083ac019839a22d03060502c000c50a073705f
  | 6, 48 => 0xac20b432c0c149c200181c305880065a0160934002be06b169bceb83
  | 6, 49 => 0xe80c00305566a08768bb1560c0a0ab580834020b5f0809883275ae88
  | 6, 50 => 0x2f5ae166eb0d829208159aa4c12d0a204020058181a8026da020d002
  | 6, 51 => 0x40e1840b0c002140badd0256d02860cb0106002542c100d802026d6
  | 6, 52 => 0x85ab02120c20205340162d241c9aa0e4d8275812d06001761407059
  | 6, 53 => 0x258181080c15c2c04183ac58082af68493440f04dbe582030780858
  | 6, 54 => 0x20045604b66c9bf54003bf34083060c0839a08b023ab02012a06b49
  | 6, 55 => 0xb008b2d095620146800830608192860c103150eada0811182020c100
  | 6, 56 => 0x4b2483aa00103000f05f0212684ef0c7024142b800000104156aacd
  | 6, 57 => 0x572b82b00ced5000045f07e41d70000182676a19d1126c039a081f8
  | 6, 58 => 0x458402000018305270d607364810968016af7c1160252b492a00108
  | 6, 59 => 0x604143220c07a0000000ab5418200b400305361165a28408070c116
  | 6, 60 => 0x602a2d0c9aaa0b0056cd060f000040824909ee6cd860ea8a922ea55
  | 6, 61 => 0x65a0dcac08882584eabb0486a0f0c021820610102212a182be00180
  | 6, 62 => 0x1534b56060ae000040458076501606049835b34080040c1c10802c03
  | 6, 63 => 0x609400f80c1562406e205b701020606a8a02581022c040045a00196
  | 6, 64 => 0x608149360cb08020960202080c9b3b0b5d08b0403025b0838212199
  | 6, 65 => 0xa000409dabf4080060c10008219a9020a6d62d570ad
  | 7, 0 => 0x8658b160058b542c581832c04b49ba5b0dd2d86d4d100c0830608183
  | 7, 1 => 0x726b00045815a2c58b5f065af962c0cb032c58b5804021832d0c1cd
  | 7, 2 => 0x6580962c581d82c00183b90ec83a85a1822d666d60400b032d56bd7
  | 7, 3 => 0xc0082162c581dcc012e0204581830724b03ab68b552c5809607581e1
  | 7, 4 => 0x60f01607770d502581019a5814d07581d82c0e19606002030334216
  | 7, 5 => 0x2c0ee960786b030600b032c5af969258b03000ee012c0e1d5060c096
  | 7, 6 => 0x658b039a001030458b032c58b58b25a1df2c001d42d56a03065ab81
  | 7, 7 => 0x2c58b01040eed7c2024d79208b03b40c15a0168b16020cb03017cb16
  | 7, 8 => 0xbe0cb169b5410306581960752c00080e1830762196c0121829b66683
  | 7, 9 => 0xaa0c182b364084b90c183c012e022c58088ae001d5060aa802c58081
  | 7, 10 => 0x6101962c10196020818307500cdaa0cb55100cb03065ab160736b03
  | 7, 11 => 0x9770049258416
  | 8, 0 => 0x162c58b16
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 1 => checkCutEntry dom_22 roots_22 4 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 3 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 4 => checkCutEntry dom_29 roots_29 7 s ws hint
  | 5 => checkCutEntry dom_21 roots_21 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 47 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 47 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 765 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 752 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 765 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split z5_336 (range_split z5_352 z5_368))))) (range_split (range_split (range_split (range_split z5_384 (range_split z5_400 z5_416)) (range_split z5_432 (range_split z5_448 z5_464))) (range_split (range_split z5_480 (range_split z5_496 z5_512)) (range_split z5_528 (range_split z5_544 z5_560)))) (range_split (range_split (range_split z5_576 (range_split z5_592 z5_608)) (range_split z5_624 (range_split z5_640 z5_656))) (range_split (range_split z5_672 (range_split z5_688 z5_704)) (range_split z5_720 (range_split z5_736 z5_752))))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1776 : ∀ i, 1776 ≤ i → i < 1789 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 1776 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1789 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432))))) (range_split (range_split (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)))) (range_split (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))) (range_split (range_split z6_784 (range_split z6_800 z6_816)) (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880)))))) (range_split (range_split (range_split (range_split (range_split z6_896 (range_split z6_912 z6_928)) (range_split (range_split z6_944 z6_960) (range_split z6_976 z6_992))) (range_split (range_split z6_1008 (range_split z6_1024 z6_1040)) (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 z6_1104)))) (range_split (range_split (range_split z6_1120 (range_split z6_1136 z6_1152)) (range_split (range_split z6_1168 z6_1184) (range_split z6_1200 z6_1216))) (range_split (range_split z6_1232 (range_split z6_1248 z6_1264)) (range_split (range_split z6_1280 z6_1296) (range_split z6_1312 z6_1328))))) (range_split (range_split (range_split (range_split z6_1344 (range_split z6_1360 z6_1376)) (range_split (range_split z6_1392 z6_1408) (range_split z6_1424 z6_1440))) (range_split (range_split z6_1456 (range_split z6_1472 z6_1488)) (range_split (range_split z6_1504 z6_1520) (range_split z6_1536 z6_1552)))) (range_split (range_split (range_split z6_1568 (range_split z6_1584 z6_1600)) (range_split (range_split z6_1616 z6_1632) (range_split z6_1648 z6_1664))) (range_split (range_split z6_1680 (range_split z6_1696 z6_1712)) (range_split (range_split z6_1728 z6_1744) (range_split z6_1760 z6_1776)))))))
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
private theorem z7_480 : ∀ i, 480 ≤ i → i < 485 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 480 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 485 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 27 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 27 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 10 := S_31.noCircuit

def isoMv_55 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_55 : Lower dom_55 roots_55 goal_55 10 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 1, 9)] (by decide +kernel) (by decide +kernel) low_55

def target (x : Fin 6 → Bool) : Bool := (15914683491452604666 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [15, 10]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_129564__k11_aux

theorem PEqualNP.Outside.V_meta_129564__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15914683491452604666 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15914683491452604666 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129564__k11_aux.upper, PEqualNP.Outside.V_meta_129564__k11_aux.lower⟩
