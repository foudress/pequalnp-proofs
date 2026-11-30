import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105914__k12_aux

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

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_100 : Nat := 0x11000000110000001100000011
def goal_100 : Nat := 0xfffffffff0f0f0f0f0f0f0f000000000fffffffff0f0f0f0f0f0f0f000000000
def roots_100 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfffffff0ff000000fffffff0ff000000fffffff0ff000000fffffff0ff000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_99 : Nat := 0xf0000000f0000000f0000000f
def goal_99 : Nat := 0xffffffffeeeeeeee8888888800000000ffffffffeeeeeeee8888888800000000
def roots_99 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_101 : Nat := 0x33000000330000003300000033
def goal_101 : Nat := 0xfffffffffafafafaf0f0f0f000000000fffffffffafafafaf0f0f0f000000000
def roots_101 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_102 : Nat := 0x55000000550000005500000055
def goal_102 : Nat := 0xfffffffffcfcfcfcf0f0f0f000000000fffffffffcfcfcfcf0f0f0f000000000
def roots_102 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_108 : Nat := 0x1111000011110000111100001111
def goal_108 : Nat := 0xfffffffff0f0f0f0fff0fff000000000fffffffff0f0f0f0fff0fff000000000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_116 : Nat := 0x110011001100110011001100110011
def goal_116 : Nat := 0xfffffffff0f0f0f0fffff0f000000000fffffffff0f0f0f0fffff0f000000000
def roots_116 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffff000000ffffff00ff000000ffffffffff000000ffffff00ff000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffffff88ff000000ffffff88ff000000ffffff88ff000000ffffff88ff000000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xfffffffffefefefef8f8f8f800000000fffffffffefefefef8f8f8f800000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xffffffffeeeeeeeeff88ff8800000000ffffffffeeeeeeeeff88ff8800000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xfffffffffafafafafff0fff000000000fffffffffafafafafff0fff000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffaaaaaaffffff00ff000000ffffffffffaaaaaaffffff00ff000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffff0f0f0fffffff0ff000000fffffffffff0f0f0fffffff0ff000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xfffffffffcfcfcfcfff0fff000000000fffffffffcfcfcfcfff0fff000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffffeeeeeeeeffff888800000000ffffffffeeeeeeeeffff888800000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xfffffffffafafafafffff0f000000000fffffffffafafafafffff0f000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffffffcfcfcfcfffff0f000000000fffffffffcfcfcfcfffff0f000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffffccccccffffff00ff000000ffffffffffccccccffffff00ff000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffffff8ff000000fffffff8ff000000fffffff8ff000000fffffff8ff000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfffffffffefefefefff8fff800000000fffffffffefefefefff8fff800000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffffeeeeeeffffff88ff000000ffffffffffeeeeeeffffff88ff000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffffafafafffffff0ff000000fffffffffffafafafffffff0ff000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffffffefefefefffff8f800000000fffffffffefefefefffff8f800000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffffcfcfcfffffff0ff000000fffffffffffcfcfcfffffff0ff000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffffefefefffffff8ff000000fffffffffffefefefffffff8ff000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_56
def pairsG : List (Nat × Nat) := [(8, 24), (8, 40), (16, 24), (16, 48), (32, 40), (32, 48)]
def r1sG : List Nat := [8, 8, 16, 16, 32, 32]
def r2sG : List Nat := [24, 40, 24, 48, 40, 48]
def mpG : Nat := 0x3f
def pool6G : List Nat := [17627085809688]
def xsM : List Nat := roots_56.map (· &&& dom_56)
def goalM : Nat := goal_56 &&& dom_56
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6b68f5ef
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4040404000000020200000202000100010001000100
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 57 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30303
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ab57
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_56 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_56 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_56 == dom_56) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_56 goalM u ys) : RunD dom_56 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_56 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_56 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_56 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_56 roots_56 goal_56 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_56 goal_56 := by
    have h0 : isConstB dom_56 goal_56 = false := by decide +kernel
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

end S_56

theorem low_56 : Lower dom_56 roots_56 goal_56 4 := S_56.noCircuit

def isoMv_100 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_100 : Lower dom_100 roots_100 goal_100 4 :=
  lower_iso isoMv_100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56

theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101010101010, 32, 36)] (by decide +kernel) (by decide +kernel) low_56

namespace S_99
def pairsG : List (Nat × Nat) := [(1, 65), (2, 66), (3, 35), (3, 67), (32, 96), (33, 35), (33, 97), (34, 35), (34, 98), (64, 65), (64, 66), (64, 96)]
def r1sG : List Nat := [1, 2, 3, 3, 32, 33, 33, 34, 34, 64, 64, 64]
def r2sG : List Nat := [65, 66, 35, 67, 96, 35, 97, 35, 98, 65, 66, 96]
def mpG : Nat := 0xfff
def pool6G : List Nat := [70382201815617]
def xsM : List Nat := roots_99.map (· &&& dom_99)
def goalM : Nat := goal_99 &&& dom_99
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbc45cff8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000f00000000c0000000c0000000c0000000ca0000000a0000000a0000000af0000000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 100 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f018e06de00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9f45ae2edf5b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_99 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_99 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_99 == dom_99) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_99 goalM u ys) : RunD dom_99 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_99 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_99 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_99 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_99 roots_99 goal_99 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_99 goal_99 := by
    have h0 : isConstB dom_99 goal_99 = false := by decide +kernel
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

end S_99

theorem low_99 : Lower dom_99 roots_99 goal_99 5 := S_99.noCircuit

def isoMv_101 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_101 : Lower dom_101 roots_101 goal_101 5 :=
  lower_iso isoMv_101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60

def isoMv_102 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_102 : Lower dom_102 roots_102 goal_102 5 :=
  lower_iso isoMv_102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60

def isoMv_108 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_108 : Lower dom_108 roots_108 goal_108 5 :=
  lower_iso isoMv_108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60

def isoMv_116 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_116 : Lower dom_116 roots_116 goal_116 5 :=
  lower_iso isoMv_116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60

def isoMv_120 : List (Nat × Nat) := [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]
theorem low_120 : Lower dom_120 roots_120 goal_120 5 :=
  lower_iso isoMv_120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60

theorem low_59 : Lower dom_59 roots_59 goal_59 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 34, 35), (0xc0c0c0c0c0c0c0c, 33, 35)] (by decide +kernel) (by decide +kernel) low_56

namespace S_103
def pairsG : List (Nat × Nat) := [(1, 65), (2, 66), (3, 35), (3, 67), (4, 36), (4, 68), (5, 37), (5, 69), (6, 38), (6, 70), (7, 39), (7, 71), (32, 36), (32, 96), (33, 35), (33, 37), (33, 97), (34, 35), (34, 38), (34, 98), (64, 65), (64, 66), (64, 68), (64, 96)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 32, 32, 33, 33, 33, 34, 34, 34, 64, 64, 64, 64]
def r2sG : List Nat := [65, 66, 35, 67, 36, 68, 37, 69, 38, 70, 39, 71, 36, 96, 35, 37, 97, 35, 38, 98, 65, 66, 68, 96]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [70515329024322, 70510599808096, 70399381684801, 36315028537891, 70399366865988, 36315028538404, 37526207349027, 70511050834497, 37414540165411]
def xsM : List Nat := roots_103.map (· &&& dom_103)
def goalM : Nat := goal_103 &&& dom_103
def NN : Nat → Nat
  | 4 => 4
  | 5 => 18
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x915c432a7079690e5acf12600d5f9974
  | 5, 0 => 0xedd73716d82ce068bd9e71baa7f41b0ca5917a6584868007826aa3086bc8207d5d54ea285c5299774b598b5a4a71c6c846a842c9459e545930681e531e36576706c00bcd02a04086
  | 6, 0 => 0xe925ee85d47bd0bbc40830e3c28ef5cbb8ed2929b68a88829c85eec973cc99f45c52997757a150e6518273d246a842c91a7f63ca0354f1b0008aaf35
  | 7, 0 => 0x57a150e6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfc000000fc000000fc000000fcfa000000fa000000fa000000fa00000000ff00000000000000ffff000000ff0000000000000000ff000000ff000000ff00000000ff000000f0000000f0000000f0cc000000cc000000cc000000ccaa000000aa000000aa000000aa
  | 0, 1 => 0xf0000000f0000000f0000000f55000000550000005500000055ff000000cc000000cc000000ccff000000ff000000f0000000f0f0000000f0000000f0000000f0030000000300000003000000030000000000000000ff000000ffff00000000000000ff00000000
  | 0, 2 => 0xff000000cc000000ff000000ccff000000f0000000ff000000f0ff000000ff000000cc000000ccff0000000000000000000000000500000005000000050000000533000000330000003300000033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x4194444a0e64398a44188204
  | 5, 0, 0 => 0x4a16082ac102914eb0148a358412542c312281073111020808a942c2054ac202aa0107915610148a83adc4541cc022a16d0115066048a9419615
  | 5, 0, 1 => 0x128081ea103ca45
  | 6, 0, 0 => 0x8081e4542c2024992858404641961011808582045020eb01146858404642c2029180942c2050216101150c58404602c202916a8584046a216101190b984046
  | 7, 0, 0 => 0x8584045
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 104 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0ffe01cffdf00ffff00000fff000000ff00e0f0e01cccd
  | 0, 1 => 0xfff00ffe33320e0f0ef00ff0000ff0f1f0010fffff0ff000
  | 0, 2 => 0xfff0e0ffff0fe0f0e000000fe3002f1f0f1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6edffe57dffd700aabf92aabffffffcdbff02e4f0e13cccd
  | 0, 1 => 0xbb600fec3332af6f0efdbffb449ff091200106d5548ff554
  | 0, 2 => 0xafff5ecffff4ff6faf892000a82002d1b0f1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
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
  | 5 => 18
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe925ee85c60b3edcb8ed2929b69daa2eb68a888299f2dc3d8b43809f7a4cca3a71a1e76d6d85c51d5cd82f91597c130257a150e6480f26214800f5003de1d3e52de8de6906f61703
  | 6, 0 => 0xda35fd99d4974199cc6a48b1ab551a9392301140669d348b0cd8a6900c73a1b209c56267
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x50443c93
  | 6, 0 => 0xcef1
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_99 roots_99 5 s ws hint
  | 1 => checkCutEntry dom_101 roots_101 5 s ws hint
  | 2 => checkCutEntry dom_100 roots_100 4 s ws hint
  | 3 => checkCutEntry dom_102 roots_102 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_103 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_99 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_101 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_100 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_102 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_103 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_103 == dom_103) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_103 goalM u ys) : RunD dom_103 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_103 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 0 = true)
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
  scr dom_103 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_103 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_103 roots_103 goal_103 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_103 goal_103 := by
    have h0 : isConstB dom_103 goal_103 = false := by decide +kernel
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

end S_103

theorem low_103 : Lower dom_103 roots_103 goal_103 8 := S_103.noCircuit

namespace S_107
def pairsG : List (Nat × Nat) := [(1, 65), (2, 66), (3, 35), (3, 67), (8, 40), (9, 41), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (32, 40), (32, 96), (33, 35), (33, 41), (33, 97), (34, 35), (34, 42), (34, 98), (64, 65), (64, 66), (64, 96), (72, 73), (72, 74), (72, 104)]
def r1sG : List Nat := [1, 2, 3, 3, 8, 9, 9, 10, 10, 11, 11, 32, 32, 33, 33, 33, 34, 34, 34, 64, 64, 64, 72, 72, 72]
def r2sG : List Nat := [65, 66, 35, 67, 40, 41, 73, 42, 74, 43, 75, 40, 96, 35, 41, 97, 35, 42, 98, 65, 66, 96, 73, 74, 104]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [79307143856705, 79306759940192, 70382201815617, 79212637806658, 37431852214307]
def xsM : List Nat := roots_107.map (· &&& dom_107)
def goalM : Nat := goal_107 &&& dom_107
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe7f7a6c377cd6a4b717669b4274ad455
  | 6, 0 => 0xd9cde658
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303000003030000030300000303f0000000f0000000f0000000f0000000000f0f0000000000000f0ff0f0000000000000f0f00000000f0f00000f0f00000f0000000f00c0c00000c0c00000c0c00000c0ca0a00000a0a00000a0a00000a0af0f00000f0f0000000000000000
  | 0, 1 => 0xf0f00000f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x846215461705621505432105
  | 6, 0, 0 => 0x462105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 108 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc7c38f001fc3f00ffe07f800fc03f801c1e3801ccdbf80000
  | 0, 1 => 0x7ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb46c38f093fc1b00a9727fab4ff6ffda5c9e3893ccdbfc954b
  | 0, 1 => 0x36ab4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe55dcbbdd9cde6585a5ef9a8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_99 roots_99 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_107 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_99 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_107 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_107 == dom_107) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_107 goalM u ys) : RunD dom_107 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_107 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_107 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_107 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_107 roots_107 goal_107 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_107 goal_107 := by
    have h0 : isConstB dom_107 goal_107 = false := by decide +kernel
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

end S_107

theorem low_107 : Lower dom_107 roots_107 goal_107 7 := S_107.noCircuit

theorem low_109 : Lower dom_109 roots_109 goal_109 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222000022220000222200002222, 64, 65)] (by decide +kernel) (by decide +kernel) low_108

namespace S_121
def pairsG : List (Nat × Nat) := [(1, 65), (8, 24), (8, 40), (9, 25), (9, 41), (9, 73), (16, 24), (16, 48), (17, 25), (17, 49), (17, 81), (32, 40), (32, 48), (32, 96), (33, 41), (33, 49), (33, 97), (64, 65), (64, 96), (72, 73), (72, 88), (72, 104), (80, 81), (80, 88), (80, 112)]
def r1sG : List Nat := [1, 8, 8, 9, 9, 9, 16, 16, 17, 17, 17, 32, 32, 32, 33, 33, 33, 64, 64, 72, 72, 72, 80, 80, 80]
def r2sG : List Nat := [65, 24, 40, 25, 41, 73, 24, 48, 25, 49, 81, 40, 48, 96, 41, 49, 97, 65, 96, 73, 88, 104, 81, 88, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [18730909181976, 79306726385760, 36358112417840, 88270724737304, 36322826786856, 88102953627744]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb7c96edf7aa9aa2145c27d02
  | 6, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c080808080c0c0c0c0808080b03030300000000030303030000000000c000c000c000c000c000c000c000f030000030300000303000003030000c000c000c000c000c000c000c000c0202020202020202020202020202020200000000c0c0c0c000000000c0c0c0f030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1f46174542c6885
  | 6, 0, 0 => 0x68d05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff9c807e0038fff83c007c01c001f0071ce7fc0ffffe0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb7ffdec97ea528f6d03d097ca5c24bf12f1ce5b40ad7ff2421
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x4c41eddc
  | 5, 0 => 0xd5ba44c877281e436966c9c10d96fa97
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xb
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_121 goal_121 := by
    have h0 : isConstB dom_121 goal_121 = false := by decide +kernel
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

end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 7 := S_121.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(4, 36), (4, 68), (8, 24), (8, 40), (12, 28), (12, 44), (12, 76), (16, 24), (16, 48), (20, 28), (20, 52), (20, 84), (32, 36), (32, 40), (32, 48), (32, 96), (64, 68), (64, 96), (72, 76), (72, 88), (72, 104), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [4, 4, 8, 8, 12, 12, 12, 16, 16, 20, 20, 20, 32, 32, 32, 32, 64, 64, 72, 72, 72, 80, 80, 80]
def r2sG : List Nat := [36, 68, 24, 40, 28, 44, 76, 24, 48, 28, 52, 84, 36, 40, 48, 96, 68, 96, 76, 88, 104, 84, 88, 112]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [35493815526496, 22042312189976, 35270475126832, 35237124122660, 35271618080804, 35271485691952]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 3
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x966cf63a10e5fbaf0e25ca10
  | 6, 0 => 0xb36ca8ed966cf63a6946ba643c43986217e96d680db77178
  | 7, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8800880088008800880088008800880404040404040404040404040404040400000000222222220000000022222223111111100000000111111110000000088880000888800008888000088880000404040404040404040404040404040402200220022002200220022002200231111111111111110000000000000000
  | 0, 1 => 0x4444444444004400444444444400440222022202220222022202220222022200000000000000001111111111111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x376505837655432105
  | 6, 0, 0 => 0x437650603765050436105a43760643976060437605
  | 7, 0, 0 => 0x437605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c007c000e73ff0fff00f000e00f80fff18ce3ff83ff0000
  | 0, 1 => 0x1cf07c1c0e7f00ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5c22fc251e736d0ad692f529e84f94dae18ca3dd03ff8842
  | 0, 1 => 0xdef7fd7d3eff0077bd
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
  | 5 => 6
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x6946ba6447b3476d46f1e0513e355b332d0f86990db77178
  | 6, 0 => 0x8a5c0a7c5ad908d94ba4db764a587014320eceb0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x18210
  | 6, 0 => 0x3521
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 2 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 3 => checkCutEntry dom_116 roots_116 5 s ws hint
  | 4 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 3 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 8 := by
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

theorem low_124 : Lower dom_124 roots_124 goal_124 8 := S_124.noCircuit

def isoMv_110 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_iso isoMv_110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109

def isoMv_115 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_115 : Lower dom_115 roots_115 goal_115 7 :=
  lower_iso isoMv_115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107

def isoMv_117 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_iso isoMv_117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109

def isoMv_118 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_iso isoMv_118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109

def isoMv_122 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_122 : Lower dom_122 roots_122 goal_122 7 :=
  lower_iso isoMv_122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121

theorem low_63 : Lower dom_63 roots_63 goal_63 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 34, 35), (0xcccccccccccccccc, 33, 35)] (by decide +kernel) (by decide +kernel) low_60

theorem low_111 : Lower dom_111 roots_111 goal_111 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000ff000000ff00, 32, 40)] (by decide +kernel) (by decide +kernel) low_103

namespace S_123
def pairsG : List (Nat × Nat) := [(1, 65), (2, 66), (3, 35), (3, 67), (8, 24), (8, 40), (9, 25), (9, 41), (9, 73), (10, 26), (10, 42), (10, 74), (11, 27), (11, 43), (11, 75), (16, 24), (16, 48), (17, 25), (17, 49), (17, 81), (18, 26), (18, 50), (18, 82), (19, 27), (19, 51), (19, 83), (32, 40), (32, 48), (32, 96), (33, 35), (33, 41), (33, 49), (33, 97), (34, 35), (34, 42), (34, 50), (34, 98), (64, 65), (64, 66), (64, 96), (72, 73), (72, 74), (72, 88), (72, 104), (80, 81), (80, 82), (80, 88), (80, 112)]
def r1sG : List Nat := [1, 2, 3, 3, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 32, 32, 32, 33, 33, 33, 33, 34, 34, 34, 34, 64, 64, 64, 72, 72, 72, 72, 80, 80, 80, 80]
def r2sG : List Nat := [65, 66, 35, 67, 24, 40, 25, 41, 73, 26, 42, 74, 27, 43, 75, 24, 48, 25, 49, 81, 26, 50, 82, 27, 51, 83, 40, 48, 96, 35, 41, 49, 97, 35, 42, 50, 98, 65, 66, 96, 73, 74, 88, 104, 81, 82, 88, 112]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [36365675272240, 37526341566755, 88043107344449, 18730909181976, 79306760005728, 37460891605296, 36331450275880, 79212637798730, 79307143856705, 37431852214307, 88102987182176, 88270724737304]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 2
  | 6 => 40
  | 7 => 89
  | 8 => 16
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x52bd7f9d32f0a183
  | 6, 0 => 0xd4a10299ccdeb539caca898cb2629710a945c227a7c08d75a3f0aaaea02111349c12929198f5cd43923d217d8c29bfa68713575c74dbd857741e2f246d74d1d66867a7436623b1aa569c0c2d5632fc9154837ddb3fd23c203b968f4f392392e232bec7702aa4a1ed2908bcec28e09174246c7075236adeff235fa4151fc3bc8b1e3e87d91e07a5031015aa4e0cb8b97407a354ee05cfc94c059fb07d02a7ba0a
  | 7, 0 => 0x85dcdae683cfc13f7f14f5127e1df22679b4b5e6731577ef725ec2797257cebc718140076f0a91e269fb6e686792710b5eb59f145e5e5582569c0c2d55d9716d513237be4fbc899c4724aab5435caf9d41224f003efebc5d3cf7e42b384236a837abcd053733800434ce2f28316df3dd2fbdc9b62eb0c5532a64c9092a4789132a140a4b29566118203167f82013dd241f5895b51cce6d5a1ac3ec72197aebee18aca1a818a376aa18216d9415fc966e15e7169a157f5514155ce7de13f04d2b11d9147d0e5861b80cdcbfac0bc379b309eedb4306b4283b04f9368d04c3c9810438395403691b930353fb780336bb820279124f012ff42d00d6ba390006692b
  | 7, 1 => 0xf43f5995ea063cdae92a5759e237fda9db606316d717d1f4ccdeb539bde62b99bab58f7db71ac66cb3997487b36216c8b313b80cae84dfb4ae29c769ad3b9333a8da9b51a33532b499f6b1b5980b84319691d7889662dc619015f7a18d0ffddc881bbd89
  | 8, 0 => 0xd717d1f4b313b80c7d4e94aa60d528e860128e28569c0c2d41e4e9c03f074be3344d27062a4cf9df23b408a92020335511d9147d0d8d18330d6fd83d05e26ce3
  | 9, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000f0f0f0f0f000f000f0f0f000f000f00f0f0f0f0f0f0f0f0000000000000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f00000000000000000f0f0f0f
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f000000000f0f000000000000a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0000000000000000f0f0f0f0f0f0f0ff0f0f0f000000000f0f0f0f0000000030303030303030303030303030303030000f0f00000f0f00000f0f00000f0f
  | 0, 2 => 0xf0f0f0f000000000000000000000000a0a0a0a0a0a0a0a0808080808080808c0c0c0c0c0c0c0c0c0c0c0c0000000000f000f000f000f000f000f000f000f0000f0f00000f0000000f0f00000f00f000f000f0000000f000f000f0000005050505050505050505050505050505f0f00000f0000000f0f00000f000000
  | 0, 3 => 0x80808080c0c0c0c080808080c0c0c0cf0f0f0f0f000f000f0f0f0f0f000f00f0f0f000f0f0f000f0f0f000f0f0f00f0f0f0f0a0a0a0a0f0a0f0a0a0a0a0af0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cf0c0f0c000000000f0c0f0c0000000000000000f0f0f0f000000000f0f0f0ff0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a
  | 0, 4 => 0xf0f0f0f00000000000000005050505050505050505050500000000f000f000f000f0f0f000f000f000f0f000000000000000000000000f0f0f0ff0f0f0f0f0f00000f0f0f000f0f0000f0f0f0f0f0f00000f0f00000f0f0000000000000000f0f00000f0f00000f0ff0f0f0f0f000f000f000f000f000f00
  | 0, 5 => 0xa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0ff0a0f0a000000000f0a0f0a00000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0f0f0f0f0f000f0f0f0f0f0f0f00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0cf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0af0f0f0f0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f000000000f0f0f0f
  | 0, 6 => 0xf0f0f0f000000000f000f0000000000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0af0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0f0f0f0f0f0f0f0f0f00000f0f00000000000030303030000000003030303f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0af0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0af0e0f0e0f0e0f0e0f0e0f0e0f0e0f0ef0f0f0f0f0f0f0f0f0f0f0f0f0f000000005050000050500000505000005050000000000000000f0f0f0f00000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ef0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c00000000000000000000f0f00000f0f
  | 0, 8 => 0xf0f00000f0f0f0f0f0f00000f0f0f0ff0f0f0f0f0f0f0f0f0f0f000f0f0f000000000000f000f00000000000f000ff0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x38604042a8406080805
  | 6, 0, 0 => 0x80c88932158d84340c0856200c101321585030460405616281012821838d060808561c0c101105d850304584056140ca81101585042224a056140c10126158504240888561440782021587041a0c101614101821815858a06044886
  | 6, 0, 1 => 0x80c101485d85230608085614881012815858406044996140c101421582200404c8561c282200405850112504056080c09f3215858a08481016080c1013215839e3a080856080889432158504380c105636282032c15858304044196
  | 6, 0, 2 => 0x80c101509d85840608099614101824c1582030460c856080c116321582032a04c8560404a08321585044a080856
  | 7, 0, 0 => 0x141018202642b8a08c47820215c50304c00880ae101825e04c857141170304042b8b14b42030405d60a080c1010ae6c5040404a0571c282032a042b8a56101820215ce8406080990ae107830404c8571c2820f06080b8014100892815950a080c0890ae0050406a40856
  | 7, 0, 1 => 0x161018202642b8b1c282030405c38a3a0c1010ae782030404c8571c2818202202b8a080db820215c5046c0c1010ae6c2030404c857542823506082b8a44101820215c534083c18202e2820304bc0857001018112642b0a080c1016615c58a08080940aec850406080857
  | 7, 0, 2 => 0x161c50406080b8a5a101811215cf0a080c1110ae0058a060808861411d0202502b8b14d02030405c00a080c8890ac29d8406080857001010128642b0a08d41ba0415c20372080990ae282030405c05708c418202642b8a080c1113215c51d080c1110ae2820f06088857
  | 7, 0, 3 => 0x80c10150642b8b14742030405c00a08801010ac281820220c857143c18202202b8406080990a5dc70a080c0890ae385040608097714b420202502bbd14101820215c38a08481010ae296846a0c1057141018202f02b8a08080940a5dc00406080990ac101ba0404c857
  | 7, 0, 4 => 0x382030404bb0406080990a9dd50a080c1300ae38504060808571629d8406080b8014080941015a00a080c1010ae382030404c8577e2820304042b8b36282030405c50406080a40ae7850304044057002c50406044b0a080c1015015c5047c0c1010ae2c50406080997
  | 7, 0, 5 => 0x2a18406080857861018202642b873c101820215c542080c1010ae1c53406080857002c50406080b0016101820265850406080c10ae6c70406080857
  | 8, 0, 0 => 0x2c50406080b0e14101820215c50406080852ee005040608085614101ba04042b80080c1013215800a08080940ac2820372080857162820304042b9e14101820215cd8a080c1010ae0050406044856141018202642b8a3a101820215c5041e0c1010ae2823506080857
  | 9, 0, 0 => 0x50406080856
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 53
  | 9 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf01fffff80000f0000007ff0ffe000000000f00003ff80000f0000007ff0001e03f07e0e0001e38e71cd000003ffffff
  | 0, 1 => 0xffe000007ff0fffffc0000000000000000000001e3ffffff001fffffffff001ffc000000ffe1fc0f81f10ffffc007fff
  | 0, 2 => 0x380700c001e00000000f0ffffff800f0f1ffc007ff0000000000000fffe1c718e32000000000000
  | 0, 3 => 0x3f07e0e0f1ffc007ff0ff0003fffff00001e38e71cd001ffff07e0e001e00000000ffe003ffffff0001e38e71cd
  | 0, 4 => 0xffe000000000fffe1c0000000fe000007fff000003fffffff00003ff8000f00003ff80000ffffc007fff0f0000007ff0
  | 0, 5 => 0xffe1e3ffffff0001e0000000f001e3fff1cdff1ffffffff0ff1e03fffffe001fff8e71cd001e03f07e0effe003ffffff
  | 0, 6 => 0xffe1e38e7ffd0f01e38e7ffdffe003ff8000ffe0000f81f1f01ffffff1cd0f1e03f07ffeffe1e38e71cd
  | 0, 7 => 0xffffff8e71cd0f1fe3fe7fffffffffff80000ffe1c000e32001ffc000000001fe3fe7fcffffe03f07e0e001ffc007fff
  | 0, 8 => 0xffe003ffffffffe003fffff0f0e003ff800f001ffffe7fcf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc9fffffb6f4cf9dddb7fff0fff11248490bf4088bff92504f044492fff0225e23f07e0e1123e38e71cd889110929250
  | 0, 1 => 0xfff556dafffbffffff6d6daf8899992500001123e39ef3dd000eedb7b6f4889ffd2524a4dda1dc0f81f10bf774006daf
  | 0, 2 => 0x88911000000011232388710d225e23606c0eb0fbbb6d000f0b9774006da44c044492b6f0eedc1c718e32c40889b79250
  | 0, 3 => 0x224223d07a0ecf9ffdb7fff4ff0ccffffff099b7f78e75edaadffff57eae081e652024a4776002dadb5b99b3f38e71cd
  | 0, 4 => 0x77600248490beedc1c610c224f644492fffb000000929250fc9ddfffb6f0fc999bff9250036664006dafcf955492fff0
  | 0, 5 => 0x7763e3defbdf0807e50424a4f52bebfff3ddff9ffffffff4ff5eeffffffe99bfffaf75edaadf33f07e0efff112dadb5b
  | 0, 6 => 0x8895540024a0fff7f7deffff5f27e79efffdfff99bffdb5b5520000a8151fdbffffff7fd6f5e67f2fffefff3f3ce79cf
  | 0, 7 => 0xffffffef7def7f7fe7feffffffffffffffff0ad414000c22000eed2524a4337fe3fe7fcfffff33f87f0f0006640024a4
  | 0, 8 => 0xf7688bffdb5bfffddffffffb30600248000bbbffffff7fef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 68 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 68 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 68 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 68 then wireAt i else 0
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
  | 5 => 3
  | 6 => 91
  | 7 => 161
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x8e9a74ac3dccb20d3d73daa5
  | 6, 0 => 0x6e02f6436ac9a014674bc2ac65670bb260d528e85e27dd905db0ed295b928691570b1a5c55b28030539d3a9f4f00d2814d78d07e4accaadb4913dfcb48c6e59e45fa7632435caf9d41e4e9c03e5fff7f3de099023ccf0bb33a3cdaea39cdd02637abcd0535d2ca3d33d5f4b832de5cd7311ac2d02e12bd332a04d1c5298afee729297695283c533c283bb7ac277009b126ca6ecb2522201a2191cf74202033551e077b601cde1a011c3601ef1bf6e47d1a92e2401933cd551627f16315e7169a151f7c2f1368e6a612e1514f12c7aebf0f30fd6a0f05d05a083f47b407d5e89d07c094e40772fe2907095dab06b4168d055be6bc055bdc8c01071bb50006692b
  | 6, 1 => 0xf21f3721d717d1f4d1804fe5c9551f0ebe58567eb99b81a1b71ac66cb58b8b04b3996be6b33a8d37b1f9aa30a97128849c3c45df9ab407139662dc61963a03e99511559994a3b6688a5c8b1483f4a9567f14f5127a1e2e1f7665d0d97387b89972f8bfc672a0c3fe6f06bc74
  | 7, 0 => 0x3a7deab838de045d36f5cea43500f0fa344d270633d950b23341d9a731d42deb2cf6ead22ca8ecb52aa341192a4cf9df287b75b5279b11302748436a2630013825f99cd325ad09a323d7bcc423b408a92335010222ba1db9227ca276224e2fc9202033551ff75add1f5d98951ec8bef21ebbc7fe1d0f26af1c7fd4ed1b1cd72c1b06a7491a1e1dce1a00f7961937359f19181ea5174e619717019fdc16da8b0f15e5177a159fdd6e14501b7e13a4c8d912d358fd0fe501130ea25c1e0e31fe6c0de7df710d8d18330d6fd83d0cc883210c79c2e70b5cbab70ae4364a08d58d9a0652e9280635a93205e26ce304101019037d81cf01e4172800c7368e0060a4f1
  | 7, 1 => 0x8f084f948ea719558e89078f8e2dc6118dcd670d8d4448e887ff24d784574ada83944a52831f807982e0e51181d68e23816b31017d4e94aa7c3937ae7b422a8c79d1f5dc7779127674ba5f89737d85326ffe11716edd27e56ec29a046e51e6666b99920d67035e4963f7cd6663e3779e6237e40360d528e860128e285f6186d85e6360a25cd79dab5bdefcb95b75927c597afee255286a1d52439cf95124d7dc4eabdec14e9cd5044db83a234cccdad34b992bdd4b27b88f49fe200c486f17d84819b5bd45855553454f66e144beabab44af196a4463b8494293be18427b9ebf41e4e9c041600f223fdb71ed3f074be33ed2bc743c999f173acd987f3ab14e07
  | 7, 2 => 0xf3913db6f184d398eabab195e369d59be136a523df679b93d6553734d4e50f83ceeffb72cd28a3efc1dbd4e9c0d024f1bdd29142bd6f92d9b8be47cbb8a857b9b6970836b37edee2b1f9aa30b03219afadf49517ad061b83a99fd440a816d6f7a3443e13a2b93b3b9edcd3239b8e60d49ab7efac98fdd2c691b101dd9060c6da8f89111b
  | 8, 0 => 0x8dcd670d5f6186d84e9cd5044b992bdd31d42deb2748436a1a1e1dce17019fdc01e41728
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x100002
  | 6, 0 => 0x6104000010000500005000000000400000000040e10400001000030e10600001000050e1020e10412100000040000500002000050000100001000020000200005061060000500006000070a10200005
  | 6, 1 => 0x600006000000610600006061000000206106c810000002000050e1040610000002021040a106121021210206104000010e1040210200005021060e100000040e1020000512104000000000400000
  | 6, 2 => 0x200005c1106000050a1020000400005000000000500001000049110012106000001210412102000000e100000030e100000050e1060000191100000000000400006
  | 7, 0 => 0x60a10600004061040000000001c11060a1020000500002121040e10000006000010610000000000000e1000000600000021060a1040000000000000061210600001000040000202104
  | 7, 1 => 0x20000002100000020000502100000020000000000061060000000000000060e1000000600006000060000000004000041210600006000060000400004000020000400006021040e106000050a102
  | 7, 2 => 0x6000000000100002000050e1040000600001021000000000001000040000600005000060000600004121000000500002121060e1000e10400004000000e10600000000041210200001000010a106
  | 7, 3 => 0x5000000000200000000061210000006000060e1060000500004000020000600005021040000500002000060000100002000020610600005000050000400004000000000400006000060000600004
  | 7, 4 => 0x500005000070000600005000010000500000000031210600000000050000612104000040e10000006000040000300007000040a10212100000060e10600000000050000200006000011210000002
  | 7, 5 => 0x5
  | 8, 0 => 0x60000400000000060000000006000000000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_115 roots_115 7 s ws hint
  | 1 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 2 => checkCutEntry dom_107 roots_107 7 s ws hint
  | 3 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 4 => checkCutEntry dom_121 roots_121 7 s ws hint
  | 5 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 6 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 7 => checkCutEntry dom_99 roots_99 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_99 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 40 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 40 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_80 : ∀ i, 80 ≤ i → i < 89 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 80 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 89 → Z 7 i = true := (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 10 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 10 := S_123.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 64, 65)] (by decide +kernel) (by decide +kernel) low_124

def isoMv_119 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_119 : Lower dom_119 roots_119 goal_119 9 :=
  lower_iso isoMv_119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111

def isoMv_126 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_126 : Lower dom_126 roots_126 goal_126 9 :=
  lower_iso isoMv_126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125

namespace S_127
def pairsG : List (Nat × Nat) := [(1, 65), (2, 66), (3, 35), (3, 67), (4, 36), (4, 68), (5, 37), (5, 69), (6, 38), (6, 70), (7, 39), (7, 71), (8, 24), (8, 40), (9, 25), (9, 41), (9, 73), (10, 26), (10, 42), (10, 74), (11, 27), (11, 43), (11, 75), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 24), (16, 48), (17, 25), (17, 49), (17, 81), (18, 26), (18, 50), (18, 82), (19, 27), (19, 51), (19, 83), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (32, 36), (32, 40), (32, 48), (32, 96), (33, 35), (33, 37), (33, 41), (33, 49), (33, 97), (34, 35), (34, 38), (34, 42), (34, 50), (34, 98), (64, 65), (64, 66), (64, 68), (64, 96), (72, 73), (72, 74), (72, 76), (72, 88), (72, 104), (80, 81), (80, 82), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 32, 32, 32, 32, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 64, 64, 64, 64, 72, 72, 72, 72, 72, 80, 80, 80, 80, 80]
def r2sG : List Nat := [65, 66, 35, 67, 36, 68, 37, 69, 38, 70, 39, 71, 24, 40, 25, 41, 73, 26, 42, 74, 27, 43, 75, 28, 44, 76, 29, 45, 77, 30, 46, 78, 31, 47, 79, 24, 48, 25, 49, 81, 26, 50, 82, 27, 51, 83, 28, 52, 84, 29, 53, 85, 30, 54, 86, 31, 55, 87, 36, 40, 48, 96, 35, 37, 41, 49, 97, 35, 38, 42, 50, 98, 65, 66, 68, 96, 73, 74, 76, 88, 104, 81, 82, 84, 88, 112]
def mpG : Nat := 0x3fffffffffffffffffffff
def pool6G : List Nat := [79307143856705, 36382921988144, 36340930717732, 79307916449832, 37526341566755, 79229836469324, 37448207442984, 79311422046530, 24249942223128, 88103874730032, 36384015659044, 79229834445385, 25353748295704, 37444737312804, 36349521176612, 37482433615920, 79229819626572, 36349520521251, 37449032083491]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 3
  | 6 => 72
  | 7 => 261
  | 8 => 400
  | 9 => 137
  | 10 => 13
  | 11 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x393b29ff21b520b50fa39552
  | 6, 0 => 0x9b1a4b109976cadd954e36179480cd2e91a57b4f8b0ef564826d8963826861e07914697276358313726751e2710cbeb369bba03369b948df6542fff05f983b5259b568b2580b09eb53306e8e523ef4f252378a234c7646bc4bfec0af4b92ed0b4b8e1c1049e0656848923c02486ba09a47cf9aaf458d2e13425928db3f5e483e3527e9353526ca6032dc32e0321d434f31c3ff08302a50e42fa12f2b2f02e17b29a73fab2313a73e2232b8cc21731ef420424de0203586cb20069edc1dfd28151c88fa2d1c7600051a180b2217fc3a18114ac9370f3293280cdbae640cafa28a09ed15aa08a7f678076f466f0641733f049fab8a0459407803756136029201d8
  | 6, 1 => 0xf7f731e4e7563842e1d45a9fdf4548b4deffc831c9f8fe29aa91b49a9b795732
  | 7, 0 => 0x1d2467b81be0271e1b1ebe351aabe9141a3cd7d118f8d87e182b205717d8fd3c178fc4e816fbb842156c3f15151606d11513bc3c14de818d14c0dbf1148b08791449797f13578b3a133ff30d128f4a9c12312e0e1216584a119499cf111233b21015a2c60ff564c70fda57880f82319f0f7d3b2e0f4aac5b0f126c940ecba4e00c5803f50b37ca880aec757f0a81cd940a6aadc10a5e85420a204a410a06962f09e6e2dc08fbae17089918f6084b2f940846795e07e9faef05f80d5005f67b9304ceb44004a95a6e049cac2804741fbf03e627fe0367dbc903301fd1031a15ab030f99ef030c46e0030426dc02d9e43002a917e200d7c6f1004106f300132b33
  | 7, 1 => 0x3f0652fe3ef455df3ed23d943ed076373e9a0f3b3e5cfc033d3e01a73be3b2213b7064c43b45fdb13a6f7f1838046d653763b21737013d3e3697fcab368a533735e5577f35b5804e35a5814c34e390e234aa710234324a13335bf1d133380ebb33146b4631e7e4cd30caa11b2fa4934f2e08b56c2dd38f1a2dac39eb2da2fa662b36cbe92ae3117e2ae289f829d305ee294c8ec728d86db828b47a4228b2f19828a19b0a27de9fdc279bac102778668d2621332825e8260b254b1e802521baa424913ffa24906255241f60132356c8ba2264101c221760c82207d6de20c4b81d206ba69320537911201fbc651fe79cfc1ea8aeca1e8cadb01e5bd8d11d869074
  | 7, 2 => 0x7c10857e7bd45dbf7b205a2c7af4ad227850e1d577ef12937758c78574453f6c73b72a207346ea5972db9249728fbab771f2eda571ee249671bb68617008ceb46cf2899a6cdd9e416bcf32556b36410c6ae04da16713ffc665aa52a3639378186307a48b61d14f416015d3695e57d3e05cb489375c49ccf15bd41b7e5bd061445aeecc095a9addfb5a921c4359bf3b70594311d458c3feae589c3240540b61ec52bf6c645221e47150bc7e47503c7bc6501016324ded72124d480a7e4c6905a44c4e13ef4c3498824bf4521f4afb74aa4931ab8d48599ce047ad7fe7479dedef454f8c47427d73f141cc105d41649ce240f1fbf4409916f13f9951973f8ac609
  | 7, 3 => 0xe9969ef9e8480a73e429a813df4548b4dd1ac122db17eda7d80da66ad63f7ce8d3e17c61ce9bcea0ce97302dcd798196cd2dcdf1cc88d239cb9cb47ec5d09f85bf1fc6a3bd66f850bc9fe29fbc8e515cbc54e49cbb34bab4bafe53b8b7548091b457f9f0b3180fd9b2eff2d1af23a4f6aeec1fb2adef8ec6ac65e7a8abb2fd8aab2e8333aa2340eba9c4b5eea734995ea66ddd73a24c6a889fe5ef2b9f67d18e9e925ed69e81bde49cfb0ebb9a47317f9a0b568399665acb95cbce2e953da596901aa4c08f1fc6478bf879d68b5c73eb88e0572c882c2bfb85eb096585a7ea8684ffa7f084aaa40283b14c2782eb217a80583d887f3d19f97f1ed39f7dab9c66
  | 7, 4 => 0xfea80ac6f7f731e4f55723e4ee1e8dd6ebc75e12
  | 8, 0 => 0x1231665711b0cf91117422fd11065ad210e7048510933add103e56f30f6fb1d50f25a03a0eee32610ee3782c0e65187c0e3a65150e2af25f0e076bdd0dc92e8d0cfa746c0cbfa8cd0c8064230c7ee93d0c5f27920c2cb7830bc224ad0b875eca0b4e3eea0b37ca880b2e7c980b25606c0b03acfb0ae5c21d0ad633950ad022ad0ac0f6cb0a5b382709a383c10902714c08cd08660835595b07968c15078fc7880703f3cf068a2a5e066b8ade065d6dbd054369d1053623710526efd2035ef12e034fd8c702ed9a7d02beadd40228a1aa01fcb17901f4609401e8bcfc01d9bbc601701e9d01520e14013ead51013b14de00f3d18c00e7b65500bcae8200600568
  | 8, 1 => 0x26097fb925eeeecb25c69507258d752725497140254439f424f3d7f824bbb5d324a7b26524582867241c84b423e7776823999d7c2385eaf72325bacd22cdd0ae2280aa75227bab03227452d521b548022194af73210c233a20ae55401faf47e91f83d1e61f0a2f6a1ea2defe1e4492a91dde14ec1d12bb9a1d03bba91c8e841f1c71e4881c1b4f211bf2ba631bd662461bcd6c251b6223891adfdf591a75e5271a3cd7d11a1798d21997d2af19765a38192b9da3185335d217b45a0e179f56e017496375164a561e153abbe814991936148f753314880ee2145ff95613f20a7713ec9f1413e03d4013d0ab4813b9c5ac137d159a132baf90131a247712aeda2b
  | 8, 2 => 0x40d05e0640980c34407842df406c04f9406987524043284a3e50f4063e2e27473d57f0e73bf9b1923b6da7023b4b59773b17573d3a98b1d63a90e6713a4daa4339a92b6a399419c338e3fd2038d0546c3841461d37da0958377ed555375a4a8d37580f59372f2ce936535f4e36269e4a35e37a7035bbb09b3585e8e9351f159634fa0f79341b1e593417f40b322f1f523161f16631055c0f30fda2ab30c3a85930c255ef30a620ec3059716d2ff9ab6e2fe010492f54374e2f44f46c2e202e892dd8a3b32cf4a41f2cdc46562b87e9732affad3b2a5d913e29e3487529d6b46328bd936c287aa0d228799b52282ac0c527eb4a8727b3c54326e8267a26ac9f9f
  | 8, 3 => 0x5924ffc958dc4c4458bb09fb58443212582436c557b8d59c57b3b768576cff44570c8317561c23d8559e2271555e8ba2551d7c9e54b726e1546d0492541800a453f645aa533a4b0a530a146a519980ca5110f49150382cb0503533085013455d4fe4dd314e6151544dffff484dce60824da6d1264d9cb7bb4d74afc44ba127a34b9b40d94b4d97c54afb74aa4ae3e16d49ea8fd7487c991d48471d164800f8fb47bb90a447b8d498478270c4477fb4b84693f4c84682fc08466ced0c45f8548945a106c245997a71456b0a5645247c674483e74f4464a02d4434ab204402c45e43f58deb439fe4d14280c0d64248eeeb4234e4024205ef9a41ee1c4e4129e34b
  | 8, 4 => 0x7f708b5d7eccf2277e97412e7e60e2a57e5a9a9c7bda8d897b80e3137b205a2c7a24d5e7799adc39796f77757886c17b78706a1e77bf234f7763f1237761408c76e8cb0d766dbfb2753e557874a6efdb740fdf99738e7c6772dc94ec71f2eda571bb6861712d179670f0ec5a706079156f6d097c6f68f86d6df680d76d44e13f6cfc2bfb6cf2899a6c22a3816b63bd8b6a9b32976a7cc1fb6a527b9a6951e79b6917e76868d7f7bc68919ede67cc18b66783a6ac6777276c6659fa0d6633c4bb65f0e9586594b01a641c5e4d63dd61a66334a95e62d620ca6151069360c2b5c85fc3a8715f94f24e5e892c895e4234375e0501665d20b1e85ab4e3085a9addfb
  | 8, 5 => 0xd3e17c61d28a48fcd104cc95cf904a01cd2dcdf1cc88d239cc65597cc428a24fc3a1c0c5c1ce66d8c1c33783bca76cc7bbddbb11bb9a0349bb34bab4b8177c6eb6d3c395b491f7ddb39566f1b347151db25f9167b0c573bbb0a46ceeae57d4c8ac65e7a8ab6d2f15aa866891aa76d699a92da1c9a5fff680a3647c0ca34b036ca05b11ed9e74348b9b3a4dd69b0a11209a52c1a0993c958f99283fab97e97d6497983b28978b310f9638cb9c9619c3c694c0cd7792d1b06a917a4b4e8f59bb098be6761c8bc0c0438b8bda428afa585889d9d9438984f55988ae9971867e3c6784bbf83884789ef9830a7c59825d4f73818180dd81793aa18124151a7f745b8f
  | 8, 6 => 0xfc792c06fabfd907f2e17a9feff004d8ed518f2aeb80bd26e6b6c017e39a7947e20e9720e0bdc5d2dec70dc3de71f834daa5aa59d81e0598d7c905fcd74b9fcc
  | 9, 0 => 0x3ea9d6383e89d54b3e70b6583d32d4f43bef7fd438b9dc4036dafc01351f28e73517af45340a2dc331df73202ecb0af82ecb07db2de250752d5c597a2b61d0852adb030f299d586a2629e4ba2603f20d25eb3ab6244a9f0e22643afd21da1d342158ba2d20d44a15209e72432073dbac1d15af381bf02e4919adf7131935d7e519056fde179e925315c9f8f414f1ed4f13e03d4013b9b2991398ef50127e0843126580f81134d98b10cf47f710b71541100673930fed338f0c1163090b66869a0b5fc9d00ab35a530a6e173a0a311e9e090539cd072f7f9a0703f3cf039fa6b50335e21d02c61e3b0207384501db85a701b0f80c01701e9d01203cb50085bda4
  | 9, 1 => 0xbcfc50b1bca76cc7b270e6dfaddf54d6a4dddfcfa44f8f04a22ad984a01ea3699f7083209d74f3089a1ae87b99563c299953801d973ed5bb960d559695265a068cad7f948b45add487ccc0a2878f7c00873a781284554d618335bccb7f4e6f717d64fb7a7b66e29478bbf1df7761408c7718055973f2d5746def1a866d7021b16b5c9d9f6a3978db69536e436905f1de669917df6633c4bb6325c53d61437d3a607c14dc5ffebdc45fc8c0f25f4e23435e8b1fd65d220a4f5ad63cb15974a30358e90c7558afec95581c4e6f5709eed651b288474ef8d9b44b7de220485d33564747e7a8467704304575963844e8ce4a43ff70dd43a0521e4210a9cf4129e34b
  | 9, 2 => 0xe90b13e1e7b46f4be6b6c017d6e75f14d64c5e49cee4c0d7cdfdc547cd75390ec816dc4b
  | 10, 0 => 0xf7e6f7f4cd3d5fe9aa83b7faa11191f4904481bd4328eb013dd5d1c136c21e2330be63352efa422719d93785120d0f3e0a79ceff
  | 11, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffcfcfcfcfcfcfcfcfcfcfcfcfffffffffafafafafafafafafafafafa000000000000000000000000ffffffffffffffffffffffffffffffff00000000ffff0000ffff0000ffff0000ffff0000fffffffffcfcfcfcfffcfffcfcfcfcfcfffffffffafafafafffafffafafafafaff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 1 => 0xffffffffff00ff00ffffff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f055555555555555555555555555555555ffffffffffffffff0000000000000000fffffffffcfcfcfcf0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000ffff0000ffff0000ffff0000ffff
  | 0, 2 => 0xffffffffccccccccffffccccccccccccffffffffffff0000ffff0000ffff0000fffffffff0f0f0f0f0f0f0f0f0f0f0f03333333333333333333333333333333300ff00ff00ff00ff00ff00ff00ff00ffffffffffff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffffff0000ffffffffffff0000
  | 0, 3 => 0xffffffffffff0000ffffff00ffff0000ffffffffaaaaaaaaffaaffaaaaaaaaaafffffffff0f0f0f0f0f0f0f0ffffffffffffaaaaffffaaaaffffaaaaffffaaaaffffffffaaaaaaaaffff0000aaaa0000ffffffffccccccccccccccccccccccccccccccccccccccccccccccccffffffff00000000ffffffffffffffff00000000
  | 0, 4 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfffffffffafafafafafafafafafafafaffffffffffffffff00000000ffffffff00000000000000000000ffff000000ff0000ffffffffffff0000000000000000fffffffffffffffff0f0f0f0fff0fff0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffffff00ff00ffffffffff00ff00
  | 0, 5 => 0xfffffffffafafafafffff0f0fafaf0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff000000000000ffff0000ffff0000ffff000000000f0f0f0f0f0f0f0f00000000ffccffccffccffccffccffccffccffccfffffffffff0fff0fff0fff0fff0fff00000000000000000ffffffffffffffffcccccccccccccccccccccccc00000000
  | 0, 6 => 0xffffffff00000000ffffffffffffffffaaaaaaaaaaaaaaaaffffffff0000000000ff00ff00ff00ff00ff00ff000000000000ffff000000000000fffffffffffff0f0f0f0fffff0f0f0f0f0f0000000000f0f0f0f000f000f0f0f0f0faaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 7 => 0xffffffff00000000ffffcccc00000000ffffffffeeeeeeeeaaaaaaaaaaaaaaaaffffccccffffccccffffccccffffccccffffffffcccccccc0000000000000000ffffffffffffccccffff0000ffff0000ffffffff00000000ff00ff0000000000ffffffffccccccccffccffcccccccccc55555555555555555555555500000000
  | 0, 8 => 0xffffccccffffcccc0000000000000000ffffffffffffaaaaffffffff00000000ffffffffffffffffffff0000ffff0000ccccccccccccccccddddddddddddddddffaaffaaffaaffaaffaaffaaffaaffaaffffffffeeeeeeeeccccccccccccccccffffffff00000000ffff000000000000ffffffffccccccccffffffffcccccccc
  | 0, 9 => 0xff00ff00ff00ffffccffccffccffcc0000000000000000ffffffffeeeeeeeeffffaaaaeeeeaaaaffffffffaaaaaaaa0000000000000000ffffffff000000000000000000000000ccccccccccccccccffffffffffffffff0000000000000000ffffccccffffccccaaaaaaaaaaaaaaaaaaaabbbbaaaabbbb
  | 0, 10 => 0xffffffffffff0000000000000000000000000000555555550055005555555555aaaaaaaaaaaaaaaaaaaaaaaaaaffaaffffffffffffccffccff00ff00ff00ff000000000055555555555555555555555500000000ff00ff00ff00ff00ff00ff00ffffffff00000000aaaaaaaa0000000000000000555555550000000055555555
  | 0, 11 => 0xfffffffffafafafafff0fff0faf0faf0ffffffffffffffffccccccccccccccccfffffffffafafafaf0f0f0f0f0f0f0f0ffff0000ffff0000ffff0000ffff00ffccccccccccccccccddddddddccccccccffffffffaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffff00ff00ff00ff0000000000000000000000ffff0000ffff
  | 0, 12 => 0xffffffffffffffffffaaffaa00000000ffffffffaaaaaaaaffffffffaaaaaaaaffffaaaa00000000ffffaaaa000000003333333333333333333333333300330000000000ffffffff0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f3f3f3f3ccccccccccccccccccccccccddddddddffaaffaa00000000ffaaffaa00000000
  | 0, 13 => 0xffffffffff00ff000000000000000000cccccccccccccccccccccccccc00cc0000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffff00ff00ffffffffffffffffff00000000ffffffffffffffffffffffffffffffff00000000ffffffff00000000333333333333333333333333000000000f0f0f0f00000f0f0f0f0f0f
  | 0, 14 => 0xffffffffffffffffffffffffaaaabbbbaaaaaaaaaaaabbbbaaaaaaaaffff0000ffff0055ffff0000ffff0055ffff0000ffff00ffffff0000ffff00ff000000000033003300ff00ff00ff00ff0000000000000000ffffffff00000000ffffffff00000000cccccccc00000000ffffffffffffffffffffffffff00ff00
  | 0, 15 => 0xff00ff00ff00ff00ffffffffff00ff00aaaaaaaaaaaaaaaaffffffffffffffff0000000000ff00ff0000000000ff00ffaaaaaaaaffffffff0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffaaffaaff00ff00ff00ff00ffffffffffffffffffffffffaaaaaaaa00000000cccccccccccccccccccccccc
  | 1, 0 => 0xffffffff00000000ffff0000ffff0000ffffffffffff0000ffffffffffffffffffffffffffccffccffccffcc00003333000000000000333300000000cccccccccccccccccccccccccccc0000ff00ff00ffffffffff00ff00ffffffffffffffffffffffffffffffffffff0000ffffcccc00000000ffffcccc00000000
  | 1, 1 => 0xaaaaaaaaffffffffaaaaaaaaffffffffffaaffaaffffffffffaaffaaffffffffffffffffffff0000ffffccccffff000000000000000000003333333333333333ff00ff00ff55ff55ff00ff00ff55ff55ff00ff00ff00ff00ffffffffffffffff00000000000000000000ffff00000000ffffffffffffffffaaaaaaaaaaaaaaaa
  | 1, 2 => 0xccccccccffffffffccccccccffffffffaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00ff00ff00ffffffffff00ff00ff00ff00000000000000555500000000000055550000000000000000ffffffffff00ff0000000000000000000000000000ff00ffffffffffccccccccff00ff00cc00cc00ffffffffffccffccffffffffffccffcc
  | 1, 3 => 0xffffffff00000000ffccffcc00000000ffccffccffffffffffccffccffffffffaaaaaaaaaaaaaaaaaaaaffffaaaaffffffffffffffffffffccccccccffffffffffffffffffffffffaaaaaaaaffffffffccccccccccccccccffffffffccccccccff00ff00ff00ffffff00ff00ff00ffffffffffffffffaaaaffffffffffffaaaa
  | 1, 4 => 0x5555555555555555ffff000000000000ffffffff00000000ffffffffffffaaaaffff0000ffff0000aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000ffffffffffffffffff00ff00ffffffffffff0000ffffffff000000000000000000000000ffffffff00000000ff00ff000000000000000000ffffffffaaaaaaaa
  | 1, 5 => 0xffff0000ffff0000ffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaa00000000ffaaffaa00000000ffaaffaaffffffffffffffffffaaffaaffaaffaaff00ff0000000000ffffffff00000000ffffffffffffffff0000000000ff00ff00330033003300330033003300330033ffffffffffffaaaaffffaaaaffffaaaa
  | 1, 6 => 0xffffffffffffffff000000003333333300005555000055550000555500005555000000000000000055555555000000000000000000000000ffccffccffccffccffffffffffffffffffffaaaaffffaaaa00003333000033330000333300003333cccccccc00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ffffffff
  | 1, 7 => 0xffffffffffffffffffff0000ffffffffffffffff00000000ffffffff00ff00ffaaaaaaaaffffffffaaaaaaaaaaaaaaaa00000000000000000000333300003333ffffffffffffffffffffffffccccccccccccccccccffccffccccccccccffccffffffffffffffffffffffffffffaaffaaffffffffffffffffffffcccc00000000
  | 1, 8 => 0x333333330000000033333333ffffffffffffffffffffccccffffccccffffffffffccffccffccffccffccffccffffffffffffff00ffffff00ffffff000000000000000000000000003333333300000000ffffffff00000000cccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40007060850300070605504030201005
  | 6, 0, 0 => 0x40307150913603000e0a0d23604000b0a09086040322000a216201f1e0e0a0c604120e1a0908603001d0a09056041c1b000e0a603000e1a11056040300151909618000e0a09086041716000e096040315091413603120e0a11056100f0e0a0d0c603000b0a09056
  | 6, 0, 1 => 0x300150a0d05603001d0a09236030e0a09132360403000a092c604032b000b09604032a000709629100f0e0a096041f120e0a09603000e280923625030027260c625030706130c604000e1a110860300150a09236200e0a09240c6041f22000a0960403150a21136
  | 6, 0, 2 => 0x3000e0a312360403151a0913625030201000c604030a09301360425030007066040322120a096042f03000a096040302220009603150a091305610040f0e0a09603002e0a092360400150a092d6041f1e000e0a60322000a0905603001528090560416150a09136
  | 6, 0, 3 => 0x300151a0905603000e0a3623603000a093005604160e0a093560f0e0a09340c600040300070651600150a0905603000e1a09236043303000a0d60403001d0a0960300150a31056100433000a09616000e0a092360403000a093260403221e000a60300071509056
  | 6, 0, 4 => 0x300150a090560403391e000e6100f330a090c603000e0a0923616120e0a09056040300150a38604000e1a092d603000706370c6
  | 7, 0, 0 => 0x250343000e420c70004030006150a60341000e0a0905700040300151a096403f03000e090c72903002e0a093772903000e0a213772503223900090c725030b0a09130c704253303000a09703000e0a3e370c72500150a11080c70403003a0e0a0d7043d03000e093c704253b000e0a097201f3a0e0a090c7
  | 7, 0, 1 => 0x400416000e0a0972503000e19090c716000e0914370c703120e0a09054b725030e1a11130c72503002e0a0d0c74a254903000e0972503000e0a480c7253316000a090c725030e4209130c72516000e0a0905745000e0a0937477250300262e0a0c704450300150a097462545000e0a09725030e4409130c7
  | 7, 0, 2 => 0x3000e1909054b7254d03000e0a0c704030e0a09134c72004033a0e0a097251f000e0a0d0c7250339120e090c725000e1114080c703000e1a0d370c703000e1a09054b7253d03000b090c70403003a0e28097042516120e0a097000400150a090860312150a09370c703000a0930370c7160e0a0913370c7
  | 7, 0, 3 => 0x3000e1a09050c72503000e0a550c7000e0a0908054b703540e0a09370c725031e000e0a0c72925120e0a0908703000e0a53370c7000e0a092d370c72503002e28090c703520e0a09370c703000e0a51500c7042516000e1a097030006150a370c70300151a09370c725030e0a094f4e72903000e0a31377
  | 7, 0, 4 => 0x2916000e0a09377255c000e0a090c72503000e5b090c7255a03000e140c704174503000e09720251f0e0a090c704120e0a09084b725032e0a09130c7251803000e0a09704032259000a09725030e0a38130c700150a0908370c725000e0a09585772925000e1a090872503000e0a560c72003223a0a090c7
  | 7, 0, 5 => 0x41603120e0a0972503391e000e0c729030e0a0d13377250300620a090c7000e280908370c72503000e61090c729251703000e0972503000e28310c70360000e0a500c725035f000a090c704000e1a09084b7030e1a0913370c725030e5e09133c70403000e0a09237000403005d0a0960f030e0a09370c7
  | 7, 0, 6 => 0x292503000e0a38703005d0a09370c72503150a0d130c7040359000e1a09704000e1a09080c720040300150a0974004032b590e0970425120e0a09087042503000b0a09725030e0a31130c7041603000e1a097250322000a0d0c72503000e31140c729666503000e0a72503000e09640c716000e0a0937637
  | 7, 0, 7 => 0x4031b000e0a0970403000e0a384b7041703000e090c70416000e0a09377040300150a0905729251f000e0a0972903000e1a0937700043303000a09625030e0969130c766040300150a097042503000e1a1172503000a09680c7660367000e0a0c703000e0a09053c7041f003a0e0a097292503002e0a097
  | 7, 0, 8 => 0x3303000a09370c703590e0a09376f703000e6e09370c725000e0a092d0c72903000e0a6d377000416120e0a096292503000e0a3172503002e0a310c720031e3a0e0a0c7253b2b000e090c720030e0a096c0c70339000e09370c76b03000e0a096a704032b00150a0970403002e0a094b7202503220a090c7
  | 7, 0, 9 => 0x201f0e0a090c625030e1a09130c7000e0a09086a6372574000e0a0d0c7001803000e0a09616120e0a09370c704251f000e0a097040322003a0a09725120e1a09080c725030e0a09730c70403000e0a314b7251c1b000e0a0c76b72030e0a09137000416000e1a09640030e7109130c770040300150a097
  | 7, 0, 10 => 0x3000e0a09054b7100f450e0a090c7400403540e0a0972925030e28091370403150a09134b704030e0a0d134b704250300150a0d7251f22000a090c70403123a0e0a097292503150a091372503071509130c716000e1a09370c71041000e0a0d0c72503000e0a760c72575000e0a090c729250322000a097
  | 7, 0, 11 => 0x42503150a0913704031e003a0e0a703000e2809370c70300150a096a0c70403000e0a096c70403150a09130c703000e7809370c704030e2809134b725032a0007090c7000403000e1a116042503001528097251f120e0a090c7042516000e0a097040322000a090c70300150a09370c77704030e0a09137
  | 7, 0, 12 => 0x425030007150972503022200090c72500150a092d0c7251f1e000e0a0c7291041000e0a09725000e0a0d2d0c7292574000e0a0972503000e19310c779040300150a09704031200150a09703000e1a11370c72516150a09130c72903520e0a0937703000e4409370c725160e0a0d130c7200416000e0a097
  | 7, 0, 13 => 0x3000e0a31370c703000e0a0d054b704032a00150a0972503007b0a090c72503000e0a0923703000e0a09230c7041803000e0a09703000e5e09373c7250e0a09132d0c700040300150a0d6257a0e0a09080c725000e0a09240c703002e0a09370c703000e0a38370c725030a0930130c703000e0a09234b7
  | 7, 0, 14 => 0x250300150a0905704000e0a092d4b703000e0a096a7c703000e0a0923057042516000e2809716000e0a09370c70300150a09050c703000e2809054b72925000e0a092d77703000e0a0905704251600150a097042516000e0a0d70300150a0d370c70300150a09054b703000e0a096a637000403001528096
  | 7, 0, 15 => 0x3000e0a0d6a637033a0e0a097d0c70300150a09376370003000e0a0923603000e1a096a0c7290300150a0937725160e0a09350c703002e0a09054b703000e1a09370c70025030007060c60425000e0a092d7400403000b0a0972503002e0a090c72503000e0a380c704250300151a097042503000a09307
  | 7, 1, 0 => 0x403000a09306000300150a09056040300150a0937725000e1a092d0c700041600150a096
  | 8, 0, 0 => 0x29250385000e0a098002503000e0a09840c800102503000e83090c800250382000e09140c800291c03000e0a0937800812503000e0a0d0c800400403000e0a093c8000025030e2809130c700002503120e0a090c70000408003000e090c7007f2503000e0a090c800250341000e09140c80025000e0a092d0c4b8007e2903000e0a0937800662503000e0a510c8002003593a0e0a090c8
  | 8, 0, 1 => 0x4004032b000e090c8008a25030e0a094f0c8002503000e0a09890c8002500150a09080c4b8002903000e0a880937800250343120e0a090c80003000e0a09370c478002503000e0a09870c800002503000e1a090c700042503000e0a214b80040250300150a090c800102516000e0a090c800462503000e0a090c80025000e0a0d080c4b80025032b0e0a094f0c8008603000e0914370c8
  | 8, 0, 2 => 0x25170341000e090c800251c0300150a090c8001045000e0a09370c800002503000715090c700257203000e09140c80025038e000e0a090c800258d03000e0a090c800290359000e0a093780029000e0a0908370c800002503000e19090c70003000e0a0d6a370c80025000e0a098c080c8002545000e0a09340c80029253d45000e0a0980004250312000e0a0980025038b000e0a090c8
  | 8, 0, 3 => 0x25160300150a090c800251612000e0a090c8006b254503000e0a09800402503000b0a090c8006604030e0a09130c80025030e1a09130c4b8002572030e0a09130c8002925000e0a090837800812503000e28090c8009003000e0a09370c8006603000e0a8f370c800251603000e0a0d0c8000029250300150a097007725000e0a09080c80003000e0a0937050c800250343000e1a090c8
  | 8, 0, 4 => 0x40300150a094b70025035900150a090c8008a03000e0a09370c8000359000e0a09376380004450341000e0a098004503000e0a0d370c800000e0a0908370c6380066250360000e0a0c8006603000e0a096a0c80029042503000e0a09800042503002e0a090c8002503000e0a09920c800000403000e0a0d4b700042503000e0a380c80004251c45000e0a09800250300910e0a090c8
  | 8, 0, 5 => 0x770403000e0a0970000000e0a0d08370c700102586000e0a090c8007003000e0a09370c80029250382000e0a098002503000e0a096a0580029250341000e0a09800250343000e0a110c8000025031e000e0a0c7007e250343000e0a0c810662545000e0a090c900102503120e0a090c8002503000e0a09940c800002545000e0a095770029932503000e0a0980000292503000e28097
  | 8, 0, 6 => 0x982545000e0a090c800030e970a0913370c80029102503000e0a0d800042503000e0a960c800030e0a09136a370c8002925030e0a0d130c800000403000e28094b700250359000e28090c800001041000e0a090c700102503000e1a090c80025030e0a1109130c8007e25030e0a09130c8002503000e0a8f500c8000395000e0a09370c800298603000e0a0937800002574000e0a090c7
  | 8, 0, 7 => 0x25334503000a090c8002503000e0a9d090c800040359000e0a093780004000e0a0908370c8002503000e9c0a090c8004025000e5e09080c800042503000e0a310c800254503000e0a09058002503000e190a090c80000040300150a090c70003000e0a9b09370c80003000e0a0d370c4b80003000e0a09370c6f8009a2503000e0a090c8000343590e0a09370c8002503990e0a09340c8
  | 8, 0, 8 => 0x2503000e0a092d0c8007003003a0e0a090c8007703000e0a09370c800002516000e0a0d0c70025039f000e0a090c800250312000e1a090c8000004030e0a09134b70003000e0a098c370c8004a2925000e0a090880040044503000e0a098000004250300150a09700039e000e0a09370c800042516000e0a094b8000300150a09370c4b80025000e0a7109080c80029660403000e0a098
  | 8, 0, 9 => 0x42516000e0a090c8002503000e0a09054b800402503000e5e093c8006625a5000e0a090c8002925000e0a09084b800254503000e0aa40c800040341000e0a090c8002503a3000e0a090c80003000e0a09370ca280003000e0a0937a10c800102545000e0a095780003000e0a09050c4b800a02503000e0a090c80000251600150a090c700042503000e0a094f80029812503000e0a098
  | 8, 0, 10 => 0x3000e0a09a9370c800006603000e0a510c700250300150a09370c80029667203000e0a098002903000e970a0937800400403000e0a094b80025030e0a09130c3c8002903000e0a096a3780025a803000e0a090c800810403000e0a094b800662503000e0aa70c800002503000e0a3e0c7006503000e0a09370c8007925000e0a09080c80025a603000e0a090c80004250341000e0a098
  | 8, 0, 11 => 0x2003000e0a0d370c800042503000e1a094b80040000e0a0908370c80003000e0a096a37638004a2925032b000e0980004257203000e0a098002503000e0a0d6a0c800041c03000e0a094b8002925ab03000e0a09800251641000e0a090c800002545000e0a09477000425030e0a0d130c80025a503000e0a090c8002503000e0a09aa0c80029251603000e0a09800030e0a0913370c4b8
  | 8, 0, 12 => 0xaf042503000e0a0980003000e0a7109370c8006b2925000e0a090880029ae2503000e0a0980003000e0a0937ad0c800253d03000e090c3c800002503000e1a0d0c7006b03000e0a09050c8004003000e5e09370c800041603000e0a094b80003ac000e0a09370c8002503000e2809370c800002503000a09300c700662503000e0a8f0c8000025160e0a09130c7002503000e0a09050c8
  | 8, 0, 13 => 0x812503000e83090c800002503000e0a530c7000025000e0a092d0c700402503000e09b20c80025b103000e0a090c8000425030e2809130c8000029000e0a09083770000250300151a090c700250359000e0a0963800040359000e0a094b80025000e0a09080c6380004000e0a09080c4b8002503b0000e0a090c8002925000e5e0a0908800251f59000e0a090c8001025000e0a09580c8
  | 8, 0, 14 => 0x6603000e0a09050c8002545000e0a09b60c800002500150a09080c7000403000e0a096a3780029042503000e0a0d8002503000e0a09b50c800250395000e0a090c8002903000e0a09374b800402516000e0a090c800292503b4000e0a098002503000e0a0d580c800002503540e0a090c700042503000e1a090c800000e0a880908370c8006625b303000e0a0c8000425000e0a09084b8
  | 8, 0, 15 => 0x3000e0a09374b638002503820e0a097d0c80025b803000e0a090c80000250f030e0a090c70040032b000e09370c8002966251c03000e0a80000292516000e0a09700102503990e0a090c800407203000e0a090c8002025033a0e0a090c80025030e970a09130c800296625000e0a09088002503000e0a09b70c80025030e0a09136a0c8007903000e0a09370c8000312000e0a09370c8
  | 8, 1, 0 => 0x25174503000e090c80025120e0a09080c4b8006b2903000e0a0937800792503000e0a094c80029257203000e0a0d8002503000eba0a090c8000000040300150a09600000416000e0a094b700251659000e0a090c800202503590e0a0d0c80029662503000e0a8880029042503000e2809800002925030e0a0d13700b92503000e0a090c80029250360000e0a098000025030e1a09130c7
  | 8, 1, 1 => 0x292003000e0a09378000003000e0a09054b700292503000e0a09b2800292503000e970a09800297f2503000e0a09800292503000e0a096a8000403000e0a09374b800251c03120e0a090c800250343000e0a500c800002503005d0a090c700402503000e1a090c8002503000e0a09bc0c800042503000e0a093c800290425030e0a091380029bb2503000e0a0980003000e0a09370c638
  | 8, 1, 2 => 0x4025032b590e090c80003000e0a09370c7c800402503000e0a110c800660403000e0a880c800296603000e0a09378002503000e0a096a63800250359120e0a090c80000042516000e0a09700000300150a09370c70016000e0a09370c4b8002503120e0a09350c80000292503000e1a0970003000e0a096a0c63800bb0403000e0a094b80000040341000e0a0970025030e0a0913500c8
  | 8, 1, 3 => 0x253303000a090c700702503000e0a096f8008a2903000e0a09378000341000e0a09370c8002503000e0a0d050c80029250359000e0a0d80003000e0abd09370c8000003000e2809370c700251f003a0e0a090c800292572030e0a0913800000403000e1a094b70003000e0a094f370c800250359000e1a090c80020250300150a090c8002903000e0a0937058000403000e0a09370c8
  | 8, 1, 4 => 0x2516120e0a090c70029202503590e0a098002503000e2809050c800255a03000e0a090c80003000e1a09370c4b8007203000e0a09370c80025030e0a0d13370c800000403000e1a090c700042503000e0a096a8002503000e0a0d340c800292503000e0a09508002516000e0a09370c8000403000e970a090c8006b25030e0a09130c800202503000e28090c800be2503000e0a090c8
  | 8, 1, 5 => 0x403000e0a093c700292503000e0a0d37800042503000e0a09578002503000e1a09370c8002903000e0a0d370c80029a02503000e0a098000403000e0a09500c80003000e0a1109370c800250322003a0a090c8007e03000e0a09370c800772903000e0a093780004250359000e0a0d80025030e0a0913050c800bf03000e0a09370c800002516000e1a090c700662503000e42090c8
  | 8, 1, 6 => 0x2503000e1a110c7000403000e0a0d370c8000403000e0a09054b8002925b103000e0a09800002503000e44090c70003000e0a09370c3c800292503000e0a0934800932503000e0a090c8000003000e0a096a6370029902503000e0a09800292503000e0a09058002503002e0a09050c800200403000e0a094b80020042503590e0a0980003000e0a0d370c6380004250359000e28098
  | 8, 1, 7 => 0x3000e1a09370c700002503000e5e093c7002503000e0a88500c8002903000e0a093763800002503002e0a090c700002503000e0a380c7002003820e0a09370c8002503000e0a09c10c8006b257203000e0a0980025a816000e0a090c8000403000e2809370c800257203000e0a090c8002503000e0a096c0c8002503000e0a31050c8000016000e0a09370c70003000e0a0937c00c8
  | 8, 1, 8 => 0x6b7203000e0a097006b03000e0a09370c800297203000e0a093780003000e0a096a0c4b80025032a00150a090c80004250300150a090c80003000e0a09370c4b80077042503000e0a0980000250300150a0d0c700290403000e0a09378002503c3000e1a090c80004250300150a094b800042503000e0a0d4b80003000e970a096a0c80025c216000e0a090c800002903000e0a0d377
  | 9, 0, 0 => 0x25038559000e0a090c9006603000e0a09370c80000292503000e0a0d729253d03000e0a090c9002503003a0e0a090c8000025030e0914130c700002503000e1a090c7002003000e0a09370c8002503000e0a090c4c8002503000e0a09b20c8002503000e970a090c8202503000e5e0a090c929250359000e0a090c900002503120e0a090c7002503000e0a096a0c825c43d03000e0a090c9
  | 9, 0, 1 => 0x4025030e0a09130c8002503000e0a090c578002503000e0a090c4e890202503000e0a090c90029042503000e0a098002503000e0a09a70c800042503000e0a210c800250359000e0a0d0c804251c03000e0a090c9004a2503000e0a090c8002503000e0a09580c820662503000e0a090c900032b000e0a09370c8102503000e0a09370c940042503000e0a090c981042503000e0a090c9
  | 9, 0, 2 => 0x25b303000e0a090c8202503000e0a090c6f90025030e0a8809130c80029257203000e0a0980040253d03000e090c8292503000e0a09370c900202503590e0a090c870202503000e0a090c99025032b000e0a090c900002925030e0a09137250343000e0a090c4b9002503000e1a0a090c8250359000e0a094f0c904250359000e0a090c9002503000e0a09500c8042503000e0a88090c9
  | 9, 0, 3 => 0x29250359000e0a098042503000e0a09370c9002925000e0a09080c8250312000e0a090c4b900292503000e0a8809898662503000e0a090c940250359000e0a090c90029251c03000e0a098002503000e0a0d370c8007e292503000e0a098102503000e0a090c4b90029402503000e0a0980025032b590e0a090c8006b2503000e0a090c82503000e0a09370c63900af292503000e0a098
  | 9, 0, 4 => 0x4250359000e0a098000425000e0a09080c825450341000e0a090c9002503000e0a0d0c4b825c403000e5e0a090c900702503000e0a090c80025030e0a0913370c8008a2503000e0a090c8002503000e0a09340c8250382000e0a09370c9402503000e0a090c3c900400403000e0a090c8250359000e0a88090c9bb042503000e0a090c900902503000e0a090c8002503000e0a09050c8
  | 9, 0, 5 => 0x81254503000e0a090c929662503000e0a090c9250359000e0a09370c900256503000e0a090c82503000e0a8809370c90003000e0a09370c63829202503000e0a090c900292503000e0a09378042503000e0a090c4b900772503000e0a090c8251c03000e0a09370c9102503000e0a09340c9bb402503000e0a090c9002903000e0a09370c800250300150a090c4b8402503000e0a09370c9
  | 9, 0, 6 => 0x402503000e0a09c50c9250359000e0a090c4b9042503000e0a09050c900792503000e0a090c800250312000e0a090c80000030e0a0913370c700292503000e0a094b8000382000e0a09370c820042503000e0a090c9402503000e0a090c4b9002503000e0a71090c8000403000e0a09370c800402503000e5e090c800202503000e0a0d0c8000003000e0a0d370c70025030e0a09130c4b8
  | 9, 0, 7 => 0x2503000e1a090c4b800257203000e0a090c800250382000e0a090c82503000e0a09370c4b90000250300150a090c7002516000e0a090c4b8000359000e0a09370c80029202503000e0a0980003000e0a8809370c800042503000e0a094b800002903000e0a09377002503000e0a090c638000403000e0a090c4b8006b292503000e0a0982503000e970a09370c92503000e0a096a370c9
  | 9, 0, 8 => 0x29257203000e0a090c900042503000e0a0d0c80003000e0a09370c4b829042503000e0a090c900000403000e0a094b70003000e970a09370c80003000e0a096a370c800292503000e0a0d0c8bb2503000e5e0a090c9
  | 10, 0, 0 => 0x2503000e0a09370c800292503000e0a097042503000e0a090c8002503000e0a0d0c7292503000e0a090c825032b000e0a090c8662503000e0a090c8202503000e0a090c80003000e0a09370c72503000e5e0a090c82503000e0a090c4b80025000e0a09080c7254503000e0a090c8
  | 11, 0, 0 => 0x2503000e0a090c7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 76
  | 9 => 76
  | 10 => 68
  | 11 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e00ffffc1ffff83ff800007c3fff8e7fff1cffd0000000fffffffffffffffffffffc00000000000000f800000fffffe000000000000f803ffff07fffe0ffe00001f0fffe39fffc73ff41f00000000007fffff000
  | 0, 1 => 0x7c0000000001fffffc0000000003ffc007ff800ff0ffffe0f1c71c638e38cccbfff0000000000000000000000000fff001ffe003fc0000f803f03f07e07e0f0e00001f0e38e39c71c733341fffffc000007ffffffff
  | 0, 2 => 0x3e00fc0fc1f81f83c3be000003fffff8000000000000000fff001ffe003fc3fff07fc0fc0f81f81f0f1f83fffffffffe000003ffc1f00000000007fffff00000001f0e38e39c71c73337e00fffffffff800000000
  | 0, 3 => 0xf800000fffffe00000000000007c38e38e71c71cccd0000000fffffffffffffffe0007c3ffffff1c71cccd0000000e38e38000000000000f803f03f07e07e0f0e0003e00fffffffffffffffffffffc00000000000000
  | 0, 4 => 0x3e00ffffffffffffffc00007c3ffffffffffffff0003fff0000000000000001fffffc000007ffffffff0000000ffffffffffffffc0000003ffc007ff800ff000001f00000000000000001f0fffc000007fffff000
  | 0, 5 => 0xfffe39ffe003fc00000003ffffffffffffff07fffff000001fffffffffffffffc0000000000000007c3e00fc0fc1ffffffc381f00003ffc007fffffff00003fffffffffffffffffc000f80000000000000000
  | 0, 6 => 0xfffc000ffffffffffffffc00007c3fffffffffffffff83fffffffffe000003ffc1ff0000000007ffffffff0000000fff001ffe003fc3ffffffc003ff8007ff00f00001f0fffffffffffffffffffffc003ff8007ff00f
  | 0, 7 => 0x3e0000000000000000000007c38e38e71c71cccdf803e00fffffff81f83c38000000000000000000000f800000fffffe0000000000000000000000000000000003e00fc0fc1f81f83c3bffff83c00000000000000
  | 0, 8 => 0xf800000000000000000003e00fffc00000000000000fffc000fffffe000000000000f83ff1ff1fe3fe3f3e07c01f0e38e39ffffff334000f803f03f07e07e0f0e0000000000000000000000000fffff03f07e07e0f0e
  | 0, 9 => 0x3ffffffffe000003ffc1f000000000000000000000001f0ff8ff9c71c733340000000000000000000000000000000000000000000000ffffffffffffffffff0003e00fffffff81f83c3800007ff8e38e71ff1fcfd
  | 0, 10 => 0xf800000000000000000003ffff83c71c718e38e333200001f0ffffffc71c73ffc1f00000000007fffff000ffffe0f1c71c638e38ccc81f00000000007fffff00000001f0000000000000003fff000071c718e38e3332
  | 0, 11 => 0xfff001fffc73fc3ffff803f03f07e07e0f0e0000000fff001ffe003fc3e000003fffff800000fff0003e0ffc0fc1f81f83c3800007c38e38e71c71cccdfffc000000001fffffc000000fffc000007ffffffff
  | 0, 12 => 0xfffc1f0000000000000000000ffff8e38e71c71cccd00001f0000000000000003fff07fc0000001f81f000fffc0000000000000000000000003ffc0ffff81fff10003e00fc7fc7f8ff8fcf800007c000000000000000
  | 0, 13 => 0x7c0000000000000000000000f800000007e07e000000001f0e38e39c71c73337fffffffffffffffffffff0003fffffffffffffffffffff0003fffffffffffffffffc1ff03f03e07e07c3c7ffffffc003ff8007ff00f
  | 0, 14 => 0xfffffffffffffffffffffc00007ff8e38e71c71cccdf83c000fffffe000000ccbe0f0003fffff800000ffff83fffffffffe000003ffc000fffc000000000000000003e00000000000000003ffffffc000007fffff000
  | 0, 15 => 0x7c3fff000001fffffc000000fffffffffffffffffff83c000fffffe000003ffffff0000000000000000000000000fff001ffffffffc1f00000000007fffff000fffffffe38e39c71c73334000f803f03f07e07e0f0e
  | 1, 0 => 0xfffc000fffffe000000003fff0003ffffffffffffffffffe00fc0fc1ffffffc3800007fc000000000000000003e00fc0fc0000000003fff0003ffffffffffffffffffffffffffe000000000000f80000000000000000
  | 1, 1 => 0xfffc1f0ffffffffffffffffff07c3fffffffffffffff803e00fffffe00000000000007fc0fc0f81f81f0f1fffc0001c71c7fffffccc81f0ffffffffffffffffff0003fff000000000000003fff07c38e38e71c71cccd
  | 1, 2 => 0xffffe00ffffffffffffffc00007c00000071c71c000fffc000000001fffffc0001ff0000000000e38e33320003fff000001fffffc0000000003fffff800000fff0000000000001f81f800001f0fffff03f07ffffff0e
  | 1, 3 => 0x3e00000000000000003ffff803ffffffffffffff0003fffe38e39fffffffffffff803fffffffffffffffffc1f0ffffffffffffffc000fffff03f07e07e0f0e07fc000000001fffffffffe00ffffffffff1c71cccd
  | 1, 4 => 0x3e0f1c71c638e38ccc8000fffc00000000000000f800000fffffe00000000000007c38e38e000000000fffc000ffffffffffffffffff000000000000000000fffc000000001fffffc000000ffff8e38e71c71cccd
  | 1, 5 => 0xf803fffffffffffffffffc000ffff8e38e71c71cccd07c0000e38e39ffffff337fff07c38e38e7fffffccd0003fff000000000000003fff0003fffff800000ffff83c1ff03f03e0000003c7e0007c3ffffff1c71cccd
  | 1, 6 => 0xfffc00003f03e07e07c3c41fff83c000000e38e33320003e0f000000000000000000f803f03f07ffffff0efffc1f0ffffffc71c733341ff07fc0000001f81f0f10003fff0000000000000001f00003ffffffffffffff
  | 1, 7 => 0xfffc000ffffffffffffffc000fffffffff800000ffffffc1f0e38e39c71c7333400007fc0000001f81f0f1ffffffffc0fc1f81f83c3be0ff803ffffffe07e0ffffffffffe38e39ffffff337ffff80000000000000000
  | 1, 8 => 0xfffc00003f03e07e07c3c7ffff803ffffffe07e0f0e07c3e00fc0fc1ffffffc3bff00003fffffffffff000000000003f03e07e07c3c7fff0003f03f07e07e0f0e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb5bbf39ffffc1ffff83ffab5d9fe7fff8e7fff1cffd000000024924a492494003fffffff6db6d6db6daffffa01084fffffe492494002d6efdefffff07fffeaffead76ffbfffe39fffd7bff51f0210892492ffffff000
  | 0, 1 => 0xc7e39ce6db6dffffffc0008441087ffc007ff800ff0f7bbc0f1c71c638e38cccbfff842249248492490aabb5ba529fff901fff203fe8422f843f03f07e07e0f0e08443f0e38e39c71c7333417fbdec000006db6dafff
  | 0, 2 => 0x94abf9cfd2fd5f81f83c3bf88c633fffff924925000a532529fff001ffe003fc3bdd07bc0fc0f81f81f0f1b83f7bddb6db4000003fff1f8a52892492ffffff0008c663f8e38e39c71c73337f88fffffffffb6db6f554
  | 0, 3 => 0xfe239cefffffedb6dbc002319afeb8e38e75d75eccda532529fff24bffe497fc3e914fd3ffffff3cf3dccd8c6718cebaebd45145222652afc63f03f07e07e0f0e108be10fc9fcbf93f97c39ef77bdf6db6d6db6dafff
  | 0, 4 => 0x319be31ffffcbffff97ff8a551fc7fff9effff3dffd8423fff49249492492955007718c400000492490fff842210824924a49249400294cb5afffc007ffa4aff008443f0c30c318618633371f8fffdb6db7ffffff554
  | 0, 5 => 0xad775adfffebdfff453fe48441087ffc92fff925ff001dce73000001b6db6bffd6b36b580036d0006da00f57cbe52fc9fcbffffffc3b9fcb5afffc92ffffffff00001ef76db6dedb6dbd550422f843603606c06c0f0e
  | 0, 6 => 0x7bdc000b6db6b6db6d6aae3198fe39e79ef3cf3dccd381d6b5db6db4000003ffc077000000000492490aaba5335adfff495ffe003fc16b34a50003ff8005b500f08443f0e79e7bcf3cf73356b36b58003ff8007ff00f
  | 0, 7 => 0x8423f9c49249490090141273b8fe3ce3ce79c79cecffa8be94fffffff93f97c3a52a842240240480480a0afeab18cffffff69369682a108a5280000024924a00094abf5afc0fc1fa5fabc3bdeef03c618610c30c2332
  | 0, 8 => 0xfa8a00092492120120282bf99ffff6db6d65965adddffff18cffffff6db6d6aac422f85ff0ff1fe1fe3f1e4fc4bf2e79e7bffffff33673bfc63f83f87f07f0f8f842318c49249400000000252afffff4bf57e97eaf5e
  | 0, 9 => 0x16b54924940000015515f2800240240492490a0a9cef3fcffaffdef1ef3b3e3198422082084104108898422108000000000000000422fbdff6ff7fedfeff5e0001e946db6ded92d954102110fcf8e38e71d71ecdd
  | 0, 10 => 0xfe22108924920000000001ce6501471c718a28a133208443f0e38e39c71c733375faa52ad26d2ffffffa0a7399c071c71c638e38ccc90f0210892492ffffff00084223f8410410820821111ce60000514508a28a1222
  | 0, 11 => 0xad76d6bfffa29fffd7bfe7ffffc63f93f87f27f0fafad76529fff821fff043fe7e804213fffff924925000108be17fc2fc5f85f8bc7a319cff3aebaf71c71cccdfffe94ab6db6bfffffeaac00039cc0000024924a554
  | 0, 12 => 0xfffebfad34d31b6db6bbbe319ffffaebaf75d75eddd80013f4492494820821113bdd07bc0fc0f81f81f0f17bdc000924921249242aac8441087ffc02fff805ff0108be10fc1fc3f83f87c381002fc90410424924a444
  | 0, 13 => 0xc7e2108000001249240000422f843f03f07e07e0f0e08442f0e38e39c71c73335ef75ad7fffffdb6db5fff8423fff6db6dedb6dbd553fff8422db6dadb6db5aab6b540e703f03e07e07c3c56b32948002da8007ff00f
  | 0, 14 => 0x7bddef7ffffffffffffffc3190fef8e38e71d71ecddfa19084fffffe49249488be874213fffff924925aab28156b54b64b40000017d40007bdd2492524924a5548423f18480480900901413fffffffffffffffffffff
  | 0, 15 => 0x47c1ef76db6dffffffd5502117fdfbefbff7df7fddd381c000924920000002aadef7040249248492490aab2110421fff001ffe003fc33f9a52a9a69affffff889ffffffffbefbdf7df7bffc4227843f03f07e07e0f0e
  | 1, 0 => 0x7bdc000b6db6b6db6d6aafef74213fffffdb6db5aabfffff5afedfebffffffebc10805ac0000000900a050108be10fc0fc1f81f83c39ff7210adb6daffffffaabfffffffffffffffffffffe000fa5124925240240504
  | 1, 1 => 0x7bdc3f0f7df7befbef7bbdff72fcbdf7deffffffeeffe23f9cfffffed92d95410000039c06c0780d80f05077d884234d34bfffffc8891f07bddb6db7ffffff5540000e73000000924929553fff8fe3cf3ce79e79ceef
  | 1, 2 => 0x7bdfe10fedfebfdbfd7ebc2110fc38e38e71c71cccd7fdc842b6db6bfffffeaac0660000000000820802220001ef76db6dedb6dbd55000000000000000000000094aa94ab40b41fa5faa82b5fafffff6ff7fffffff5e
  | 1, 3 => 0x8423f5a480480924929411ff7f94bfb7fafffffffaf0844ff3e38e39d75d7b777ffffc63fb7faff6ff5faffffe3f8f7df7befbef7bbc422fbdff4bf57e97eaf5e47dc84224924bfffffeaaff99ffffffffff7df7fddd
  | 1, 4 => 0x1c070c30c618618c4420007bdd2492524924a554fe6718cffffff4d34d62242110fc38e38e71c71cccdfffe94ab6db6bfffffeaafef7000249248492490aab7bdc000b6db6b6db6d6aac0007bdda69a734d34e554
  | 1, 5 => 0xfa01ef7fffffedb6dbd5502117fdfaebaf75d75eddd4bc4000a69a6b6db6d6227fffafebdf7deffffffeef0401ef7492494924929553fff842249248492490aaba8341ad0360340000003c7f99cff3ffffff3cf3dccd
  | 1, 6 => 0xfffe10892d92b25b256aac16eb02c000000c30c23320001c070820841041084400007949b25b2b6db6f504ffff3fcffffffefbef7bbc15d05ac0000001b01a0f10003ef74924949249295511f0210892492ffffff000
  | 1, 7 => 0xffff18cffffff6db6d6aae108fffd2492524924a5547bdc3f0f3cf39e79e73bbc000018c0000000900a050fffffffff6ff5fedfebffce27f843f93f87e07e0fafffffffffffffffffffffffffffe736db6d6d26d0faf
  | 1, 8 => 0x6b5400002d02a05a054287ffffe73fffffff6ff5fafd7ebf5afc9fcbffffffc3bff8e73bfffffffffff000000000000900a012014001ef70002d92d85b25b0aab
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 86 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 86 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 198 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 198 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 198 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 198 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
  | 5 => 4
  | 6 => 106
  | 7 => 643
  | 8 => 1611
  | 9 => 521
  | 10 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa7b684062b3525b6219b07d91e02360c
  | 6, 0 => 0x5fe52d335d13375d5beeae885b82cd505aeecc095959eb3c594311d456e2c33a541c71225368678050f2950e4fa177d44f22a7fb4f08519a4e1617384d728786497ccb59490a01bd48bdc3b546681c3f43ff362b426a3fcd41a4d7103bd8c217382c65a83807828237f853e637c4da9b3782485036295509320747572ec2f8db2cc7579a2c50b67d2b52747e29458acc28f815632706affb2612b5bb254400d025274964228e63e6212a69d1205870b61bb8009f1a1df8b419bbdf7014c834e0126b62540f68de080f5d936b0e12747509f1545509d508d6099a4c5d087d266d07ab47650757d1e70622c75204a95a6e035fe24f030b3ef2027decee01b4281a
  | 6, 1 => 0xf0cab326ee3978afde0cd450c8a3725bb3d02b9dadbd8115a77201efa4fc1fa3a3a508cba1cb23f2a18e2c019a0a1a719673c92593b9a890937ebb6092bb93d79123e5388e6055d68b1e2963891e6245886408ce87b65efa85bd633d85a40b69858a543182d0339c7c86f57d78c1dfc77502d94b6fad15776ec1fef26d47be096c4a63dc68ef2dbc664914346527e115633320da6314255a627bd5d161dc0a02618f0f4861510693
  | 7, 0 => 0xa6e173a0a356f170a0916cb09edfe0909e1add8097049430933cc0e08cae58108c7129608b29b62086a729b085206a0080fa8f007bf5a5d07b3f6a50783872e07764141074a6ce307392e7e072f7f9a0703f3cf06ff68f506905343068b8893067617ac06753969067066ad062be1580609d74505d95f5205981a6f0551c1ed052a2c8e0512243404f3a8d004e01c7b0420383803f721e303e5cef4030bf44102c18c3402b315db02af39950276fbe30262cf3f01fe767a01e3532a01dba24501a834d501701e9d015d74740145cf83012a1b3800f7a92e00bc30e300b5485800ab3e7a008eeaaa008cc4ec008932a6006b1cfe0024cdae001e8df90004453d
  | 7, 1 => 0x15c9321815bdb0d415af37d915a796b61589016715753b5d15639fe0154b90311520302e14f4a46314dede9b1496c6e014440c7b142ec49f13e8254113e722f813cd2ae01345bf1113024cf812eedf2812dc27bf12b7285712369cc6121b1c331214d4b411f5731511ed677b11d923d11143ff49113dbf7d112cf2291124910e10fc823410f493e610e569bd10c19c7f105c1a7b0ff5cae00fbb004d0f60cf310f60c3ac0edf0da00e9ae28d0e534dc60df317250d4f2d340d4d81480cce285d0c7ee93d0c7e906e0c444c3b0c3477510c3136010c304b970c2f65320c2a3fd30bd97b7a0bb98f120b83fead0b60beb40b536d720b31bfa20ad09f050a807b4f
  | 7, 2 => 0x20d44a1520b6215a207b4f6120722f2d20420f2a203048db202ecd3e1f83d1e61f18ce3d1ec149311e90049d1e8b696d1e8561de1e5d3e001e221e1c1de4079c1d9e12861d84f5771d4273321d2caf291cf82a961c92724b1c71e4881c6d59a51c56d5241c49a2971c3ad4831c2741e21c1e60391c160dc81bbc16ad1b6ff8e11b4e46d61b175d071afd24b91ab8e3a51a6403eb1a27ea951a0b809419b55dfd19612e8c195949ad194a3e78193b5023190f4abd18d5350918d18f5b18c7915d18887d6b185335d2180df40018032f1717f2add5179f56e0178cb68f176dfe1f174c1f811749637516eac9301667971d16441a4716139ebf15e3ef2015e1007b
  | 7, 3 => 0x2f9ea1bb2f5289d52f4ce6b02f3ad03b2f1f12dc2ef2f85b2eef52ad2ec7bf412ec4faa92e5458632d9cbff82d9278312d83448b2d0360392ce9a92a2c6a6e172c1215902bff91712bbe482b2bb010212b87e9732ae5cb482ad8a0572aa234c22a4d21172a09a79529e0412c293f473b2925f45328fff8a028eca29a28d67fc428cdc8de28be403728b951e5288a133328396439281cca142802f7d427e9298a27c826362757fe6827035a9726d016e92683358325b9bd11257461a225277c4d2524ebf6250adcb6250a31e924425f1f24265b67239170722381f28c2347de0123047a7e224d81e0223e21be21f64d2721e08dbb21b671e220ec2e0020dd83ee
  | 7, 4 => 0x43ed5e42437e2b194294e3b4427afdc541ee1c4e417cb5e3417a8a8b3fbcbe4f3f0a73173eeb8f6d3ec027303ebf96783e8694eb3e7eecff3dfdfd043ded67b73dcbfb123dc6bea33d1fc3b43c6352153c5052823bed5cef3bad1b133b7467803acfb4303ac448543ab24a3439f03f2739eb619439ded1b239be161b39a9e357399419c3397386fb38b92919389d4772385c8a5e3770c0c33764a55f3731c36136e1d7a3369f5350364e0c2d35881b1034df0c8334de695734578c623449152f3420e1a133b384f333595e84327c40a332293a7e31c651eb31be7bce318250eb3138be3f30f8a76830c1874830be633530bd05e7307d7e7c304e764e2fe20222
  | 7, 5 => 0x59a29bd95972974a58a7738e585a7ece582b5f66580d697e57b3b768575ffbcf56e87b4456d479e15661e89055f83b9055dd084d5583ed235560f4f555265a0b54d6fdee54d00e31547a1ac653946cd852207f9a5215ed9c5204919451e0ada75135ffde50c2909e5081bf2e4f4222b24f256c0e4df3ac564de23fd74ddb5b134dce60824dc349c04d7dee514d488c134ce7ac624c5dc7914c4af28a4bf166d64bbe7a524b6b1c664b4d97c54b1479d24afc2ca94ae2cf0f4a97085e4a87147c49afa08e491ef99e49097f1348cc283347fa8dcd476683e94713ded3465b0a74462d762c45553f88450b6f0544e4adf644b44b60446eeff14434ab2044069f30
  | 7, 6 => 0x70607915705430d670256e4b6fe08cc36fb2394d6f6a7eb96f0c2f186eba1f5e6e5579326df680d76def1a866d8429976ce8201a6cc6395c6cbb996d6cadc1836c9a54af6c84ee9f6b34f9f16aeef31c6a8bd04969f71af8699f8ef7695badf66804b1be67ed17ba6753c33066d3db7f65f7ff2f65ec10db6473df346459df3163e33ed363e0daa363a5d0fa639328366334d065630da598630c48d862d87b576275014361f4296861b3e90561ab5a6c6188dfb861697d2e60d3206260c571d460c2b5c8604caf965fc85b925f44d9db5f0d846e5e12a1605ddf0c915dd5da315d6ee9b45cd63bf05be9bf4c5b4ae0d15b24ebfc5b1699b45ad0a7ad5a44fe3e
  | 7, 7 => 0x94e46eb9947f6e4a9223cd24904a90de8f04912e8eb5263d8db4adad8d09a4958c05c75e8bf931d58baa07268b9cb4e589c38c96890209e58839651d86c210e7867e3c6785f7190985de591585a627dd85409a7d8531b04c84ce7eab84554d6184173d6b840e1180828db6858273954882178b7781c1885280b48e36805639757fbcb6127f659b537eea6ce37ea815777e9860537dbbc7ce7d0d8e2f7c5292a77bb93ee47b5a9e5f7b51b3d77b3fa43e7afb5f427a8be5d37a7d5151796f777579053de5789e5e537795281975db6e83758b81c874f9e87f749f2d51747d8580746d7b3f7427105273a4952c737a60f972a5191d724fd217721be5d971f5ac94
  | 7, 8 => 0xb15d7e41b0fa8d0bb06343eab005f061afd73d18af750a15aece7fe6ae5936bdae42d19aad913066acfa2359ac698461abd833cdab9bf487ab916948ab24acbfa9d5ed70a98698d4a921d8eea86d1793a865b142a7ff8aaaa7699d59a7692056a6e83c07a6bffa16a6a0fe96a64bb643a608af0da591926ea4ea424ca4dddfcfa4d4502ca4b2890ba454854ea42c3976a372066fa3414022a26c92b9a2223698a1bfbaf4a19eabc2a0dc1cffa0a010999fd8627a9fa5b8949e57715f9df36d199d33640d9ce6c4789bde07429bc3eb2f9b394c849a9a9c9d9a1ae87b98b0bc94985f6ca398359b3097a94a5e9793350a972345a896f540bc96c848689622e8ed
  | 7, 9 => 0xf36c8af0f012ccb8efdac1adef23f51fe8f8a0ace66016cbe557fd2ee485ba91e468f63be4359182e3debd48e026730bdfe3793edd8ce9f8dad1a8a9d80f7d10d64c5e49d4e084e9d4b0be74d4917f37d3f8ffb9d07e2506ce5542f2ccab3b81cbd18689cbbd6522cb853b6bca6c1ac7c91f6b86c9172d6dc8d2ec03c842010fc77b4193c756c926c6a83fb2c6152671c4ff9a65c4e2facec4a025fac41dffb1c3aef3b8c1af2c9ac0f4d323c0106d26bf94fdb4bf73d55bbd3adb21bc4eb903bc04a4d7bbee2be0bbdb821abb83a821bb0f0151ba6c7ca1b88fb287b851117db6a02ec6b596f0e8b5333062b4fedfd6b4a067a8b3e60e31b2de4f3db2b14bbf
  | 7, 10 => 0xfee3c337fe51f9c2f542fb62
  | 8, 0 => 0x4ca271d04bc7839049b8f7c048e98b5048e6b16047a8c3d047466d60470c2e704512b5a043a36f90438f99c04285a160424c0210407b6ec03f534c103e71a2803cc369b03bb1cdc03b55356039662c10369d10503530970034e8dbb03428b230335e21d0326d9510321d6f0031873410311b8570304ebd102e8aec302b2c16f02b0056302a2a010027aa30e0272f4780268b773026100ef0258b80e02369055023009f602073845018f6fdf01717367016c15ce015a22bb014962750145f4a7012102db01203cb500fc454700f377db00c8859a00aa0da100a4234400912c040077fe400071fbf9005e88390046f3ef002cf9b000291661001c5a73001be826
  | 8, 1 => 0x918942209166108090539cd08f9bc3b08e5cc1e08cf885a08cce1a808c2e2a90896de45089092cb086fd40a085dbe65083cac23082cff36081e128c07de5fce07d43d1807b3f6a507b2115007ab214507a43e71079fc8e6078b43f0076ca8b5075531b2073e208f073af61f07392e7e0735fb68073268800721faf10720364a0715411006dd620906da590406ceb0d006b39a54069fcbed069910f806624be706393a5d06362985061fa530060df973060b6974060b28e50607d10b05f60d8505d6d14505ccafb005bebc2205966cf505932095056a4217055726990550a2c805466fc70542e9eb053350d305216965051a443f04e8498504e370c804d82b35
  | 8, 2 => 0xda0a32f0d98fc060d2ca49d0d297a2b0d2026450d09914a0d07d5240d02254b0cf119bd0ce15bee0cdaa0b70cba6e830cb5d0230cb1f90b0caeb7bb0ca328a80ca057610c93dc330c8041e10c7dd4470c7658fa0c389ee30c1f1cd40c1a278b0c19f0ca0c196e4e0c1578280c11b4610c08f9fe0c00f11c0bf2cb5a0bef4fc60be1f14f0bdd49030bd8d11b0bd58bb90bceda4b0bc0d07f0bbf481e0bae1a290b9efe170b7ab4970b73633d0b5f16690aed9e860aa60c770aa030730a7efb4e0a79ceff0a38ea460a38c10a0a35e04f0a3518ee0a1fa6d60a19d1db0a0916cb09df583c09d63bc409b934e309b49380097aa46009761303093c831009362f25
  | 8, 3 => 0x134c5281133936201321082f13070f681302fdba12f79db512ecfbb912d96c7a12bc1b3612b72610129ed2ae1272f96d125cda631247892d12283bed12133409120d0f3e1202089611f9d1ad11e21c2e11df2a2711d5ebdf11bd060a119e31fb11811c6e117f81a41177082411592d331134d98b113351f81110dcbf10c2f50510a82d0210a1a1561060122d105fae6e105dfc33102c72bd101ff38e0ff7e8d90febe2800fe4afc30fe0207d0fd6ec0a0fd07ca90fc3e7ae0fa77a880fa776fc0f5129ce0f1580d60f10ed490ea4db010ea4b72a0e836ea20e490c8c0e35280f0e3094ea0e2a78f80e1992180e0582770e048de30dd1027d0dadfa5a0dac144a
  | 8, 4 => 0x187a8f6918734bb3186d5e25186a7f93185a936f18539cf417bf934f17a55ba6179e9253179cca2717984acf17726926175f864b175d1aeb175808f01751eb401733f5dd17322679172d7aa41728b7d216fc9b8716b91e5316b15c2b16a8198616880dc5167cf011166030cc16249a98161a7094160d6be215f204bd15e137f715d10ff215c0d9f915b98d40159c356b15863de615638d1f15604bcf155eb105153cb91e1515c2a91505be2f1503b48e14e9e90514d3ba3014828340146fce6b145fb46d143540511425703a1410503313ebe40013e2b36513bea77613b9828713aa7fa113a793eb1399eb75138fffba13753dcd13721b9413513c36134e95b2
  | 8, 5 => 0x1d0d1e451cfae2601cf9b02b1cf4f1851ccba3cc1cb682d21cb5e8b51caf01861cadccc41c993eef1c93ded31c79356e1c63ebba1c52aac71c4d5a531c49a2971c476a8b1c31e77e1c2cf98e1c0bd0931c013c871be5404a1bdf0b0b1bdd45d11b9c564c1b7c610c1b5f00c01b5e108d1b53b91e1b49a3a31b492da01b25e74a1b1700711afe9a501af7d7731af16a911ae299891ac3af9d1ac0a6871abad93c1abab8251a7f192a1a6cce891a6563481a64efd41a572e131a0bfe2c19fc959c19d9378519d2c262198a40a319874f1c1974f461196840251960c2161942bc801931313f191da05118f7cbde18d084c118cd7925189f6bc1189b6d3918958e71
  | 8, 6 => 0x222b0607221f8f83220288e021faa37121c729e4219e680c2157c0af214febc0212d08252118a27a211645ad210f648a20e76f1520d96c2020d38b8320be731320b465e6207ec1672073dbac20458b1720378a811ffdbfd21fd256d21fc6abe21faef4a91fa5849f1f9366421f8f8d0d1f891b9f1f5a46621f3886711f375c881f3629cf1f2a07251f233dd11efbdddb1ee4d0121ee3b6ec1ecb5e7b1ec652da1eb82b211eb7c4051eab67381ea42c081e9c7ba21e7b00ba1e755a8c1e62fd7b1e62f1221e4b67051e4ad60b1e399ec41e268cb21e144e8a1de930731ddc3ea41dbb648d1dad04581da907421da655f11d86dec81d2cf3d91d2a2f471d279037
  | 8, 7 => 0x2816f93f28053b1327edd70727dcd5d327cf8f2d27c9e81927bf85b7279bd784279a1762278a12dd2774be59274e05192744e97d274327e3270326d026c85f7126bdb87f26bc66ae26b6c75826aa1e3a26862669266551af26645d2e2658d5f72656c3862647f3232621278c261807582603f20d25eed11a25be38c925a5bb97257f06d52569af1d255e9ba0254a64ef252fc8e324fabdcd24ee93eb24cb4b5724b4e1a824654f612437355823f5315323e4a4ca23daaaca23cf6cdf23c9d79c23bc36f623ba557223a83bf4238a1d592370527a234d27bf2340a8d5233313d623237f4c23141bd02302751722f0b73c22a46a1f2271ac232246ef41223513de
  | 8, 8 => 0x2c9961082c8797da2c6fd17b2c66eb752c5d904e2c58d2d22c3ade782c24d2f32c06cf112bef05de2be76f412be00bae2bdcb1e72ba773292ba6d3112b88c2372b7392d82b64e1bb2b6264c42b61d0852b3a25122b2807ac2b244c1f2b1ca9e02b0695662afdf7ae2afd332b2afb91772afa62812aee41bd2ade85122adb030f2ab5e6c62a709c152a702b682a3b70dc2a23fcd82a21db2a29cf964b29b75d2829aaa1e3298fe0be296d5f05296d42432932bdad2931f1682930456f2923aedb290505892901201628f6495828e95a7d28dcd32028d33cda28c747de28c6126328a985ec289f0a302860bc67285801d8284b57d22840a05b28326e91282f6e7b
  | 8, 9 => 0x326ad67e325d8eb03255c019321af59832166642320b0aeb31ea8a1731dfa4a531caa44b31c393e531c0177c31376cda310f3ebd30ef0df930d7d7c330cee59f30c7f0cd30c1874830be633530bda6f830bd60ee30b963bd30a65a32307effd73075ae333049c223302df575300a812a3008c6f2300092462fc230b62fbcb6b42fab8e582f5c45ad2f33ac002efa42272eb4b9f72ea0b9ee2e9cea3b2e9b62492e8915132e85d6ed2e83bd082e68e0082e5b298b2e5a69ca2dfe7daa2dfcd5272de250752ddabc982da1c63a2d999d292d9111bf2d764a9b2d5e4d022d5cf3792d20c9a52cf4538f2cde318d2cdbb36c2cc663a72cc00b152cbb19562cb8ac4c
  | 8, 10 => 0x37edcefe37cf0f5237be323837bba0f4378aa34737740b83376c2a163764032637640009370e29423706b1b436dd944a36c21e2336abf7b2367da97b367b48a3367807bd3665029135ead06135eaafd135e7437335deb66a35b98a7435b7071935a0d6df35718c673563b33b35596d7d355528273551f3783546009c3517af453505b63934fe19b334d7d74b34cf888034c5555e34a9520634a10bc7349eee39347febe234687a18345a966f343bb780341f438d340a2dc333ff503033fac8b333eafd0833e9b08b33d3d10133b8ccb333b7c479339fa5f43380ffa73373fb3d33679ae933033c3632baa7d432b0ce5b3294913f328aac3c328181fc326b85c4
  | 8, 11 => 0x3e60454c3e42ce183e140b213e109cc93e0d74483e0c67653dd5d1c13dc566003db821153db0a7733daaba523da1925e3d7cb2723d7778783d696f793d60c0623d57fbb23d38dac53ceaf2bb3cc0bd3b3ca325f13c9a846a3c8da8ef3c849daa3c7699493c4be6cd3c41bf1d3c3a94ba3be15f083bd8e42e3bb9c1273ba831e43b8f21fd3b7cf7c33b7783583b4e9ac73afaecb23ac5d0cf3abd248a3aa90e6b3a8f085b3a8bb1503a85280a3a781eca3a6097fd3a2e2c183a1e3d1d3a19bd8039ffd97739fcd07239ec520139bf63b83972e2ce394fb8b4391d395e3908820a38da85b038c41c55389138e23887afc3385dfb3d385df510384ca3fc37ef7f3a
  | 8, 12 => 0x44f9471a44e4620e44887802447f6ae9446036eb44490a1f443d6aaf43e9c36843e11cda43d9463d43d487a443c418c443aa0e1f4328eb01431d89ff431145a4430f921042edcab542c9f1f6428bfec142709c73425e31c442124b394210a9cf41fcdde741f2b73641ded2fe41c7526f41c4966341bc4b3341299c19411142794110188d40cd837940c88db740c7e70740c7ddb340a9fe3a40a16a2a409874b040872960406ff8b64062af31406118d540579ccc4039b3044035c682401c96214018cc433ff6d58c3fafec013f9de9893f98f0883f7400f13f50cc513f37ef963f172a5d3eea2bed3ee949f53ed0feb33ecaa0a33ea6761b3e8e344a3e70b658
  | 8, 13 => 0x4b8f85844b7de2204b5b8a524b3727814b109e074ad626ea4aa9a1fd4a9befca4a863d6a4a1e2fb049c2db7949af4ba54993e1a049535e2c4944642248f5e23848eba98648d1af4748bfacc848a7e7ea488fb9af4889d3b048818ff848729a87485d33564857b3354842a79c4836c082482d0a7c481ea2b448139e6748123a7847e411a447e19966477f8713477738404772a830475f6bbe475724304742ce6646e11ee446defc3546d72f0546cc60ce46bf8dd046b5d26346aae71f468ed855467d24f3466ebc01464c7f794647ccd9463dd36c463c12d14637cc21462236bd460904e445e6094e45c14a1c4579b36845553f884541539d454129cf44fe7e34
  | 8, 14 => 0x541a4f2f5416da4e5408a08c53cdd3ad53af9a6d5382a41c533fdb2a531d96cc530d6af85300966952fab04552b22857527dd9065268e6d05248018d51f5e70651bef31051b27c0b516bfbcb51352a5c512ee4f450ea69ea50a4d410508ba49750211fec4fe0dfd64fdf589a4fbc3e6e4fb9e57f4fb373614fa36d4d4f5787544f2914564effbd3f4ef8d9b44e86f3dc4e8442d54e814afc4e67ced24e5c30d54e56d3fc4e2c4ffd4e1569d84e0fb2ca4e0b01864db277e64d81c6784d6e87144d5e94d14d563d2e4d52ae7d4d44706f4d3ab0a54d372ae44cd61f6c4cc0a54a4cb52f924c83a5fa4c705ce14c5af3454c0fa0f94bc7e6684bc682554baa0859
  | 8, 15 => 0x5d9b7fe45d5c4e825d5432e35d220a4f5d09520d5cffca0d5cf7dda75ca4974f5c9c23f95c3494e75bf253785b5bdba75ae1fd255ad63cb15ab1a4e25aa20e075a9d78765a6d58325a6b151e5a2acee25a25d2055a1897e059fb65da59f4f09d59f4705959f28e5759e1dc1659dd1fc659d56d8458b365cf58ad207d589044d25876ab9a57bb3e6f57a07b15577ed4ca57602ff4575d68c2574ea07f573690e1570f490756ff797256deae6456d2984d56bf2d7c5679e2b75650cbc3564aa6bb563e87505616312655c6e18d55824c51557150ab556ff94e55070d4754f6868d54cf49a454ccda9b54cad82554c0b15b54b9cb6554b87ef4547242f9544fce41
  | 8, 16 => 0x66f19ec4669fba10661fac08661b48c16612ac1d65c1309f65bb027d659417fb656d66f76518830d64e60b5364e28eea643b2e7c641f4cd563f9018c63e76ee963e4cd5d63e0daa363720e8163716d64636e74a6636233c162d68fbc6299d26762836c946275014362442bd26238695d6235c30e6217cfc761d36afe61c3315c618703ae618204a3617ece35617dc16d61437d3a6139e25f6136955d60ccd9bc60c229ff609184476087738f601f4b876016cafd5ffebdc45fe5ed375fdd90c45fd40e965fbe2e5e5fa2e7045f6c4f7d5f417acf5f387d575f2f6fc85f2f0a2b5f02a7085ee12a695eab39a55e717ff45e46c38d5e05f2805dfae6475d9d4a65
  | 8, 17 => 0x705b523370317fda702145966ffad12e6ff7e5786fe6876c6fde32fa6f62f49b6f4e71fc6f3b60056eccbce96e884aa26e6448ad6e31254e6e2f0dfe6e295eb96e1d64206dfffe9a6df22b9e6d6c373d6d34bf896d143b996cf766f56ccf13506ccc20776c8d81436c7230226c7134006c3a27dc6bfbc2496bfbbf2c6bf3a6846bee2b116be5b1306b8fd1106b7f01cc6b34f9f16b1307c66a7661856a5014066a3999a66a2d85b36a100ebf69dc756869c6793a69856c2c6983c9a76960e320694ef051693ffe35690ab9d56900a5a468aa0c3968a91fdc6897b5f268508bd6680bba6067d22ea6675ddd506755c1ed6744022a673d0cbc66fe62b866fb4557
  | 8, 18 => 0x7b5fd13a7b51f31e7b06eba37ad0c8697a92bdda7a7fb75d7a581df27a0911117a06e3fc796e406879340fc0793167ca7920372578e4906b78bbf1df789c2ad6784c687d78086cb8779b84bf776ce74c7755d71d7740a240773ab2ac76d9f1cc768812b4766edb8d765b316576493e4876382ba375f3fcb975e64f5475df99a275d85c6775b613ba75611d687546e97a751d55c575021fba74957f9b746c255b74628e77744fe62d73f756c873a0f6da73846786737d0b187371f63573632d58733bdd82731ebec372f0848b72efddde729991b7722acb2571ed181171c402e4719eea0c713ae5147138b4df712f0d7e70b1b6f8709575b370832897705f75e2
  | 8, 19 => 0x85838c2c8556e34d8552cf1784f1229684d0ef0c84cf6a1084a5b2e6845e804a84429bbd83c1e88e83a47ede8351c694832b476782b38e0b827b6aac8273039882649a208262ca5482531c5d824d006c82047dff81f0ba7681ecbfe2817a40f38130d501812d78f4812abce88113e31a80fb179980fa58f2804ca718800a23d07ffa38ba7fd34e387f9cd77f7f6ecba77f6095c67f5f65067f4e6f717f4161207f267e3a7f16c98d7ebe636a7ebd748f7eb86e047e82c5c37e82c2a67e6e7d5c7e36b6c17e0c797e7dda6e267dcc53b17d97c9c07d335b237d1637df7d02a7d67cd84d117c58eab07c50e0867c2a20ae7bc691fc7bb98a487ba07a077b9511f5
  | 8, 20 => 0x95916ad094e4db9d94d6e25b94a0891594800cea94631aac93a00940936fd01f935fa3319339c5bd92895ae69279824192470a11922cc4d79207a08491dc2cd791c8649a9193f76290df504e90b48048904481bd902585918fd5b8278f610efa8f51d3128f3c62d48f3b0b718f3901d08f27d65d8e9f353f8e6fa84b8e4fedaf8e23e19a8e089b8f8df457b98d0917748ca10e6e8c6cb7898c5d81108c59016f8c4c822f8c4777378c46b47c8bf3bff48bceb4f98ba73a9f8a0729b589a2105d896f70708926bee388f7d1a2884d666687e7679f87b1826e87ae5550878f7c00873a781287179b04870b045586577b1385fbf64c85f2af6f85e0c17385bcac0c
  | 8, 21 => 0xa46c7ba1a44f8f04a3c316f7a3b9f2d3a3b6c9cea36f4a4fa31eecd5a2d4b0bba2b3e0a9a29a5daaa28cf627a28c9ca3a26a4d41a214e9d2a1ef3457a1ec784ba11191f4a10f323ca0fbc2f0a0956bae9ff18abe9fd7cde99fccc4cf9ec18d469deb954c9dbbe5829d5bd5769d56c5379d2f75159cfe4f8a9cfbf66f9cec8fc79c8884f19c6954239c5b88fc9c3a9e009bcb0ecc9bb49ad39b777ade9b41707c9ab418979a9a9c9d9a552cae9a3a571a9a1dbcc5998c297d99563c29993590c1991a769d98d62b7398b33347989d01f598555962984105c6980d57739806f40297a9dec797a99be1973ed5bb970202f396c8486896a538ed95faf2c595f61702
  | 8, 22 => 0xb69e9a18b69856f9b68be0bdb631f259b5cce227b5a8b81cb54c75d9b51615d0b5092363b4a0d848b447606ab3605be6b2df2d80b2de4f3db2914315b270e6dfb1e2526eb1d7d748b1592e2fb1015e51b08b0c3bb07e60d1b0695691b033b44bafcd9266afa4521faf82409eaf7ebc03af750a15af6bf86daf39eb23aee0e034aec8413aae78ce61ae5ec918adb64ce9ad5c990dad13ebfaacefaf76ace88732acd46178ac5489feac46d6c1ac34694aac10bcfbabae4f50ab7734eaab2ae426aa83b7faaa784e8baa52ff16a99152fba9903720a95aa311a9021110a8dae501a84639aea7f25ff1a6c1a9a1a60deb36a5bc0925a4f2565ca4e67a52a470f6b2
  | 8, 23 => 0xce750853cdfdc547cdb5e510cdb1a3fccd75390ecd3d5fe9cc897ddecc4396ddcad55143cabb1879ca72a210c9aa759bc95b430ac9185dbcc906948ec8b8049ec8666bf5c7ca9682c76d3e71c76277c6c6ad0127c59c7123c5464492c54064f5c5311d1ec4d07c50c4c5c8ffc49691b3c432c1f7c3eb26d0c3450d93c32b360ac2b00d77c277461fc243e3c9c21f0d59c1810a21c0b9ee08c066741cc063a17ec0259a9bc00fa899bfca259bbf804ddabefb7c92becc7e94be9478e7be3b0f3abe32a82ebe15043abda6d551bcfc50b1bc515386bb9008beb9cf19e1b9c93f8eb979f281b934e569b92569bfb912db87b8cf3a4cb82b2d5bb7dda5c6b787ccc1
  | 8, 24 => 0xf19cbb29f0fc4a45efefdc9deefdf988eefd1815ee42da45edb2c3c1ecae4bdaea80d514ea751543e99af991e92d25d2e83f6247e68fe069e68b7fa5e5d41fa9e54c9430e485ba91e475d361e3ad83a9e37a821ee2ca680de2bdaf2ddf79065cdf34e1addee0d486dd88c58bdcbcebbcdcb5130cdbfe3a9ddb8828b0daae8b0fdaa678b4da8a970dda508549d92a0cd6d919811ed8c6191ed7eb89c4d686f37ad684376ed65366bbd6375c61d4a27a0dd483a3c1d46f8d0cd44c304bd3ca16d9d2bc6351d26cfd76d26a416ad241ff79d22e4c6cd1d41367d14186e9d120087bd0953ee5cf92a09acf8bac16cf55d5c7cf007eb0cee4c0d7ced4abc8cebad0b4
  | 8, 25 => 0xff10815dfd4334caf9aa16bbf8e7a68cf82d40e4f7e6f7f4f7bdf99af7210c8cf5fd93b4f44d8a09f3f01d26
  | 9, 0 => 0xe5087eb0e4252850e1e05440df7229e0d7d6c860cf079e20cdb76c20cd5cba30c773f860c5d09e50c0d30c80c0824a90bfe0a830bbf9b690ba542880b2d4dd00b0609310afc833e0ade4b3c0a944c7d0a7c280e0a7b81a90a39e9750a39349c0a1fa6d609dadc4209ba04ca099b0cec08f35af208ef394508a4095e089092cb085b85c80833f08107c4f17b071ea43a069910f8068a02260681adb40642e70005dedabf0576d511053879fc04f8aa7204b6598804abe7cb04a8654f0487c30203b7b653038f5dbf0383e8be02e8416a029f3d030275b6fd01dbcf0801c16855019055c0011ae94c00d5075b007ff02200784d73004d5d9c0028e6e600274461
  | 9, 1 => 0x1d4925861d1de21f1cca14431ca348d61c8a2ea21c4f9d401bfa5e071b427a201b2c93f61afe2ed51ad4e0f81aa6076c1a69146e1a3eff681a3a788b1a0a50b219efd7ff19cec221194ad9ae1915790f18f6971718d249fc18c9b76418b8376218a4f36017beeb9217371562168f19c1160a2e8115f71aa615ecdf7b158474001526407d1487308f1480c30914722333143b447a13b6b7da13ab5aa213a6229013172ba71312c72d1277236c1247a9f0121dabb812034bf41201c57111f9607711f56dd811ccda2b11aa665d118e5e791147512f113f09bd1112b4a910fb98ac102bab530fd78a7a0fc3b1df0f9b2f460f3fa5900f0eb80d0e65393f0e5596ce
  | 9, 2 => 0x31aa4f8031a69105318d6ed73157935130f8a7682f7ff2802f407caf2f30908e2ee480802e96285a2e4d59812ddbcebc2dbc729b2cd39c3a2cc59c1c2c54b4db2b4e1fdd2a8bda8b2a709c152a4383fa2a134ad929c14690299e18fb292cd5a028e43b1e281f5435281423592812935527b71d74278082fa277001772768b49226c574dd26a5cc46262904c125f5452f25ebc9f8256c840d254a64ef24ebbc022485daa4245f8e4924582c84240101dd238643e122a83ace22800a9a22722fb3224ab559222e065121a537e52152b306214fc1dc214de56120d53b2f206ccf5c1fa127401f8b13d91f233dd11ee09f861e7441cd1e1770491dfcd0841d6cc125
  | 9, 3 => 0x46b54ddb46ae797946710d20463cde9f460f732745e5bcaf45af4082454ab35b451c491b43d559634387ae154299077f4253599642393a3b41a5e61041579f7d40bb737440967786404f1c0b404bf199402b00353fd8e4e73f5b22933f5b16513f3c68383ee9460a3e95daab3e74f39a3e56a3be3d9880a53d421e443c73fa773c151f933ba34caa3b975d6c3b8d1b9e3b22e05c3ac240543aaac2cc3a5d6d8d39575b63394fb8b4393070e138e1339038d28ff338b5980338a9fcac3856a686375cae673720d79136b8da2f36703f89366502913644442c360b263135bf7ce534ea464934ac1e7b3464a5e43380ffa7326090e2323b40d3321af59831e4c1ee
  | 9, 4 => 0x6065e91a5fe8db155fdeb1cc5fbbd8765faa0f485f09e6af5f0070025e46c38d5e10b92b5d3e274e5d3c4ef45c7870785be9bf4c5b5de9415b3db6ed5b2f269c5b104e755a659f515a45f78f5a181b2459f2f1e85995922d59287c47591317225895d9fb586cdc5d57071c3856fe4ce656f672fe56cab362558a091355621699554859df5341743e52f4ce405259d3f6521999825103223250361d054fd860234fb656414f23b3f54efbd6594edcff114ec859be4ddd2f934d7bc6a14d38e2494c976bcf4c13b3364beff0934b86e4eb49d0dfe649b3ae9c4982a83a495d046448dac7554881287348729a8748262bfc481b44524732c7a146f9354b46f51a2c
  | 9, 5 => 0x7cb16c777be6454e7be224367b4f81ea7b0410d47a7d515179eed83c796de2c779480e1778f08c77789c2ad6781bbe8877fa70a8775fe21d770394487610422375ae762f759d192074c0da70741349ff740bd91373c163027374bfbf72cfc407725b97fd7247a0e372419333716535897135a93b712e11c7709f29e0704ce451700d6a296fe334a96fbcfbd86e6db0cf6ddf9bf86d24b2e96c7230226bf75ff269fcbc7a69a020e9699123f1691c354e68eb74dc687be4eb67c38335673efb34670c27f96656b49665a3f96a6591c777658d4dec650d018564a6687d63e0daa3632cf89863203f7e631487cc62e4a8246288b7176256236e610e9a9c6087bb9c
  | 9, 6 => 0xa523e742a2f22a65a2c55693a1227608a0ae2d00a0580e3aa01b888f9f637cd09e57715f9dac62129d7dd3be9c96b01c9bff42339b8332a39af4a61499ac6d499944ebcf98f5a3e598dd79eb9821e4cf971b78fa967b3d7a95f65e1194c2039893ef512a93e5ce46925af4c592251e76912b77e290f4bfb19087ed36904481bd8fd5b8278e6174548e00993f8bd5dd3d8af104c38a31c07588f05b9888b2f428888b5770879fc4ff8679671185d45b7a85b9e68085629b128538b80284e1b41c84d08377848e733984515c6283f2153f835f72f38262ca9e8137bedb810451b4802baf917fd0a08c7f719db57ee8f9c37dbe67387db75c1f7d71592d7cd1c313
  | 9, 7 => 0xf0c94cbfef56e089ea77234be9c11186e4fa4eb6e499b796e08b28c6df632782df56bf14dd5b127fdb9cc1d4db63d939da67937ed92f797bd8f4014fd871b4d9d8242d6bd6d9413cd6416443d5a5735dd58cc4afd37d19fcd2ef3c3dd0a04b2ccf7e006accaea0ebcacc134fc96d9aafc87dfbd2c5abd254c4b79624c4a18a62c401c7bcc2838668c25b793ec24a4dcbbe98e935be9151c1bd1587e2bc493651b8df237ab8ca3237b88bf100b7f3667ab67f7548b31cb028b0ba412eb035944eae42d19aadd2a1dcac0707d9aba72f48ab0ab3ffaae29b29aa8f5ebaa9aa8a22a9167427a7ac2611a77b5b1ea7451c10a6fd7469a6c36e48a68bbc41a5f919f5
  | 9, 8 => 0xfd98d448fd5618cafb14a5fdf995f551f9124805f7e6f7f4f7705476f5d284e5f333378c
  | 10, 0 => 0xf1b3c92fbe137c31b2f317faac905a359222e7707b9511f56c79d2d16992b6f763e0daa35c4f4d0e586cdc5d475dbbe83d421e4431caa44b2a92cbe4227957f715d5932113753dcd12859ef011f2fca40ebf39420c51f0e90542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1000000000000100189340d130000000340d1200
  | 6, 0 => 0x40009945514307001153651430200000000000010000000000003001c545514302000000000000100000615142070011516514305000000000000900115605143028641e45514402064594551440200015344d030a8641e4551440200015344d030a3645945514402000000000000300059455143050000000000003001c045514302000000000000300000625142080011561514302455c9460d540782518434d5402000000000000100019455143028351842495402364194551440200115625143078701a45514402
  | 6, 1 => 0x11526514308000d1524d0300001146351530200000000000030000036514207000d1254d0300000000000000b0000000000003000000000000300000000000042651536514402001154609530200015344d030a0000e4551430200000000000040009d45115307000594551430500000000000010000000000003001d441515302000594551430200000000000010000000000003000000000000100000340d12008701a45514402000000000000416419455144020001e45514302000000000000300000000000010000000000003
  | 6, 2 => 0x185d440515406000000000000100000000000038701a455144020000000000004000000000000300000344d02000005d451153060000000000003000000000000436459455144028641e4551440200000635142070005d45115306000000000000326515365144020000000000003000000000000400019340d130a00019340d130a000000000000100000000d0100000000000000400099340d1300000000000000400000524d0200364194551440200095344d03000005d451153068701a4551440200000000d01000000e45514302
  | 6, 3 => 0x265153651440200015344d030a00002455143020000000000004000000000000406459455144020005945514306000000000000300000000000030000000000004
  | 7, 0 => 0xe0480630200190644163020000036514205001840391530200000414062070000004816206000000000000b000590291430200000000000020011526514307000000000000b00000048022000000060115207000000000000b00000500d12000000004914205000006401620700099059143020000003812206000000005010000000000000060000000000003001d4405153020009d460d5302000dd651013020000016514206001c5460953020000000000003001c5460d5302000d905914302001d4404153020000036514208
  | 7, 1 => 0x2048163020000006514207001d842495302000000580e205000004551420800000340d120a0011536514302000000000e10a00000154d02000005900914302000000000000b000000281220a0001e065143020000002915205001d564016302000000000000b0000025412205000000580a205001d8404153020000a0480630200059029143020019c00915302000000000000d001184549530200002028163020000002812206000003651420800000000000050000060115208000000000000a00000165142080000002915206
  | 7, 2 => 0x18405915302000000000000b0011516514306000006051420700000000d0100000994551430700000000d010a000990491430200000340d120a00000000000060000040416208000002651420600000000000030000064016206000003040e20000180029153020000016514202000003641220800000364122080000603816302000000081220000000000000040000045514202001d441515302000190191430200000054d02000000040412207000000000000b000003440a20a0000000000003000000181220a0000000114108
  | 7, 3 => 0x4816206000000651420600000058122060000036514207001c06251530200000000d110a0001e4551430200000000000080000a048063020005904914302000000000e100000d901914302000000180e20a00000000c810a0019c019153020000006514206000000000000b0005945514306000006141620800000514d02000000006416205000000480e20a000002540a20600000454162060000036514207000000000000300000000000050000060514202000000000000a000000180e20a000000000000b0000065508206
  | 7, 4 => 0x6251420700000059152060000045115208000005440e20a000d9455143020000016514208001146111530200000028122050000e04915302000000000000700000000d110a000002540e20a0000045115207000000000000b00059059143020001d069153020000034402200000000011410800000304c020000000165142060000003914205000000000000300000000d01000000000012100000000000000b000004551420200000000d110a00118454d53020000000000005000dd4609530200000654122060000006915202
  | 7, 5 => 0xa04816302000001441220a000002651420800000165142060000045115208000000000000b000000000000b00000001141080005902914302000000000000b00000038d120a000002651420600000000000050000000012100000000000000b00000000000030000000000004000000591520500000625142070019c01915302001c5460953020000045115205000000000000b0000045115206000001440e20a001d840415302000000581220600000000000050000e06914302000024551430200000064162060000000000005
  | 7, 6 => 0xd9455143020000045115206000000000610a0000006514206000000480a20600118434d530200095344d0300000000000000a001d4424953020000000000000000000381220a00000049152070001a4551430200000510d1200000000000000a000dd06909302000000000e1000001a45514302000000000000300000058d520500000451152060018404915302000000000000800000058d520600000058022080000003812200000000000000300000000c110000059455143020000004802207001d4434d53020000000000008
  | 7, 7 => 0x50000004914208000000000000300115265143070000a00915302000000000000b000594551430200099455143070000a0481630200000165142070000062514208000000380a20a00000000d010000000039142060000e455143020000000000003000000000000000000265142060000000000004000001651420500000000000030000604816302000000000000800000000000030000006514205000000381220a0000061115208000000000000b001800291530200000615142020001e165143020000000000003
  | 7, 8 => 0x114106000000000000a0000000000003000d94551430200000038d120000000028162050011842495302000003041220000000000d010a000000000000b000000000000b0000000812207000000000000b00059059143020009936514302000000000000b000d900914302000000281620500000029152060000a45514302000000000000300000054d020a0000005802207000006141620800000000000030000000000008000000001610700109264123020000026514208000003501220500000059152070009d65101302
  | 7, 9 => 0x7000000000000b0011902855302000000000000700000000d010000000650122080005945514302001c0464d530200000018d120a001800591530200002455143020001d6510530200000154d020a000000001210a0010546085302000594551430200000000d0100000004141620800000000d010000000001141060000a61115302000000000000a0000000114108000000000000b0001a049143020011841455302000994551430700019019143020005936514302000004551420700118454d53070000000000003
  | 7, 10 => 0xb00000340d120000000000000030000045514202000004501220800000000000060005d069153020011461115302001d42049530200000000000030000000000003001890491530200059455143020009945514307000000000000b000d90291430200000000000010000045416206000000000000b001d4415153020011460115302000000180e20a0000602816302000000000000200000000d010a0000000012108000006051420700016009153020000034412200000000000000300000000d010a001d4314d5302
  | 7, 11 => 0x30000000000003000000000000c0011905855302000000000000b0009903914302000000000000b00000451152060001a45514302000004551420200119008d5302000593651430200059455143060000000000003000000000000b0000a45514302001946541230200000048d120a00000000000030001e3651430200000000000070001661115302000000000000b000004551420600000000000030000036514208000004150420700000048162080011845495302000024551430200000058122070000000000005
  | 7, 12 => 0x455142020000000000002000d904914302001846351530200000344d020a0000000000003000000000000b000000000e10a000000000000800000265142060000004816207000000000000300000000000030011461515302000dd65101302000000000000b000d945514302000d905914302000000000000600019165143020000045514202000000000000300000344d020a0005d65101302000000000000b000000000210000000000000070011502816302001146111530200000000121050005d068153020000000000003
  | 7, 13 => 0xb0000000000004000003641220700019029143020000003802200000020481630200000455142050000000000003000594551430200000455142080000e04802302000006151420800101460c13020000026514205000000000000b0000000000005000000000000d00000000000030011d6501230200000018d120a00000451152080000a04802302000000000000100115365143020000045514202000000000000b000000000000300000000000030000003802200000594551430600000048022070000a45514302
  | 7, 14 => 0x204816302000000000000100000000000040000053012200000000491520600059455143050000036514208000590491430200000000d01000000061115208000590651430200000254d020a001d441455302000d945514302000000000000500059455143020011516514306000002409120a00000510d120000000000000040001e455143020019c00915302000000000000800184049153020000036514208000005400e20a00000340d12000000065012205000000000000b000000000000300000404122080000026514208
  | 7, 15 => 0x3000993651430200000038122000001e1651430200000000501000001945514302000000000000b0000016514205001153651430200000000000040000003812200001146351530200000340d120a00000000121000005d069153020001d06915302000000000000b0000000000001000000651420500019059143020000004915205000000000000300000065142050000a04802302000000381220a000000000000700119058d5302000000000000b0000045514202000594551430600000048d120a0000025095206
  | 7, 16 => 0xb000594551430200000611152070019d04816302000002651420800000000d110000180049153020011841455302000000000000b000000000e10a000004551420200000524d0200000000000000b000000091420800000000000020000000000003000003641220700000254d020000000038122000001945514302001153651430200000000121060000e04816302000000000000b00059049143020001e455143020000000000003000000001210700000454022070000000000004001d8434d53020000a04816302
  | 7, 17 => 0xb000000000e10a000594551430600000510d12000000000000004001d841455302000000000000b0000045412205000000000000500000000000030000004816205000d945514302000000000000b00002455143020000000000004000000000000300000000000040005d06815302000003651420800118454d53020000204915302000994551430800000455142050001e45514302000000000000b000193651430200000254d020000000510d12000000016514206000000000000000190644163020000005914202
  | 7, 18 => 0xb000000000000d00000455142020000016514205000dd069093020001a45514302000000000000b00000340d120a0000000000003000000000000400059455143020018405915302000000000000b00000000161070000045002208000000000000400000000000010000245514302001850491530200015344d030a000003441220a000000000000b00000054d020a00000038d120a00000000000030018404915302000000000000800194654123020000000000004000594551430200000000121060000005812208
  | 7, 19 => 0x1e365143020000045115205000000000000b0000045514202000006251420700000000d010000000000000040000000012107000004551420200000038d120a001d4314d53020001d6510530200000000000040000000000003001d44151530200000344d02000000045514208000004551420800000000d01000001604915302000d900914302000000000000300000344d0200000000000000400000450162080001d068553020000063514207000006111520800114611153020000000000003000000000e100001d440515302
  | 7, 20 => 0x1a45514302000000000000b000000000000b
  | 8, 0 => 0xb00000018d5202000000005010a00000000000070000000000003000000011410800000000000030000000145108000000000a106000000001210500000455142020000000000003000000000000b000004549520200000000000030000000000003000000391520200000654122020000000000006000000480e2020000004802207000000000e1050000000109105000000005010000000000121000000001816202000000481620800000000161060000000016106000002651420200000000161070000000000007
  | 8, 1 => 0x1210600000000000060000000000008000006401620500000455142020000000002108000000000000000000048552020000002816202000000489520600000000000090000000000005000000010810600000000d510500000265142080000000000003000004141620700000264122020000000109105000000081220500000000161060000036514206000000000e100000000481620500000001141060000003806207000000000000b000006341620200000018d520700000000161080000004816202000000000000b
  | 8, 2 => 0xd1100000000641220200000048162020000000000000000000291520200000018162020000003802202000000000000600000305152020000004815207000000000610a0000004802202000003651420600000265142060000000012107000000000000000000464d520200000000161080000004802202000004645520200000048162020000006855202000000000a106000000001610700000001011070000000000007000000000e105000000011410700000000d010000000000d01000000000915205000000000000b
  | 8, 3 => 0x3914202000006510120200000001141070000000016105000000381520800000000c910a0000000006107000004241620200000000061000000000000005000000691420200000000061080000000114106000000000000b000006401620200000000161060000006915202000000591520200000000d110a00000018d520200000000c1100000000000e10a000000001610600000601152020000000816208000000000e1000000004855202000000651420200000464c1202000000000000300000265142020000000000003
  | 8, 4 => 0x1610800000000c810a00000000161060000004816206000006510120200000604162020000003812206000000000000b00000065142060000061416202000000491520200000068c52020000000101108000000000000b0000016412202000000281620200000008d520200000000d5105000000488520200000038062020000000114102000000480a2020000000000005000002651420200000008162020000000000008000006541220200000048162020000000016107000000690520200000038162020000000000007
  | 8, 5 => 0xb0000042412202000000480e20200000000121050000000000008000004541520200000000d110a000000001210000000001011080000002806202000000005010000000000000020000016514202000004340620200000000021000000003806202000000000e105000000000000500000000161050000000012108000000000000700000424122020000006514202000000000000200000434122080000000006107000000000e10a00000424022020000000000003000000191420200000000161060000040481202
  | 8, 6 => 0x70000004816202000003651420200000000000080000000114107000000000000500000008162020000016412202000000000000500000000000050000002914202000000380620200000000000050000045495202000000000e10a00000000d01000000000812207000000000000b00000654122020000065012202000000000000b0000000012105000000181220200000048d52080000000000002000000000e10a00000000000060000016514205000000001210500000008122020000000000005000000000000b
  | 8, 7 => 0x40412202000000381620200000001141050000000816202000000010110800000000000060000004815202000000000000b0000000000008000000000a10600000048022050000000016108000000000000000000365142020000002812202000000000610800000038162020000001914202000000491420200000000d010000000365142080000000000003000000000000300000460952020000000816206000000480620800000460c120200000038022060000000016105000000001610600000038162050000045514202
  | 8, 8 => 0x2802202000000011510700000644162020000000012100000004551420600000018162020000002816206000000480e20800000068852020000020416202000000001610700000048162080000000000006000000000000b00000000000060000000000002000000001210800000000000020000000012108000000001210500000059142080000000000002000006501220200000038022060000000000006000000000000800000001151050000000000003000000000000600000008d520700000000000000000004881205
  | 8, 9 => 0x5110a0000000000006000000011410800000048d520200000000d1100000000280220500000424952020000000012106000000011410800000068d5202000000081220200000604162070000045514202000000000e106000000000000a0000000000005000000000000700000001001080000000095105000000001210800000000c410a000000000000b00000028022020000003914206000000001610600000364122020000004802202000000000000a000000000a106000000001610500000000551070000002914202
  | 8, 10 => 0x895202000000001610500000000061000000000016107000000000000000000000d010a0000000000005000000000000b000000000e10a000000091420500000000c5100000000001210a00000000c1100000000000a10a00000038022020000002812205000000000000b000000690920200000651012060000000095106000000480e20200000068d520200000000000030000002816202000000000000200000000000080000000000002000000000000b000000480220200000048852020000000101107000000000a105
  | 8, 11 => 0x91420700000455142080000000000007000000000000a000000381620700000058d520700000049152020000000002108000000000000a000003651420200000048022070000005915202000004240220200000068152020000000000005000000651420200000058d52020000060115202000000000000b000004140e2020000004802202000000001210a0000000000003000001641220800000000d010000000000000070000000000003000000000000c0000000114106000000291520500000000000070000046485202
  | 8, 12 => 0x4601520200000464152020000000000007000004551420200000434022070000002802206000000000e10500000000121080000006514206000000000610a000000581520800000000000060000000012105000000000000d0000000000002000000000a106000006508520200000165142050000000054108000000385520200000018122020000060495202000000000a10a0000000094105000000381620800000000000090000000115106000001651420700000304d5208000000001210a00000000000060000003802207
  | 8, 13 => 0x9152020000000000007000000001610800000000d11000000000000005000004140a202000000480a20600000058d5202000004605520200000000d010a00000000d5105000000181620200000000000050000026514207000000000000b00000000c510a0000000000003000000001210600000001141050000002816202000006510d202000000480e2020000004915202000002651420800000460d52020000000000000000004549520200000028152050000041455202000000391520200000000000060000000012107
  | 8, 14 => 0x55107000000000000600000455142060000004802202000004040e2020000000000007000000281620200000000d0100000000010d10500000065142050000002812202000000005110a000000001210500000038162020000000101100000000000000b0000000012106000000001210a0000041412208000000000000700000000000040000000000008000000000a105000004040e207000006508120200000000d5106000006141620200000000000070000065412207000000001610700000069012020000000000002
  | 8, 15 => 0xc11000000006412202000000481620200000364122020000064416202000000491420200000264122020000000000006000000480e20200000404c1202000000009110a000000010510700000000000050000000012107000000005110000000038162050000000002107000000011410600000000c5100000001651420600000028162020000000115106000000005110a000000000000b00000434162020000003816202000000011510800000001151060000064016202000000000000100000000161070000005914202
  | 8, 16 => 0x64016207000000001210600000028022020000000000007000000000000800000000c4100000000010c10500000000121080000000012107000000685520200000000161050000002816202000000000e10600000000061080000003815202000000000a106000000480a205000000691520200000000000020000000000002000000000000b00000000d4105000000000e100000000005110a000000000e1050000003802207000002041620200000000161080000006895202000000000000a00000000121080000000000005
  | 8, 17 => 0xe1000000004802202000000385520200000000021000000042495202000000000000d000000000000b000000000e10600000000000070000000012100000004241220200000000161060000000101108000000000000a000000591420200000650122050000000115106000000011410600000000161060000063416202000000009510600000000000020000004816208000000000e100000000001610600000038162060000042495202000000000000000000000d110a000000000e10000000434d520800000000d5106
  | 8, 18 => 0x265142020000061115202000000480a2020000005855202000004551420200000000121060000064016202000000000a1050000000108106000000000a10a000000000000a00000314d5202000000001610500000404152020000002812202000000480e206000000000000b00000000d010a00000000000070000000016106000003651420600000604162060000003816206000000641220200000001141080000004816207000000000e1050000000104108000000480a20200000415152020000036412208000000001210a
  | 8, 19 => 0x48022060000004915202000000009110a000000380220200000000d110a0000046455202000000481620200000001141070000000000007000000000e10a0000065012202000006550d202000000591520500000000000050000065085202000000000000200000601152050000000016107000000481620200000000d1100000000005110000000018d5202000000001610800000344d020a00000001141050000000000005000000000000800000048022060000043402202000004641520200000048162050000000012106
  | 8, 20 => 0x1141080000000000005000000000000800000001141060000000145108000000081620600000038022000000063416202000000000e10600000000000030000000101107000006510d20200000000000020000060416202000000000000b00000634162020000000812207000000480a2060000000114107000000690520200000414852020000000114105000000001610800000604d5202000000000000b000000000210000000038022020000000114102000000000000b00000000d1100000000000e1000000046081202
  | 8, 21 => 0x500000414d520700000000d5106000000089520500000048c5202000006151520200000000d110a0000041416202000002149520200000644162080000036514202000000000000200000424022020000003816207000000480e2070000064416202000002641220200000018162020000000012105000000000000b000002651420800000000c11000000006514202000000000000000000615152020000002806202000004551420800000049142060000005815205000000000210800000165142020000004802202
  | 8, 22 => 0x454d52020000004816207000000000e10a0000001915202000006501220700000008952020000041412202000000000000300000000c51000000000114105000001651420500000000d4105000000000e10000000000d110a0000045514205000004040a205000000641220200000048162020000000012100000000480a20200000000c51000000000012108000000380a20a000000000e10a0000000012100000000000610700000029152020000006909202000000010d1060000003816202000000380620200000304d5202
  | 8, 23 => 0xe100000000000000a0000046455202000000000000600000049152080000006901202000000010810500000304162020000000812202000000000e1060000000012106000000001210500000000000030000036514206000000000e10a0000002802202000000000e100000000485520200000434122020000060416202000000000e10a000000000e1060000000000008000000000000b0000000016106000000011510800000000d110000000001141060000004802207000000000a10a0000000000006
  | 8, 24 => 0xc410a000000000e100000004240220600000000000060000005855202000002651420600000414162020000000016107000000391520200000000000080000000016106000000011510800000000d0100000000000000e000000081620200000048812020000001914202000000000a10a000006441620200000058d520700000000c11000000045514205000000000e100000000000e10a00000000121000000003802206000000001610600000000021000000004816205000000000000700000000000070000003816202
  | 8, 25 => 0x4816202000000000000a00000058152020000002816205000000000610a00000651012020000000012107000000000000b000004041220200000068c5202000000000000a0000004816202000003651420200000048852020000000000005000000000000800000008d5202000000480a202000000000e10a00000048162020000006914202000000000000b00000614d5202000000010910500000028162020000006514202000000000000b000006501220200000455142020000000012105000000011410700000048c1202
  | 8, 26 => 0x121060000004815202000000000000300000000d1100000000000000b0000000115105000000000000b000000589520200000650122020000002806202000006041620600000000121080000036514202000000000000b0000005914205000000000e10a00000000000050000000000006000000009110a00000000000060000006514206000000000000b00000038162020000000000005000000000a106000004551420200000008122050000004816205000000001210800000000c410000000001151050000000000003
  | 8, 27 => 0x12105000000480a20200000000000000000001816202000004341620700000000121060000046485202000000489520200000000000030000000000007000000691520200000048162060000046495202000000381620700000000d010a00000000161060000000016106000000001610600000048162070000000000005000004241620200000254d020a000000000000600000000121060000000016107000000000000d00000028062020000000002108000000481620200000365142080000000114106000000480e205
  | 8, 28 => 0x80000000000008000000011510700000048c1207000000381220200000000951060000000115106000000000000800000059152020000000002107000000690d20200000000c110000000650122020000016514208000004151520200000001141080000000109105000004041520600000000d0100000000000000b0000000114105000000000e10a00000000000080000036514202000000011510500000039152020000000816205000000000e106000000481620600000000000080000040412202000000480e202
  | 8, 29 => 0x689520200000028122020000000000005000000000000b000000000e1060000026514207000000001610700000008162020000031416208000000000e100000000005010a0000020416202000000000e105000000001610700000614162020000000012106000000001210500000000000050000000812202000004551420800000049152060000000016106000000081620500000655052020000000000002000000690d20200000404162050000000114102000004551420500000165142020000040416202000000000000b
  | 8, 30 => 0x11510600000000941060000000016108000003651420500000000c51000000000000005000004040a20200000000121070000004816202000000380220200000000121060000016514206000004151520200000000c110000000038022060000000055107000000000000a000000651420600000000000070000000000003000000480e2020000000000008000000011510600000214162020000000000003000000681520200000038162070000000000008000000000000b000006341620200000165142060000045514202
  | 8, 31 => 0x480220600000000161080000000016106000000481620200000000000030000000012100000000000000c0000001816202000000011410700000434162020000000000003000000000a106000002641220200000001141020000000012100000000000000700000000021070000042416206000000000e10a0000062416202000000001210a000004140a2020000000000007000004608120200000460d52020000000000007000000491520200000454d52070000000012100000000481620200000001091050000000115105
  | 8, 32 => 0x16514202000004549520200000000d510500000000161080000004816202000000000000200000000d010a000000381220000000069012060000000000002000003651420800000001141050000004816207000000000000b000000001210000000000000080000063515202000000001210500000009142020000016514202000000000000a00000049152020000000114107000000001210000000000121070000020495202000000000000500000654122020000003816202000000081620200000000d110a0000000000003
  | 8, 33 => 0x58952020000064416202000000000e105000001651420800000000d110a00000405152020000004816202000000081620200000165142020000064016202000000000e10a000000000000200000000000030000045514202000000000e1000000005895205000000000000b00000000000020000000016105000000001210a000000000610a000000000000b000000281620500000000000020000043412205000000000000800000640162020000000000003000000005110a000000000000500000000121080000000012106
  | 8, 34 => 0x604d5202000000000000d00000254d02000000000000008000000491520200000000000030000063416202000000001210700000000121060000046415202000000691420200000048162020000000000005000000081620800000028162020000000054107000004649520200000001141080000040481205000000000000b000000001610800000404152020000006914202000000000e10a00000000d5106000000281220200000464c120200000455142080000000002108000000281520200000414c52020000065412202
  | 8, 35 => 0xe1000000000016108000000000000800000000000060000000012106000000281620600000414162020000000012108000000000000200000058d5202000006501220200000009152070000006514202000000000e100000000000000300000000021080000000000007000000480a2020000000000002000000691520200000464d5202000004041620200000000000050000000012106000000000000b000000000610a000000000000800000000021000000000000007000000001210a000000005110a0000045514205
  | 8, 36 => 0x12100000000000000300000000d110a000000000000500000604162020000004802206000000000000500000028162020000000016108000000000000800000000121060000004802202000000001210800000065142020000000115106000000000000600000008162020000060416202000000000000500000001151080000016412202000000000000b0000004816205000000480e20700000460c12020000000016106000004251520200000000000070000000816208000000009110a000000000e1000000000000006
  | 8, 37 => 0x121000000000016105000000181220a0000000000002000000009110a000000001210a00000000161070000000012106000000001210600000000d1100000000001210a00000000951060000000016106000000480620200000001141050000000016105000004051520200000064122060000000115108000000491420800000164122020000046495202000000000000d000000001210a0000004802202000006541220200000001141060000000115107000000000e10a00000000121080000000816202000000000e10a
  | 8, 38 => 0x491520200000009152020000000000008000003641220700000001141080000041515202000002641220200000000c510a000000000000b000000000000500000000551080000045514202000000001210800000000161050000000095105000000000000700000364122060000000114107000000000610a0000064416202000000481620200000604162020000000016106000000581520200000065142050000036514208000000011510800000365142020000000915202000006111520700000069152020000000000006
  | 8, 39 => 0x1210800000008162080000000000006000004551420700000048d5202000000000e10a000006341620700000455142020000000101100000000001210a00000000121060000064016202000000381620200000000000060000002802202000000000000a00000000161080000000000003000000001210a0000000914202000000000000b0000000000000000001651420800000165142020000045495202000006501220200000455142020000000000008000000000000b00000000d010a00000038122070000000000008
  | 8, 40 => 0xb000000391420700000028552020000000915202000000001210a0000000016108000000001210700000651052020000002816202000000000000b000000000000500000000000080000005914202000000001210a000000480a202000000281620200000625152020000004914202000006111520200000000121000000026412202000000000610a0000000104107000000011510600000001141070000000012105000000000000b0000065412205000004151520200000000121070000045514206000000000e100
  | 8, 41 => 0xb00000455142020000016514202000000011510500000000d110a0000000016106000000001210a00000000161080000045495202000000000000000000048162020000036514208000000000000b00000029152020000000012100000000001210500000001091050000000000002000000480e2060000000012105000000381620200000009152020000000012108000000001210600000000d110a0000000000002000000001210000000000121080000004914202000000000000500000265142070000000050100
  | 8, 42 => 0x1011080000036514202000000000e10000000424022020000000012106000000688120200000008162080000000002100000000591520700000000121060000000016108000006111520200000654122020000004816202000000000000b0000036514202000000000210000000048152050000002914202000000001210000000000d110a000000081620200000165142080000000000003000000001610600000000121060000064416202000000481620800000365142020000000115107000000000000a0000000000007
  | 8, 43 => 0x30000036514202000004551420700000058552020000004802202000000291520200000048d5207000000000210000000048162020000000114102000000081620200000000d11000000000012106000000000000b0000065012202000004551420200000048022020000000000002000000000000b000000011510700000000000060000064416202000000481620200000640162020000036514206000000001210a000000000000b0000061115202000000000000300000344d020000000365142070000000002100
  | 8, 44 => 0x16108000000591420200000009152020000000000008000000000000b000004340220200000365142020000036514202000000480e207000002651420200000000d1100000000000000500000424122020000000012107000000000000b00000000000060000004915202000001641220200000001141070000065412202000000000000b0000000000005000000000e10a00000000161080000000000003000000591520200000000d010a00000455142020000000000002000000000000800000038122070000005915202
  | 8, 45 => 0x480220200000065142060000000016107000000000000b000000081620500000165142070000000816202000001651420200000000d0100000000000000300000000c510a000004041220500000008162020000000012106000003641220700000264122020000016514202000000491520200000000000060000045514202000000001210700000654122020000000115105000006041620600000204162050000063416206000002651420200000644162050000016514202000000581520200000000121070000000114106
  | 8, 46 => 0xe100000000000000400000455142020000006901202000000000000a0000000016105000000000000300000000161050000004806202000006510d20200000464d5202000000000000b0000000016108000000001210000000065142020000065085202000000000e1000000063416202000000000e10a00000165142020000005915202000006111520200000460552020000045514202000000000000500000059152020000036514202000000081620700000000d010a000004145520200000000d01000000045514202
  | 8, 47 => 0x64016202000006541220200000154d0200000000000000800000008162020000004816202000000081620600000000000050000042495202000000591520200000048952020000046055202000000000000b00000000121000000000816202000004551420200000424162020000065412202000000001210000000008162020000000115108000001651420200000000121000000064016202000000000e100000000000210000000039152080000045514202000000000000b000000000000500000001141060000000000003
  | 8, 48 => 0x30000005915202000000000000b0000000000008000000001210a0000006514202000004551420200000000000030000000000003000006441620200000000d110a0000000012106000000001610700000000000030000000002100000004551420200000048d5202000000000000b000000000000b000000651420200000000000070000036514202000000000000b000000081220000000404122020000036514202000000091520200000000021070000000012100000001641220200000000d010a0000045514202
  | 8, 49 => 0xb0000000012100000000000e100000000000000200000000121070000061115202000000481620200000640162020000016514202000000000000b00000069152020000004816206000001651420200000604162020000000012106000000000e10a000000000000b000000001210700000048022020000000012107000000001210000000048162020000000016106000000000000b0000000012100000000000e10000000008122020000061115202000000000e10a000004551420200000009152020000004802202
  | 8, 50 => 0x54d020a0000064416202000000000e1000000000000002000000000000400000028122020000000016106000000000e10a000000001210a000000381220a0000016514206
  | 9, 0 => 0x55107000000000000500000000000060000000109105000000000e106000000000a106000000010510200000000c1106000000000000200000000551020000000000006000000000000500000000d110a0000000000007000000010110600000000c110000000000000020000000095102000000011410200000000d5102000000000000a0000000081102000000000000800000000851020000000109102000000001210500000000151020000000012102000000001210800000000811050000000002108000000000a102
  | 9, 1 => 0x16102000000000000500000001051020000000085102000000000000a0000000000008000000010d10600000000c11020000000016106000000008510200000000000050000000000007000000001210500000001011070000000000005000000001610800000000000080000000000006000000010d10200000000000050000000000008000000000e1020000000000005000000000210500000000121070000000000007000000010d10200000001151080000000000006000000000000a00000001011020000000000005
  | 9, 2 => 0x50000000095106000000010110600000000c11020000000012102000000010d10200000001151050000000015102000000008110200000000d510200000000551020000000114102000000010d1080000000000000000000010910500000000c110500000000000050000000000006000000000610a000000010d10500000000d510200000000000000000000000007000000000000700000000d5102000000000000a000000000000600000000121060000000000005000000000e10600000001141060000000115105
  | 9, 3 => 0x10d107000000000000a0000000000006000000008510200000000000070000000016106000000000210800000000151020000000000000000000000000a0000000000006000000000e102000000001210200000001091020000000000006000000000000a0000000012102000000000e10200000000000070000000101105000000000000a0000000000000000000001510500000000811020000000055102000000000e1020000000101107000000000e1080000000000007000000000000b00000000161020000000081102
  | 9, 4 => 0x10d102000000008510200000000121020000000000006000000001610500000001151080000000012106000000000000600000001051080000000095106000000010d10200000000151080000000015106000000000000200000000000080000000114102000000000000a00000000d510600000000000060000000101102000000000000e00000000161080000000016102000000010910200000000000050000000114102000000000000700000000c51020000000114106000000001610200000000951020000000000007
  | 9, 5 => 0x151080000000016107000000011410600000000000070000000000008000000005110a00000000000000000000109102000000000210200000000000050000000000006000000010d10600000000021020000000085102000000000000600000000161080000000109106000000010d1070000000012106000000000000a0000000000008000000000e10600000000000080000000012102000000000000700000000000060000000016102000000000000300000000000050000000101102000000001210a0000000055102
  | 9, 6 => 0x951020000000016105000000008510200000001151080000000016102000000000000a0000000015105000000000000200000000121020000000012108000000000210200000000021020000000105102000000001610200000000c110800000001151020000000000006000000001210600000000021050000000012102000000001610500000001011020000000016102000000000000a00000000c1105000000005510200000000d51080000000016108000000000e108000000000000000000000021080000000000008
  | 9, 7 => 0x10d10200000000151060000000000005000000000000b000000001510200000000811050000000000008000000000a1020000000114102000000000000300000001011020000000000008000000011510200000000161060000000000005000000000000800000001091020000000012102000000000e1020000000000005000000011510500000000161060000000000005000000010910200000000000080000000016107000000000000200000000951050000000016102000000000000b000000000a1020000000109102
  | 9, 8 => 0x10d107000000010510200000001151020000000000007000000000e10a000000005510200000000d5108000000011510200000000021070000000002102000000010110700000000161020000000000000000000000000600000000151080000000016102000000000e102000000000000900000000021020000000016107000000010d10700000000d5106000000000210200000000551020000000085102000000000e108000000001210600000000161080000000114102000000000000500000000121060000000000005
  | 9, 9 => 0x15102000000000a1020000000101102000000000000000000000021020000000109102000000001210200000000161080000000000000000000010510200000000551020000000115106000000000000700000000000030000000000009000000000000000000000161020000000000007000000000000b000000011510600000000d510700000000c11020000000115107000000011410600000001151020000000002102000000000000500000000121080000000012100000000000000800000000000060000000115102
  | 9, 10 => 0x551020000000000002000000000000a0000000012102000000010510200000000c1107000000000000800000000951050000000000000000000000e107000000000000800000001151020000000114106000000000000600000000021000000000000000000000000a10600000000d51080000000000000000000010d102000000000210600000000161020000000012102000000000000200000000021060000000095102000000008110200000000161050000000114102000000000a10200000000121050000000114108
  | 9, 11 => 0x10510200000000000000000000016107000000001610200000000151020000000000005000000000000800000000121020000000095102000000011410800000000161050000000016102000000011510700000000000070000000101102000000000a102000000001610200000000c5102000000000000b000000010510700000000d010a000000001610200000000000050000000012108000000000000800000001091020000000114102000000000000a00000000d1100000000011510200000000000050000000105102
  | 9, 12 => 0x12108000000000000600000001151020000000016102000000000e10a000000001610200000000121080000000016102000000000000300000000000000000000101106000000010910600000000121020000000000008000000011510200000000951060000000016106000000000210200000000000060000000000007000000009510200000000811060000000015107000000000000300000000951020000000012106000000010910200000001011020000000095102000000000000600000000151020000000016106
  | 9, 13 => 0xc110700000001151020000000012102000000000a102000000000000500000000121020000000095102000000000000a0000000000002000000000000a0000000012102000000001210500000000000070000000000008000000000a10200000000c11070000000011100000000000000a0000000016102000000000000500000000000000000000115102000000001610200000001141080000000012100000000009510200000001151020000000000007000000001510200000000c510a00000000000050000000016102
  | 9, 14 => 0xe106000000000000600000000000080000000114102000000000e1000000000012102000000000000500000000000020000000000000000000009510200000000d510200000000d510200000000121020000000115102000000001610200000001151020000000000005000000001510500000000061020000000012108000000000000a00000001141080000000000008000000000210200000000000080000000114102000000001210600000000121020000000101105000000000210200000000121070000000012102
  | 9, 15 => 0xa0000000012102000000001210a0000000002102000000011510200000000c510200000000d01000000000012107000000001610600000000000000000000012102000000001210200000000121020000000012102000000001610200000001141020000000000007000000000210200000000d51070000000101102000000000000600000001011050000000016102000000000000200000000000000000000000002000000000000600000001141060000000114107000000001610200000001141020000000000005
  | 9, 16 => 0x1210200000001141020000000114102000000011510600000000161020000000012102000000000e10000000000000000000000115102
  | 10, 0 => 0x2000000000000a000000000000600000000000020000000000002000000000000600000000000020000000000002000000000000200000000000020000000000006000000000000200000000000070000000000007000000000000000000000000020000000000006000000000000600000000000070000000000002000000000000200000000000020000000000007
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_103 roots_103 8 s ws hint
  | 1 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 10 s ws hint
  | 3 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 5 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 6 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 7 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 8 => checkCutEntry dom_111 roots_111 9 s ws hint
  | 9 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 10 => checkCutEntry dom_124 roots_124 8 s ws hint
  | 11 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 12 => checkCutEntry dom_109 roots_109 6 s ws hint
  | 13 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 14 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 72 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 72 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_256 : ∀ i, 256 ≤ i → i < 261 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 256 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 261 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256)))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 400 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 64 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_64 : ∀ i, 64 ≤ i → i < 80 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_80 : ∀ i, 80 ≤ i → i < 96 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_96 : ∀ i, 96 ≤ i → i < 112 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_112 : ∀ i, 112 ≤ i → i < 128 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_128 : ∀ i, 128 ≤ i → i < 137 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 128 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 137 → Z 9 i = true := (range_split (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48)) (range_split (range_split z9_64 z9_80) (range_split z9_96 (range_split z9_112 z9_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 13 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z11 : ∀ i, 0 ≤ i → i < 1 → Z 11 i = true := span_ok (by decide +kernel : span (Z 11) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 11) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z11 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 11) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 12 := by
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

theorem low_127 : Lower dom_127 roots_127 goal_127 12 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282366920937249796741765829157191680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [3, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 12 ≤ t := by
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
  show 12 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_105914__k12_aux

theorem PEqualNP.Outside.V_meta_105914__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937249796741765829157191680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937249796741765829157191680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105914__k12_aux.upper, PEqualNP.Outside.V_meta_105914__k12_aux.lower⟩
