import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_114091__k12_aux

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

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffff00ff000000ff00000000000000ffffff00ff000000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xf8f8f8f8808080808080808000000000f8f8f8f8808080808080808000000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffff0ff000000ff00000000000000fffffff0ff000000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfff8fff8808080808080808000000000fff8fff8808080808080808000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffff88ff000000ff00000000000000ffffff88ff000000ff00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffff8f8808080808080808000000000fffff8f8808080808080808000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffff8ff808080ff80808000000000fffffff8ff808080ff80808000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (40, 56), (40, 104), (48, 56), (48, 112), (72, 88), (72, 104), (80, 88), (80, 112), (96, 104), (96, 112)]
def r1sG : List Nat := [24, 24, 40, 40, 48, 48, 72, 72, 80, 80, 96, 96]
def r2sG : List Nat := [56, 88, 56, 104, 56, 112, 88, 104, 88, 112, 104, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [44084759124024, 52880986888248, 52949974804536, 79337044326504, 79268594333784, 88064822098008]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa343a5c772d323673ba6780b
  | 5, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2020000020200000202000002020000000000000001010101010101018080808000000000808080800000004040000040400000404000004040002000200020002000200020002000201010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x66848d146884
  | 5, 0, 0 => 0x6884
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xccc03fc3c3330cffc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x488015ebdb775dffea
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_120 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_120 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_120 roots_120 goal_120 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_120 goal_120 := by
    have h0 : isConstB dom_120 goal_120 = false := by decide +kernel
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

end S_120

theorem low_120 : Lower dom_120 roots_120 goal_120 6 := S_120.noCircuit

namespace S_103
def pairsG : List (Nat × Nat) := [(7, 39), (7, 71), (35, 39), (35, 99), (36, 100), (37, 39), (37, 101), (38, 39), (38, 102), (67, 71), (67, 99), (68, 100), (69, 71), (69, 101), (70, 71), (70, 102), (96, 100), (97, 99), (97, 101), (98, 99), (98, 102)]
def r1sG : List Nat := [7, 7, 35, 35, 36, 37, 37, 38, 38, 67, 67, 68, 69, 69, 70, 70, 96, 97, 97, 98, 98]
def r2sG : List Nat := [39, 71, 39, 99, 100, 39, 101, 39, 102, 71, 99, 100, 71, 101, 71, 102, 100, 99, 101, 99, 102]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [77129144805220, 106950111217508, 106812135384932, 40713157305383, 40833887986727, 75896990426183]
def xsM : List Nat := roots_103.map (· &&& dom_103)
def goalM : Nat := goal_103 &&& dom_103
def NN : Nat → Nat
  | 4 => 3
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xaf595b6e079136ef02dfee5e
  | 5, 0 => 0xb8ed292957a150e646a842c90ff743c302dfee5e
  | 6, 0 => 0x57a150e6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ffcc000000cc000000cc000000cc770000007700000077000000770000000000000000ff000000ffff00000000000000ff00000000f0000000f0000000f0000000f088000000880000008800000088ff000000ff0000000000000000
  | 0, 1 => 0x33000000330000003300000033aa000000aa000000aa000000aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x325044321432104
  | 5, 0, 0 => 0x328905326805268705326105032104
  | 6, 0, 0 => 0x326805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 104 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7f01e31e3fff3e0001fff80fe03e7cc00c1fffe00
  | 0, 1 => 0xe70e06366f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x29016b5ebeb52a0000a5fd6fed7efdd4ad5ffff5a
  | 0, 1 => 0xa50a0e76ef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 21 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 21 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_103 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_103 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
  scr dom_103 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_103 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_103 roots_103 goal_103 7 := by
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

theorem low_103 : Lower dom_103 roots_103 goal_103 7 := S_103.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (28, 60), (28, 92), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (48, 56), (48, 112), (52, 60), (52, 116), (68, 100), (72, 88), (72, 104), (76, 92), (76, 108), (80, 88), (80, 112), (84, 92), (84, 116), (96, 100), (96, 104), (96, 112)]
def r1sG : List Nat := [24, 24, 28, 28, 36, 40, 40, 44, 44, 48, 48, 52, 52, 68, 72, 72, 76, 76, 80, 80, 84, 84, 96, 96, 96]
def r2sG : List Nat := [56, 88, 60, 92, 100, 56, 104, 60, 108, 56, 112, 60, 116, 100, 88, 104, 92, 108, 88, 112, 92, 116, 100, 104, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [83752337815656, 105777199331440, 105880949643368, 57296280377400, 83683887560792, 57365201184824, 48500052351032, 105742973810792, 92480114800728, 105915175164016, 83684760773720, 48500388684856, 57296481182776]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 22
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x902794f6
  | 4, 0 => 0x7951ead356b9c17e4b7fa3a34066bb42
  | 5, 0 => 0xf1ef41e7e89fc4f2c7a2b706a7c4694c8d1600a97050f30a6d96ae20506d08fd46f1e05138c30cc335a223fb34a9f98032267d8d2a938ab529b4037a237af2fa1279bb2c10e5fbaf10d8fe700ba9ce2c092d025701896a91
  | 6, 0 => 0xd1ca1acf9fa424458a5c0a7c883076ed6946ba645075020d4ba4db764b9781ec4a587014320eceb031c9f37f
  | 7, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888000000000000000444400004444000044440000444400022002200220022002200220000000001010101010101010101010101010101088888888000000000000000000000004444444400000000444444440000000220000002200000022000000220000011111110111111100000000000000000
  | 0, 1 => 0x8888808088888080888880808888808004400440044004400440044004400460202020222222222020202022222222000000011111111000000001111111188008800880088008800880088008804444444400000000440044000000000220022002200220000000000000000011111110111111101111111011111110
  | 0, 2 => 0x8800880000000000880088000000000444400004400000044440000440000022220000000000002222000000000001111101000000000111110100000000088808880888088808080808080808084040404040404040444444444444444400000000000000022222222222222220001111000011110000111100001111
  | 0, 3 => 0x8888888888888888880088008800880444444004444440044444400444444022202020222020202220202022202021111111111111111111111110000000088808880888088808880888088808884444000044440000444400000000000000200020002000200020002000200031111111110011001111111111001100
  | 0, 4 => 0x11110000111100000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x862c0418a109408804741851034
  | 5, 0, 0 => 0x218b6475018197107500258b10750023cb40750952c110760022062c750025062c7501108f18b500218b4c750023cb04750120862c7501118b10c501108b11050023c638750062ca10750062cd3075
  | 5, 0, 1 => 0x210e4075002781107500219d2c7501c18b10350866cb1c3600268b1075
  | 6, 0, 0 => 0x9e18b10760862c440760862c110760110862c45002184387500219b2c7544218b107670218b10760862c41c360862c41e060867cb1076
  | 7, 0, 0 => 0x218b1075
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000f0783c0783c033399ce000007007fc000001e3fe000
  | 0, 1 => 0x1f9fcfff0f8407ff33e3fe00f01e0f7f0007800780003fffff
  | 0, 2 => 0xf0000783c003c00001f9019fcce0ccfffc003fffc3e1f0
  | 0, 3 => 0xfff0f78ff7fbc66733ffffff019fcff8f07803980c01c3dfff
  | 0, 4 => 0x3c0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffaad4f57abd2f97de73399cf55aa87aaffd42a955ffff55a
  | 0, 1 => 0xbfbfdfda0d040eef33c15400a4be5f7faaffd52f8295ffffff
  | 0, 2 => 0x4145f2cf57abe503d4b6a3fb57bfcef1cceef400154ac2a150
  | 0, 3 => 0xffffffeff7fbceef77fffffff7bfdffcf57abe100801ffffff
  | 0, 4 => 0x13d540a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 33 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 33 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 33 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 33 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 11
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe938422cdd427f3fd63244d55499f7bc3d5569fe2f18eab12d0f8699102f2e280e25ca100db771780c27e135
  | 6, 0 => 0xb49fe53cb2968124a51672b57c1450977a0aec7f5ad908d917e96d680db77178
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6100a100e10021000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x200d2240
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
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

namespace S_111
def pairsG : List (Nat × Nat) := [(7, 39), (7, 71), (15, 47), (15, 79), (35, 39), (35, 99), (36, 100), (37, 39), (37, 101), (38, 39), (38, 102), (40, 104), (41, 105), (42, 106), (43, 47), (43, 107), (44, 108), (45, 47), (45, 109), (46, 47), (46, 110), (67, 71), (67, 99), (68, 100), (69, 71), (69, 101), (70, 71), (70, 102), (72, 104), (73, 105), (74, 106), (75, 79), (75, 107), (76, 108), (77, 79), (77, 109), (78, 79), (78, 110), (96, 100), (96, 104), (97, 99), (97, 101), (97, 105), (98, 99), (98, 102), (98, 106)]
def r1sG : List Nat := [7, 7, 15, 15, 35, 35, 36, 37, 37, 38, 38, 40, 41, 42, 43, 43, 44, 45, 45, 46, 46, 67, 67, 68, 69, 69, 70, 70, 72, 73, 74, 75, 75, 76, 77, 77, 78, 78, 96, 96, 97, 97, 97, 98, 98, 98]
def r2sG : List Nat := [39, 71, 47, 79, 39, 99, 100, 39, 101, 39, 102, 104, 105, 106, 47, 107, 108, 47, 109, 47, 110, 71, 99, 100, 71, 101, 71, 102, 104, 105, 106, 79, 107, 108, 79, 109, 79, 110, 100, 104, 99, 101, 105, 99, 102, 106]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [85959731783524, 106976046966883, 106846625425508, 47344689301287, 82528520595527, 50763869152295, 85827105809479, 49543744283687, 106838069045347, 49544081664039, 49664340747303, 84728453752903, 47345058735143, 76025472954212, 106984603347044, 82529430824007]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 45
  | 6 => 59
  | 7 => 19
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7096a81c
  | 4, 0 => 0xcccaefcac41a27bd7fa60a5b3fe835c53706ba69121dee65
  | 5, 0 => 0xf2f29857c0fae3fcbb64d2a2b50daa2ab186c4e1b13f75ebabff95fca5d2e5b4a4b4f66ea3176327a0386db59d2702889c5c2e2c9b3e3ee69b3ae94690c54338635f95025caadda95be0094d5ac21a07549569bf4dcda8144c17e74741d5bd5f330ba4072e0fb17928a97ebc282af0252498f9f1245a2bdb243a862e1da3950f174adda416600825130bbd7210b519d60f2642410e03ae510dc95bf80d175eb10afe98ca0695ed1d04fec5340244fcd100875808
  | 6, 0 => 0xf4d13fede9f5e2f8e54a9b76dffc7207dbe4e345c7019b86c19182eabcfb1599bc2fa6febb64d2a2bb1251f7ba46e35caf93149dac681f379a7099868e5fe9698b5a1d87887b281584ba8abf7df3ccff7c9ac11571347ed7710551c670f8ffce625ddfb961d43d8b60d78ff85de5908f507dbd1f4cb3f75349331d9144fa0ee9421a6af43bb6c6f538231dfe3618f4a832d6a72c307cdaef2a502aa729323b6128154f95275ed4d9220c3abb2086a038191a89bb1762f5481597cbd611d6fcd10f7534950c4fcdec0b845f510886082006e92cdc05052e5e047d594403679b1703406bcf020da7c90071c7a9
  | 7, 0 => 0xebaa5577c224757bb0028674a54a46d996692c988d034d13796ac1ab6bd49741552177dd4d5615d9459ad3662e54f18321e1bada21164c3f204bc7c71e17f50e1c7fdeee1a971b4c0bb7c113
  | 8, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff80000fff80000000000000000ff000000ff000000ff000000ff00ffff000000000000f0f0000000008888000088880000888800008888f0f00000f0f00000000000000000fff8000000000000fff8000000008080000080800000808000008080ffff0000ffff0000000000000000
  | 0, 1 => 0x88880000888800008888000000008888000000000000888800000000ffff000088880000000000000000fff80000fff80000fff80000fff8f0f00000f0f00000f0f000000000ffff000000000000000000000000ffff000000000000ffff00000000f0f00000f0f00000f0f00000f0f0
  | 0, 2 => 0xffa00000ffa00000ffa00000ffa0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa00000000f0f00000f0f000008080000080808888000088880000000000000000fff00000fff00000fff00000fff0c0c00000c0c00000c0c00000c0c0fff00000fff00000ff000000ff00
  | 0, 3 => 0xf0f00000f0f00000c0c00000c0c0f8f80000f8f80000f8f80000f8f88888000088880000808000008080f0f0000000000000f0f000000000aaaa0000aaaa0000aaaa0000aaaaffff0000f0f00000000000000000ffff000000000000cccc00000000fff0000000000000fff000000000
  | 0, 4 => 0xf0f00000f0f00000f0f00000f0fff000000ffff0000ff000000ffff000f0000000f0000000f0000000fff800000ff800000ff800000ff8000000000ffff000000000000ffffff88000000000000ff88000000000000000000000000ffff0000ffffff880000ff880000ff880000ff88
  | 0, 5 => 0xcccc0000cccc0000c0c00000c0c00077000000770000007700000077cccc0000cccc0000000000000000ffff0000f0f00000ffff0000f0f0ffff0000ffff0000ffff00000000ff880000ff880000ff000000ff00ffff0000ffff00008888000088887777000077770000777700007777
  | 0, 6 => 0xffff0000aaaa0000ffff0000aaaabbbb0000bbbb0000bbbb0000bbbb3333000033330000333300003333fcfc0000fcfc0000fcfc0000fcfcff000000ff000000ffff0000ffffa8a80000a8a80000a8a80000a8a8aaaa000088880000aaaa000088882222000022220000222200002222
  | 0, 7 => 0x5555000055550000555500005555eeee0000eeee0000eeee0000eeeeffc00000ffc00000ffc00000ffc0ffff0000ffff0000cccc0000cccccccc000000000000cccc00000000ffff000000000000aaaa00000000a0a00000a0a00000a0a00000a0a0f0f00000c0c00000f0f00000c0c0
  | 0, 8 => 0xffff0000cccc0000ffff0000ccccdddd0000dddd0000dddd0000ddddcccc0000cccc0000cccc00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80803
  | 4, 0, 0 => 0xc2078a40c2070d4123008040c2c20a4122020740c142034
  | 5, 0, 0 => 0x2431f080140090c7808050024308086940090c20e8050018e1636694006106420050024c08080140092e20200500184162a2940090c10a0051218401004d8009182020050024308083544860804003600249110801400920202005
  | 5, 0, 1 => 0x250044e014009542020050024308524d40094c2020051248404002980092421400500249044e0140090ca1380500984044601400910112805002490402014009482020050084308088d400944202005002430b0801402112804045
  | 5, 0, 2 => 0x910117005001841936b540090c21400500243081e01402c0c70200500250080201401210111805001842846014006089d180500ac308082940061658d8a512804040029800940214005
  | 6, 0, 0 => 0x243086cd403005824308080180090cd089b00c019891058d80600b031c2c6c03001218416640180121058da300c0000610111805001841b088c03001218416620180062c6d3a300c004861011180600ac3082c6c5300121841b60018000128040400a0048610bcd806
  | 6, 0, 1 => 0x2430808009b0012484167e0180090c2023f00c004862cfd380600243087c10030012f4416360180090c21e1b5ac019a11220b1b60024308761003000c20b1b740180092420b0400c00486105940060024316089c03001248b1b720180090ce0b1b00c01b890c202006
  | 6, 0, 2 => 0x486089c02801218f08080180091058da500c003082cfd180600843082c6d1b005624308080180090c2cb1b00c004861010003600243082c6cd3001218441360180090c2201b00c004981058d80600250082c1003001280416360180090c21c8400c004901058d806
  | 6, 0, 3 => 0x12184044e0180090c2148400c004866820200600243087ed403001218404020180090c2022800c0000924202005124841636005380121840400298000121842800a004922c6d3806
  | 7, 0, 0 => 0x121843e2c6c03890c20b3b3601c4861058d8400eb04861058d8070018416368c03090c20b1b4e01c4861070b1b00e243341058d80742243082c6c0380124841636018000121840400a243082c6da8070024308361003090c20b1b0029c0090c58da700d084861058d807
  | 7, 0, 1 => 0x2b12184163601c4861058db900e004861059f806
  | 8, 0, 0 => 0x4861058d806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff80000003ff01ff80cff00007c1f000018060c03f00f83e000000000001ffff000000000003ffffffe00000
  | 0, 1 => 0x6018300c00000000c030ff060180000003fffffffff00f83e7c1f03fc000000000ff00007fffc003e0f9f07cf
  | 0, 2 => 0xffcc7fe63f831cc78e63f1c368d9b46c003e0f80000f00060180000003fff9fffcf00c03060183c03fff9ff80c
  | 0, 3 => 0xf83e60183c03f8fffc7ff00060180003c000001f07c01c368d9b46ffffe0f800000ff00006398c0000001fffc0
  | 0, 4 => 0xff07c183e0c003ffffff80fff00018000c003ff01ff80f00ffff80003c000001ff8300000007ffffc03ff07ff83f
  | 0, 5 => 0xe0c731e0183ffc00f8007c0e0c731800003ffe0f9fffffffffffffffc003ff07ff80cffffff8300ffffe7f9f3fc0
  | 0, 6 => 0xff368dfffffc7cfb3e7d9ff1f38ce1c670383fcfffe7ff00ffc07ffffc00d8366c1bf1c06019b46fc70c23061180
  | 0, 7 => 0xe3c97264b903f3def7ef7bf00fff07ff83fffffff8e63fe000006398c3fc00006d1b000300c18063c0300c1f07cf
  | 0, 8 => 0x3ff1cc7fffffe3cf73e7b9ff831cc78e630
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffd6f5aa4bff01ff80cffadeb7fffd4915856ac2bf49fa3ed4152bfeb7adffff5005214a90a7fffffff5bd6a
  | 0, 1 => 0x245615ab0afc901004ac2b5ffffffd6f5abfffffffffff49fa3efd1f7ffeb7ad5bd60ffadeb7fffd527e8fbf47df
  | 0, 2 => 0x9affdcffee7f935cd7ae6bf3c769dbb4efd27e8fbf47df2456158200ab6ffffbfffdf40d234e91a7f6ffffbffd4e
  | 0, 3 => 0x49fa3efd1f7db7f8fffc7ff245615ab0afd26a0a9f47d53c769dbb4effffffff5bd6affadeb7fffd76eb7a9fffd5
  | 0, 4 => 0xb605c102e0824bff53ff80e2400010000824bff53ffa9f00521480002adab705ffab5000000290a56dbff57ffabf
  | 0, 5 => 0xe4d735eb9afd2400a800540e4d735c290abffffffffffffffffffffffedbff57ff82effffffffffff6ea7a953d40
  | 0, 6 => 0xfffffffffffcfdfb7efdbff1b28ca146503b7fcfffe7ff92ffc07fea74b1d876ec3bf3c769dbb4efc60822041100
  | 0, 7 => 0xc3896244b103f3def7ef7bfd2fff4fffa7ffffffffffffe485216b9ad7feb7adffff508721cb90e7d27e8fbf47df
  | 0, 8 => 0x3fffffffffffe7df77efbbff935cd7ae6bf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 67 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 67 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 67 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 67 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 18
  | 6 => 27
  | 7 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd9b898ffb6b082b29b6403ec8f1602aa7cbbec746690f603657306bd615e4768604058224cc600fd448e7309408801e221164c3f13b171750c7133f3020da7c901edd7bd01157d89
  | 6, 0 => 0xef663a9acc426fa0c5c33eadafa5c4baad1638eda0d839d28166842f66f2807265ec9cf35b2ea9d559a0b97455fbfb3a551bab0949eb4b1d3b2dc7a53a08d0ef23d5814b220320e11f04c9b01ea2d2b01b83efee192494951700baa2150777081343da0011ce0c070f1fd1a9
  | 7, 0 => 0x8425b93b8166842f7ef30aa07974cc8539b575da36d61ca92c92a79027bad6fd275ff8f50ff5fcaa
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x42000004840000020800000a100000000000003840080681002344020068880400121008008005100134042002001c40000100402a22010005840200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x530980505765343210
  | 6, 0 => 0xb2c2bbbddf2fbedc2222c2a2ba2
  | 7, 0 => 0xbbbbbbbbbb
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_103 roots_103 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 45 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 45 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 59 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 59 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 19 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 19 → Z 7 i = true := (range_split z7_0 z7_16)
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

namespace S_123
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (67, 99), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (80, 88), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (96, 104), (96, 112), (97, 99), (97, 105), (97, 113), (98, 99), (98, 106), (98, 114)]
def r1sG : List Nat := [24, 24, 25, 25, 26, 26, 27, 27, 35, 40, 40, 41, 41, 42, 42, 43, 43, 48, 48, 49, 49, 50, 50, 51, 51, 67, 72, 72, 73, 73, 74, 74, 75, 75, 80, 80, 81, 81, 82, 82, 83, 83, 96, 96, 97, 97, 97, 98, 98, 98]
def r2sG : List Nat := [56, 88, 57, 89, 58, 90, 59, 91, 99, 56, 104, 57, 105, 58, 106, 59, 107, 56, 112, 57, 113, 58, 114, 59, 115, 99, 88, 104, 89, 105, 90, 106, 91, 107, 88, 112, 89, 113, 90, 114, 91, 115, 104, 112, 99, 105, 113, 99, 106, 114]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [47396229240888, 56261411366968, 91376292214872, 107010374981744, 82648514443368, 106838173628520, 106872399149168, 82580064450648, 56261428144184, 106976149461096, 56192457005112, 45188615723576, 91377063127128, 82580970106968, 47396598018104]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 26
  | 6 => 33
  | 7 => 12
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5678ebc8
  | 4, 0 => 0x7d1f3d273e81b36806f92e0206940f90
  | 5, 0 => 0xf12371ebebcf8237db5f831ed26e841bc3218fd5acddfaba941fea7d817becf9679c3c7c5bf089b74ed8eefc4210e2ee3813178b355728e0340c2d832b19ffea2553118f208a66821425c5500ffbbb720f25e4360c65431b099181c705c29eb702f21fa2018d5258
  | 6, 0 => 0xd75874beccdeb539b71ac66cae29c769a193515c9edcd3237ae0c8df77a67ebb6b7494c66629a67260dfbb455618ea9d55b280303e62da803b465c8e37abcd05361dd12f3341d9a731d1d4e531b494ef2bb164d92712f18a26ca6ecb1ff75add1dd91d0015dd0da2140d0c2b0fc770d10ec029060e74a1110bdf423f06f8bd64014a68be
  | 7, 0 => 0xb313b80c8519e59a7d4e94aa569c0c2d41e4e9c037f61ac431d42deb1a1e1dce17019fdc11d9147d0d8d18330d6fd83d
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000000000000000000f0f00000f0f00000f0f00000f0f0000f0f0f0f000000000f000f00000000008080808080808080808080808080808f000f000f000f000000000000000000f0f0f0f000000000f0f0f0f00000000f0000000f0000000f0000000f000000f0f0f080f0f0f080000000000000000
  | 0, 1 => 0xf0f0f0f000000000f0f0f0ff0f0f0f0f0f0f0f0f0f00000f0f0000f0f00000f0f00000000000000000000f0f0f080f0f0f080f0f0f080f0f0f08f0f0f08000000000f0f0f0800000000f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0000000000000000f000f000f000f000f000f0000000000
  | 0, 2 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f000f000000000000000000f000f000f0000000f000f000f000000f0f08080f0f08080808080808080808f0f0f0c000000000f0f0f0c00000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0c0a080f0c0a080f0c0a080f0c0a0880808080f0f0f0f080808080f0f0f0f
  | 0, 3 => 0xf0808080f0808080f0808080f08080800f000f000f000f000f000f000f000ff0f08080f0f080800000000000000000000000000000000f0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0ff0f08080f0f08080f0f08080f0f0808f0f00000f0f00000f0f000000000000f0f0f0f000000000f0f000000000000
  | 0, 4 => 0x50005000500050005000500050005a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0ff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f000f0f0f000f0f0f000f0f0f00f080f080f080f080f080f080f080f080070007000700070007000700070007
  | 0, 5 => 0xf0f0f0f0f0f0f0f0f000f000f000f00f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0af0a0a0a0f0a0a0a0f0a0a0a0f0a0a0af0f0f0f0f0f00000f0f0f0f0f0f0000f0f0000000000000f0f000000000000f0a0f0a0f0a0f0a0000000000000000c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0ff0f0f0f0f0f00000000000000000000
  | 0, 6 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cf0f0a0a0a0a0a0a0f0f0a0a0a0a0a0af0f00000f0000000f0f00000f000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x8c04942c6289418810741851034
  | 5, 0, 0 => 0x218a25d501c09a18a500268a6c9500268a04950860442436019297487501829748d500218a1165002195109500218a409500218a509501318a489500219128950062903c95002188109500238a10d5
  | 5, 0, 1 => 0x1c18a10f5002306289502318a107500211e6c950028811095002686789508684a247600218a809500219f289500611e3c95
  | 6, 0, 0 => 0x2c0a5d225800a218a10960021af28425800ae18a5c9600264a5d22580086b4a5c9602caca5d2258008629726a601c0a518a498018aa523c960860574890dc00862974a8600218a5e725800a52926c9602608629725800a59062896
  | 6, 0, 1 => 0x1c18a5d23d808c629748760025d279b258008628424760028815d225800062843c9500008684a25400b22926c9600008611e25400a41b2289600218a04425800b118a5c9600218a11e258008628424360065d278f25800862843c96
  | 6, 0, 2 => 0x8c218a1096
  | 7, 0, 0 => 0x8c218a5d225c000218a10950862974891dc018a5d23c9600219749e2580086cca5c960862815d225c218a5d278970862974890dc218a5d23c970a218a5d225c21af2974897
  | 8, 0, 0 => 0x862974896
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0000000000003fc01fe00ffff0000007f8000303038181c00000ff0000003fc0001ffff0000000000003fc03fffe000000
  | 0, 1 => 0xffff80003fffffffffe00ff00ff00000000003ffffffffff0000007fffc000003fc01feffffffff80000000003fc01fe00
  | 0, 2 => 0xe0f0f0f8787c3fc03fc000000000000007fbfc03ff038181c0e000007fffc007333339999cc00f0ccf8667fc03ffff8181ff
  | 0, 3 => 0xc0c0e0607fffffc03fe010000ffc08000000000001ffffffff00ff807fc0003ff03ff81ff00ff007f80003fc0001fe0000
  | 0, 4 => 0xe333001980000733333ffffffe0fff0fff87fc73ff33ff99ffffffffffffc0003fffdfffeff00c0ffe07fffffcfc007e0000
  | 0, 5 => 0xffffff807fbfc73ffffffffff1ccccce6667fffffc01ffffff0000007f800007333fe000000e0fffff8787fffffc00000000
  | 0, 6 => 0x1cccffe67ffff83c3ffe1ffff1cccccffe6730000001fe00ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffaaaad5554024bfd55feaaffffaaaaffffd549303038181c04955ff00552abfeaaabffff550055552aaabffffffff5555aa
  | 0, 1 => 0x555500002abffffffffffff92ff5555002abffffffffffffffaaaaffffd552557fcabfeffffffffd5556a92557fcabfeff
  | 0, 2 => 0xe4f0f0f8787c3ffffff5555aa4955ff2affbfedbff57d581eaffaaaaffffd54f333339999ccacf5ddfaeeffc9357578181ea
  | 0, 3 => 0x24d5d5eaeaffedaa803540100b6ffd5d5406a8000000aaaa556d00aa8055402dbff57ffabff92ff557faabfffeaaabffff55
  | 0, 4 => 0x8222001100000f33333bbbbddf6fff5fffaffefbff77ffbbfffffffffffffff6ffffdfffeff6dd5ffeaffffe48a800540000
  | 0, 5 => 0xfffffffffffffffffffffffff3cddddeeeefffffffffffffff92aa007faa955f777ff1155aae4f5f5f8787ebffffff5555aa
  | 0, 6 => 0x7dddffeefffffb7d7ffebffffbeeeccffeef764bfd55feaaff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 5 => 21
  | 6 => 25
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe72546d1a0399b218519e59a820acb2177a67ebb604ed3645de0bd36548cf9c24e030321440537be33f4bd7831543df428e92e8d206ef7121dbff83e1aabac6e0d1fc6b204bfb81e0321fb4f028690e800246a49
  | 6, 0 => 0xd7c05a15b1f9aa30a49ebce07776f83e76c2c74b6ec5910360d528e85886b916549050574c0ce7963cb1e3223623bdfa2c25f2971f14a9711dcb41851c0767f31bab1f501a613ac91812509a15e7169a106988a806381e0505aa185c04b8983a012ff42d
  | 7, 0 => 0x8dcd670d60d528e860128e28530637b94b992bdd2748436a23b408a92020335505e26ce301e4172800801e3f
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa10000006100e1002100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x34e36d94d36d9288
  | 6, 0 => 0x36d96c36ca6db8e3618
  | 7, 0 => 0xdb6db6db
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 26 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 26 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z7 : ∀ i, 0 ≤ i → i < 12 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 9 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 9 := S_123.noCircuit

def isoMv_119 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_119 : Lower dom_119 roots_119 goal_119 9 :=
  lower_iso isoMv_119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111

namespace S_127
def pairsG : List (Nat × Nat) := [(7, 39), (7, 71), (15, 47), (15, 79), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (35, 39), (35, 99), (36, 100), (37, 39), (37, 101), (38, 39), (38, 102), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (46, 47), (46, 62), (46, 110), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (54, 55), (54, 62), (54, 118), (67, 71), (67, 99), (68, 100), (69, 71), (69, 101), (70, 71), (70, 102), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (78, 79), (78, 94), (78, 110), (80, 88), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (86, 87), (86, 94), (86, 118), (96, 100), (96, 104), (96, 112), (97, 99), (97, 101), (97, 105), (97, 113), (98, 99), (98, 102), (98, 106), (98, 114)]
def r1sG : List Nat := [7, 7, 15, 15, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 35, 35, 36, 37, 37, 38, 38, 40, 40, 41, 41, 42, 42, 43, 43, 43, 44, 44, 45, 45, 45, 46, 46, 46, 48, 48, 49, 49, 50, 50, 51, 51, 51, 52, 52, 53, 53, 53, 54, 54, 54, 67, 67, 68, 69, 69, 70, 70, 72, 72, 73, 73, 74, 74, 75, 75, 75, 76, 76, 77, 77, 77, 78, 78, 78, 80, 80, 81, 81, 82, 82, 83, 83, 83, 84, 84, 85, 85, 85, 86, 86, 86, 96, 96, 96, 97, 97, 97, 97, 98, 98, 98, 98]
def r2sG : List Nat := [39, 71, 47, 79, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 39, 99, 100, 39, 101, 39, 102, 56, 104, 57, 105, 58, 106, 47, 59, 107, 60, 108, 47, 61, 109, 47, 62, 110, 56, 112, 57, 113, 58, 114, 55, 59, 115, 60, 116, 55, 61, 117, 55, 62, 118, 71, 99, 100, 71, 101, 71, 102, 88, 104, 89, 105, 90, 106, 79, 91, 107, 92, 108, 79, 93, 109, 79, 94, 110, 88, 112, 89, 113, 90, 114, 87, 91, 115, 92, 116, 87, 93, 117, 87, 94, 118, 100, 104, 112, 99, 101, 105, 113, 99, 102, 106, 114]
def mpG : Nat := 0x7ffffffffffffffffffffffffffff
def pool6G : List Nat := [58469024557112, 47413408778023, 107937597449315, 91393472084056, 84796296881223, 50763869152295, 49612465920056, 107950432020582, 106976181186659, 106881022703728, 106846797183080, 49664340747303, 58408692897848, 82597244319832, 106872563000419, 59572831217976, 106838069045347, 47413778208824, 82598150289496, 106872399476848, 84797169296455, 47413778736184, 56209636022328, 56261411366968, 91393504852056, 56209670428728, 56209871755320, 106976046966883, 106838203265123, 108075709591651, 56261411366951, 56209870907448, 91394243835992, 82598149976152, 47413777887288, 106838174480488, 82598150825048, 47413778736167, 56261411365944, 58460434097191, 49612799304743]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 28
  | 6 => 503
  | 7 => 1214
  | 8 => 895
  | 9 => 205
  | 10 => 17
  | 11 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xeeca0173d78a1ce5c6d94713ba84571fb8fd7e25b3eb09549e9f65339802ea818b7c842387fd28ec7ffb332b7210251e6db0320868c7ca935f82ef875f1130e35d8c53c53e3fb6932b2107111d35f904189d2e531200b3a1114b6e110fc495170bb8886005fd6a0b0415a59401faf20c
  | 6, 0 => 0xac38b110aa95af60a71e4af0a252dcc09fd230e09e3bff609cf46bf09b61ddb0989e199096dd458096a57df092ce3b109139d1708a0bb4d082a7a4707f4a40a07a139950798b60907988283077d3c76076f466f0732edcf07235a9306df9bbc06938f3206794e58065ea737062fe31d06222a9305edbf6705cc012905af25660576bb8f0537cffc051e3738048fdefd04321476041c237a03f5ae4503f4838e03be3951038cf5f203527dfa0333bd6102dfea4202cabb5b02b2f43a025698370240cee90234cad6020fe77101e61b4001b4281a0173144a0169f4eb016068a9012936db01184fbd00eb84f200da5de100d4c1960061ba22005039a1002597a4
  | 6, 1 => 0x1860256518526194184d5fc417fa65f017f07a071738af64172bd9bc1705dd351681c59215f5629015aa69d215337da9152f52671522317e14fb13d214e79e2e14a761191469f3fe145cd77b13f8605f13ee4bc113ecda291384b0a7136d3015136912c313586ca112ffa523128c979912771044120eb1d4117a1b0a1170bb6710b51d0e1079adbb1076d741106ef3fb106ed893106ad8351041ec2f10181612100bf0990fef61270fbf51770f7d8be30f558fd40efb8ebf0ee0fff90edb0b8d0e8f569d0e4e183a0e03120e0d7b5f290d64e68a0d5f12940d55124c0d3579120c7fdb780c4138670c312d3f0bee2ef60bddc2790b97a47a0b679f810b50123a
  | 6, 2 => 0x29950e662903933e28ec6bb22885d1cf28426dd2281babd6277554c7271df0bb26fc4e2a26eed178267c59bd25ccdaf525b02b67257ba46f2572cc1f2565b93a252aa24f243ca39923e923f323cf8b2f23a2fc3c23314d5d223cc8ca21a95bc321254e002122a2a620ccb284209643dc209375992047adc4203bf4551f336f721f2ff2f91ec5935a1e9518321e6656671e619b371e4232ce1e2cfa3c1e2a4f1c1df227011ce659021cbc991e1c7600051be1ebff1bc078321bbf7ef51b7139341b1a4eae1b1287f71b10c3cf1b0f34d61a8954db1a7cda7d1a588f4e1a47b9f51a292e191a25125319bbdf7019aa9f5a1938170b1929c50919138af618acfe70
  | 6, 3 => 0x3e17910e3de146f03d3634b13d145cd63c84cbe33c3d4c0e3c0a66b53c0118f63bac23893b44b4ac3ad55c6d3ab673143a9d4b543a228d2b399b056739680134390d3ca738018ac137e96b0237b56ba23645432e360cabe435df19ba35dd2db335a8866c3516546a34ceb6943427365133e0d7e733880e683330a92032dc32e03238513a32180e3f32132bd231c1a426315f1aea30b3c2f530aeb3ce305902d42fd86a1e2fd8352a2fa23bc72e674d832e06e3cb2dfeaa282d6d52062d0d2d992cf9bbd02c8c5aec2c6706a42c4ca6192c1569602bf69d472b59d85a2b0b35fd2afeda4a2ae6599d2ad91e4b2aacf2b92a8f16702a33424f2a0dace229a73fab
  | 6, 4 => 0x548687f9542bdbbe53f38a1152e60b2352d88a4851615dcd512b278050db3a0e50ccd3a350bcc9b5509b69cc502c098c501ee5624fb51a6d4f834d484f7f69354e89be154e87d4134e333b3d4d7b06bc4d6b74c44cc354a14c28ac494c1fb3494b846afa4b74d9024ab28c384aa1d34f4a92feee4a8eacce4a6bfd2e4a131b1f48f4e10248e5243448bd9a9c48923c0248366c014827d701479455104719f71446b5ca95468d1a0646744ee8465223ea46477ecf44c9795a44282eb3440ad8f543d2af634346a576432ca3f7432a05df431caf6b42ef5abf42d2c8b34254402742484e6141d73b6440431bf43ff4b56a3f59727c3ef2e3cc3ed07ed73eb784cc
  | 6, 5 => 0x7b03ba8b79a9dee5796a6ec3796509607914fe1e75f5402175e5ae297528b22974cae4777470189873999d0972d7f7e6728e606771ed083471189e5f71007caa6f6d93d46f4d73706f2cde236f12cf476e81f1a76e45a9ed6d00d6c26bc004276a1cab48695b03af693e273669185eb268ffa5216816c35465af8a5764b7479d6443893663af003e62935808615ec8b4612705c46105941e6081a23f603b02ed5e7ed1875e4800725e3c44265d8c53c55d89aed45ce2527b5c5cacc75c3190835b98b7455a95d54959b568b2594311d45939a35359038b755834d3eb5813373c57c4754b57926c7d570a6ece56a4c386568a051c56568821564645dc5493695a
  | 6, 6 => 0xa6964dbda6798006a5583eb0a42f311ca3a508cba3763bdda155c3c09ffcee3d9f0bc32e9d73951e9ab8ef999aa7ad5b9a913eb99a2691af97b5d9c097a054be9792060c96ca3d9d9673c925957cb797955ad6dc95582b829470cdec94280b8c93b9a89093aaaaf193707a489234f11290ed733d8fed37d98ee5674e8ebbb0d08e5a9b2f8e422d4e8dbb41618d8279c78ca630ac8c8f97bc8c87ea7089fc5888897824a98822630587b65efa86de397985fb01b685332eee84d2bc2384a061118449863483b3e6fb834dfbfc829421fc828399b8822545db81aee6da80e6b97e8070209c7facff187f1df7887f1bd0f07e620b477c7742597ba76a917b8df67a
  | 6, 7 => 0xfcb6305afa3d52cff08ea186f04d80e8ed30306deced60c6eb3994abe63422cbe582c7c2e41e8176e0bcfe14e047bf53dfb0883fdf4548b4dd776616dcb286b0dbcc0107db6b28c7d84cff45d78a1ce5d6ec463ad67b08f4d53b1cfad52f8655d3a80006d10187fcd0528229d01d1184cfd7e1cecf1e9c6ccea5de9ecd6f2c2fccda62c4c99f0ed8c917b25fc6b09dbac529c4c0c046da28c0174fefbf390705be98e0b3bde05ca8ba890ee6b97ad53db92f4032b8fb2b29b8892c58b5d6ea2cb25ba99db24d7109b17a5f19aced6356aaaa30ecaa12b68fa99fa13a
  | 7, 0 => 0x4a2d42a0495ab130488b20204844949047c4d100476659a043c8ea7043ac95a041df15a04081ba303f4838e03f456f903de981903de3aca03d089e503c93c0b03b8249003a04ea2038d9264037239550367dbc90335f4ba03301fd10317fa1d031319720303034902f2f4cc02ebecdf02d4c24902d0236b02c9ad6302bf9df502a58b5b029fae6d028ada970289a6ce0276fbe3024113da023a48e7023603d9022e1775022a84bd0229158b020ca4c501e3532a01b4cff2017cc7dc0157f35d0151876a0138049c0115a87b00f8fbde00da374b00b0d3b100af931900a900350083ffca0075da5300727c12006d8acd0037c587002cb35100158ff30004d019
  | 7, 1 => 0x7e2f13107cd317507cc006a07b74fd507b67b8107b3f6a50798828307706c58076bb0b30753351007461b620743b67b07235a93071d4d95071c5b0f071c492a070fd33c07058e3306ff68f506ef3fe006dc031a06dad32a06da0e3206d20bfd06c68d7606c5bff306c423f206a2042706947177068bb112068a5c4e067617ac0674ff4f0669940306619ebd065f41af063bb2e9061e911106036ab4060339f506027b2305f8fdd705f3e48605e8230005e0daf805a2b927058b29f005833fd2056ef9750532051d0528d7610518a8b1050eea100507ad0b05072d4604fb632a04e01c7b04db232404cd5fe004c85c2904c4355504b3545004a97c8804a4cfda
  | 7, 2 => 0xca5aaa30c9fd0060c96f8c00c8a87e70c482ec20c414b4e0c412aff0c3136010bfbbcdb0ba674150ba30fd70ba0647d0b9743770b8b219e0b822b380b7a767d0b7714a30b43c4e20b43ae6a0b37ca880b3119980b2b924a0b297b4e0b182d120ae6831e0ad7fe9f0ad4ebd30acb7dce0ac9c3160abe10b40a9641790a938d400a8e82480a5e85420a5d949b0a5104e30a376ab709e7c71b09d467a309b8d61f09ad6416097f47190979c38e094163690936cdfe0925229f091caa4c09048bb308e642d708d9db1508d410ab08d04cf108cfda0208c907b508c1cfc8089a90f108839c400844c57508384d8a081ebb4f081c22ce08176c03081001800802bccd
  | 7, 3 => 0x12336af012056e6511cc76e7117e6080116d8e62114f54ff113a15e811329ec811266a631118bb7b10fdf09910f9505b10d7c80b10d065f71081561e1074a5bf104eab9510469d3210402027102bb5ba102b478a1021b55c101816120ff7e0f40ff0594c0fe83ce60fb9c2350fb824a20fa675f50f94b9e20f73f4740f5f4ef80f4957f70f3b6eb60f327ca20f1c71fe0ef5e6b50edf544f0eb5cf950e52f6330e37fbcd0e23ff320df27c0c0dcd75110db57d810db3719e0d9f5ae50d81cf280d7cae4d0d7c3e130d7761d90d6ee16e0d645a370d4d81480d4496580d2e8f7b0d29dee20cf528f20cf3698a0ccf9c190cbfeffa0cbbcd660cb97dc80cb87889
  | 7, 4 => 0x1783a0a0177e474a1763de5216fa3e5816e40d0616b4ca201681c5921674677d16391a491616316915e1007b15ce5cd615cbca6d15c8e2bd15b370ed15aeba9b15936279158d13b91585e0cc158480e71563f12015639fe01533346e15296f371528c16e151c221c1507e89c14e9bf2214da2d2a14d7905314c9994014b2fd7814b01114148b0879147fd6ad145ca7651449797f1428439d13f3501b13f0181213cd7c2413c845f313b505ed138ab150137ef62613774218135df599133ea80f133b270c133171ae132ec654132a3d7d1329ffc31319966c1318c0d91307d8881301ecce12eede7d12d3f463129bebbc1293db5d127e936612505c5c124eeabf
  | 7, 5 => 0x1bfb29d31bfabf291be0271e1bcbb7b01bb97fa01babbecb1ba9dc6a1ba626121ba2e0871b4e11b41b455a9b1b43dbcb1b3645371b1ebe351ae27ea71ab961101aa2940d1a9c88a21a9a34fd1a8af6b41a88cf131a6a6af41a18f7601a07f2da19fe87be19fba5e419c2b10019a013c519880181198283d5196eceaf19612e8c195e40fd194afafb19284b4b1925dce51913f17f190d051c18e8388a18d8b48c18c7915d18c0c57018b88fe6189a5d6318887d6b186ee3541868c3db1864c7d61861f38c18309c6b18107f19180d40f3180a091417f07a0717e67e4c17c4b1fb17a77af617a1e0b6179f56e0179e942c179d473a179a8b2e178fc4e8178aef70
  | 7, 6 => 0x23016ee022f5fd9722b904a422b7f3f0228fec102269788721b6556021b22f0f2191c7fd2183dd302166dd20211d857820fb49bf20f774fd20e6ef5c20d3a7b420c536ba20c4b81d2093427020680832206005fa205aef8a201fbc65201920c41ffc1ad01fad74b31facd0de1f9be5891f801ce11f58da431f42f7941f2c8a0d1f272e4a1f25fb711f1951471f12a1041ea356df1e9a73781e99abc51e51474c1e2875cd1dfbb3071dc349301d6ad5aa1d4d7f3f1d33732f1d2979401d0898571cb583981c8e841f1c8aa63c1c86705c1c849a0e1c7c26ce1c71e4881c5f30b21c59af0c1c58f4ce1c4a33a81c2f85d21c257e151c06cef51c06265c1bfcf8cc
  | 7, 7 => 0x297e3f922970b473295df044294c8ec7294795702929aa1228dce2c928d86db828cd73a228cac30b28bf599c28bde1aa28b2f1982896d5e1286e85702863356f283fd0a42804d23627e9516127d85e0c27d7423127d5e40527c936c327bfab9927a8aa25279796ce2790b1052774acda274d6b812743f19426f5b70f26a4f0512696f709265317d92608cddd25e8260b25b9bd1125b14ad8259649a5258de13a2587628c2536166825333167252f30cc2524ebf625232cd42511d47c24fe15e924dc95b124d2c37d24d15c1024c34a27249062552472e91f2442e03724419dc523fffe8223d62eba23c6705723c00f0223b5961e239170722364f5ff23542821
  | 7, 8 => 0x30475c38301ee259300f82233008e4bc2fc3efaa2fbd5b242fb2de282f9ea8a12f77c36b2f5564552f1f12dc2f0c7ecc2effff8c2eeb77ff2ed7210e2ea31c4b2e7a77f12e6db4b12e1015e92e08b56c2e031b4c2def4ece2dc94baf2dac39eb2d937c612d42fe282d41268e2d28167b2ceaabe52cea65922ce9a92a2cca3e302cbfd9722ca3d0032c9edfd92c70802e2c6325db2c4a90ed2bf0c9122bcfff9c2ba3c2032b6c692d2b17863c2ae289f82ac15ecd2ab239102aacf2b92aa7c9982a9b950f2a8de1d22a6fdd002a57c80c2a31bf2e2a2620992a1d5e462a168ea129f1e38529e4c7e929d305ee29b43a262993173e298fc4482988b0332987fdef
  | 7, 9 => 0x368a5337365f88ea35e5577f35dbaf6135d56ba835ced7d235bc765835962265357879793563770535574244351a9107350892ae34deec6134c5c6ca34bcbc4b34ad85b334a4b80b3486f372347a36b43476d877346a666934600e92340ae032340a9eb933ee950d33db79b833c14a3033b93c933394f5133388e44a337b4dbb33502e74334a17663330becd33135fa4330b24d132ae784732a2159e32872d03323521403224cbcc321b818032132bd231e7e4cd31dcb30131dc7202318e202e316f7784316b7baa316061e4314d65c8314a193b3100927f30d6566530be633530a2da5f30a1c71530844b41306d2d31306c4aed3068ea3430682f27304ca443
  | 7, 10 => 0x3f5d3fa33f5a94493f38e8653f254e0e3ef455df3eec524c3ede670e3ebca5dc3ea88bf03e5fa5413e1130ac3dfca3443dedeac13dc758eb3d9913b03d40180f3d1883b73cf205523cdb83f83c5c0f4b3c5052823c18b2f33bfc79533beab9963bd243ea3b76e5f23b33ca2c3ac3b1033aa99e693a985e973a816bfe3a71d3f03a4221473a24c6223a1784a339e3cd6a39a9e35739a99db4398c0b71397f688d390de76c39013f4238fc61f538eea14e38c008c938bb6d4b38a622c5389932fd386c8df6386b6222385c8a5e38446e8a3811b9f837d5d4c037d4ce483787694e377bf07a3775db073731c36136f9a57736c9405236be94ea36bb5d0b36a8af7c
  | 7, 11 => 0x4902238a48b0e73448a6f855486992a94822086a481d8b4048065c12480370cd47f180ac47d5a39147ad7fe747a24e1b479dedef472bfd03470f519746e2b9af4694949146654a7f4661f711464323cf4630da2a4578af8a44e4adf644d47a7e44c9b66c44a24f1e44960d77446eeff1445f6fd8443b32e943b7652a438d4fa343894a264378282f434a4e2043291a7f4320d9a84302d4e84294e3b4428fd94a428caef4426fad6042102c07420b605541e8cbd641da8088419ec063418ed8e0416b423541655a0240f7188840f1fbf4408aeeda40537cec4051d5a2404d1dcd40431bf4401831173fced96f3fbf97d63fab686b3f9951973f69db5d3f652947
  | 7, 12 => 0x54543bf254541d9c5447c56e54451a14541b312754151f56540e70f253ed944053c023bb53496da9532df7db5311b7cc52b45b2b5289d5d25219f1dc5215ed9c52143a02521121ea51a8b371519b4e1351932466513810b850bcc9b550bc7e4750b4088750b14c7b50ae9c0a50a982355093543050371ef8501016324f4553854eebb8d94edceb764e9357b34e8ec5b14e4a166f4df3ac564deab1de4dd755124dc349c04db60fee4dabcc494d7dee514d4789c14d01dbc54ce71b584cbc13644c56457f4c3ed56e4c2e00284b8355f54b74d9024b45c7014b1f2a674b1cdd5e4b1479d24af77eb34abf8a2549f9b3c549e87a2949c5fd0a498bdcf4490c5fd7
  | 7, 13 => 0x601d694f5fb22ab95f967fd55f78bfe85f5eac275f5d18e25f04d0e35ee8a6b55ec0b2645ea7249f5ea4f7455e8a59f35e7e841f5e7d92735e72f4985e6f30f65e503fb65e2e20655e032a445dc0116d5d7becbe5d241db65c49ccf15c25fda35c190f8f5c0fb5b25c0792f85ba19f665b8231b05b24ebfc5ad0a7ad5a5dfd7b59b6e73459a29bd9599ed12b597504fa59452d6a594311d458ddd8dc58b058a858ad9c9c585a7ece583be9a057cd20e6579a3706576ee44f57566c68575473fa571273b356f2029d56e87b4456baf36956b50dc75698f23a56759579562f000455f89e0655b9d8145560f4f554d6fdee54c3883054a059225493695a5482cc39
  | 7, 14 => 0x6fb2dc926ef5cfee6ee447ea6e370fe96e2a054c6e18bc706dcd7d406db75ad86db6d2b06d642ba26d2eb3206d033bdb6cf2899a6ce6535c6c651b8a6bf9ced26bf8ddb86b3431666b31755a69a388a76980feed6977eaa7697420d86937a9b7691ccaf868ffa52168063ad367ed17ba67e204a26713ffc666f1ffc866d3db7f66c6ba0f66bb68356656073865cf3688653c6bce653634ff64bc92676459df3164386ec063c9b1ef63447bfe62e952fb62c325f662b69b25627986ff6275f3036246da10623673bd6213150761cf0c0a61697d2e615c7af4610acbf160ffccda60dd907860ba585f607c92876063725a605a36e3604d21b36042f772602fa507
  | 7, 15 => 0x85d5186985a7ea8685852ba0850ff32884dc141484af83c3846be92983da2ba683b6e01e827d6c64821593b081e5daaf81c2949881a46a4a812569298124bd0780f7107480d0e3707fc419767fbcb6127f906d867f6747c67f3d85c17f3d19f97f2ec1667f043e817e6f25497c9809917b6c19607ab0d9b77a65105279ef9e9b7954f96c7913af677906e41878d0198f78a09c7178420ab7782e543b77f19b0e77ed06c9777194f676dbeb707654937c75ffbf7a75f5402175efc95e75b642de75b0fb0b74f9e87f74d0730274a11fd074453f6c73f37d6173d9234e7381b24471c09c9b71bdf3077103be5e70a117267035669c7008ceb46fdb4f556fba5a18
  | 7, 16 => 0x9b79cbdf9ae7f76b9ae2b9f89ab8ef999a6ba9679a5d797a99e3615d99c1affd99b35adf99a92e9a9819cd7397b8b4fa97ae577f97635ec19742516d97178fd2966904fa9622e8ed961fdddf95a67ac8953da5969500296494c3fb22947e33d9944ea9a09428430894280b8c9329b056931ac54193102684925dfea9922748519217b65991d10b0191a05879913e26ba8f9eac848f0a00168ee8ac678ee0b72b8ec068978eb596d78dea222e8db22eee8d3284da8cebc23b8c5c1ac18b9cb4e58b42d6888afa339a8ab7138d8a7fe7958a09ea1f8956e6f38951049188f3aa81884c8421872f69c386c210e786b6df1b86651d9d86236eda861bb83a85fb01b6
  | 7, 17 => 0xc07a5934c074faeac00e5d80c00ba174bf70ee5cbdf6f712bcf747ffbc8e515cbbee2be0ba819fcbb7980ea9b7548091b5d6ea2cb5a1559eb59f1a6ab509d121b3e7e1f0b3180fd9b2f6e099b1aebfc7b17aff69b131f11eb0db9c50b0d83d60b005f061afb79f17afa28278af04b209ae40b67fadf29969adbd76ddacc1ec21ac65e7a8ab4e0355aa2340eba9354ccea92e49b6a8d838dca8724959a7c843fba7692056a734995ea723de31a634e218a632fb77a4546b35a44afd1ea4452193a371586ba3125668a24c6a88a0bd524ba01a90269ffb27bd9fe5ef2b9eac42969dd668899d9ae0ee9c6e8f499c4fcfa89c4cc4139c4439929bde07429bad5669
  | 7, 18 => 0xfebd22abfd047fa0fc79c783f9e78518f5aafc34f47f0775eeb9cbb1eea25d44ebb3424eeb3994abeab89a10ea2cbc41e795fb62e5d11708e4e6c521e41e8176e3506db1e26657e6df4548b4df13e4cdde45c8d5ddcdd69bdd76153cdcf18a71dc83ec08dc4dd623db86aa78db691560dacae8e3d97d6a3ad80f7d10d71bbf31d64c5e49d63f7ce8d4917f37d43ee2b7d37a1115d296d952d0ddbb86d0c3b324cea98b31cea5de9ece5a506ecd51bf03cd2dcdf1cc88d239cc47a1bdcb99b98ec922ccb7c91f6b86c80b18d9c7daecb1c5cf7019c4fa7a73c4e2facec4daffd9c48bbda2c3b69217c29117bdc1678a1ec0d309d2c0b7a784
  | 8, 0 => 0x54369d1053623710527149f052055e404e8498504e02bd404d82b3504d39f6404b72d0704988495048e43e8048598db047956e3045ad5920438f99c043661530435a7ed0431094e0400f19103e71a2803e62a9203a01ac1039ecf9e037b898703657c4503652a720361a3e2034fd8c702ed9a7d02ce548102bfba2902beadd402b2c16f02b0056302af43b602a2a010029c58720268b773026744270258b80e0228a1aa01fcb17901f4609401d9bbc601c0909e017fb111017cc7dc0171736701496275013ead51013b14de012102db01203cb500f377db00f35c0d00ecb2af00e7b65500d8376400bd337000b2dd950090786c0077fe40004afebe00020b94
  | 8, 1 => 0xace13880a96e29b0a7efb4e0a7c9e080a6d19820a6782040a5b38270a4bccb70a36f3e60a35e04f0a26a4960a12416309c8d0a809a383c1098cb8e5097613030958cf13093c8310091edf720916610808e85eb208cd086608bb340208a637a4089a90f10878cb86086fd40a081e128c0812d36907dc63c907b3f6a507b23ac407af0eee07ab214507a7391807a43e7107a21f2607968c15078fc78807849b35076c78aa07649684074491e0073e208f0735fb680732688006f9ff3906f2e13406ec847506dd620906d96f4f06d6b6a506d2628106c81deb069fcbed0681cf710668cb130613cbb305d687110593209505893c3d058183230573c91e056a4217
  | 8, 2 => 0x10c2f50510a1a1561093195510825809103e56f31034997b1009e8f80fd6ec0a0fd2b1760fc98d190fc52a140fc3e7ae0f8d3d1d0f6b23dd0f25a03a0f18337a0eeb756d0ee3782c0ebe30660ea4db010ea4b72a0e987c960e8b8cce0e65187c0e5da48e0e490c8c0e2af25f0e150fb00e076bdd0dc590c80db01a9d0d98fc060d7648900d65691d0d1ae4eb0d179e140d02254b0cf9ad0b0cf74fad0ce5a85b0cdaa0b70caeb7bb0ca328a80c98badb0c70087c0c5f27920c38dc840c2cb7830c1f1cd40bf61b9b0beeb3c30bc224ad0bae1a290ba0ec6e0b8d47330b8b7a900b8a50a60b875eca0b4e3eea0b37ca880b2e7c980b25606c0b0fdbe20ae799f3
  | 8, 3 => 0x179d473a179a8b2e17984acf173dd39e1705625f16e7374416c3edbc16b91e531696d4431693c89c167cf011166030cc162c3c5515e137f715e1007b15df4cf515aed023159c356b1585e0cc1562840b1555120d1550c78c153cb91e153abbe814e9bf2214d589e314d3ba3014c2488b14a2713214880ee2145ff956145460a71401f24013e2c21c13e03d4013d0ab4813b9c5ac137d159a136d65171364a06013594d681353fb9f132baf9013208772130674d812ecfbb912d96c7a12a6e24c1275744412365c3b12283bed12254472120555711202089611f9d1ad11e21c2e11d5ebdf11a581a2117708241157a173113f174e113db027112ebfc41103d71e
  | 8, 4 => 0x1f6981191f676da71f5684181f3cf4561f2a07251ea2defe1e9f194b1e65ae7a1e58041c1e4492a91e3087ca1e277c711e2708db1e0e28711dde14ec1db78e311d12bb9a1d03bba91cd410e31cc6f7611cb5e8b51ca0ec5a1c9e7c701c8e841f1c71e4881c6c034b1c61112d1c476a8b1c37015a1c2cf98e1c249e561c1b4f211c0bd0931bf2ba631bd662461b9c564c1b6223891b5f00c01b5e108d1b25e74a1af7d7731aecafb91adfdf591ab284521a9ca4301a8af6b41a75e5271a64efd419d2c262197dc1631971a9e919466977192b9da318d084c118cd7925188c1dac1874ded018660f521861f38c185a936f17d8d2ce17d42e0b17b45a0e179f56e0
  | 8, 5 => 0x2993d7f828dcd32028d7b2d328cac30b28c747de288b774d286152fd283ccd23282ac0c527edd70727cd8c6b27bf85b7277c5d82276e49ee2757fe6826e8267a26b77d20264fe52d2608a2b82603f20d25fe168225f3a4b825f3312225eeeecb258d7527252fc8e3252a4d5a24f3d7f824cb4b5724a7b265245a37a0244ee1ad2440250623e7776823daaaca23cf6cdf23bb491f2302751722cdd0ae229bef73227bab03227950df226b829e2257cd1b222b060721faa37121e8b36321ce7ebf21b548022194af7321393576212d08252123624f210c61a4210c233a20febfd520d38b8320b465e620ae55402084cfd91fe522c41fd256d21faf47e91faef4a9
  | 8, 6 => 0x33bcf7a033b2efda339f38af3333f45833089e2333033c3632eae60d32a36d47329b311d3294913f3291324f328181fc325d8eb03215f457320b0aeb31d1db693161f166315b776731376cda3131f056310d2f17310a730b30fda2ab30d7d7c330c3a85930c255ef30be633530bda6f830bd60ee30b7f1f03076a3993000c3ad300092462ff9ab6e2fd0aec22fca65242fab8e582f5c45ad2e8fc29d2e7ae1102e2d424b2e2521922dfe7daa2dd8a3b32dcef4e22d6041fc2cf4a41f2cdc46562c66eb752c265fe72c21f1e72ba6d3112ba644182b7530822b74da5f2b57f9062aee41bd2a994cca2a8d80ac2a2b3e482a21db2a29e3487529d6b46329b27d8c
  | 8, 7 => 0x3e2e27473e0f8e883d7778783d38dac53cdff4463cd85cd23cb0883f3c6067703c3a94ba3b9e78ec3b5d1f803b4de8633b4b59773b4132bd3b143bc43abd248a3aac7a6b3aa90e6b3a98b1d63a934a2c3a90e6713a8f085b39ffd97739fc7b9539a92b6a39436c093939d20039263e3838d968f638c5309538b62d4d389138e23887afc3385df510380f012837da09583796f0b8378aa34737740b83375a4a8d37580f59372f2ce936dc5e0836d2fc1136c2c61036c2922f36acc581367807bd363a718b35eaafd135e37a7035bbb09b35b501ad35af476435a0d6df3585e8e9355cc055354225a2352f1c3334a10bc7349acc0b3479a59834687a1833bfc13d
  | 8, 8 => 0x48b5d9e748a6f855488fb9af487c991d48471d1648322850482d0a7c47e1996647b8d498477fb4b8477f8713477f1ed347773840476b140647253e22470a4a7446e11ee44693f4c8465de75c464c77314632649745f94da845997a71456f870645247c6744c8de114483e74f444a0cac43f2dd6543f1b3c943e9c36843e11cda43c418c4439fe4d1430ab454428bfec14280c0d642709c734248eeeb42408b504205ef9a41c7526f41c4966341af860141476a894129e34b4111427940d0fea640d05e06409158dc407842df40579ccc4039b3043fafec013f8c8f403f50cc513f172a5d3ed0feb33eb03cee3eac5b143ea78f473e5112673e50f4063e42ce18
  | 8, 9 => 0x59f34b3159e3cce55915274858d4b42058b0247658ae9e8f5776848c576cff4456f0be4656cc60e75635ce89560cf18055b2637e558beff5552e6a25551d7c9e54b726e154b3439f5493695a546d0492544fce41540ed001533b983252f001d052cc25035235187252157d89514aed3b5110f49150e5c09e5082022e5022fa235013455d4fbb027c4f9e9e3c4f289dca4e8442d54e56d3fc4e2df1d44dffff484d9cb7bb4d52ae7d4d3a55d84d2bcbe84cf155bc4cd56d114cd3cf454c83a5fa4c7964684c4ac2b94c16b64b4b9b40d94b915ac24b846afa4afb4a3c4a871bb249efcb5e49ea8fd74993e1a04982fc9b496fc1ac4952ffe3490f468548f4b38e
  | 8, 10 => 0x6d6c373d6d34bf896cf2899a6cedfbd66caffd6a6be5b1306b9ab8726b63bd8b6b5d67156ac05b686a7cc1fb69ddd479694ef0516937a9b76900a5a4687bb06467521ef266fc8cd366ab5bb8669fba1066566bc6657a9d80650962a0643b2e7c641f4cd5634159c76334a95e6331f99162e0c2a7626cbf3661c150cf617b84806147bfd9613b968d60ef06b060ccd9bc5ffebdc45fd40e965f2f0a2b5ed233d75ecb0ff95e4234375e126bd55d9f44365d9d4a655d92546e5d220a4f5d20b1e85cb090ca5c83ddd25c7a9c315c6a0cde5c3494e75bf259c05ba647875ba21d905b71e44c5ae1fd255aba0e3c5ab1a4e25a5a8de55a5a86da5a0140b959f47059
  | 8, 11 => 0x8c4777378b8bda428b32b87d8b21c4fe8ac2c22e8aa5ebc2896f70708925564d88cdc9d8889723ba884d6666881334fb86f6b90386c7deff86c02235866c493f857ab59d84bbf83884890f1c845e804a83eef8c88335bccb824d006c81e6b1c6800c23b17f6747c67ebd748f7e60e2a57e5a9a9c7de201937d65a3677c7236d77c61ad377ba07a077b5fd13a7abe9e957a49354a795bb10e790eb30078d3b66b789757187886c17b7763f12376d1e14e76cc38c5766dbfb275e64f5474f4c2db7432816e738e7c67737d0b18733aa885731ebec3722acb2571d02788705b52337007c4086f9f68d36f9c2aad6f6d097c6f68f86d6f34dcd76f1a13a96eb555eb
  | 8, 12 => 0xac46d6c1abd6af28aa83b7faaa76d699aa1c2a5ea99152fba82d3511a7e4637ba6958aa0a5bfecb8a44afd1ea36f4a4fa2d4b0bba291aa1fa154da78a14849609d5bd5769d56c5379d2f75159d0706a39cfe4f8a9c5b88fc9bb49ad39b70da9a9b52f6a09b464ee49b1735ec9a52c1a09a3a571a9a1dbcc59a1ae87b99c635e299563c299953801d993c958f98b33347989d01f5988ffbe2982d325e982042969781d7ac974608a8973ed5bb9638cb9c96159c5495a1133e94d1b5c894c0cd77943e25b7932bd1499305cfac92c45fc992895ae6922748519207a0849200bdaa91d10b0191019a0b908eb501904a5705902585918d0917748c977c688c7705a3
  | 8, 13 => 0xef7cb44cedf7eeb4eb551d37eab89a10e9ece863e99af991e6758756e3eb047be2734d4ee12c82a3e0bdc5d2e00d0e8fdf79065cdec31fedde45c8d5db691560db45c9d8dafe2259d9a64fa2d9335404d74b9fccd684376ed64c5e49d3ca16d9d26cfd76d26a416ad13bd951d02f862bcf904a01cebad0b4ce1f6b34cd2dcdf1cd0f64cfcc88d239cbdf86b5cbac0d68cb82671bcb7fed5ac8c84686c76277c6c428a24fc400c7b3c3c45544c363542cc243e3c9bf70ee5cbe9478e7bc0d1e63bb9a0349ba74623aba0870b9b794a450b787ccc1b69db197b5092363b39566f1b3473354b10de5aeb0c961e2af82409eaf5c0aa0ac65e7a8ac5489fe
  | 9, 0 => 0x21467f8a20d53b2f20d44a15209e72432073dbac206ccf5c1e1770491e0d69d71d29cf891d15af381bf02e491b2c93f61a69146e19efd7ff19d9378519056fde18d249fc18a4f36015f71aa615c9f8f41584740014e4c63813e03d4013b9b2991398ef50136e7e0313172ba7127e0843126580f81247a9f012034bf4113f09bd10cf47f710b71541100673930e8b8cce0c7bb71d0c5d09e50c1163090b66869a0b5fc9d00aefa66c0ade4b3c0ab35a530a7b81a90a6e173a0a311e9e09ba04ca090539cd072f7f9a04d682d40487c3020430c5bf039fa6b50383e8be0335e21d02e8416a02dfb56302c61e3b0207384501db85a701b0f80c01203cb50085bda4
  | 9, 1 => 0x4f7b8cff4f23b3f54ef8d9b44ec859be4d38e2494c13b3364b846afa4a09aeb24982a83a485d335647af64b84795521e46770430463cde9f460f7327454ab35b451c491b43d5596343b590c343a0521e423aaae841f446634129e34b40bb73743e89d54b3e70b6583e56a3be3d9880a53d32d4f43b22e05c38d28ff338b9dc4038b598033856a68635becfe03517af45340a2dc3323b40d331df732030be63352f407caf2ee480802ecb0af82d9c2f0a2d5c597a2cd39c3a2b61d0852adb030f2a4b176729a94a66299d586a292cd5a028cac30b2812935527fb74ab27561ea926c574dd2603f20d24582c84244a9f0e233af72223013e4f21da1d34214fc1dc
  | 9, 2 => 0xaa83b7faa8d9d6f5a7ac2611a2f22a65a2dc573ea2b7b4c4a1227608a01ea3699a89a54c9a1ae87b99563c299953801d98204296973ed5bb971b78fa967b3d7a93ef512a904481bd903a07b58a98fbfa8a31c07587ccc0a2878f7c00873a78128335bccb810451b47b66e29478bacb45781bbe8875ae762f7135a93b6ffb47d66ffad4406ddf9bf86d7021b167c38335673efb34669917df65a3f96a6325c53d62d1c519619d587e607c14dc6065e91a6035215e5ffebdc45fe8db155e8b1fd65e10b92b5d220a4f5b5f44915b104e755a45f78f5974a30358afec955895d9fb5709eed656f672fe5457cbee53945c035341743e52f4ce4050ee793f4fd86023
  | 9, 3 => 0xfb14a5fde7b46f4be4fa4eb6e499b796e227e5b4e08b28c6ddab4eafdd5b127fd64c5e49d4f48d21d303e22ac24a4dcbb865ba70
  | 10, 0 => 0xe227e5b4aa83b7faa11191f49983301d904481bd63e0daa35c4f4d0e4328eb0130be63352efa42272a92cbe419d93785120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 11, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000088888888888888888888888800000000ffffffff00000000000000000000000000000000ffffffffffffffff00000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f088888888888888888888888888888888
  | 0, 1 => 0xff00ff00ff00ff00ff00ff00ff00ff77777777777777777777777777777777ff00ff00ff00ff00ff00ff000000000000000000ffffffffffffffffffffffff0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff0000000000000000ffffffff
  | 0, 2 => 0xffff0000ffff0000ffff0000ffffffff888888888888888888888888cccccccc888888888888888888888888ffffffffffffffff00000000ffffffff00000000fffff0f0fffff0f0fffff0f0fffff0f0fff08880fff08880fff08880fff08880ff88ff88ff88ff88ff88ff88ff88ff88ffffffffffffffff0000000000000000
  | 0, 3 => 0xfffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c000000000ffffffff00000000ffffffff77777777777777777777777777770000ffff0000ff000000ffff0000ff000000f0f0f0f0f0f0f0f08080808080808080f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 0, 4 => 0xccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffffffffffff8f8000000000000000000ff00ff00ff000000ff00ff00ff0000fffff8f8fffff8f80000000000000000ffff0000ffff0000ffff0000aaaa000088888888888888888888888888008800f0f0f0f0f0f0f0f0f0f08080f0f08080
  | 0, 5 => 0xffff0000ffff0000ffff0000f0f00000ffffffff00000000f0f0f0f000000000ffffffffffffffffffffcccc00000000ff00ff00ff00ff00ff00f000ff00f000f0f0f0f0f0f08080f0f0f0f0f0f08080ffff0000ffff0000ff000000ff000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ff00ff00ff00ff00ff00ff00ff000000
  | 0, 6 => 0xffff0000ffff0000ffff0000ff000000f0f0f0f0f0f0f0f0f0f0f0f0f000f00088888888888888888c8c8c8c8c8c8c8cffffffff00000000ffffcccc00000000ff00ff00ff00ff00ff000000ff000000ffffffffffffaaaa0000000000000000ffffffffffff88880000000000000000ffffffff00000000ff88ff8800000000
  | 0, 7 => 0x8888888888888888808080808080808088888888888888888880888088808880f0f0f0f080808080f0f0f0f080808080ffff0000ff880000ffff0000ff880000ff00ff00ff00ff00ff00ff00aa00aa0077777777707070707777777770707070f0f0f0f0f0f0f0f0f080f080f080f080ffff0000ffff00ffffff0000ffff00ff
  | 0, 8 => 0xff00ff00ff00cc00ff00ff00ff00cc00ffffffffffffffffffffffff000000000f0f0f0f0f0f0f0f0f0f0f0f00000000888888888888888888888888aaaaaaaaffffffff00000000ffffffcc00000000ffffff88ffffff880000000000000000ffffffffaaaaaaaa0000000000000000ffffffff00000000fffff0f000000000
  | 0, 9 => 0xffff8888ffff8888ffff8888ffff8888ff88f080ff88f080ff88f080ff88f080ff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffffff00003333ffff0000fff00000ffff0000fff00000f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffff0000ffff0000ffff00ffffff00ff
  | 0, 10 => 0xfffffffffffffcfc0000000000000000ffffffff00000000aaaaaaaa00000000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffffffff00000000ffff00000000000088888888888888888888888888880000f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0777777777777777777777777000000000000ffff0000ffff0000ff880000ff88
  | 0, 11 => 0xffff0000ffaa0000ffff0000ffaaff00ff00ff00ff00ff00ff00fffffffff0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffff0000ffff0000ff880000ff8800008888888880808080888888888080808088888888888888888888808088888080ffffffff00000000fff0fff000000000ffff0000ffff0000fff00000fff00000
  | 0, 12 => 0xffff0000ffff0000ffff0000cccc0000ff00ff00ff00ff00ff00ff00cc00cc00ff00ff00ff00f000ff000000ff000000ffffffffffff8888ffffffff00000000ffff8888ffff88880000000000000000ffffffffff88ff880000000000000000ffffffffffff00000000000000000000ffffffffffffffff0000000000000f0f
  | 0, 13 => 0xfffffffffff0fff00000000000000000ff00ff00ff000000ff00ff00ff000000ffff0000ffff0000ffff0000f8f800000000ffff0000fff00000ffff0000fff0fffffffffffffffffff0fff000000000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c00000ffff0000ff000000ffff0000ff0000000000ffffffff00003333ffffffff
  | 0, 14 => 0xffffffffffffcccc0000000000000000ffffffff00000000ffffaaaa00000000ffffaaaaffffaaaa000000000000000000ff00ff00ff00ff00ff00ff00000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0f0f0f0f0f0f0f5f5f0f0f5f5fff8fff8888888888888888888888888f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 0, 15 => 0xffffffff00000000ffff888800000000ffffaaaaffffaaaaffffaaaa00000000000000000000000000000000ffffffffff00ff00ff008800ff00ff0000000000888888888f8f8f8f888888888f8f8f8fff00ff00ff00ff00ff00ff00880088008888888888888080888888888888808088888888888888888888888880808080
  | 1, 0 => 0x888888888a8a8a8a888888888a8a8a8affff0000ffff0000ffff000fffff000fff00ff00ff00ff00ff008800ff008800ffff0000ffff0000ffcc0000ffcc0000f0f0f0f0f0f0f0f0f0f0f0f080808080ffffffffffccffcc000000000000000088888888bbbbbbbb88888888bbbbbbbb0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c
  | 1, 1 => 0x88888888808080808080808080808080555555555555555555555555555555550f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c00000000ffffffff00000000ffaaffaaf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff77ff00ff00ff00ff77ff00ff00ff00ff00ff00ff00f000f00088888888ffffffff88888888ffffffff
  | 1, 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffff00ff00ff00ff00ff00ff00ff00f000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000f0f0f0f0f0f0f0f0f7f7f7f7f7f7f7f7ffffffffffffffffff88ff8800000000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ffff0000ffff00ffffff0000ffff0000
  | 1, 3 => 0xffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000f0f0f0f0f3f3f3f3f0f0f0f0f0f0f0f0cccccccccccccccccccccccc0000000000000000ffffffff00000000fff0fff0fffffff0ffff0000ffff0000ffff0000ffff0000ffff0000ffffffffffffffff0f0f0f0f080808080f0f0f0f08080808
  | 1, 4 => 0xff00ff00ff00ff00ff00fc00ff00fc00ffff0000ffaa0000ffff000000000000ff00ff00ff000000ff00cc00ff000000ff00ff00ff00ff00ff00aa00ff00aa00ff00ff00ff00ff00ff00ff00fc00fc00ffffffffffff0000ffff0000ffff0000fffff0f0fffff0f00000000000000000ff00ff00ff008800ff008800ff008800
  | 1, 5 => 0xff00ff00ff000000ff000000ff00000088888888888888888f8f8f8f8f8f8f8ff0f0f0f08080808080808080808080800f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affff0000fff80000ffff0000fff80000fffff8f8f0f0f0f0f0f0f0f0f0f0f0f00000ffff0000ffff0000ff000000ff00fffff0f0fffff0f0fffff0f000000000
  | 1, 6 => 0x888888888f8f8f8f8f8f8f8f8f8f8f8f00000000ffffffff00000000ff88ff88fff0fff0fff0fff0fff0fff0fff0fff0ffff0000ff000000ff000000ff000000ffffffffffffffff0000000000770077ffffff88ff00ff00ff00ff00ff00ff00888888888b8b8b8b888888888b8b8b8bffff0000ff880000ff000000ff000000
  | 1, 7 => 0xff00ff00ff00ff00ff00ff00ff33ff33ffffffff000000008888888800000000888888888888888888888f8f88888f8f0f0f0f0f0f0f0f0f0808080808080808ffff0000ffff0033ffff0000ffff003377777777777777777777707077777070f0f0f0f0fffffffff0f0f0f0ffffffffffff888800000000ffff888800000000
  | 1, 8 => 0xff00ff00ff00f000ff00f000ff00f000ffff0000ffcc0000ffcc0000ffcc0000f0f0f0f0f080f080f0f0f0f0f080f080ffff0000ffff0000ff000000ffff000077777777777777777070707070707070ffffffff888888888888888888888888ff88ff88ff88ff880000000000000000ffff0000ffffffffffff0000ffffffff
  | 1, 9 => 0xffffffff00000000ff00ff0000000000f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f300ff00ff00ff00ff00ff000000ff0000fffff8f88888888888888888888888880f0f0f0f0f0f0f0f0f0f0f0f0f0f0000ffffffff00000000fffffff00000000000000000ffffffff000f000fffffffffffffffff00000000ffccffcc00000000
  | 1, 10 => 0xfff0fff000000000fff0fff000000000f0f0f0f0f0f0f0f0f0f0f0f0f5f5f5f5f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaaffffffffffff0000ff000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f08080808ff00ff00ff00ff00ff00f00000000000
  | 1, 11 => 0xff00ff00ff00ff00ff00ff0088008888888888808080808888888888888888fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffffffff0f0000000000000000088888888888888888f8f8f8f888888888888888888888888888888888888fffff0f0f0f0f7f7f7f7f0f0f0f0f7f7f7f7f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0
  | 1, 12 => 0xff00ff00ff008800ff00ff00ff00880077777777777777777777777770707070ff00ff00ff00ff00ff00ff00ff77ff77888888888888888888888888bbbbbbbbfffffffafffffffa00000000000000000000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00ffff0f0f0f0f0f080f080f0f0f0f0f080f08
  | 1, 13 => 0x8888888888888888888888888f8f8f8f0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cfffffff0ff00ff00ff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0aff88ff88ff88ff88ff88ff880000000000ff00ff00ff00ff00ff00ff00cc00ccfffffff000000000fffffff000000000ff00ff00ff00ff00ff00ff00ff008800
  | 1, 14 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f7f7f7f7fffffff800000000fffffff800000000ffff0000ffff0000ffff000088880000f0f0f0f0f5f5f5f5f5f5f5f5f5f5f5f5ff00ff00ff00ff00ff00ff00ff00cc00ffff0000ffff00ffffff00ffffff00fff0f0f0f0f0f7f0f7f0f0f0f0f0f7f0f7f0f0f0f0f7f7f7f7f0f0f0f0f0f0f0f0
  | 1, 15 => 0xf0f0f0f080808080f0f0f0f0f0f0f0f00000ffff0000ffff0000ffff0000f0f0777777777070707070707070707070700000000000007777ffffffffffffffff00ff00ff00ff000000ff000000ff0000ffffffffffffff8800000000000000000f0f0f0f080808080808080808080808f0f0f0f0f7f7f7f7f7f7f7f7f7f7f7f7
  | 2, 0 => 0xffaaffaaffaaffaaffaaffaaffaaffaaffffffff00000000ffaaffaa00000000ff88ff88ffffffffff88ff88ffffffffffffffffffffffffffff0000ffff0000ffffffffffaaffaaffffffffffaaffaaf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffff0fff0fffffffffff0fff0ffff0000ffff0000ffff0000ffff5555
  | 2, 1 => 0xf0fffffffff00000f0fffffffff00000000555555550000000055555555ffffffffffffffff0055005500550055ff00ff00ff00ff00ff00ff0fff00ff0fffffffffaaaaaaaaffff0000aaaa000000000000000000003333333333333333ffffffffffffffffffccffcc00000000ffffffffccccccccffffffffcccccccc
  | 2, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000fffffffffffffffffffff0f0fffff0f055555555555555555050505050505050ccccddddccccddddccccddddccccddddccccccccccccccccccffccffccffccffffffffffffffffffffffffaaffffffaaffaaffaaffaaffaa0000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000
  | 2, 3 => 0xff88ff88f080f080ff88ff88f080f080000f000f00000000000f000f0000000088bb88bb88bb88bb88bb88bb88bb88bb00330033003300330033003300330033ffffffffffffffffccccccccccccccccffffffffccccccccffffffffffffffffffffffffaaaaaaaaffffffffaaaaaaaafffffffffcfcfcfcfffffffffcfcfcfc
  | 2, 4 => 0xaaaaaaaabbbbbbbbaaaaaaaabbbbbbbb000f000f000f000f000f000f000f000f0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cfffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ff00ff00ff00f000ff00ff00ff00f000ccccccccccccccccc0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaafafafafafafafaf
  | 2, 5 => 0xaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0888088808880888000000000000000000f0f0f0f0f0f0f0faaaaaaaaaaaaaaaaaaaaaaaaaa00aa00ffffffffffffffffffffffffaaaaaaaaffff0033ffff0033ffff0033ffff0033ffffffff00000000fafafafa00000000fafafafafafafafafafafafafafafafa
  | 2, 6 => 0x33333333333333333333333300000000fffff0f000000000fffff0f000000000ffffffffffffffffffffffffccccccccfffffffffffffffffffffafafffffafa0000000000000000ffffaaaaffffaaaaffffff88ffffff88ffffff88ffffff88ffffffff88888888ff00ff0088008800fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 2, 7 => 0xffffffff88888888ffffffffffffffff55555555555555555555555500000000ffffffffff00ff00ffffffffff00ff000000000000ff00ff0000000000ff00ffffffffffff88ff88ffffffffff88ff88ffff8888ffffffffffff8888ffffffffaaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0000000000000ffff000000000000ffff
  | 2, 8 => 0xffffffffffffffffffffffffff00ff00aaaaaaaaaabbaabbaaaaaaaaaabbaabbffffffffaaaaaaaaaaaaaaaaaaaaaaaa33333333333333333333333333333333aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffffffffffffccffccffccffccffccffccffccffcc0000000000000000aaaaaaaaffffffffaaaaaaaaffffffff
  | 2, 9 => 0xffffffffffff0000ffffffffffff000000330033ffffffff00330033ffffffffffffffffccccccccccccccccccccccccfffffffffffffffff0f0f0f0f0f0f0f0ffffffaa00000000ffffffaa00000000aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a00f0f0f0f0f0f0f0f0f0f0f0f0f000f00ff00ff00ff00ff00ffffffffffffffff
  | 2, 10 => 0xff88ff88ff880000ff88ff88ff880000f0f0f0f0f0f0f0f0ffffffffffffffff00ff00ff00ff00aa00ff00ff00ff00aa00000000ffffffff00000000ffffccccaaaaaaaaafafafafaaaaaaaaafafafaf00000000ffffffff33333333ffffffffaaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa000000000050505050000000005050505
  | 2, 11 => 0xffffffffffffffffff00ff00ff00ff00cccccccccccccccccfcfcfcfcfcfcfcf8888888888888888ffffffffffffffffffffffffff00ff00ffaaffaaff00ff0000000f0f00000f0f00000f0f00000f0fffffffffaaaaaaaaffffaaaaaaaaaaaaffffccccffffccccffffffffffffffffff00ff00ff00ff00ff00ffffff00ffff
  | 2, 12 => 0xffffffffff00ff00f0f0f0f0f000f000ccccccccccccccccccccccccffffffffccccccccccccccccffffffffccccccccffffffffff00ff000000000000000000ffff0000ffff0000ffffffffffff0000aaaaaaaabbbbbbbbaaaaaaaaaaaaaaaaffff000fffff000fffff000fffff000f00000000000000000000ffff0000ffff
  | 2, 13 => 0xfffffff0fffffff0ff00ff00ff00ff00ffffffffffffffff00000000000f000fffffffffffffffffffffffffffff000000000000fffff0f000000000fffff0f0ffffccccffffcccc000000000000000000000077000000770000007700000077ffff0000ffff0000ffaa0000ffaa000000070007000700070007000700070007
  | 2, 14 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affffffffffffffff00000f0f00000f0fffff0000ffff0000ffff0033ffff0033fffffffffffcfffc0000000000000000ffff0000ffaa0000ffff0000ffaa0000cccccccccfcfcfcfcccccccccfcfcfcff8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fffff8f8fffff8f8fffff8f8fffff8f8
  | 2, 15 => 0xfff0fff0fff0fff00000000000000000f8f8f8f8f8f8f8f8ffffffffffffffffffffffff88888888ffffffff88888888ffaaffaa00000000ffaaffaa00000000ffffffffffaaffaa00000000000000000000000000000000ff88ff88ff88ff88fffffffff8f8f8f8fffffffff8f8f8f8ffffffffffffffffaaaaaaaaaaaaaaaa
  | 3, 0 => 0xf0fffffffffffffffffffffffffffffffffffff0000fffffffffffffffff0f0f0f0fff0fff0f0f0f0f0cccccccccccccccccfcfcfcfccccccccfcfcfcfcfcfcfcfcffffffffffffffff000000000000000000ff00ff00000000fffffffffffffffffff0fff0fff0fff0fffffffff0f0f0f08888888880808080
  | 3, 1 => 0xfffffffff0f0f0f00000000000000000ffffffff00000000f8f8f8f800000000aaaaaaaabbbbbbbbbbbbbbbbbbbbbbbbffffffffcccccccc0000000000000000ffffffffffffffffffffffff88888888ffffffaaffffffaaffffffaaffffffaaffffffffffffffff88888888ffffffffffffffffffffffffffffaaaaffffaaaa
  | 3, 2 => 0xfffcfffcfffcfffc00000000000000000000000000005555fffffffffffffffffffafffafffafffafffafffafffafffaccccccccc0c0c0c0ccccccccc0c0c0c0ffffffffffffff000000000000000000ccccccccc0c0c0c0c0c0c0c0c0c0c0c0ccccccccccccccccccccc0c0ccccc0c0ffffffff00000000ffffffff0f0f0f0f
  | 3, 3 => 0xffffffff888888880000000000000000aaaaaabbaaaaaabbaaaaaabbaaaaaabb00000000ffffffff0000000088888888fffffffffffffffff0f0f0f0ffffffffffccffccffccffccffccffccffccffccffffccccffffffffffffccccffffffffff00ff00ff00ffffff00ff00ff00ff000000000000000000ffffffffaaaaaaaa
  | 3, 4 => 0xffffff00ffffff00ffffff00ffffff00f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0fffcfffcfffcfffccccccccccccccccc00770077007700770077007700770077f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffffffffaaaaaaaafffffffffffffffffffff0f0fffff0f0aaaaa0a0aaaaa0a00000000000000000000000000f0f0f0f
  | 3, 5 => 0xffffffffffffffff0000000055555555ffffffffffffffffffffff00ffffff00ffff0000ffffffffffff0000ffff0000ccccccccccccccccccccccccc0c0c0c0ffffffffffffffff888888888888888800000000777777770000000077777777aaaaaaaaaaaaaaaaaaaaaaaaaaffaafff0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0
  | 3, 6 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffccccccccfcfcfcfccccccccc00000000ffffaaaa00000000ffffaaaafff0fff0000000000000000000000000ffffffffffffffffffaaffaaffaaffaaffaaffaaffaaffaaffaa0000ffaa0000ffff000000000000ffffffff00000000f0f0f0f0f0f0f0f0fffffffff0f0f0f0
  | 3, 7 => 0xffff0000ffff0000ffff0000ffff00ffffffffffffffffffffff8888ffff888800ff00ff00ff00ff00ff00ff00ff0000fffffffffffff0f0ffffffff00000000ffffffffff00ff00ff88ff88ff00ff00ffff0000ffcc0000ffff0000ffcc0000aaaaaaaaaaaaafafaaaaaaaaaaaaafafffffff88ffffff88ffff0000ffff0000
  | 3, 8 => 0x33333333333333333030303030303030fffcfffccccccccccccccccccccccccc0000000000000000000000000000ffff55555555555555555555505055555050ff00ff00ffffffffff00ff00ffffffffffffffffffffffffff88ff88ff88ff88fffffffcfffffffcfffffffcfffffffcffffffffffffffff0000000000003333
  | 3, 9 => 0xccccccccccccccccccccccccddddddddccccccccffffffffccccccccffffffffcccccccccccccccccdcdcdcdcdcdcdcdffffffffffffffaa0000000000000000aaaaaaaaffffffff0000000000000000ccccccccccccccccccc0ccc0ccc0ccc0fffffffffffff0f0fffffffffffff0f0bbbbbbbbbbbbbbbbbabababababababa
  | 3, 10 => 0x7777000000000000777700000000ffccf0c0ffccf0c0ffccf0c0ffccf0c0ffff0000ffff7777ffff0000ffff7777f0f0f0f0f0f0f0f0f0f0f0f0f3f3f3f3ffffffffffccffccffffffffffccffccfffffffc00000000fffffffc00000000ffaaffaaf0a0f0a0ffaaffaaf0a0f0a000003333000033330000333300003333
  | 3, 11 => 0xffffffff00000000cccccccc00000000aaaaaaaaffffffffaaaaaaaaaaaaaaaa0000000000000000ffffffffff00ff00f0f0f0f0f0f0f0f0f5f5f5f5f0f0f0f0ff00ff00ffffffff00000000000000000077007700770077fffffffffffffffffffffffffff0fff0fff0fff0fff0fff0ccccccccddddddddccccccccdddddddd
  | 3, 12 => 0xfffff0f0ff00f000fffff0f0ff00f00088888888888888888888ffff8888ffff00000000000000003333333300000000ffffffffff88ff888888888888888888ccccccccccccccccffffffffffffffffffffffffff00ff00ff00ff00ff00ff0033333333333333333333333333003300cccccccccccccccccccccccccc00cc00
  | 3, 13 => 0xf0f0f0fffffffffffffffffcccccccc00000000ffffffff00000000aaaaaaaaafafafafafafafafafafafaf00005555000000000000555500000000ffffffffffffaaaaffffffffffffaaaa000077770000777700007777000077778888888800000000ffffffff00000000f0f0f0f0f0f0f5f5f0f0f0f0f0f0f5f5
  | 3, 14 => 0x55005500550055ffff8888000000000000000000000000fffffafaf0f0f0f0fffffafaf0f0f0f000000055000000550000005500000055ffffffffffffff00ffff0000ffff0000ffffffffffffffffffff8888000000000000000077777777777777777777777700000000ff88ff8800000000ff88ff88
  | 3, 15 => 0xfff8fff8fff8fff8fff8fff8fff8fff80000000000000000555555555555555500000000ffffffff00ff00ffffffffff0000000000000000fffff0f0fffff0f0ffffffccffffffccffffffccffffffccffffffffffffffffffffffffffffaaaafffffffffffffffffffffffff8f8f8f8ff00ff00ff00aa00ff00ff00ff00aa00
  | 4, 0 => 0xf0f0f0f00000000000000000000ffff0000ffff0000ffff00000000fcfcfcfcfffffffffcfcfcfcfffffffffffffffffffffffffffffffffafafafafff8fff8f0f0f0f0fff8fff8f0f0f0f0fffffffffafafafafafafafafafafafafffff0f0fffff0f0ffffffffffffffffaaabaaabaaabaaabaaabaaabaaabaaab
  | 4, 1 => 0xff00ff00ff00ffffff00ff00ff00ffffcccccccccccccccccccccccccfcfcfcfffff0000ffff5555ffff0000ffff5555000000000000000000000000333333330000000000000000ffffffff8888888800ff00ff00ff00f000ff00ff00ff00f0ffffffffffff8888ffffffffffff888800000000000f000f00000000000f000f
  | 4, 2 => 0xffffffff00000000ffffffff0000fffff0f0f0f000000000ffffffff0000000000000303000003030000030300000303000000000f0f0f0f000000000f0f0f0ffffffffffffff8f8fffffffffffff8f8fffffffff0f0f0f0fcfcfcfcf0f0f0f0ffffffaaffffffaaffff0000ffff0000ff88ff8800000000ff88ff8800000000
  | 4, 3 => 0xff00ff00ff00ff00ff00ff0000000000000000777777777777777788888888ffffffffffffffffffffffffffffaaaa00000000ffffaaaa000000000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c000000000000000000ff00ff00ff00ff0000000000000000000000ff000000ff0000000077777777ffffffffffffffff
  | 4, 4 => 0xffffffffffffff88ffffffffffffff88ffffffff88888888f8f8f8f888888888ffffffffffffff00ffffffffffffff00bbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaaff00ff00ff00ff00ff00ff00ff0fff0f8888888888888888ffffffff8888888800000000ffffffff00000000ffff0000ffffffff00000000ffffffff77777777
  | 4, 5 => 0x55555555505050505050505050505050ffffff00ffffff00ffffffffffffffffaaaabbbbaaaaaaaaaaaabbbbaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffccccccccf0f0f0f0c0c0c0c0ccccccccccccccccddddddddddddddddfff8fff8fff8fff88888888888888888ffffffffffff0000ff00ff00ff000000
  | 4, 6 => 0x88888888dddddddd88888888ddddddddfffffff0fffffff0fffffff0fffffff03333333330303030333333333030303000005555000055550000555500005555000000000f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffff0000777700007777fffffffffafafafafffffffffafafafa0000000000000000fffffffff0f0f0f0
  | 4, 7 => 0x888f888f888f888f888f888f888f888f00000000000000000000000077777777fffffffff8f8f8f8f8f8f8f8f8f8f8f8f0f0f7f7f0f0f7f7f0f0f7f7f0f0f7f700000000ffffffff00000000cccccccc88888888ffffffff0000000000000000000000000000777700000000000077770000000f0000000f0000000f0000000f
  | 4, 8 => 0x77777777000000000000000000000000333333333333333333333333fffffffff8f8f8f8f0f0f0f0f0f0f0f000000000000000000707070707070707ffffaaaaffffaaaaffffaaaaffffaaaa8888dddd8888dddd8888dddd8888ddddffffffffff00ff00fff0fff0ff00ff00fffffffffffffff00000000000000000
  | 4, 9 => 0xf0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffffff0000000000000000fffff0f0fffffffffffff0f0ffffffffffccffcc000000000000000000000000f8f8f8f8fffffffff8f8f8f8ffffffffffff0077ffff0077ffff0077ffff0077cccfcccfcccfcccfcccfcccfcccfcccfaaaaaaaaaaaaaaaaa0a0a0a0aaaaaaaa
  | 4, 10 => 0xfffffffffffffff0fffffffffffffff0ff00ff00ffffffffffffffffffffffffffffffffffffffffffffffffffffff00fffffff8fffffff8fffffff8fffffff8ffff0000ffff0f0fffff0000ffff0f0faaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0ffffffffffffffffffffffffff88ff88ffffffffffff8888ffff8888ffff8888
  | 4, 11 => 0xfffffffff0f0f0f0ffffffffffffffff88888888ffffffff8888888888888888ffffffffffffff00ffffff00ffffff00fffffffffffffffffffffffffff0fff0f0f0f0f0ffffffffffffffffffffffffffffffffffffaaaaffffaaaaffffaaaa3333333333333333333333333030303000000000ffffffff00000000f0f0f0f0
  | 4, 12 => 0x3333000000000000333300000000cccccccccccccccccccccccccccc0000fffffffffcfcfcfccccccccccccccccc00000000ffffffff55555555ffffffffff00ff00ff00ff00ffffffffff00ff000055005500550055005500550055005500000000fff0fff000000000fff0fff0ffffff00ffffffffffffff00ffffffff
  | 4, 13 => 0xffffffffffffaaaaffffffff00000000ffffffffffffffffffffccccffffccccfffffcfc00000000fffffcfc00000000ffffccccffffccccffffccccffffccccffffffffffffffff0033003300330033ff00ff00ff00ff00ff33ff33ff33ff33f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0
  | 4, 14 => 0xfffffff0ff00ff00fffffff0ff00ff0000000000000000000000ffff00000000fffffffffafafafaf0f0f0f0f0f0f0f0ffffffffffffffaaffffffffffffffaafffffafafffffafafffffafafffffafaccccccccffffffffccccccccccccccccfffffffffff0fff0ffffffff00000000fafafafafffffffffafafafaffffffff
  | 4, 15 => 0x505050505050505fffffffffffffffff8f8f8f8f8f8f8f8ffffffffffffffff000f000f000f000fffccffccffcc0000ffccffccffcc0000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffffffccffffffccff00ff00ff00ff00ffaaffaaffffffffffaaffaaffffffffffffffffffff0000ffffccccffff0000
  | 5, 0 => 0x55550000000000005555fffffffffffff0f0ffff0000ffff0000ffffaaaaf0f0a0a0ffffaaaaf0f0a0a000000000000000000000000000ff00fffffffffffffffffffafafafafafafafa0000000000ff00fffffffffffffffffffffff0f0000000000000000000000000ffffffffffff0000aaaaaaaaaaaa0000
  | 5, 1 => 0xffffffff00000000aaaaaaaafffffffff0f0f0f0fffff0f0f0f0f0f0fffff0f0ccccc0c0fffff0f0ccccc0c000000000333333330000000033333333ff00ff00ffffffffff00ff00ff00ff00ffffffffffaaffaaaaaaaaaaaaaaaaaa00000000ffffcccc00000000ffffccccfffffffffffcfffcfffffffffffcfffc
  | 5, 2 => 0xffff0000ffffffff0000000000000000fffafffaaaaaaaaafffafffaaaaaaaaa000000000000ffff0000ffff0000ffff55555555505050505555555550505050ffccffcc00000000ffccffcc00000000ffccffccffffffffffccffccffffffff00000f0f00000f0f0000000000000000aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 5, 3 => 0xfffffcfcfffffcfcfffffcfcfffffcfcfff0fff0fffffffffff0fff0ffffffff0000555500005555ffffffffffffffff000000000000000000000f0f00000f0ffffffffff0f0f0f0ff00ff00f000f000fffffffffffffffffffffffffcfcfcfcfffcfffcfffcfffcf0f0f0f0f0f0f0f0ffffffffffffffffff00ff00ffffffff
  | 5, 4 => 0xaaaaaaaaaaaaaaaaffffffffaaaaaaaa00000000ffaaffaa00000000ffaaffaa00000000333333330000000000000000ffffffffffffff00ff00ff00ff00ff00ffff0055ffff0055ffff0055ffff005500000000000000000f0f0f0f00000000fff0ccc0fff0ccc0fff0ccc0fff0ccc0ffffffffffffffff0000000000ff00ff
  | 5, 5 => 0xffffffffffffffffffffffffffaaffaaffffffffffffffff000000000f0f0f0fffffffffffffffff000000003333333300000000ffffffff0f0f0f0ffffffffffff0fff0fff0fff0fff00000fff00000ffffffccffffffcc0000000000000000f0f0f0f0fffffffff0f0f0f0f0f0f0f0fffffffff0f0f0f0ccccccccc0c0c0c0
  | 5, 6 => 0xfffcfffcfffcfffcfffcfffcfffcfffcaaaabbbbaaaabbbbaaaabbbbaaaabbbb00000000000000ff00000000000000ffccccccccffffffffffffffffffffffffffffffffffff0000ffffffffffffffff00000505000005050000050500000505000f000f000f000fffffffffffffffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x28020041602140402802004065028020041502141404c12044105028020040002140d01c0002c0550100a0040003d4030040603c0550100a008010394040280201c00500c0d0040601540c00c02004065008010000b02140a0080002408500c0201c0601540400c02004005
  | 5, 0, 1 => 0x28020040602140402802004005028020600002140303407000055030030080700140300807038055028020040e02140a0080700008505c0200400021403008010000850100a0080002540300806024055
  | 6, 0, 0 => 0x140082a00019041800028290000f07010600014028280000904180007c0a0080e0241c6000040280209c260258000500a01c0603c1060001402802004000958000500a000090901060500a008010000508dc0005022008070001060000a008010841c04180002802080000701060001f0500a0081e001800028020740007010600014028020041b0418000501a00800064106
  | 6, 0, 1 => 0x3c008010001c0418000503b0040002c10600014008010e80b04180007c14028020e40060001f0503800801001800050370083600010600014028010d40f0418000500a008010003260003402833004000418000500a0082900032600014028010000f0c580007c0a0c0020040060002f008010b8000418000b40a008010000560000a0b0010001c0418000500a0ac0003c106
  | 6, 0, 2 => 0x1f008010380b0718000504b008010381060001402802128000418000502200849000106000040080109c2602d80007c1400c020040660001412002004000418000500a11c00024106000460280200045015800050020044402c1060004302802004000418140280200400014427000140280d004001058001000a008010fc1060000a008010f81c0418000503c0083d000106
  | 6, 0, 3 => 0x40028020045a041800164580080100010600014028020040015d8000283b00456000106000140284d154000418001180a0081e0000560000a150020045304180000c02004270980860001f0500a008520018000500a0045103c106000140001903c0b04180005002004001401060001413c4e00801041800050030000903c1060001f0500a134010018001300a00801000106
  | 6, 0, 4 => 0x1400c020041504180005022034010001060001402865004000418640280200400014637000140f002004001898000502f00801038106000140280201c0018580005c0200427098086000140280200400181800050020040017c1060001400c020a4000418000285e0040007010600014008070380b04180007c14028021740060005c008010001c0418001180a0080116c056
  | 6, 0, 5 => 0x1f050021cc0002d8000500a008720001060001402802004710418000500a1b8700001060001406802004001bd80007c0a1b8010001c60004600c02004060158000501700801000106000141b4020040004180005002004001b0106000140280d0043f0418000286b00801000056000140086a0000b04180007c14008010006960000a00801000680418000506719801000106
  | 6, 0, 6 => 0x140286e01c0004180007c0a0000903c1c600014028011e40f0418000502f03401000106000020045b02c1c04180000c0201c000701060000a008010000801580002802004780701060001402802000091dd8000500a0340e024106000140082a1c00004180007c141600200400600014034070000b04180005017008010541060007602802004001d58000500a000091d0106
  | 6, 0, 7 => 0x14028021cc81041800028020600007010600014028020008004180007c0a008290001c60001402802004001bd80007c140280201c06600014004001d00b0418000500a0cc550001060007f02802004000418001f80a0080100005600003008010007d0158000500a1e83d000106000140287c00400041800050020047b02c1060000a1e8010001c0418000280200426000086
  | 6, 0, 8 => 0x140288a00400041800050890040002c1060000a0083d2201c04180007c140280200487600003008010381c04180005086008010001060001f02802004150718000500a21400024106000141c00003c0b04180007c010000f02c1c60000a0080709c26021800210020040007010600014008830000b04180005c02004001f405600014034010380b0418000280200400070826
  | 6, 0, 9 => 0x1f050020001902d800050022440002c106000140280201c1504180007c1400c020000960001401c0003c0b0418001180a0cc01000056000460100a0080100180005090008010001060000a150020780004181404c0a0088f0400570001400c0200416041800028020042723808600014028020008d0418000500a0b0010fc1060000a008010008c0418000500222c0002c106
  | 6, 0, 10 => 0xa008011101c04180005037008070001060000a0ec010001c041800028020043a07010600014028890045b041800254940280200009600014028930000f0418001180a0083d0000560000a0cc000241c04180000c0d004000701060000a24802004000158000500a0b0011681060000a00801000080418001180a008070180560001405c020041604180007c1402802004516
  | 6, 0, 11 => 0xa008010009b0418000509a0080100010600095250020040002d80007c0a008010581c6000460280200451015800028000640f0701060004600c0200009015800264140cc0100010600014008002600b04180005003008360001060000a0a0010001c04180002801000240701060000a008070007d0158000500a008970001060001402896004000418000500a00806114106
  | 6, 0, 12 => 0x1429802004000418000501a0080108410600014028a500400041800028020040e1f405600014028a412400041800030460280200406600014028a3004000418000500a0085d0007760001428802004002858000500a28001000106000140dc020040e041800028020040027c9e60000a008070381c04180000c0201c26000056000140280227400041800028020049c098086
  | 6, 0, 13 => 0x14028af0000904180005003008000641060001402802004ae04180000c0201c272380560000c02802004001f58000502f008011e010600014028002b40f04180007c14028010180f600014008002b00b041800050ab008010001060500a008aa00010015c00050020040e2a41060000a0086a0001c0418002a00a0080100005600014028a70040004180000c010000f070106
  | 6, 0, 14 => 0x460880200400015800050b52d0010001060000a008830001c0418000500a0041503c1060001f0500a008011698000500a00801000b3600003008070001001580002801000740701060001f0502f00801001814028b2004000400570001402802004b104180007c14008070000b60001404c1200800041800050020a8010f810600014008b0004000418000280109c2603c086
  | 6, 0, 15 => 0x46028020380901580007c0a008000641c600046008070000b0158000500a0cc010181060001402802004ba04180000c0d01c270980560000a008b916c1c0418001fc0a00800064106000140dc02004210418002e0a2008010001060000a00801000081f5800030030080709c2660001402802004b70418000280222c000701060000a00801000b60418001180a0040603c056
  | 6, 1, 0 => 0x46008010380b015800050380080002410600003008010b8000418000304602802000096000020043f02c1c0418000500a008012f41060001f00c0200400071800050020004502c1060000a0c0020000904180007c1402802000bc60000a008010181c041814044b400400040057000142ec020040004180000c0201c9c0980560000a0040003c7d0158001182f00801000056
  | 6, 1, 1 => 0xa0080130c1c04180003046008010000b60001402802004c2305800028020602709808600014120020040e04180000c0709c2603c05600076028010000f0418003006e00400070106000020380902c1c04181404caf004000400570001f0500a008002b580007c17008010001c60001400c02018090418000500a2fc010001060000300801000be04181402811008ad040057
  | 6, 1, 2 => 0xa008002b01c041800028020040032410600014028020f48804180007c140280200415600014028020601504180032084008010001060000303401270260158000500a31c010001060001f0500a008010018000500a008180001060001431802004000418000300300801270266000140280231400189800050170080700010600046034010000b015800008c400400070106
  | 6, 1, 3 => 0xa008180007d0158001180a008290000560001402802000d10418000500a340010001060001f0280201c000718000280233c010181060001405c020040e04180007c140280233800600014008b40040e0418000500a0040033410600046028000240f01581402802004cc0400570001402802000cb0418003280a008010001060004602802000ad0158000286e00009070106
  | 6, 1, 4 => 0x1402802060160418000500a3540003c1060000a0080109cd40218000100a0080109c266000000240f02c1c0418000500a008010386f60001434c020040004180000c012702603c0560001405c0d00400041800050d200801000106000140bc8900400041800028af00400070106000460280200415015800118010000f02c0560001f0500a0cc010398001180a00801000056
  | 6, 1, 5 => 0x1402802004db041800050170040003c10600014028330045b04180002802004441f405600014028330780004180002802000450701060001402802004da04180007c14028023640060001400c02004210418000500a008510241060001408802360000418000000a00801000085000140bc0200406041800028d7008010006f60001402802358000418001183700801000056
  | 6, 1, 6 => 0x14028060240f0418000500a3840100010600014028022e45b04180005022008000241060001402802000e00418000501a008c50001060001405c5e00400041800028020040e27c9e60001404c4f2d4110418000500a0040037c10600014034010180b04180007c1402802004de6000140280100074041800028d7008dd0001060000a008010001c3718001180a00801058056
  | 6, 1, 7 => 0x140dc02004060418000500a008aa000106000460280235400015800050170081800010600014028e50040004180007c1400c020040060001400c0206000041800050010180f02c1060001402802004e40418000500a00801000e3600040028010000f04180000003008070000550001400c7a004000418000500200400388106000140280123c0f04180005003008011e0106
  | 6, 1, 8 => 0x1402802000ec041800010030080109c266028eb0080100010015c000500a1e8070001060004605c0200400015800118022d0010000560001f02802060000718000500a004003a81063a40a0080100010015c000287a004002f810600014028b2004000418000500a3a001000106000b802802004000c580002802004061f405600014028e70ac000418000500a00801398106
  | 6, 1, 9 => 0x1f050010380f02d8001180a008060240560001402802004ef0418000100a008010000560000300801018100158000500a0081502410600014028020600e041800050112d0010001060001f0500a008003b980005003008070381060000a008270980902180007c14028020048f60001f0500a0080700180007c14028020180960500a3b40100010015c0007c140286e0040e6
  | 6, 1, 10 => 0x143c802004000418000500a008f100010600004028020042723980005003008830001060001402833038090418000500303401038106000300082a004000418000500a00800114106000040280201c2709980002802000091f40560001400c01000740418000500a008f0000106000140286e0045b0418001180a0080123c0560000402802004260018000500303407000106
  | 6, 1, 11 => 0xf602802004000418001180a008010840560000a008002f01c0418001180a0080100008600004028020049c0998000500a01c001d01060001405c0200406041800050f50040003c10600014028180000f0418000500a008f40001060000c1180a008010018000500116c0f02c1060000402802004000418000500a0047803c1060001400c0222c000418000500a3cc01000106
  | 6, 1, 12 => 0x95028020040027d80005003008001141060004602802060000158001180a1e8010000560004600c0201c000158000500a008003e41060004602802004780158000501700800024106000140280200451041800050f51e80100010600014028023e0000418000500a008f7000106000030089c09809015800050020d80002c10600014028010387404180007c0a008010181c6
  | 6, 1, 13 => 0xc1180a008070018000300402802004006000140287a20c0004180007c14028020047b6000460280201c0e0158003f014028020040060001f028020045b0718000500a00893000106000140380903c0b0418000500a004003ec1060000000c02004060154000500a00801000fa60004600c0d004000158000304600c020040060000a3ac02004000158001180300801038056
  | 6, 1, 14 => 0x940280200400279800050030340101810600014028020041504180005002004003f81060001400c02004510418001180a0088b0000560000a0080109c260218001180a0088300005600014028020600604180003046028020040e60004602801000740158000500300807018106000000100a008010014000500a0045303c1060001402802004fd0418000500a0080e114106
  | 6, 1, 15 => 0x5003034000241060001402801018740418000500a1e800024106000140280201c5104180002802004151f40560001f0500a008ff00180002802004001f4056
  | 7, 0, 0 => 0x1f0500a008010010e7000140d00a00801000107000140280200400434107000140290c00427098107000140290b008010001070001402802128004281070000a42402004270980570001f42014028010000f700014028020040e1f41070001f05107008010000b70000a4180209c26124107000140290500801000107000144100a0a001000107001030500a00902000107001010500a00801038107000144000200427098107
  | 7, 0, 1 => 0x46028b500801000057000140280109c263a81070000a1640200427238107000144480a008010001070001f0500a1b80109c8e70000007c14028020045b60000a0080130800070107000142a00a008010001070001f0500a0080100111700014034270980902c1073a40a0080109c260400580001f04c0a008010001c7000140282800427440107000460500a034010181070001f0500a0080100005700014028020040043c107
  | 7, 0, 2 => 0x118050020040002c1070000300827098090701070001413c0a2d4110041070000a0340109d170400570001f02802060270981c7000140dc02004270001070001f028020042745c1c7001160280200400070107000140280109d1503c107000460500a008010009f700014028014502603c1070000a0080709c00070107000000500a0f40003c10600014028020602600010700014028020051300010700000118020040002c056
  | 7, 0, 3 => 0x1f050010980003c0b7000140292200427098dc7000140280200521480107000140291f008010001070000000c020049c0980560001402802374010381070004605c020042709805700014028020040047810700014028020051d470107000990510400801000107000000500a0080100032600101028d700801000107000140091b0000902c10700046008b4004270980570011a07c1402802004007001190500a03401000107
  | 7, 0, 4 => 0x12b0500a00829000107000144a80a0080100010700034028020051b000107000460500a0080100041700014028024a4010001070001f050020a80109c8e70001400c024a001000107000140080109d2702c107000140089c0980902c1070001402802158000241070001f0500a00801001267000000500a00800494106000142100209c7009810700124028020042e0001070000a0080109c001f4057001230500a0040e03c107
  | 7, 0, 5 => 0x13602802374270981070001f02802004880001c7001350500a0088b0001070001402802000be064107000144d00a008010001070001f0513302802004007000144c80a0080002410700014028024c401000107000140280209c263b01070001400c0201c27238107000144c0010000f02c1070012f07c14028010000f70001402802004004b810700000008000240b0701060001402802004ae4b41070001400c02004274b0107
  | 7, 0, 6 => 0x1f0500a008015000070013f07c1402802004007000140280201c274f81070013d0500a008010841070001406802004004f010700014008b90040002c1070013b0500a008c50001070013a0280200400070107000460280233c010001070001f0500a0080109d397000140080109c002a410700014028020040e4e01070001f0500a1b8010001070500a3b40109c260400580001400c02004264dc1070001f0500a09c8e0240f7
  | 7, 0, 7 => 0x140280d00427528107000140280209c26524107000940280200400070107001480500a00801038107001470500a008070001070001f0500a0080709c267000000500a0084a000106000140280200427518107000140280200406070107000140280200427515117000140282c00426510107000140286e0042750c107000000504800801000106000140280d004001f41070001402942008010014170001f0500a1980109c267
  | 7, 0, 8 => 0x108050021cc0002c10700014029570080100010700014028270742603c1070015607c1402802484267000140280109c265541070000a0080109c265501070001400c020042735010700014028020042754c1070001402802004005481070001f0500a0080109d5170001402802004005401070014f028020040e0701070001402802004005381070001f0500a0080153400700002530010000b0701070001452c0a00801000107
  | 7, 0, 9 => 0x1402802004000149e7000140280206027238107000990500200400580107000140295f0080116c10700014028015782603c107000140280207827098617000140082a0042750c1070015d07c1402802000097000131000a00801000107000140295c0080100010700014028010000f56c107000145680a0080100010700014028010012d03c1070001f050020a801000107001590500a00801000107000140295800426510107
  | 7, 0, 10 => 0x140280200567000107000b5008010000b0701070000a0c15f008010001070001402802005660981070001f0500a00827098ee7000140285e0049c0981070001f59414028020040070001f1000a0080109c2670001402802004274b164700014028010380f070107001630500a00801000107000140280200427588107000140285900801000107000145840a0080100010700014008011580002c1070001f0500a0000903c107
  | 7, 0, 11 => 0x1400c1100801000107000140295f0083900010700014028010000f0416b7000460280209c700980570000a3200209c260241070501328802004000400580001405c02004273501070001f0500109c8e03c0b70001f53c14028020000970013d050020000902c1070001402833098000241070001400c0d004260001070001402802004005a81070000005169008010001060001402802004005a01070013d0503c00801000107
  | 7, 0, 12 => 0x145d402004270981070001402889005210981070001402802004270997470000a008000241c040057001080500a0cc01000107001730080109c2607010700046050220080100010700014028020057221c10700099028020040007010700046028025c401000057000145c00a0040003c1070001404c0a008dd000107000140296f008010001070001402802004270996e70016d0500a0cc010001070000a008010001c5b0107
  | 7, 0, 13 => 0x1f0500a008015c8267000040280200427098057001240500a008010381070001f5f414028020000970000a5f002004270997b70001f0500a5e802004007000460500a008010fc107001470500a008010381070001402802004000402370001f0500a0082900010700179050020040002c1070001f0500a005780000f70001f0500a008270997770001402802004005d8107000460500a0040603c107000143000a00800024107
  | 7, 0, 14 => 0x1f050010000f02c107000140280200584098107001830500a008010001070001402802004006081070004602866004270980570000a0340109c000701070000005017008010001060001460458008010001070001402802004006001070016d028020040007010700000050022d0010001060001402802004000157f7000140280109c8e3341070017e07c14028020040070015d07c14008010000b7000340280109c2603c107
  | 7, 0, 15 => 0x9907c140cc0109c2670017d0500a008d9000107000000280d01c2709805600014028021c000428107000460500201c0002c107001870500a0080109c267000140286e078270981070014f0500a0087300010700046028020054d000057001860280200400070107000140042750c0f02c1070001402985008010001070001402802244010001070001f028024a0010001c7000140285e004265101070001400c0d01c27098107
  | 7, 1, 0 => 0x140283b01c27098107000140283309c8e0241070001400c0d004272381070001400c0201c9c098107000020040002c1c0400570001f0518a028020040070015607c140280253000700014028010000f1f41070000a0094000009070107000460502f0080100010700014508020a801000107000140280200589000107000140286e00427098dc70001f05188028020040070001441d6900801000107000460500a0080e024107
  | 7, 1, 1 => 0x1900500a008010001070001f02802004273501c70000c07c0a008010001c70000a008010001c0418f70000a00801598261f40570001402802638010001070001402802004d4000107000140dc0209c26024107000140280109d4a03c1070001402802004276341070001419c02004270998c70513202802004000400580001404c0a034010001070018b0500a008000641070001400d0700801000107000140280200400040427
  | 7, 1, 2 => 0x25c4010000b0701070001402802004000419370009507c14028020040070000a0080109c260717b700014028a409c260241070000a00827098091f40570000007c14028330040060001400c0109c261d01070000209c700980b0701070004b0080109c2607010700014008016482602c1070001f0500a0340109c267000140280d060270981070001f5f414008010000b7000140282c0059109810700014028016442603c107
  | 7, 1, 3 => 0x1f66014028020040070001400827098092a410700014008ce09c2602c10700014028dd0040003c1070001f4f41406802004007000140280200400041977000001fc0a00801000106000460280209c00024057001960500a0080109c26700014028020040e041647000140280209c26114107000140282801c27098107001240500a0340100010700014654020040002c1070001402811004004981070001f05002005940980b7
  | 7, 1, 4 => 0x7c0a008010001c60000a508c800801000107000140297c008000241070001466c020000902c10700046050020040e02c107000000500a008010006f600014210020051b0001070001402889530010001071180a04402004000400580019a02802004000701070001f0500a008012702670001402999004270981070001402802004000409e700046028020040004005700014028020609c0981070001400c010980003c107
  | 7, 1, 5 => 0x140280200400680107000143c802004270981070000a008010001c0419f700014028010000f4e0107000140280200566110107000140280200427678107000460500a034000241070001f0500a0080109d157000140280201c273501070001402802004006741070001f0500a008014502670000007c14028020f40060001402828004272381070001f02811008010001c70018b0500300801000107000140280267001000107
  | 7, 1, 6 => 0x14f028010000f070107000141615f008010001070001402802005a5000107000140280200427098dc70001402833005780001070001f48c14028020040e70001f0500a00801001a47000140090209c2602c107000144100a00801018107000140280268c01000107001a20500a00801000107000140283b09c261241070500a0080100010014a180001402802005a10001070001400c0222c270981070000201c270980b070107
  | 7, 1, 7 => 0x1402802364006a81070014f0500a008010003270001402802004276a410700014028026a0270983270001f050024c0010000b70013b0500a00800024107000000500a0043f03c106000140280d01c260001070014807c140295f0040070001402802005200001070004669c0a00801000057000000500a1b80103810600014028a46982709810700002004270980b1f40570002f0080109c260701070001404c0a2d402038107
  | 7, 1, 8 => 0x1402802004006bc107000140e00200427098107000146b80a00800024107001ad0280200400070107000140bc02005ac0981070001f028020040e0701070000c1180a0080109c2670001400c0709c2603c107000140285e004001f4107000a20280200400070107000040280200427098107000460080109c0002c057000144580a008010fc107000000500a198010001060000a009ab00019070107000140286e17427098107
  | 7, 1, 9 => 0x1f02907008010001c7001470500a008010841070001400c0109c8e03c1070000209c000240b070107000460500d0040002c1070000a005940980f0701070001f0500a008270742670001402802004261ec107001a702802000090701070017d0500a0f40003c1070017d028010000f070107000144100a0040e03c107000146cd690080100010700014029b2008010001070001f051b102802004007001b00500a00801000107
  | 7, 1, 10 => 0x1402802004006d4107000140281809c2603c107000141200200427000107000142e00a008000241070001400c0d0049c0981070001402801098001d0107000140280109d3e03c1070004600c020040007010700014028026ac002f01070014f0500a0080006410700046028020051b0000570500a0080100010015b480001404c0a0b0010001070000c0500a00801038107000000500a0380903c10600014028023d027098107
  | 7, 1, 11 => 0x13d051ba008010001070001402802004276e41070001f0517002802004007000146e00a008010001070000a0091b00009070107001180280200400070107001240500a0040003c107000140286e005ab00010700000050020040602c1060004602802004276dc0570013b050020040002c107000140094c0043f02c107000144580a0080116810700014028020042e03810700014028026d801000107000460500a1b801000107
  | 7, 1, 12 => 0x147040a00801000107000460500a0000903c1070000a1500201c27098107000140280200427099c07000146fc0200427098107000146f80a21401000107000140082a005ab000107000140288900426000107000140280109c266f4107001bc028020042709805700014028012200003c10700014029bb00801000107001350500a008000241070000a0089c098090701070001f11814028020040670001f028010980003c1c7
  | 7, 1, 13 => 0xd004270980b0701070001413c0a0000903c10700014028020040071410700046028020042709808700014028280049c09810700014029ab0000903c1070001402802004277101070000a008010381c0409e70018b02802004002f8107000145cc02004270997b70000a224010b827098107000140280709c261d010700014069c30042709810700014029c2008000641070001f46414028020a400700000050010380f02c106
  | 7, 1, 14 => 0x1402802005cd098107000140280200427099cc7000140280109c8e1d010700014028020000927c107000140280200400041cb7000140082a005ca098107001c90500a00801000dc70017d0500300801000107000460280209c1d09805700108028021cc0007010700014028070980003c1070013d1180a008010000570001402802005c871c1070001402802005c609810700014028025300130c107001230500a00801000dc7
  | 7, 1, 15 => 0x14028020000974010700135050020040002c107000140280200406040057000020049c0980b0701070000a008011580007010700014008b400427000107000140286622c270981070001402802005cf0981070001f0500a008010007d7000460500a008010001070001402802738000241070001402802060001f410700014028020049c3501070001400c02005940981070018b0500a00807000107000460500a00829000107
  | 7, 2, 0 => 0x14029d90080100010700046050010000f02c1070013202802004000701070013d028020000907010700014028020a5d80981070001f0500a1780109c26700014028020040075c107000140285e0602709810700014029d600801000107000147540a008010001070001402802750270981070001f74c14028020040070001f0500a0080109d4a7001d2028020042709810700014029d1008010001070001405c0200427000107
  | 7, 2, 1 => 0x1f0500a008dd004007001790280200400070107001dd0500a00801000107000140280277027098107000140083609c2602c1070001400c012702603c107001560500a0082750c107000140288900427238107000140280200400041db700014005ab0000f02c107000140299b008010008270001f0280109c8e03c1c7000460500a00801054107001da0500a0080100010700000028020040027c9e60500a2d40264826040058
  | 7, 2, 2 => 0x14008017380002c1070001413c0a008013081070001402802005e40001070001402802004d4510107001e30500a00870098107050b8028020040004005800014028b57880100010700014028020042678410700014008010000b27c10700014008017802602c107000140280277c7000010700014028330a42709810700014028020045b0701070001402802005de00010700046008270980902c05700014028010380f040057
  | 7, 2, 3 => 0x12b0500300801000107000460280201c000701070000a0cc0109800070107000147a40a0080100010700014028027a027098107000140280233c000241070001479c0a008010001070001402802005e600010700014028020040079410700014028d700801038107000140280709c8e03c1070000a008010001c0418c70001f028010000f0701070001f0500a0080100138700014028010010a03c1070001f0500a0cc0109c007
  | 7, 2, 4 => 0x7c14028020043f60011902802000090701070001402802004270006f7000141200209c260241070001402802004277b4107001190500a0ec010001070001402802004007b01070000a0080109c26070107001eb0500a0040003c1070001400c02004270998f70001402802000097a81070000a008010001c040a170014f0500a008700001070004605037008010001070001f53c0a008010001c70001402802308002b4107
  | 7, 2, 5 => 0x1469ca2008010001070014f0500a1b80103810700014028020041500010700014788022d0010001070001402802004007c41070001402802004007c0107000460280200427528057001240500a008011e0107001ef0500a008010001070001f050030080709c267000952500a00801098007000000500a008012b8106000140280109cd403c1070000c0500a0040003c1070004602802004001f40570001f051ee02802004007
  | 7, 2, 6 => 0x14008270992502c1070014f0500a008070001070000a0082909d400701070000a65402004000701070001402801000be03c107000147cc0a008010001070001f02802005940981c70001f0500a008000641070013d0500a0086a0001070001402802005940986f7000460299b008010000570016d0500a008010006170000a0080164826070107000147c80a008010001070001f5f40a008010001c700014028010b80003c107
  | 7, 2, 7 => 0x1f0500a0081809c2670004600c02004260000570001f0500a0080109d3e70001402802004007d0107000000500a0b0010001060004602802374010000570500a045e2004000400580001402802004441f410700014008cf0040002c107000140280200520510107000000500a0a40003c1060001402801270261d01070000007c14028020380960001f050030080109c8e700014029b3008490001070000a150020049c098107
  | 7, 2, 8 => 0x1f0500a0085509c26700014028020055e480107000370080109c26070107001350500a008010018c70000a0040003c1c0409e7001fa0500a00801000107001f90500a008010001070001402802000095801070001f49014028020040070001f0500a0094c0040e70001f0500a7e00109c2670001402802004007dc1070500a0080100010015f680000a66c020000907010700046028020040e070107000147d40a00801000107
  | 7, 2, 9 => 0x1405c0209c260241070001402802004007f41070001469c0a0080101810700014008b409c26024107000952500a0080109c8e7001230500a0cc010001070001f0500a00801220007000140295f008010fc1070001402811008017a810700014028890049c0981070001f0500300801000107000460500a00801058107000147f00a00801000107000147ec0a00800024107000140f01100801000107000000503c00801000106
  | 7, 2, 10 => 0x140295f0080e0241070000a16402004270997f70001402802808010001070020107c140280200400700014028072702603c1070001f0504f028020000970001402802004278001070000200427098a90701070001f0500a00427098cd70001f0500a009ab0000970004600c0201c270980570000007c14008010380b60001f0500a2d4020040e70001f11814028020000970500a7fc02004000400580001402802001fe024107
  | 7, 2, 11 => 0x1f0500a0cc270980970001f050030340109c2670001402802004008201070001402802004000420770004602802004274f80570001404c4f2d40200010700014004270980f8181070000a00a05004000701070000a70c020040e0701070001f0500a00801001647000144100a0081e000107001c902802004000701070004600c0200427238057000952500a00801000107002040500a008010001070001402a0300801000107
  | 7, 2, 12 => 0x30080109c26158107000140280109c26828107001ae02802004000701070009502802004270989f7001241180a008010000570001f11814008010000b70001400c0209c261141070012b0500a008070001070000002802004060701060013b02802004000701070000a0094c0043f07010700014028af00400040057001471180a008010000570004602802060270980570001f8241402802004007000760283300427098107
  | 7, 2, 13 => 0x14604020a8010001070001402a0f008010001070001f050d30080109c26700014028020060e098107000460500a008360001070001f05013028b5008007000140288b09c2603c1070001f0500a00801038057000148340a008010001070001402802004008301070001f05003008012702670004600c02004000400570009505094028020040070014f0500a034010001070001f82c14028020040070018b0500a0040003c107
  | 7, 2, 14 => 0x14029e200801038107000460280201c260000570000a35de200427098107001230500a008b9000107000140286609c2602410700108050010000f02c1070001f0500a0080709c8e7000b802802004000701070001f0500a008700001070001f0504f02811008017000148440a008010001070001f0500a0080109d2c700014840020040002c107000146180a0080100010700014098000240f02c1070000007c140286e004006
  | 7, 2, 15 => 0x1f0500a0080700010700014028af004272381070001402802004270997b70004600c0d00427098057001350280200400070107000000500a1e8010001060013b0500a00801000627002130500a00801000107000140280284801000107000140080109c2602c6f70001f0500a0080109cd470000c07c14028020040070001402802060273501070001402802534000241070000005003008070001060000c118030080109c267
  | 7, 3, 0 => 0x2170500a008010001070001f0500a0086a09c267000148580a00801000107000140280209800114107000000500a008180001060001409c8e0240f02c1070004600c020049c0980570000007c14028020a40060000a0083609c260701070001402802004008541070004f028010000f0701070001f0500a530010000f700014028020045b8501070001416002005210981070015607c14028020040e7001080500a008ce000107
  | 7, 3, 1 => 0x14120020040086810700014028020045b040057000140280109c263ec107000140280200400864107000460500a00800064107000460280201c272380570000a00801001d00701070001f02802004000709e7000460282800427098057002180500a008010001070000005003008010381060004602802004274b00570000007c140040003c0b600046028024a00100005700014008015340002c1070001f0509402802000097
  | 7, 3, 2 => 0xc1180a00801098007000460280201c0004005700014028020040087c10700014028020021e024107000146200a008000241070021d0500a00801000107000000500a004003341060004602802004273500570000c0500a008010009e70000c1180a008010000570001402802004061f41070001f0521c0280200400700014028ed00427098107000140280209c2686c107000952500a004270980f7000140282c00427000107
  | 7, 3, 3 => 0x1f88814028020040070004600c0109c2603c057000000500a0cc000241060000005003034010001060001402833004274401070001f0500a004270987470001416002530010001070018b0500a1e8010001070017d0503c008010001070001f051a7028020040e7000140290900801000107000140280209c8e1141070000a008010001c884107002200500a008010001070009907c14028020000970001f0500a00807270267
  | 7, 3, 4 => 0x1f0500a09c700980f7000000500a008010e81060000c1180a0080709c2670004605017008010001070001402833530010001070009507c14028020040e7002250500a008010381070000a0084a09c260701070013d0501a00800024107000480080109c260701070000c0100a0080109c2670000a008270980927c9e70001402802006244dc107000460281100801000057000001180a008010000560001402a2300427098107
  | 7, 3, 5 => 0x15d07c1402802005ab70000c1180a0080109c8e7000000500a0a0010001060000007c0a008010381c600014028028a001000107000000100a0080109c266001240500a2240100010700014028020040e0409e700046028020040e0400570001f0500a0088b09c267002270500a008010001070001402802450260241070001402802898010001070000a008010001c04063700014008010021e02c1070001f62c1402802004007
  | 7, 3, 6 => 0x22d00109c260701070001402802004278bc1070007f02802005ab0001070000c1180a008010001070022e07c1402802004007000460280109c261d00570001402802004278b410700014028023382749c10700014028020043f0701070015607c14028010000f70022c0500a0080100010700014028020062b000107000140286e0a427098107000460280201c9c09805700014028028a826024107000140280200629000107
  | 7, 3, 7 => 0x13b02a10008010001070001402802038090701070001469c0a0080116c1070001f4f414028020040e700046028020042e000107001240500a008010181070001f1180a008010001c70001400801001a402c1070001457c02004002a41070001f8c414028020040070004f1fc0a00801000107002300500a00801000107000144d80a0040003c107001470500a00801018107000146f80a0cc010001070000a5f00200400040057
  | 7, 3, 8 => 0x140280200637438107000148d80a008010381070001f0500a0080109a357000140283300400040057000460280222c2709805700014028010000f8d0107000460288900427098057000140283000801000107000140280d078270981070001402802004008cc1070001404c0a0040e03c1070018b1180a008010000570004602802004002f81070001402802004008c810700014028022702611410700000050030040003c106
  | 7, 3, 9 => 0xb802802004000400570000a008010001c0423a7001080500a008004941070001402802004008e4107000140a4270980f02c10700014028020f4000400570001402802004008e0107000460280709c2603c05700014028335c4010001070001f02833004270981c70017d0500a1e801000107001080500a008012041070000a008010001c040617000140280200487850107000460500a00806024107000140080109c263f8107
  | 7, 3, 10 => 0x7c0a0040003c1c600014028010000f0409e700046028010000f040057000140280200400041b470001402802004008ec10700014028270984503c10700014028022e4008501070001402802338270981070009507c14028010000f7000000500a004001d0106000140283301c270981070009402802004270989e70001402802000091f4107000460280109c8e03c0570001f029c3008010001c70000c1180a00801270267
  | 7, 3, 11 => 0x50b52d00109c26040058000141780109c2602c107000140280224c010001070000a008010009f0400570001402802514d50001070013505067008010001070001402802004008f81070001f0500a1b8270980970013d050380080100010700014028028f40100010700101050020040002c10700014028028f0010001070000a0080109c261f4057000000500a224010001060001400c0209800024107001560280200400070107
  | 7, 3, 12 => 0x1470500a00800024107000140280209d3e02410700148050020040002c10700014028020042709a40700046028012702603c0570001400c0209c8e0241070001f0500a2d411004007000144100a0080116810700014028020063f00010700123050010000f02c1070000007c14028020001960001f0500a00801001aa7000000500a01c0003c1060000c1180a004270980f70015d0500a008018781070017d1180a00801000057
  | 7, 3, 13 => 0x140280200400910107000140295f00800064107000950280200400070107000000500a008002601060001402802220000241070012b1180a008010000570001f02802098000241c700014028330049c09810700046029e2008010000570001f050270980903c0b70018b0500a00883000107001bc0500a008010001070001490c0a008019081070000007c1400c020040060001469c0a0083d0001070001402a4100801000107
  | 7, 3, 14 => 0x1f1180a00801000057000140280200400041f670001402811788010001070001f0280209c8e0241c700014028020040091810700014028020040027c1070001f0500a008270984570000a008018a8260701070012f07c0a008010001c70000011803008010000560001400c0d09c2602410700014028029140100010700147050020040002c107000460500a008010841070013d06802004000701070001f4200a008010001c7
  | 7, 3, 15 => 0x140dc020d827098107000140280200566350107000c0028010000f070107028118400200400040058001240500a0080116c1070001404c4f0040003c1070000a0b00109c260701070001f02802000090701070001413c0a044020241070000a008010012d07010700014028020040004247700014008cf0a8010001070000007c14028021c00060001402802038090400570001402802004ae0001070001400c0227026024107
  | 7, 4, 0 => 0x1f0500a0085209c267000140280292c010001070016d0500a034010001070001f0523602802004007000149280a008010001070001402802006490001070001402802000be02410700014028013080003c107000460280209c261140570500a2d40237400040058000140280209cd40241070000c0500a008000241070001f6c014028020040070001f0500a008010017f70000a0080109e480701070000007c140280201c006
  | 7, 4, 1 => 0x460500a008180001070001405c0200427098107000143a40a008010001070504f028110080104005805013028b500800040058000001180a008070000560001f028022e4010001c70001404c02004007a8107000460500a1e8010001070000a16402005ca0981070001400c020a427098107000460500300807000107000460500a008011e01070001402802004000424c700000050000240f02c106000460280207827098057
  | 7, 4, 2 => 0x18b0500a008000241070001f028270980903c1c70000a008010001c0424e7000001180a008010380560000a0080109c260200570009507c4602802004007000149340a0080100010700014028eb0080100010700046050030080103810700014028000240f040057000000500a008001141060001402827098091d01070001f2500a008010000570001402802000ad0400570001469c0a0080e0241070001f1181402802004007
  | 7, 4, 3 => 0x140280200426054107000460500303401000107000170080109c261f4057000000304602802004006001230500300801000107000149400a00801000107000140040003c0b04005700014028022e4010381070001f028020a4270981c700014028020040027c7d7000140280293c0100010700014028020a4000400570007e0280200427098057000030080109c261f40570017d028020f4000701070004602802004000409e7
  | 7, 4, 4 => 0x1494c0a00801000107000142880a0040003c1070000a0080109c260201070004602802004279480570001401c270980f02c107000460283300427098057000460100a0080109c26700014028025c401308107000000500300801018106000140280209c26234107002510500a008010001070500a04402004c2040058000145c4010000f02c1070017d0500a008012201070001f004270980f02c1c7000140280200019070107
  | 7, 4, 5 => 0xa0080109c2627c9e70000a0080109c2626c1070000a0080109c8e1f405700104028010000f0701070004600c0209c260240570004602802004060400570001469c0a008290001070004602802004c20000570000a0080709c261f4057000140280225c270981070009507c94028020040070001f48c0a008010001c7000149500a00801000107000460500a008070381070001f050940280200400700014028334a001000107
  | 7, 4, 6 => 0x460500a0088b0001070000c02802004270987d7000140280200426964107000460500a008830001070000a008010001c960107002570500a00801000107002560500a008010001070014f0500a00801000dc7000140049c0980f02c107000a80280200427098057000460500a004001d0107002550500a008010001070000a008010007d04005700014029e2008000241070000a00801000be0701070000a008010b800070107
  | 7, 4, 7 => 0x14028020040e27c1070500a2d411004000400580001402802000090409e70004602802000090400570001402802004001f41070009507c14028020000970001402802354000400570000a0080109c260207d7000460280209c8e0240570016d0500a0a001000107000030080709c260400570000a00801270261f4057000000500a008011441060001f028020040027c1c7000149680a00801000107000000500300800024106
  | 7, 4, 8 => 0x1405c0201c27098107000149740a008010001070001f5e414028020040070004602802270260240570001f05c02004270981c70025c0500a0080100010700014028020042e0fc1070001400c025c4010001070000c1180a00827098097000140285e008010001070001f00c02004270981c700014028b50080056c1070001400c02004000400570001402802004151f41070000007c0a008000241c60025b0500a00801000107
  | 7, 4, 9 => 0x46004270980f02c0570523602802004000400580004602802004270980570000a0081809c261f40570001f0280201c270981c700014028020040e85010700014028020048f040057000140280201c0004005700014028020065e0001070001f028025c4010001c7000140280200019878107000000500a008930001060001f02802004000700570001402812008010001070001402802060270981070001402802004274f8107
  | 7, 4, 10 => 0x25f07c1402802004007000000500a008010541060001469c0a00807000107001231180a008010000570000002802004270980860001f69c0a008010001c70000c0500a008010001070001402802308000241070001f051ae028020040070001402802530012b810700014028020040e4981070001f0500a0094c0043f700014028025c4dd0001070001f0280200400070107000460500a008001141070001405c0d00427098107
  | 7, 4, 11 => 0x14028023740123c107000001180a00800024056000460500a00801144107000140280201c001f41070001f02802004000707d7000460500a008070181070001405c5e00427098107000149800a008010001070001402802060010001070000002802004001f4056000140280109c261d0107000141f80a00801000107001470500a00836000107000001180a00801018056
  | 8, 0, 0 => 0x14028020042709a4604200098c1402802004270981080001402854008010994404200011814008270980902c1080001402802004270989f04200000930004270980b0701080014f0500a41c02004000420000500a41c02004009881080012f07c0a0080109c26072000000140280146c0003c10700000118030080109c26015c000500a008015e0007f81080000a0080109c260726104200007e250500a0080109c26800014029810080109800042000052430280200400040058
  | 8, 0, 1 => 0x1f0500a0080109c2627a00007c460280200427098058000000500a004276dc0f041c00051040280209944024108000000000a0040003c1c0418001180a0080109d1704005800014028020066509c260420000500a0080109c2699010800014029c3008010994404200007e4302802004270981c80016d0500a0080109c8e04200000014028012702603c107000000515f008010000b041c000517013c0a008010001080000007c140280200400015c005201f0500a00801099448
  | 8, 0, 2 => 0x1404c0a0080109c263720000500a60402004274e4108001230500a008010001c0420000500a9a802004270981080000007c14028025c401001c0002802004260009f07010800014008cf0a80109c260420000001f0500a008271c026700014028029a4275e026042000000140280209c262b01070014f0500a0080109e6804200007c14029420080109c26800014028020042709a670420000500a0082909c260404180011911814028020040004200053c140280200666098108
  | 8, 0, 3 => 0x26f0500a0080109c2604200005002004272380b040058000140280109c0003c1001600053c14028010980003c108000140080109c2602c10592000000149b80a00801000107001a207c14028020042709a0000526d02802004270981080014f0500a0080109c261de000051422100200427098108001190500a0080176026042000000149b00a008000241070000a0080109c2656c1c042000000140286e09c2602410700014028020042709a6b04200002802004270992d070108
  | 8, 0, 4 => 0x2710500a0080109c26042000028029c00109c26070108000460500a0080109d4a042000050a20280200426000108000140280200578000100160000500a1b94c004270981080001f05013028020042651200005104028270980903c1080001402802004272381063e0001181402802004001f4108000004ac140280200400041c0007c0a00827098090701080001457c020a8010980004200000014029e200801000107000142880a00801000100160000500a008270990a024108
  | 8, 0, 5 => 0x14028110080100010306000051160280200426510108000000001402802000190418009d0140280200427098108000000500a0080100010305c0002802004270981c0416b800014028020042709a21042000464140283300427098108000460500a1780109c26042000000149cc0a00801000107000000500a00801001aa041c003000a004270980f070108001eb0500a00827098090420000500a008019c8270981080001f0500a00928004000420000526c0280253001000108
  | 8, 0, 6 => 0x140082a5300109c2604200007d2305002004270980b80018b5f41402802004000420000500a00a75004270981080500a2d402374270981001640007c0a0080109d780981c800014028020042709805506000051a70280209800024108000000500a0080109d53041c000015607c14028020040070000c0500a008270980904200007db00500a0080109c268000460500a66c020040004200007c1402802004270997f80000007c140280201c27099c000500a35c0200427000108
  | 8, 0, 7 => 0x148d81302802004000420001181400c02004260001080001f050130280109c2603e00000014028b504401000107000149dc0a0080109c260420004201469c0a00801000108001480500a0042709a1a0420004640a0082909c26070108000147ee6c028020040004200000014008265100902c107000149b00a2d4020040004200005104028020a4270981080012302802004276dc1c0420000500a0080109c269d8108000140295f00801000100160000500a008ce00427098108
  | 8, 0, 8 => 0x14028024a00109d450420000500a57c025c401000108000001180a0080109800015c00052780280200427098108000140280200427098105ee000051160282c004270981080001f0510402802004270020000500a57c0209c70098108000144580a004270980f04200007c0a57c02004270981c80001f0080109c2602c1c0420000001402802005660981070000a0080109c8e27c1c04200005002004270990a02c10800014028020064909c26042000000144d80a00801000107
  | 8, 0, 9 => 0x14029b300a7b09c260420000001f0500a00827000097001080500a0340109c260420000515f0082a004272381080001f0526c0299b0080109a0004100a008010980007010800014028020042e09d430420000001404c0a008010381070001402a7a0080109c2604200053c140280109c8e03c108000140094c004265100b0420000000005003008010001060016d0500a0340109c260420000509402802004265101080001f05236028020042709a0000500a9e40200427098108
  | 8, 0, 10 => 0x14028021cc270981c0420004640a0080109d400701080001402a7c0080109c260420000280209c260241c0409e80001402802004270981093200007c1402811008010001080000007c140280200400041c00050a20280200427238108000000500a008010013c041c0048c0a00801099440701080000c05002004270980b0420000001409c260240f02c1070000a0080109c260707d0420000001402802004008d0107000140294c0042750c0f0420004040a0080109c26070108
  | 8, 0, 11 => 0x1180a0080709c26015c0007c0a008b9004270981c8000004200a008010001c041c000514c004270980f02c108000142500a004270980f042000051a70280209c8e02410800014028022e40109800042000050b5008010994402c1080001f0500a0094c00427002000050020042e09c2602c10800014028020042709a7d0420000500a57c0201c2709810800014028023740109e520420001181400c0201c270981080016d0500a00801270260420001180a0080109c00070108
  | 8, 0, 12 => 0x460501302802004000420000001f051a702802004007001230280109c2603c1c0420001181400c02004272381080014f0500a009a809c260420000500a00826510090400580000a008dd004270981c0420000500a1b80109c2604005800014028020042709a80042000000140082909c2602c107000148700a008270980904201404c0a2d40209c260400590000a0094c004260001c0420000500a0080109c269fc108000000500a00a7e00400041c000518890c0a00801000108
  | 8, 0, 13 => 0x1350500a0087309c2604200051c460500a008010001080001f11814028020042709a00011814028020602709810800014028020042709a8404200000046028020042723805700014028020040027c1c0420000500246c271c02602c108000143a40a0080109c260420000501302802005ab000108000460500a0080109d3e0420000001f05002004270000b70001f0500a2d4020042700200002802a0c0109c26070108002820500a0080109c260420000500a0080109c26042818
  | 8, 0, 14 => 0x14029952d40200400042000264140280109c2603c108000002541f0500a00801001c00002250500a008010001070014f5f414028020040004200007c140290700801000108000140280209c260251c0420005200a0080109c260701080000007c140280d00427099c004f41402802098000241080001f2500a0080109c26016000490460500a00801000108000000500a0340109d17041c004100a0080109c8e07010800002004270980b0701027a0000500a0080173800070108
  | 8, 0, 15 => 0x500a0080100010279c0000046028020040004005700014028022e40109c8e0420000524302802005140981080000a70c02004270001c0420000024302802004000701070001402802005210981c0420002541f1180a0080109c2680013d42014028020040004200048c144100a00801000108000149340a0080109c260420000000a00827238090701070014f0500a00801650260420000500a09c260240f040058000000500a0082709845041c00052850280200427098108
  | 8, 1, 0 => 0x140280293c0109c2604200007c14028010980003c10800014028020a427098100160000500a0082909c2643810800014028020042709a870420001180a0080109c260409e80000a0094c004272381c0420000528602802004270981080000007c1402802004276ddc00000000500a00870000106000000001f02802004000718005b4140280109c2603c1080000a0080109c260701093a0000518802802005780001080001f77414028020042709a0000001f0500a00801270267
  | 8, 1, 1 => 0x1080500209c260240b04200053c1430002004270981080014702802004270981c0420000500109c2603c0b0400580001402802004270989f1f60000500a0080109e8a09810800014028020042709a89042000a20140280200427098108000140080109c264700b04200007c1402802004270000580001f0500a150020042709a000051ae4100a00801000108000460500a0080709800042000000140280200427098dc700014029070080109d45042000464145cc0200427098108
  | 8, 1, 2 => 0xaa2c02004270981c04200007cc002802004270981c8000140280200592098100160000510402802004000701080012402802004270981c0420001181400c0d0042709810800000000140280201c00041800000140e0020042709810700000030460280200427099c00050c002802004260001080014f0500a1b8270980904200007c144100a008270980980014f0500a009300040004200046814028020042709810800123050030080109c2604200000002004272380b070107
  | 8, 1, 3 => 0x5013028010000f041c00118140283b00427098108000460500300801270260420000528d02802004270981080012b0500a008d809c260420000500a004275142603c108000000500a008000241c041c000001f4f41402802004007001240500a008016b0260420004bc140280109c2603c108002090504f0280200400042000050d70080109c2602c1080000048c14008010000b041c000500a0080109d27a301080001402802004275010e0420000000a008015e000070107
  | 8, 1, 4 => 0x460500a0080109d2c0420000280109c2603c9f070108000460500a00928004000420000500a0082777c2602410800000052360280200400041c000500a0094c004000701080001f0500a004272380f04200048c140280200400850108000950500a0080109c260160000500a0080109c26a3c108000001180a0080127026015c000500a57c02004276dc108000144581302802004000420001180a0082709809070108000140295f00801270260420000528e0280200427098108
  | 8, 1, 5 => 0x14028b5008010001c04200002802004272381c0400580000007c14008270980902dc00051b30080109c2602c1080013d0500a008015e00004200078c1f0500a008270980980001402a0f00427099380420004641402802004270997b80000a005ce09c2603c1c0420000500a0080109c8e040a180017d0500a00801001aa042000050030080109c26070108000460500a0080709c8e0420001181402828004270981080015607c140280200427002000050670080146c27098108
  | 8, 1, 6 => 0x48c14028020045b041c000500a0080109c2604291800000050030080109c00041c0007c142500a0080109c26800014028334a00109c26042014028d70080109c26040059001230500a00801000100160000500a0080109e90098108000460080109c2602c1c0420008c4140080109c2602c1080001494c0a0080109c26042000118140280200427350108000142880a004270980f0420000500a008015982709810800000050020040002c1c041c005741f0500a00801000108
  | 8, 1, 7 => 0x140082a0051b09c260420002541f2500a0080109c268000460500a0440200400042000000460500a00801000107000000286e004270981c041c001181400c0109c2603c1080001402802005ab000be04200004c0a2d40209c260701080000aa4802004270981c04200007d2302802004270981c80001402802004270013c042000029c30082709809070108001230500a0080109c261be0004d41400c020042709810800000050020042709869041c00050020042777c2602c108
  | 8, 1, 8 => 0x1490c0a0080109e620420000500a008010001c0400580000a604590080109c2604200007c140280209c260240580001f051a70280200427002000558140280253027098108000146b80a0080109800042000000020a80109c26070107001040280109c2603c1c0420000001402802005d80981070001490c0a00801000101d6000051a7028020a42709810800014a4c02004270980b042000000460280109c2603c0570000a0080109c264281c04200007d7d0500a00801000108
  | 8, 1, 9 => 0x12b0500a008270980904200002802004270987d0400580001402a960080109c2604200000014028540080100010700014029e20082709809042000118140280201c9c09810800014028025c4010001c042000028020042e09c26070108000000500a4a0010000f041c000500a008271c02607010800014028b9004270980f0420000500a0080109c26a54108000000500a0080109e94041c004201404c0a00801000108001470280233c0109c260420000300a0080109c26070108
  | 8, 1, 10 => 0x1f05002004270980b016000118140280109c261d01080014f0500a0081e09c26042000000144100a008000241070001402802004270001027a0001180a0080109c0004005800046028540080109c260420000500a00a99004270981080001402a980080109c2604200002802004270981c0429780000002802004270981c041c00954140280200427098108000140051b09c2603c0b04200000014029c30080100010700014028023382709a8c0420000014807c1402802004007
  | 8, 1, 11 => 0x460500a004260000f0420000500a0080109c26984108000144100a0094c0040004200002802004270981c9601080001402802a0c015e000042000051ae0280200427238108002570500a0080109c260420000500a00a9b0042709810800014029ff2d402004000420009581402802004270981080014f0500a0080109c263720000000109c2603c0b070107000140280201c270981c0420000280246c271c0260701080029a0500a0080109c260420000001f02802004270001c7
  | 8, 1, 12 => 0x51160280200400041c00a741402802004270981080021c02802004270981c0420004ac140080109c2602c1080026c0d00a0080109c26042000051040280200400580108000460500a0088b09c26042000051b10280200427098108000000500a0080130800041c001181402889004270981080000007c1404c0a00801001c0069c0a0080109c8e0701080018b1181402802004000420000500a0080109c26a701080001f0500a0080109d4509a00048c140280200572098108
  | 8, 1, 13 => 0x140280209c260253c0420005581f05002004270980b8000140280209c000241c0420004204602802004270980580012305002004270000b042000a7c0a0080109c26070108001350500a0080709c2604200007c0a0080109c2627c1c8000149680a0080109c260420005b4460280200427098058001350500a1980109c2604200005104028b50080100010800000050030082709809041c000500a008010980027c10800123051a7028020040004200002a9e0080109c26070108
  | 8, 1, 14 => 0x1402aa10080109c260420004ac0a0080109c2615810800014028020042709aa00420000523602802004270001080001f050a2028020042709a00074c14068020042709810800014028029c00109c26042000490140bc02004270981080000a0080109c264701c04200007c1457c020a80109c268001010501a0080109c2604201404c0a00801098000400590001404c0a004270000f04200000000050020000902c10600014028020052109810016000118140280709c2603c108
  | 8, 1, 15 => 0x4690c0a0080109c260160007241402802004276dc108000460280200427514260160009800a0080109c260701080001469c0a008010001c042000001230280200400070107001881d80a0080109c2604200007c1469c0a008270980980016d0500a0a00109c2604200007c14028020042750c108000146f90402802004000420000500a0080109c26a88108000460500a004272380f0420000014f0500a00801038107001230500a0080146c000420004200a0082709809070108
  | 8, 2, 0 => 0x13d02802004272381c042000000140280200009040057001080080109c2602c1c0420000500aa900200427098108001030297c0080109c260420002541f0500a00827098098002250500a00827098090420000500a1b80109c264e010800014029580080109c26042000052a30280200427098108000140280209c263541001600051c140295f00801000108000140280233c010980004200007c46050030080109c2680001402802004272389f04200005002004270980b4f0108
  | 8, 2, 1 => 0x1f0500a008b90042709a000118a20280200427098058000005b4140280200400041c000001f0280209c260241c70000a6cc02004270981c04200096c14028020042709810800014028020049c0981c0420000500a60402004270997f8001190500a0080109d400420000500a00827098090409e8000460280209c260241001600053c1402802005ab00010800014028020051b0001c0420000500a0080109c261f4108002430280209c260241c04200053c460500a00801000108
  | 8, 2, 2 => 0x1402802aa40109c260420000500a1780200427098108001350500a0080146c0004200000014008010000b04005700014028b500801000100160000500a0080109ea80981080000a0080109ddf0981c0420000500a2d40209c2656c1080001fa9c14028020042709a0001181402802005940981080000a0080109c26072a6042000050030080109c260400580000007c14028024a001001c005f4460500a0080100010800014028020042709810a960008c40a0080109c26070108
  | 8, 2, 3 => 0x50025c4010000b041c000001402802004270997b70001f4f4140280209c2602600011814028012702603c1080000007c02004270980b071c000500aaac02004270981080001f028b50080109c260720000280209d7809809070108000460295f0080109c2601600011802004270980b0400580001f0500a0080109c2615a0000001402802004000418f7001470501a0080109c26042000050022d00109c2604005800014029c2008016ac000420000500a0080109c26042aa8
  | 8, 2, 4 => 0x12b1181402802004000420000001402802004000419f7000149b00a66c02098090420005b41402802006660981080000007c140281100801001c000000007c14028020040060001402802004270981093a0000500a008010980085010800123464140280200400042000051ee02802004270981080025c0500a0080109c260420000500a2d402004004981080001469c0a00801484260420000001402802005450001070013d0500a008010001c0420000012f0500a00801000107
  | 8, 2, 5 => 0x1f02802004270981c016000051884100a008010001080000007c14028020040e041c0000014028026ac0006410700014008270980902c1c04200007c460500a0080709c268000000515f0082a00400041c000500a0080109c8e58010800002004275e02602c1c0420000525d02802004270981080001404c0a00801000102860000000a008017380007010700014028020042709aac042000405230500a00801000108000460500a0080109c2663e000000140080709c2602c107
  | 8, 2, 6 => 0x140280109c2603c9f0420000500a0080153400040058000000004602802004000158004ac0a0080109c26070108000140280201c2709810016000558140280209c264b4108000001181400c0200400041c000500a2d402374270981080001402802004260012604200000014008270000902c10700014028020042723a140420000001469c0a008000241070001f11814028020042723a0000017d0500a0040003c10700014028025c40100010016000464140280200400070108
  | 8, 2, 7 => 0x1f0500a0cc0109c260420000000a0094c00400070107001d30500a0087309c260420148d80a0080109c2604005900014028029f8016ac0004200000014028022e401000107000000000a008000241c04180053c1402a0f0042709810800014028020057209a140420000500a0080109c26ab81080001402802005210992d04200007c1402802005ab000108000000500a0091b00009041c00001180500a008010001070001f1181402802004000420000500a0080109c26ab4108
  | 8, 2, 8 => 0x140280200427098101be000118140280209c261141080016d0500a0080109c000420000001402802004560001070001f72414028020042709a000491230500a008010001080001f0509402802004260020004f4144100a00801000108001190500a00801000101060000500a70c0209c260241080000042014028021cc00041c0007c1466c02004270980b800014028025300109d150420000500a0080109c8e498108000140280209c00024100160000500a1500209c26024108
  | 8, 2, 9 => 0x5741f0500a00801001c00051a7028025c4010001080001402802004270001063e00007da702802004270981c80000c0500a0080109c260420001181402802078270981080001f051ae028020042709a000051a702802004000400580000a35c02004270981001600007c460500a00801270268000144a00109c2603c0b04200005132028110080100010800046028020042709856042000000144c80a008010001070001f02802004270981c042000abc140280200427098108
  | 8, 2, 10 => 0x1f0509402802004000420000000a008271c0260701070000007d7d0500a00801001c0097c1f0500a0080109c26800014028020042709a58042014028b57880109c260400590001469c0a0080709c260420000500a0080127026040058001231180a0080109c26016000000460500a008070001070001f05094028020042723a00000014028330042600010700014a7e6c02802004000420000500a0b14c0042709810800014028020042709ab1042000ac0140280200427098108
  | 8, 2, 11 => 0x14028020600109c260420005b4140280209c260241080000002802004270987d015c000500a0091b09c263b81080009907c1402802004000420000507e02802004270981080001400c02004270987d04200007c1402802005ce09c2680000a0080109c26070105fe0000001402833004272381070001f0500a0080109c2627e000000460500a00801038107001470500a0083609c26042000000140280233827098107002b207c14028020042709a0000500a004270980f850108
  | 8, 2, 12 => 0x460500a0cc0109c260420000500a0080109c2627c9e8000140280209d45098090420000013b0500a008010001070012f0500a0082709809042000acc14028020042709810800014028025342707426042000052600280200427098108001230500a0440200400042000000140297c00801000107000000519b008010000b041c0002802004270989f0409e8001351180a0080109c260160000500a00a83530010001080001405c02004270987d042000490140280200521098108
  | 8, 2, 13 => 0x11814028010000f041c000500a0080709c261f41080001f051fb028020042709a0000500a008dd0042600010800124050030080109c260420000500a008dd00400040058000144100a00427098cd042000050a2028af004270981080000007c14028020042750dc00028020042709a1a0701080001f02802004270981c1f6000000000500a0040e03c1060001402802004260007d04200002802004270981c041cb80001f0500a0082723809042000051a7028020049c098108
  | 8, 2, 14 => 0x1240500a00801098000420001181402802004270989f8000000500a7fc0200400041c001180a2d40200427098058000142a00a0080109c2604200007c14028020042709805800014028023740109c8e0420000013d028020040007010700014028020042709ab404200000014028020040027c107000001180a0082709809015c00028540080109c260701080001402802004272387d0420000001413c0a0040003c1070004605003008270980904200048c140288900427098108
  | 8, 2, 15 => 0x1402802004270980527a0000500a00801270261f4108000140280109c2603d5b04200048d7d0500a008010001080001402802530010b800042000000140281100800024107001470500a0080709c260420007254f0500a00801000108000144100a04402004000420001181402802098000241080001f0500a1b80109c260420000001402802004007a81070000a0094c0042750c1c0420000500a00929004270981080001400c024a00109c260420004900a008010b827098108
  | 8, 3, 0 => 0xc0500a00801000100160000001402802004008501070000007c1402802005ab001c0007c0a00801098000701080001f028024a00109c260720000001f11814028020040070001f0500109c2603c0b0420000001402802004007f810700000050170080109c26041c0005013028b50082600010800014028024a00100010016000000147ec0a00801000107000460500a0082723809042000490140280200427238108000000001f0500a00801039800051610280200427098108
  | 8, 3, 1 => 0x1402802004270981027a0001180a0080109c260400580001f66014028020042709a0000500a3740109c2603c1080001f4f414068020042709a00005013028b500827238108000140281100801000100160000001402802004000400570001465402004270980b0420000500a0080109c260419380009507c14028020042709a0000301f02802004270981c80000a0080109c260701063e0000301402802004260001080015607c14028025302709a0000500a004270980f1f4108
  | 8, 3, 2 => 0x14807c140295f0042709a0001181402802270260241080000c0500a0080109c8e0420000500a0080109d200981080004669c0a0080109c2601600053c0a004270980f070108000140280268c0109c26042000000140280200400498107000140280200427ad5d004200000014004260000f02c107000140280200427099a004200007c0a0080109c8e070108001240500a00801270260420000500a0099c004270981080000007c0a0080109c26071c000519b008270980902c108
  | 8, 3, 3 => 0x460500109c2603c0b042000000000500a0cc01000106000460500a0080109c260420000500a0081809c261f4108000460500a0082909c260420000500a008270980927c1080017d0500a0094c004000420004f4140280200400041648000147040a0080109c260420000017d0500a008000241070000007c142500a00801001c00490140280109c2603c108000000500109c8e03c0b041c0007c1402802004000701080500a0080109c26040056d2400051a7028024a001000108
  | 8, 3, 4 => 0x14028029f94c004000420000500a0080109cd41f4108000147ec0a0082709809042000000460500a00801018107000140280200427099f40420001180a008dd0042709805800123118140280200400042000051a728802004270981080004602802004270987d0160005f41402802004000400580000048c14028020040e041c000500a044020040069010800014028b57880109c260420000001402802005140981070000002802004270989f279c000500a7640200427098108
  | 8, 3, 5 => 0x500a0081809c26041c0053d3d0500a00801000108000000500a0080109d3e041c00050130281100801000108000000001402802038090418000001400c02004272381070015607c1402802004000420000001400c0201c270981070015607c14028020042723a0000500a0080109c268301080017d051a70280200400042000118030080109c26040058000000500a008dd00400041c00490460280200427098058000000500a008010007d041c000500a00a0200427098108
  | 8, 3, 6 => 0x7c0a008010001c041c000001413c0a0440200410700014028028a00109c260420000001404c0a2d402000107000000500a0080103810015c000001f02802004272381c700046028020042723810016000000460280200427098057000460280201c27098100160000301402802004270989e80000c1180a0080109c26016000000460500a00800024107000000500a0080122000041c0007c0a0080109c260709e800046028024a00109c26016000001240500a00801000107
  | 8, 3, 7 => 0x1181469c0a008010001080000062c140280200400041c000500a0080130800040058000000500a0042709874041c000001469c0a00801038107000140280209c260247d0420000500a0080109c268e010800000000140040003c0b0418000500a0080109c268cc108000460500a009710040004200007c4602802004270981c8000148d80a0080109c8e042000030460280200427098108000460500a00801000100160000000c0500a00801000107
  | 9, 0, 0 => 0x140280233c0109c2604200000014028010994403c1078c5230500a0080109c26042519051a70280200427098109000000500a0093000400041c004f40a0080109c26070108050130280200427098100164000500a0080109c2604041805104028024a00109c260424000001f0500a00801098007000140280200427099d00420000500a00801738270981084f414028020051b09c2604241f0500a57c02004270981090001402802004270989f0420149ba6c0280200427098109
  | 9, 0, 1 => 0x1402802004270996004213d4641402802004270981090000a66c02004270981c0420000001f0500a008010001070500a0094c0042e09c260424000500aad80200427098108420460500a0080109c2604256d1181402802004270981090500a5095f0080109c260424000500a57c02004260001087254f0500a0080109c260424004640a0080109c260701080001400928004270980b0420000001f0500a0080109c8e707c149b00a0080109c2604254f48c140280200427098109
  | 9, 0, 2 => 0x1441c02004270980b04201404c0a0080146c27098109030140280200427098100164000500a0080109c260414180500a41c025300109c260424000500a0080109c268501080001f11814028020042709a0000500a0080109c267f8108000460500a0080109d170420000500a008275e026124108000140290700827098090420000500a57c02004272381081181490c0a0080109c26042414028024a00109c26040059000147ec0a0080109c260420144100a41c0200427098109
  | 9, 0, 3 => 0x501302802004270995b0424005581402802004270981080000007c140280109c2603dc14029070080109c2604005900014028020054d09c2604213d05013028020042709810907d230500a0080109c26042414028b535c0200427098109000140280200427099260420140295f0080109c26868109118140295f0080109c2604240005243029070080109c1080001302802004270981c042014028024c00109c2607010900014028020042709810016000420140280109c2603c108
  | 9, 0, 4 => 0x504f0280200400041c000001402802005ab0001074f414028020042709810592400028024a00109c2607010800000118140280200400041c14028020051b09c264281090001f0500a0080109c0004200048c14028020042600010853c14028025300109c2604240007c142500a0080109c2680014f0500a008270980904201f0500a0080109c260701090000000014028020040e04181469c0a009280042709810951d3d0500a0080109c26042414029070080109c26041119
  | 9, 0, 5 => 0x1f0500a00827098090421231181402802004270981090000000014028010000f0418000500a0080109c8e0701080012f07c14028020042709a0146280a41c020042709810953c140280200427098100164000000a0080109c260701070013d0501a0080109c2604200048c1402802004272381080001f42014028020042709a0000500a0094c005210981080500a0080109c260701027a41404c0a66c02004270981090009907c14028020042709a000051880280200427098108
  | 9, 0, 6 => 0x14028023740109c26042014028020051b09ddf09810900000420140280200400041d35118140280200427098109000460500a0080109c000420000001402802098000241070001402802004270987d0420004041402802004270981081181402802004270981c04240007c140080109c2602c10807c14028b50080109c260425e307c1402802004270981090500a78802004270981001641f0500a0094c00427098109461080500a0080109c260425eb464140280200427098109
  | 9, 0, 7 => 0x140280200426000100160000500a2d40200427238108001470500a0080109c2604214f4f41402802004270981095581f0500a0080109c260424140299b0080109c26470109000000001f0500a008010018000001490c0a00801000107000000500a0082723809041c005201402802004270981080000005002004260000b041c000500a2d402004260001080500a70c02004270981c04241f0500a0080109c260400590001402802a0c0109c2604200048c140280109c2603c108
  | 9, 0, 8 => 0x144100a004270980f04200007c0a0080109c260701080001404c0a2d40209c2604200007d230500a0080109c2682541f0500a0080109c260425080500a0080109c260701090004605002004270980b0420460500a2d402004270981090001402802004272381001601f051a702802004270981090529f04c0a0080109c26042400000140295f0080100010748d080500a0080109c26042400118140280209c2602410805236028b50080109c26042400490140280200427098108
  | 9, 0, 9 => 0x48c140280200400041c00420140280209c26024108000140280109c2603c10016000051a70280200427238108051ae0295f0080109c2604241402802004275e026070109000000500109c2603c0b041c1f4f414028020042709810905116028025300109c260424000500a008010b827098108118140280200427098100165230500a0080109d780981090001469c0a0080109800042000030140280200427098108000000500a09c260240f041d35420140280200427098109
  | 9, 0, 10 => 0x1f051a7028020042709a00007c140280200427098108000000500a2d40200400041c00000000500a008000241060015607c14028020042709a0460500a0080109c261f41090012b0500a0080109c260420000500a78802004270981080001f0500a0080109c2601601402802004275142604005942014028020042709810016414029812d402004270981090001f0500a0094c0042709a0000001f0500a008270980971181469c0a0080109c260424000500a35c0200427098108
  | 9, 0, 11 => 0x460500a0080109c260420000001469c0a0080100010748c140280200427098100164460500a0092800427098109000148d80a0080109c260421230500a0080109c268501090001404c0a004270980f04200007d3d0500a0080109c268000000500a0097100400041c000001f02802004270981c70001402802004270981027a0001180a0080109c26040058000000500a0080100010015c002541f0500a0080109c268002250500a0080109c26042124118140280200427098109
  | 9, 0, 12 => 0x14028023740109c26040059000460500a0080109c8e042000118140280201c270981080529f9b00a0080109c26042400000000500a00801000106051a702802004270981001652448c1402802004270981094f4144100a0080109c2604240000046028020042709805700046050030080109c26042000051a70280209c26024108000140280209c2602410016123051a70280200427098109
  | 10, 0, 0 => 0x11814028020042709810800014028020042723810700014028020042600010707c1402802004270981080001402802004270981070500a00928004270981080500a66c02004270981080000a0080109c260701070500a0080146c27098108051a702802004270981080500a0080109c26040058000140080109c2602c1070500a2d402004270981080500a0094c00427098108000140280209c26024107051040280200427098108
  | 10, 0, 1 => 0x500a00801000106
  | 11, 0, 0 => 0x140280200427098107
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 94
  | 10 => 84
  | 11 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fe00ff007cff007f803e000000000038001c00601c000e003000003ff80000000000000000000000000000ffffffffffffffffffffc00000001ffff000000ffff8000000000000000001ffff000000ffff80ffff30007f803fc01f3fc01fe00f9fe01f80000e00070018070003800f0303f
  | 0, 1 => 0xfffffff00007fffff80003f800067ffffc7ffe3ff9fe3fff1ffc3f3f000000003fffe000001ffff0000000000ffffffffffffffffffffffffffffe0000ffffff00007fffff80001e003fffe000001ffff000000ffffc3ff807fc03fe0c03fe01ff0601fe07ff000000000000000000003fffff
  | 0, 2 => 0x1ffff000000ffff8000007ffffe000038001c00601c000e003f0f0fc000070003800c038001c007ffffffff00000000007fffffffffc00000001ffffff007cffffff803e7ffffe003fc0001c001fe0000e000fffffc0000703fffe0c0381ffff07ffffffffffffffffff8000000000000000
  | 0, 3 => 0xfffffffffffffffe003fc01fe00f9fe00ff007cff00c000700038001838001c000c1e001f800ffffffffff80000000003fffffffffe3fff1ffcff1fff8ffe1f9f800000000000001ffff000000ffff00007f803fc01f000000000018001f800ff007f803e7f803fc01f3fffff
  | 0, 4 => 0xf01c1f0e0f863e0f8707c31f8787e1e0739839cc3639cc1ce61bccccfffffffffff81fc0000000000000007ffffff8000007fffc0001fc00030001ffffffe07f0000000000000000003fffe000001ffff000000ccccc0000070003800c038001c00781806000ff007f803e7f800000003fc03f
  | 0, 5 => 0x1ffff000000ffff8000007f8061ffc0000000001fe00ff007c000003fffffffffffffffffc1f0c60000000000007fffc000003fc0003fffcc001fe00000000ff007f803e7f807e003fffe0000000000000000ffff00000e000700063fc01fe00f99801f80000007fffc000003fffe03fffc0
  | 0, 6 => 0x1ffff000000ffff8000007fff80003fc01fe00f9fe00ff007cff0030000070003800c03e001f00781e1ffff00000000007ffff83e18c000000000000ffff8000000000007fff81ffffffe39cc360000000000000003ffffffc03800c0000000000000007ff000000000000703fffe0c00000
  | 0, 7 => 0x1c000e003000000000060007e000038001c006000000e000c0c0fc0000000000003fc01fe00f98001f80000e00000007fffc000003ffff00000000ffff8000007fffc0666619ffffc01fe00f9fe3fff1ffc3f0000007f803fc01f00001fe0001fe01f800ffff80003fffffc000003ffff3
  | 0, 8 => 0xe0f80000007fffc07fff99fffffffffffffffffffffff000003ff807fc03fe0c03fe01ff060000000000e00070018070003800f3333fffe0000000000fffffffff1800000003ffffffff060000000000000003ff8e73073986c0000000000000007ff00000000007fffffc01f000000
  | 0, 9 => 0x1ffff00e003ffff807001fffffe0000381fe000001c0ff0000fffffc0000003fffe000001c1f001fffe67ff00000000007fffffffffc00000001fe00000000ffff8000007fffe0003fc01fe00f9fe0fff07fcff0ffc007f803fc01f070003800319801f800ffff8000007fffc0001ffffff3
  | 0, 10 => 0xffffffffff87f0000000000000001ffc000000000039cc1ce61b000000007f803fc01f3fc01c000c1fe01ffff00000000007fffc0000000000000001c000e00300e0007001e060600007000380031fe00ff007cff00ffffff8fffc7ff3fc7ffe3ff8000007ff00007fffff80003fffe0c0000f
  | 0, 11 => 0xffe0000ffff9b00007fffff80001e0000001ffff000000ffff80fffffc007f803800183fc01fe00f9fe01f800ffff80000000700000003ffff0000000000000000e0007001e0007e000038001c00601c0000000c0c0ffff80000000003fc01fffff800000000ffff8000007f800000003ffff0
  | 0, 12 => 0x1ffff000000ffff8000007878600000001ffff000000ffff80f0f0300000003fc00000000000001fffe07ffffff807001ffffffffffc00000001ffff00e0030000000000000001ffc0381ffff060000000000000003ffffffc0000000000000000000007ffffffffffff8000000000000000
  | 0, 13 => 0xffffe00fffffc000000000000000000000000000000000ffff80ffff00007fffc000003fffe000001ff8187ff00007ffffe00003fffffc0000ffffffffffffffff007ffffe0000000038001fe00c1fe00ff007cff00ffff80003fffe000001fffffe00006000ffffffffff800007c1e73fffff
  | 0, 14 => 0xfffffffe0f8630000000000000001ffc0000000001ffff1ce61b0000003c7fffc73986c0000000000000007ffffff80003fffffc0001fc00000001c000e00060ff007f803e78007e003fc01fe00f9fe00ff19fcff00fc000070003800c038001c0078181f800ff007f803e70003800183c003f
  | 0, 15 => 0xffe0000000000ffff8070018000001e3fffe39cc37ffff1ce61b00000000000000000000000000001fffff800000000700000003fffe000000000001ff00ff8300e0007001e07ffe0000001ffff000000ffff80c0c0300000700000000038001c0078181f80000e00070018070003800f0003f
  | 1, 0 => 0x1cc00e60300e0007001e0667e003fffe000001ffff000003ffffc00000003fffe00000001c001fffe6000ffff800000707c0000003ffff0001fe00ff007cff007f803e60007ffff83e1ffffc60000000000000000000ff3c7f9e7c038001c0079f9fffff00ff807fc1807c003fe0c03fc0
  | 1, 1 => 0x60007fe1f8c67c633c9c633e319e4333303ff807c003e00c03e001f00601e00000ffffffffff80000000003fffff001fe00ff007cff007f803e78007e0000001fffff80000ffff80ffff300000003fffe000001ffff01fe006000ffffffffff8070003800ffffff
  | 1, 2 => 0x1fe00ff007cff007f803e7f807e0000001ffff000000ffff80ffff33ff80000000003fffffffffffffff80000000000007fffffffffc00000001fe00ff007cff1fff8ffe7f9fffffffffffffffe01c0ffff83000000007f8cffc67f3fc01fe00f9fe67f800ffff80003fffffc000003ffff0
  | 1, 3 => 0xfffffffffffff00000000007ffffe003fffffffffe0000000000000000007f83ffc1ff3fc01fe00f9fe01ff80e0f8707c31f07c383e18c00000001ffffffffff00000000007ffffe003fffe000001ffff000000ffffc0007fffc000003ffffffffffffffffff00e0007001807fc03fe0c03000
  | 1, 4 => 0xffff8000007ffc007fff980007398000001ffff00000000000000000000000000001c1f001fffe000000007fffc000000739803fffcc0000000ffff8000007fffc07ff819ffffffe000001ffff000000ffffc0007fffffc01f0000000000000000000000000700000000038003fffcc
  | 1, 5 => 0x7fff80000038001c00601ff00ff83c0fffc000000000000000000000018001ffff00ff807fc18073003980c03300001ffc0000000ffff8000007fffe0003fc01fe00f9fe00ff007cff00ffff80003fffffc0001ffff0000006000ffffff803e7fffffc01f000000
  | 1, 6 => 0x1ff00ff8300ff807fc1e07ffe003fffffffffe0000000000fffffc007f803fffff3fc01fffff9fffff800000000000000000000003fffc0fffffffffffff00000000000000000000001ffff000000ffff80ffff30000073c039e0c038001c007819ff80000e000000000000000003fffc0
  | 1, 7 => 0xffff8000007fffc07fff99ffc000000000001c000e003000000000070003800c038001ff078181ffff00ff807fc18070003800c03000001ffff00001cffff8000007fffe1ffffc7ffe3ff9fe3fff007c3f3f00007fffffffffffc01fe00f9fffff80000000000007fffc03800c00000
  | 1, 8 => 0xff000000007f80007fff9800383e0000001c1f0000000ffffc00000003fc0003fc01fe00f9fe01f800ffff80000000000000003ffff0ffffe3fff1ffcff007f803e1f8001ffc038001c00601c000e003c0c0fc0000703fffe0c000000000000000000ffffffffffffffc000003fffff
  | 1, 9 => 0xffe000000000000007fffc0000000003fc1ffe0ff9fe00ff007cff0fffffffffc0001fffffe0000000001800000e00070018070003800f0303fffe01ff00ff8300ff807fc1807f81ffc0000000001fffffffffc000000007fffffffffc03fe000007ffffffff0000000000707c3ffff8c00000
  | 1, 10 => 0xff007ffffe000000003fc01fe00f9fe00ff007cff33fc000e00070006070003800319801f8781ce60e730d8e73073986ffffff0000000000000ffff8000007fffe0003fffe000001ffff000000ffffc3ff807fc03fe0c03fe01ff060180000000007fffc000003fc000000000
  | 1, 11 => 0xfffffff00007fffff80003f800066000000000000001c000e003c0c0ffffff803fc01f3fc01fe00f9fe01ffffffffff803e000000000000000000001c000e00300ff807fc1e0607e000038001c00601c000e003c0c0fc007f8fffc7ff3fc01fe00f9fe7ff800ff007f803e7f803fc01f33003f
  | 1, 12 => 0xe00000007fffc07fff99ffffc7ffe3ff9fe3fff1ffc3f00000000003fffe000001ffff01fffe600000e00070018070003800f3f3ff0f1ffffffffff0000000000000001ffc0001fffffe0000ffffff0000300000003fffe000001ffff01fffe7fff00e0007fc1807fc03fe0c03fc0
  | 1, 13 => 0x1c000e00300e0007001e07fffffc03fe01ff0601f000f80300f0000000003fffe000001ffff01fffe67ff00ff807fc1807fc03fe0c0330000001c0ffff8300e07fffc1800001ffffffe0000ffffff00007f0000cc0000000000003fffffffff80000000000007fffc000003fffe03fffcc
  | 1, 14 => 0x1fe00ff007cff007f803e7f9ffe0000000000001ffffffffff000000007fffc000003fffe00000181818000ff19ff8cfe7f8cffc67f3fccff0000000ffff8000007fffc07fff98003fffe0000ffffff00007fffffcc007f8fffc01f3fc01fe00f9fe01f800ff1fff8ffe7f803fc01f3fc03f
  | 1, 15 => 0xff007f803e7f807fffc0001fffffe0000ffffff00003fffff803fc01f3fc01fe00f87e00000000007f8ffe7ffffffffffffffffffffff000000ffff800000000061fffffffffff060000000000000003ff8070003800c038001c00601800000ff1fff8ffe7f8fffc7ff3fcfff
  | 2, 0 => 0xf039ccffff9b1ce67fffcdffffffffc000000000039ccffff9b000000007fffffffffc0381ffff07ffffffffffffffffffffffc000003ffff0ffe39ccffff9bfffffffffffffffe0007001fe0031fe00ff007cff00ffffff803fffff3fffffffffffffff800ffff8000007fffc000003ffff0
  | 2, 1 => 0xfffffffffffff0000007fc1fffffe0038c67c633c80000000000333303fffffffffffff8c660000c80000000000007fffc000003fffe0ffffccffe39cc1ce61bffff80000066666000000000000003e0f1f079c0f0f03fffffffffffff83e1ffffc6000007ffe0f8707c31fffffffffffc3c3f
  | 2, 2 => 0xf039cc1ce61b1ce60e730d800001fffffffffffffffffff007cffffffc3f18cf8c67938c01c600c866000787e0f871fcf3f07c38fe79fc3c3ff01c1f0e0f863fffff07c3ff8787ffffffffffffffffffffff9bfffffc3c0e733fffe6c0000000000000000781ce60e730d8e73073986f33330
  | 2, 3 => 0xff000000e07fffc1ff807fffc000000000001ff0000030000003f8ff3c03807c7f9e01c03f8181f87f1f0780000e0f83c00007000000fffffffffffffe0f8707c31f8787ffff83e1c1f0c7ffffffffffffffffff8e73073986fffffffffff9999fffffff87ffc3ffffffffffffffc3f
  | 2, 4 => 0xf03fcf1fe79f1ce60e730de7e7ffffc03fe00000601ff000003000003ff807c003e00c03fe01ff0601e007ffffffffffffffffffffffffc03fffffe00ff007cffffffffffff807e0000001fe00000000ffff80ffff33c0707c383e18f8001c000c1e001f8781ce60e730d8e7fc73fe6f33fff
  | 2, 5 => 0xf039cc1ce61bfffffffffffffffe003fc01fffff8000000e000c0c0fc000000000000003fe01ff0601fe00781ce60e730d8e73073986f3330cfffffffffffffffffffffffe6667e1fffffe000039ffff00001cffffc3ff80000000003ff99ffccfe00000078ffe67ff33ffff33ff99ffff33f
  | 2, 6 => 0xfe3e0f1f079c1f078f83ce0000000000000000001ffffff007c000003fffffffffffffffffffffffe1e1fffffffffffffffffffff99fffffff0000000000000ffff8e730dfffffe003ffffffff07ffffffff83ffffffff8070003800c0001ffff0181806780fff87ffc3ffffc3ffe1ffffc3f
  | 2, 7 => 0xffe01c000e003ffffffffffffffffe1f8c67c633c9c633e319e4000003ff80003fffe03fffffffffffffe6000ffff80003f8000000000000033ffe01c0ffff83fffffffffffffffe003ffffffffffffff00e003fffffc3c0e73073986c700039cc319999f80000007fffff800000000000000f
  | 2, 8 => 0xfffffffffffffffffffffffffff981e07f9e39cc3e39cc1ce61bccccffff8e73073986c739839cc379999f87f1f078f83ce0f83c7c1e703c3c00f039cc1ce61b1c000e000c66007ffffffffffffffc1f0ffffe3ffffffc0707c3ffff8c000000000000000078ffffffffff8e73073986ffffff
  | 2, 9 => 0xfffffff000000ffffffffffffffe01fffffffffffe3e0f00001cfffffffff07c383e18f83e1c1f0c7e1e1ffffffffffffffff803fc01f3fc03f0f00000000000ffffffffcd8000001e0739839cc3639cc1ce61bcc00ffff807fc03fe0c03fe01ff0601fe000000007fffc07fffffffffffffff
  | 2, 10 => 0x1c000000000e07fffc1ffffe0003fc01fe00f9ffffffffffffffffffffffc00006ffffe0000fe00019800ffffffffff80000000003fffff0f039ff1cff9b1ce60e730de67ffe003fffffffffe3e0f1f079cfffffc3c0e000739860739839cc379999f8000019800cc00000000000000cc0
  | 2, 11 => 0xfffffffffffff00007fffc07fff99e0383e1c1f0c7c1ffe0ffe3f0fffc000070003800fffffffffffffffffff00007fffc00e733fffe6ffffccffe000000ff830000007fc1800001ffc739839cc37ffff1ce61bccccffc07ffff83e18ffffffffffffffff80000007fffc000003fffffffffcf
  | 2, 12 => 0xffe0000ffff80ff007f803e7f8019e0383e1c1f0c7c1f0e0f863ffffffc0707c383e18fffffffffffe1e1ffff00007fffc00000000000000000001ffff000000ffffffffffffffe01e07f9e3fcf3e39cc1ce61bccccffffffffc00000ffffe000007ffff8000000000000000003fffffc0000f
  | 2, 13 => 0x1fffffffffc00007fffc07fff99ffffffffffffe0000000000000003fffffffffffffffffffffffffff8000ffffff803e00000000003ffffff01ffffe0f8630000000000000001ffc00000000f8000000007c000000007fffc0000007398000001ffff87ff001f800000000fc00000000000
  | 2, 14 => 0xffe01cc00e60300ff807fc1806601ffffffffffffe000000ff83000000007fffc000003fffe000039ffff87fffff87fffff800000000000000000039cc000000ffff8000007fffe1e0383ffc1ffc7c1f0e0f863f0fffc007ff03ff81ffff81ffc0ffff81f800fffffff03ffffffff81fffffff
  | 2, 15 => 0x1fe00fffffc0000000000000000003ff81ffc0ffffffffffffffffffff8070003800fffffffffff8181f87800000000000e733fffe6c00000ffe39ccffff9b0000000000000000000000000000001c0ffff83fffffffffff03ff81ffffffffffffff81ffffffffffffff8e73073986f3333f
  | 3, 0 => 0xff83fffffffffffffffffffffffffffffffff000000ffffffffff803fc01f3fc01fffff9fe01ff80e0f8707c31f07ff83ff8fc3c3ff01fff0fff87ffffffffffffffffe0000000000001ffff00007f000003ffffffffffffffc01fffff9ffffffffff007f803e0070003800f0003f
  | 3, 1 => 0xffffe00ff007c0000000000000001ffc0000000001ffc0ffe07f0000003c0ff3c7f9e7c7f9e3fcf3f9f9fffffe0f8707c318000000000000000fffffffffffffffffffffffe0607e1e3ffffffff37ffffffff9bffffffffffffffffffc038001c007ffffffffffffffffffffffc73986ffffff
  | 3, 2 => 0xf01fff0ffffff00000000000000000000001c633c9fffffffffffffffc3c7ff33ffffffff99ffffffffffff80e000700030707c383e18fc003ffffffffffff800000000000000001e038001c000c1c000e00060f000ffc0707c383e18f83e1c000c1e1e1ffff00000000007fffffffffc03fc0
  | 3, 3 => 0xffe01c000e00300000000000000001fc739839cc3e39cc1ce61fccccfc007fffffffffc00000000018181ffffffffffffffff803fc01f3ffffff01c1f0ffffe3e0f87ffff1ffffffe03ffffffffffffffe0f863fffffc0000003fffffc0001ffff01fffe600000000000007ffffffffff3333f
  | 3, 4 => 0x1ffffffff80ffffffffc07ffff8003fc01fe00f9fe001c0018ff00ffc07ffc3ffffff83e1c1f0c7e1e1ffffff1f80003e7f8fc0001f000000f0ffe33ff007cff19ff803e7f807fffc739839cc37fffffffffffffffc007fffffc01f073983800319999f80000000000000000000000003fc0
  | 3, 5 => 0xfffffffffffff0000000000199981fffffffffffffffffffff80fffff0007fffffffffffffe000001ffff8780e0f8707c31f07c383e18fc003ffffffffffffff00e0007001e0607e003fc7ffe3ff800000000003f3f003c0e73073986c739839cc379999f800ff000e000c7f803fc01f3fc03f
  | 3, 6 => 0xf038001c00181ce60e730de6007ffff83e1c1f0c7fff0fff87ff0f0fc007fffc73986c0000000001fffff80000000000000000000000000000fffffffffffff1ce67fffcdfffffe1e07399ffff3639cc000000ffffc00000000000003fffffffffe00000000ff007f803e7fffffffffffc03f
  | 3, 7 => 0x1ffff000000ffff8000007fffe7fffffffffffffffff00e003ffffffffffffc0001fffffe0000fe000187ffffffff803e7fffffffffc00000ffe0000ffff8000e07fffc1ffff9800383e0000001ffff000000ffffc03c0e73073fe6c739839cc379999f800ffffffffc1ffffc000003ffff0
  | 3, 8 => 0xfe3e0f1f079c1f000f800e078001e0383e1c1f0c7c1f0e0f863f0f0fc0000000000000000000000000007f87e319f18cf2718cf8c0190cccc0001ffffffffff00007fffc07fffffffffffffffffe01c0ffff83ffffffc07ffffffffffffffffffffffffffffffffffffff8000000000000000
  | 3, 9 => 0xf01c1f0e0f863e0f8707c31f9f9ffe03ffffffffffc1f0e0f863ffffffc0707c383e18f83e7c1f3c7e1e7ffffffffffffcd80000000000000000f1ffffffffff0000000000000001e0383e1c1f0c7c000e0f860f0f0ffffffffffc01f3fffffffffffffff87f1fe78ff3cf8ff307f987f3f33f
  | 3, 10 => 0xffe000000000000007f8ffe00000000383e1fe00c1c1f0ff0060fffffc007fffffc7ff3fffe000001ffff8000ff007f803e7f803fc01f3fc3fffffc1f0ffffe3ffffffffffffffffe000000000001ffffffffff0000003c0e003fc00607399ffff37fe01f87f00000f83ce000007c1e7000000
  | 3, 11 => 0xffe0000000000e0f8707c318000001e3fffffffffe39cc1ce61bccccfc0000000000003fffffffffffffe6000ff007f803e7f8cffc67f3fc03f001ffffffffff0000000000000001ffffc7e0000f9ffffffffffffffffffff803fffff3fc01fffff9ffffff80e3f9f1fcf3f07c383e18fcfcff
  | 3, 12 => 0xff0000ffffff803e7fff98000038001c00601c0ffffffc0c0fc00000000000007c1e3e0f38000007ff00e07fffc18070003800f0303ff01c1f0e0f863ffffffffffffffffffc0001ffff000000ffff80ffff303f8f83c7c1e707c1e3e0f381e1e0780e0f8707c31f07c383e18fc3c0c
  | 3, 13 => 0x1ff00ff83ffffffffffffffffe000000000001ffffffffff0000003c0e7fc73fe6c73fe39ff3799ffff870000000000000038c679000000fffffff1ce61bffffffffffffffffffc0001fe3ff80000ff1ffc0000000000000000003fffffffffe00000000ff007f8cfe7f803fc01f3fc03f
  | 3, 14 => 0xe319800032000000000000000000000000000000000003c7f803fc01f3ffffffccfffe01ff8700000000320000000019000000fffffffffff80ffff8000007fffe1fffffffffffffffff00e003000000007f8fffc7ff3fc7ffe3ff87e7e000000e07fffc180000000003fffff
  | 3, 15 => 0x1ffc0ffffffffe07ffffffffffe0000000000001c633e319e4333300007fffffffffffffe0000fffffff80000000000007fffffc01f3ffffff01ffffffffe3fffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff81f80000000e730000003fffe03fffcc
  | 4, 0 => 0x1ff00ff830000000000000001ffc0001fffffe0000ffffff000003c07ffffffffffffe1fff0fffffffffffffffffffffffffffffffff33f001fe00ff007cffe07fffffff807ffffff99ffccffffccffe67fffccfc007fffffc01f3fffffffffffffff87f1ce78e730d8e73c73986f3333f
  | 4, 1 => 0xffffff00007fffc07fff9fe0383e1c1f0c7c1f0e0f863f0fffc007ffff8c6793fffe000001ffff80000000000000000000000003c3c00000000000000ffffffffffe0607fffffffe0000f9ffff00007f0000cfffffffc03800ffffffffffffffff80000ff8000018000000000000000
  | 4, 2 => 0xffe0000000000ffffffffff80001e0000000000001ffffffffff0000003f80000001e000000000f000000000000ff807fc18000000000003fc0fffffffffe07fffffffffffffffffffffc01fe00f9fff0fff87fff00fc3c7fffffffe6ffffe000001ffff8000000000000000703fffe0c00000
  | 4, 3 => 0x1ffff00007fffff80003f8000660000000000001fe3fff1ffc3f3f00007fffffffffffffffffffffffff87800000000007fffc73986c00000ffe01ff00ff8300ff807c01807f800000000000001ffff00007f0000cc000000000000000000000fe00001800ff1fff8ffe7fffffffffffffff
  | 4, 4 => 0xfffffffffff83ffffffffffffffffffc038001c007ffc0ffe07fc0c0ffffffffffffe03ffffffffffffffe07f1fe78ff3cf8ff3c7f9e7f3333f0000000ffff8000007fffc07fff98000038001c007ffffffffffc0c0fc007fffffffffc0000000001ffff87ff00000000007fffffffffcfcfc0
  | 4, 5 => 0xf0fc600e30064e300718032198000003ffffffff01fffffffffffffffc3f8e73073986c73983fcf3f9999f878fffffffffffffffffffffffffffffc1f0e0f863ff007f803e78007fe0383e1c1f0c7c7f3e3f9e7f3f3fc007ff03fffffc038001c0078181ffffffff80000000003fffe03fffc0
  | 4, 6 => 0x1c7f3e3f9e700e0007001f9f9fe003fffffffff9fffffffffcfffffc3f8f8007c00707c1e3e0f381e0007870000718cf2000038c67900000000001ff00ff8300ff807fc1807f81ffffffffffffe0000ff1ffc000003fffff33ff99ffffffffffffff99f80000000000007fffffffffffc03f
  | 4, 7 => 0xffe01ff00e00300ff807001e0607e000000000000000000000003f3f03fffff03ff81ffff81ffc0ffff81ffffff007f8ffe7f803fc7ff3fc03f001ffffffffff000000000078787e003fffffffffe00000000000000000000003fc7ff00000000000000007ff00000000018000000000c00000
  | 4, 8 => 0x1fe3fff1ffc00000000000000000007c1e3e0f383e0f1f079c0f0f03fffff03ff81fffc01fe00f9fe01f8000000000000000fc007e0000fc00f1ffff1ce61bffff8e730dffffffe1c0381c7f3ce01c0e3f9e7c0c0ffff80003fffe03fc01fffff9fffe67fffffffffffe0000000000000000
  | 4, 9 => 0x1ffffff007fff007f803e7f807e003fffffffffe0000000000000000007fffffffffffffffe00f9ffffff8000000000000000000000000000001ffffffffffffe07ff03fffffffffffffe0000f9ffff00007cffffc3fff07ff83e18f83ffc1f0c7e1e1f8781ce60e730d8e0007000633333f
  | 4, 10 => 0xffffffffffffcfffffffffffffffe003fffffffffffffffffffffffffffffffffffffffffffffffffffffe000ffffffffffffffffffffffffff001ffff00ff83ffff8000007fffe01e0700038003038001c0018cc00fffffffffffffffffffffffffffffffffffff807001ffffc03800ffffff
  | 4, 11 => 0xffffe00ff007cfffffffffffffffe003fffffffffe01c000e003c0c0ffffffffffffe03ffffffff01ffffe7ffffffffffffffffffffffffffff001ffffffffffffffffffffffffffffffffe39cc37ffff1ce61bfffffc3f8f83c7c1e707c1e3e0f381e000000ffffffffff80000000003fc03f
  | 4, 12 => 0xfe000000000000000f83ce000001e0383e1c1f0c7c1f0e0f863f0f0c3fffffc3ffe1ff83e1c1f0c7e1e1f800fffffffffff18cf8c6793fffff0000000ffff80ffffffffffffff99e1f8c660000c9c633000064000000007f803fffff00000000001fffff800ffffffffffffffffffe03fffff
  | 4, 13 => 0xfffffff1ce61bffffffffff800001fffffffffffffffffe0f863ffffffc000000000003fffffff0fe00000780fffff07c31fffff83e18fffffffffffffffffff1f0780000e0000000000001ffff003e0fffff9cffff30007f803fc01f3fc67fe33f9fe67f8781ce60e000c0e73073986f3333f
  | 4, 14 => 0xffff80fffffffffe7fff9800000000000000000ffffff000003fffff33ff99fffc01fe00f9fe01ffffffffffffcdffffffffffffffff0f1ffffffe67ffffffff33fffffffe03ffffffffffc1f0e0f863f0f0ffffff803fffff3fffffffffe00000078fffffffffffff33ff99fffffff
  | 4, 15 => 0x19800cc0001981fffffffffffffffc0ffe07fffc0ffffffffffffffc03fe00000600000780e0f8000000707c3ffff8fffff0001fe00ff007c1c007f800c7f807fe03ffffffffc60000ffff80ffff303c7fffffffffc7399ffff37ffffffffffff8000007ffff83e18fffff0
  | 5, 0 => 0xe319e40000000000000001ffffffffe00f9ffff000000ffffc03c7f800700063fffe39cc37fe01f80000000000000000000000000033fffffffffffffffe67ff33fffe67e003fffe0000fffffffffffffffffc00000000000000000000000000007ffffff8000000e73073986f33330
  | 5, 1 => 0x1ffffffffff000000000066667fffffc01fe00f9ffffff007cff00fc00707c3800183fffffe00f9e1e1f8001f078f83ce000000000003c3c0001ffffffffff00007fffc07fff99ffc7399ffff3639cc1ce61bccccfc007ffff83e18c0000000001fffffffffff87fffffffffffffffffffff
  | 5, 2 => 0x1ffffffffff00000000000000001e0739839cc37ffccffffffccccfc0000003fffffc0001fffffe00007f87e300718032718cf8c6790cc000f000000000000e0f87ffff1800001e03ffffffffffc1f0ffffe3ffffffff8000003fe0c0000000000000000781ce60e730d8e733ffffff3333f
  | 5, 3 => 0xf01fffffff87ffffffffc3ffffffe003fffffffffffe00fffffcffffffc3800038c6793fffffffffffffff80000000000000000003fe0c00000ffffe00ff007c00007fffc07f8019ffffffffffffffffffffffffff0ffc07ffc3fffffffc01fe00f9fe01ffffffffffffff80003fffe03fffff
  | 5, 4 => 0xf039cc1ce61bffffffffffe6667e0007399ffff360000000000fffffc000f83c7c1e700000000000000007ffffffffffc000003fffe03fffccf0fffff000064ffff8000327fffe0000000000000001ff00ff83000000007f80383e183fc01c1f0c1ffffffffffffffffff8000000000000033
  | 5, 5 => 0xfffffffffffffffffffffffffffffffffffffffffe000000000000ff03ffffffffffffc00000000001e1e0000ffffffffff807fc03fe0ffffff001fe00fffffcff000000007fffe1e03ffffffffc60000000000000000007fffffffffffc01fe00f9fe01ffffff007f803e707c383e18fc003f
  | 5, 6 => 0x1e03ffe1fffffffff0fffffffffffc3f8e7307f9e7c73983fcf3f9999f800000000003f8000000000000003f01ffffffffffffffffffffffffffffffffe000001ffffffffffffffffc3800000066000000003300000007ff00ff800001ffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x223fe40ff207dff207f903eff807e220938049c05649c024e02bc0c0ffffc94aa4a555a4a55252aac000000006d6ab6b554b6b55b5aaa7fffff889ffff494a80ffffa4a5407fffe0889252bffff009295ffff80ffff3088ff903fc81f7fc81fe40fbfe01f88824e0127015927009380af0303f
  | 0, 1 => 0xbbb6d6a00007fb6b500003f800067ddf6c7fb63fa9b63fdb1fd43f3f011124a57fffe01252bffff01fffe60006d6ab6b554b6b55b5aaa7fffff7760000b6b57f00005b5abf80001f113fffe929501ffff494a80ffffc377006fc037e08037e01bf0401fe07ff9295494aab494aa4a555800000
  | 0, 2 => 0x889ffff494a80ffffa4a5407fffe0220938049c05649c024e02bc0c0fc44127009380ac938049c0578181ffff9295494aab7fffffffffd55555aabffffff6afdffffffb57efffffe003fdaadbd553fed56deaa9fffffd5536f57fffeadb7abffff57ffffffffffffffffffc94aa4a555aaaaaa
  | 0, 3 => 0x6d6ab6b554aaaaaa447fc81fe40fbfe40ff207dff00fc88fb103d881f7d881ec40fbe001f8006d6ab6b55480000000002aaaaaeefb63fdb1fd4db1fed8fea1f9f811136f7e929501ffff494a80ffff4088ff903fc81f6d8816c40fbd401f911ff207f903eff903fc81f7fc03f
  | 0, 4 => 0xf11c9f0e4f86be4f8727c35f8787e3e0f39879cc7679cc3ce63bccccffffffffffffffe4a55252aad555555ddb6b500002b5b5a80001fc00031bbbffffffeaff929549402b555555113fffe929501ffff494a80ffffc044127009380ac938049c0578181f911ff207f903eff903fc81f7fc03f
  | 0, 5 => 0x889ffff494a80ffffa4a5407fffe1ffe4a55252aadff6affb57f550057ffffffffffffffffffffffffffffa22494affffc024a57fffe03fffcc223fe40ff207dff207f903eff807f113fffe929501b7bf494a80ffff8088df102f881f7fc81fe40fbba01fa22494affffc024a57fffe03fffcc
  | 0, 6 => 0x889ffff494a80ffffa4a5407fffe0447fc81fe40fbfe40ff207dff00fc44127009380ac93a049d05781a1ffff9295494aab7fffffffffd555554449295ffff80494aedefc07fff91fffffffffffff252a929556aaaaabffffffffffffe4a55252aad555557ff9295494aab7fffffffffd55555
  | 0, 7 => 0x11049c024e02b24a0125015e0407e220938049c05649c024e02bc0c0fc88db102d881f7fc81fe40fbaa01fc44ffffa4a5407fffd252a03ffff04449295ffff80494affffc07fff99ddf6c55b62aa9b63fdb1fd43f150088ff903fc81f7fc81fe40fbfe01fc44ffffa4a554ffffd252a03ffff2
  | 0, 8 => 0x4449295ffff80494affffc07fff99fffffffffffffffffffffffffffff77006fc037e08037e01bf0401fe008824e0127015927009380af0303ffff252a929556ffffffffffaaaaabbbbffffffff57252a929502aaaaabffdf7bafbddfe4a55252aad111157ff9295494aab7fffffffffd55555
  | 0, 9 => 0x999ffff6deaabffffb6f555fffffe001b7abfed552dbd5ff6aa9fffffd1124a57fffe01252bffff01fffe67ff9295494aab7fffffffffd55555889ffff494a80ffffa4a5407fffe0447fc81fe40fbfe45ff22fdff05fc88ff903fc81f6f8817c40fbdc01fc44ffffa4a5407fffd252aa7ffff1
  | 0, 10 => 0xfffffffffffff9295494aab555555ffe4a55252aad7deebef77f44445488ff903fc81f7fc81fe40fbfe01ffff9295494aab7ffff6f7f595555011049c024e02b24e0127015e0607e446f8817c40fbfe40ff207ddd00ffbbed8ff6c7f536c7fb63fa87e7e03bb00005b5abf80002dad5fc0000f
  | 0, 11 => 0x7760000b6b57f00005b5abf80001e889252bffff009295ffff80ffff3088ff903fc81f7fc81fe40fbfe01fc44ffffa4a5407fffd252a03ffff0110494024a02b24e0127015e0207e220938049c05649c024e02bc0c0ffffc94aa4a555bfffffffffeaaaaac44ffffa4a5407fffd252a03ffff0
  | 0, 12 => 0x889ffff494a80ffffa4a5407fffe0889252bffff009295ffff80ffff311124a57fffe01252bb7bf01fffe47ffffffffffffffffffffffffffff999ffff6deaab9295004001555555fffffffffffff252a929556aaaaabfffffff6f7f5a4a55252aad555507ffffffffffffc94aa4a555aaaaaa
  | 0, 13 => 0xfffffffffffff9295494aab555554889252bb7bf009295ffff80ffff12227fffd252a03fffe929501ffff83bb00005b5abf80002dad5fc0000fffffffffffffffffffffffffffffe447fc81fe40fbfe40ff207dff00fddd80002dad55800016d6afe000068006d6ab6b55480000000002aaaaa
  | 0, 14 => 0xfffffffffffff9295494aab555555ffe4a55252aadffffffffff5555567e7fffdf7baee4a54210825555555ddb6b500003fdb5a80001fc00033223ec40f6207dff207f903efa807e447fc81fe40fbfe40ff207dff00fddddb702dbd5fedb816deaff8181f911ff207f903efb103d881f7e803f
  | 0, 15 => 0xfff252a929556ffffffffffaaaaab3f3fffefbdd77ffff7deebbfffffc0000000000000000000000000000222494affffc024a57fffe03fffcc11049d524eaab24e0127015e0757e889252bffff009295ffff80ffff3044127009380ac938049c0578181f88824e0127015927009380af0303f
  | 1, 0 => 0x11049c424e22b24e0127015e0647f113fffe929501ffff494a80ffffc11124a57fffe01252bffff01fffe6444ffffa4a5407fffd252a03ffff0223fe40ff207dff207f903eff807ffffffffffffff252a929556aaaaa84416f14b78aac938049c0579595feee00df806fc1006fc037e0803fc0
  | 1, 1 => 0x110494024a02b24a0125015e0007fc1f0c678633898633c319c433330377006e8037408037401ba0401e000006d6ab6b55480000000002aaaaa223fe40ff207dff207f903eff807e889252bffff009295ffff80ffff311124a57fffe01252bffff01fffe60886deab6f555927009380afababf
  | 1, 2 => 0x223fe40ff207dff207f903eff807e889252bffff009295ffff80ffff33ffc94aa4a555bfffffffffeaaaaa800000000000036b55b5aaa555555223fe40ff207dff2aff957eff8affffffffffffffffffffffffffffffc88ff947fca3f7fc81fe40fbfe45fc44ffffa4a554ffffd252a03ffff2
  | 1, 3 => 0xfffffffffffff9295494aab555554001b5aadad5520000000000aaaaa888ff917fc8bf7fc81fe40fbfe15ff88e4f8727c35f27c393e1afc3c3f000dad56d6aa90000000000555555ddfffffb7bfa9ffffdbdfd4ffffc2227fffd252a03fffedad553ffffaeee00d5006a81006fc037e0803540
  | 1, 4 => 0x4449295ffff80494affffc07fff99113fffe929501ffff494a80ffffc11124a576f7e01252bffff01fffe2222494affffc024a57fffe03fffcc4449295ffff80494affffc07fff99fffffffb7bfadffffdbdfd6ffffc2aaffffffdabf64a552400a955555222494affffc024a57fffe03fffcc
  | 1, 5 => 0x4449295dbdf80494aedefc07fff80220938049c05649d524eaabc0d5fc88db102d881f6d8816c40fb8001feee00df806fc1006b8035c0803b80889ffff494a80ffffa4a5407fffe1777fed5ff40ffff6affa07fff00fddd80002dad5fc00016d6aac00007555ffffffb57effffffdabf7fffff
  | 1, 6 => 0x11049d524eaab24ea927555e07ffe001b5aadad5520000000000aaaaa999ffb57fffff7fdabfffffbfffffc44dbdfa4a5406defd252a03fffc0fffffffffffff9295494aab555555bbb6f7fffff05b7bfffff82ffff304412714938aac938049c0578195fc44ffffa4a5406defd252a03fffe0
  | 1, 7 => 0x4449295ffff80494affffc07fff99ffe4a55252aad6deab6f57f40405444127009380ac938049c0578181feee00df806fc1006a803540803a80889ffff494a80ffffa4a5407fffe1ddf6c7fb63fa9b63fdb1fd43f3f0088ffb57fdabf7fc81fe40fbff55fccc92950040017fffdb7aaad55555
  | 1, 8 => 0x4449295ffff80494affffc07fff99113fffe929501ffff494a80ffffc088ff903fc81f7fc81fe40fbfe01fc44ffffa4a5406defd252a03fffe0eefb63fdb1fd4db156d8aaa1f9501ffedbd56deaff6deab6f57fc0c0fd5536f57fffeac0201252a0555555444ffffb6b554ffffd252a03ffffa
  | 1, 9 => 0xfff252a929556dbdfffffeb2aaa88447fc8bfe45fbfe40ff207dff0afeeedb5a80001fedad40000ac000195ddb6f55b703fdb7aadb81ff0303fddc01bf00df8200df806fc1007f81ffe4a55252aadffffffffff5555540036b55b5aaa40000000001555557ff9295494aab7fffffffffd55555
  | 1, 10 => 0x6672400929554ff6afffffeaaaaaa447fc81fe40fbfe40ff207dff00fc88df102f881f6f8817c40fb9801f8f83ce61e731d9e730f398ef3333f889b7bf494a80ffffa4a5407fffa1113fffe929501ffff494a80ffffc377006fc037e08037e01bf0401fe0222494affffc024a57fffe03fffcc
  | 1, 11 => 0xbbb6d6a00007fb6b500003f800066220928049405649c024e02bc040ffffffdabfed5fffed5ff6afffe01ffffffffffffffc94aa4a555aaaaaa11049c024e02b24ea927555e06afe220938049c05649c024e02bc0c0fc88ff957fcabf7fc81fe40fbfe55f911ff207f903eff903fc81f7fc03f
  | 1, 12 => 0x4449295ffff80494affffc07fff99ddf6c7fb63fa9b63fdb1fd43f3f011124a57fffe01252bffff01fffe608824e0127015927009380af0303ffffffffffffff9295494aab555554eec00016d6afe0000b6b57f00003d1124a57fffe01252bffff01fffe66ee00df806fc1006fc037e0803fc0
  | 1, 13 => 0x11049c024e02b24e0127015e0607fbb8037e01bf0401ba00dd0200fa03bbedeffffff536f7fffffa9fffe66ee00df806fc1006fc037e0803fc0554dbd5ffffab6deaffffd5ffffff776dad40000ff6d6a00007f0000cfbbc94aa4a5553fffffffffaaaaaaa22494affffc024a57fffe03fffcc
  | 1, 14 => 0x223fe40ff207dff207f903eff807fffe4a55252aadffffffffff555556227fffd252a03fffe929501ffff8111ff28ff947eff947fca3f7fccff4449295ffff80494affffc07fff99113fffe929553ffff494aa9ffffcc88ff903fc81f7fc81fe40fbfe01f911ff2aff957eff903fc81f7fcabf
  | 1, 15 => 0x2236c40b6207dff207f903eea807eeec00016d6afe0000b6b57f00003fbbed8ab6c55536c55b62aa87e000000000000000036b55b5aaa555555bbb6d6a000056b6b500002b000061fffffffffffff252a929556aaaaab77006a8035408035401aa0401800111ff2aff957eff957fcabf7fcfff
  | 2, 0 => 0x5f4fbddffffbb7deeffffddffffffffe4a55252aadffffffffff5555555536f57fffeadb7abffff57fffffffffffffffffffffff6f7f5bffffaffffffffffffffffffffffffffffe447fc81fe40fbfe40ff207dff00ffffffffffffffffffffffffffffffc44ffffa4a5407fffd252a03ffff0
  | 2, 1 => 0x554dad56dffab0000004a8155555400104228211000000000000222203ffffffffffffe4a55252aad55555222494affffc024a57fffe03fffccfff7deebef77fffffedefeb6eeef400000000000001205090280050503ffffffffffffffffffffffffffffffff6fd7b7ebffffffffffffd7d7f
  | 2, 2 => 0x1f079cc3ce63b3ce61e731de6667ffffffffffffffffffffffffffffff83e18cf0c67130c458622886644078be4f8737cb7f27c39be5bfc3c3ff11c9f0e4f86be4f8727c35f8787fffffffffffffffffffffffffffffd7d3ef77fffeec4211252a25555550f83ce61e731d9e730f398ef3333f
  | 2, 3 => 0x554db40ffb52b6deaffffd5ffaaff3300254000004012a0000020000006e9b7289380fcdb9449c07f8181f855120500000a0902800005000000ffffffffffffff6fd7b7ebffd7d7ffffdbf5edfafffffffffffff5f5ffffdf7bafbddffffffffffffbbbbfffffffd7ffebffffffffffffffd7f
  | 2, 4 => 0x1f07bcd3de6bb3ce61e731de7677f3300254000004012a00000200000377006e8037408037e01bf0401ea07fffffffffffffffffffffffffffffffff6affb57fffffffffffffaafe889252bffff009295ffff80ffff33c4727c393e1af92c1c960d7e141f8f83ce61e731d9e774f3baef3377f
  | 2, 5 => 0x1f079cc3ce63b7deebef75deeeefeccffdabfffffb6cc0b6f57deaeafc0000000000000012a00950000aa00f83ce61e731d9e730f398ef3333ffffffffffffffffffffffffffffff157fffe929529ffff494a94ffffc3ffc94aa4a555bffddffeefeaa88a9f9ffe67ff33ffff33ff99ffff33f
  | 2, 6 => 0xee360f1b07941b078d83ca0787815564a552400a9ffffff6afd555557fffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000006d6ab6b554aaaaabbbbffffffff57ffffffffabffffffffdb7aadbd5ff6f7fffffadabab7799fff87ffc3ffffc3ffe1ffffc3f
  | 2, 7 => 0xfff6deab6f57fffffffffffeaeaffc1f0c678633898633c319c4333303ffedeffffff5bfffffffffffffee80024200000148000000000000022fffffffffffffffffffffffffffff333fffedbd557ffff6deaabfffffc7c1e730f398ecf39879cc779999f8000000121014800000000000000a
  | 2, 8 => 0xffffffffffffffffffffffffffffe3e0f39879cc7679cc3ce63bccccffffdf7bafbddfefbdd7deeff9999f8771b078d83ca0d83c6c1e503c3c01f079cc3ce63b3ca41e521de6447ffffffffffffffffffffffffffffffd576fd7ffffae0241252a85555550f87deebef75d9e730f398efbbbbf
  | 2, 9 => 0xfffffffdbdfd6ffffffffffffffea155fdbedad57a240a000014aaaaabfffb7ebdbf5ffdbf5edfaffe1e1ffffffffffffffffdabfed5fffeabfdfd252a929512ffffffffddaaaaaa3e0f39879cc7679cc3ce63bccccff77006fc037e08037e01bf0401fe0222494affffc036b57fffea7fffdd
  | 2, 10 => 0x554dbd5dbdf826deaffffd5ffffea447fc81fe40fbfed5ff6afdff55feeedb5a80001fedad40000fe000198006d6ab6b55480000000002aaaaa1f079dd3ceebb3ce61e731de6777e001b5aadad5521205090280afafa87c1e730f398ecf39879cc779999f80000088004400000000000000880
  | 2, 11 => 0xfffffffffffffdbdfffffeb7fffdde2393e1c9f0d7c9f5e4faebf0f5fc44127009380adb7aadbd557ababffffdbdfffffeb7fffffffffffffdd55400000095020000004a81000001ffefbdd7deeffffffffffffddddffe67ffffb7ebafffffdbf5d7fffffa22494affffc024a57fffea7fffcd
  | 2, 12 => 0xfffb7bfffffd6ffb57fdabfffd53be2393e1c9f0d7c9f0e4f86bf0f0ffc4727c393e1afb7ebdbf5d7ebebffffdbdfffffeb494aa4a555aaaa88889ffff494a80ffffb6b554ffffea3e0f79a7bcd7679cc3ce63bcecefe667fffd252a0bfffe929505ffff80000000000000000009080a400005
  | 2, 13 => 0xeeffffffffffddbdfffffea7fffddfffffffffffff252a929556aaaaabffffffffffffffffffffffffffff8006d6ab6b55480000000002aaaaaf99ffffedfaeb929540482155555444400000000a80000000054000002227fffd252a03fffe929501ffff84440015000000000a800000000000
  | 2, 14 => 0xddc01ae00d70200df806fc1006e81fffffffffffff252a929556aaaaaa227fffd252a03fffe929501ffff87ffffffffffffc94aa4a555aaaaaa889ffff494a80ffffa4a5407fffe1e2393ebc9f5d7c9f0e4f86bf0fafcccfff03ff81ffff81ffc0ffff81fdddfffffff57ffffffffabfffffff
  | 2, 15 => 0x667fed5fffffd9200494aaa555554667ff81ffc0ffffd5ffeaffffd5ffffdb7aadbd5ffffffffffffababfafa1084494a893ef77fffeed55555fffffffffffff9295494aab5555540000000000000dad56d6aa9555557fffffabffd5ffffffffffffffabffffffffffffffdf7bafbddffbbbbf
  | 3, 0 => 0x6d6ab6b554aaaaabfffffffffffffffffdbdfd6ffffebffffdabfed5fffffffffffffeabff88e4f8727c35f27d793ebafc3d7ff33fff0fff87ffffafffd7ffffafe00000000000004840000029000047fffffffffffffffffffffffffffffffffb57fdabfdb7aadbd5ffa903f
  | 3, 1 => 0xfffff6affb57f9295494aab550055ffe4a55252aadffeafff57f5540547c1ef34f79aecf79a7bcd779f9ffffff6fd7b7ebfc94aa4a555a8282afffffffffffffffffffffffffffffbfbffffffff77ffffffffbbffffffffffffffffffedbd56deaffd5d5ffffffffffffffffffffffffffffff
  | 3, 2 => 0xf77fff5ffffff9290494aab5555540000000000000dad56d6aa9555555fdfff77ffffffffbbffffffffffff88e4b0725835f27c393e1afc143ffffffffffffd69295494aab555551e2392c1c960d7c960e4b06bf000ffc4727c393e1af93e1c9f0d7e1e1ffff9295494aab7fffffffffd55555
  | 3, 3 => 0xfff6deab6f57f9295494aab4040543e4f39879cc7e79cc3ce63fccccfc0036b55b5aaa40000000001555557ffffffffffffffdabfed5fffeabff55dbf5ffffebedfafffff5fffffff33ffffdbf5d7ffffedfaebfffffd1124a57fffea5252bffff01fffe7000000000000036b55b5aaa555555
  | 3, 4 => 0xccdffffffff80ffffffffc07ffff8447fc81fe40fbfe40ff207dff00ffddfffd7ffffffdbe1edfafff5f5fd55921500002a490a800015000000a2bfe62ff207dff317f903eff807fffefbdd7deeffffffffffffddddfeaaffffffdabf6fbdd7cc4fbddddf80000000000000000000000000000
  | 3, 5 => 0xfffffffffffff9295494aab555555fffffffffffffffffffffd6fffffa227fffdb5aaa7fffe929501ffffd788e4f8727c35f27c393e1afc3c3ffffffffffffffb6f55b7abff5757e001242a92150000000000002a2a007c1e730f398ecf39879cc779999f911ff207f903eff903fc81f7fc03f
  | 3, 6 => 0x1f079483ca43b3ce61e731de6227ffffdbf5edfafffffafffd7ff5f0fc0036b55b5aaa40000000001555553339200494aaa490024a555000000ffffffffffffffffffffffffffffebe9f7bbffff76fbdddbdf92ffffea22494a8000003fffedad552aaaaa911ff207f903effb57fdabf7fd57f
  | 3, 7 => 0x889ffff494a80ffffa4a5407fffe1ffffffffffffffffffffffffffffeeedb5a80001fedad40000fe00019ffffffffffffffffffffffffffffffffb7bfffffd6ffffffffffffffbb113fffe929501ffff494a80ffffc07c1e730f398ecf39879cc779999feeeffffffffd5fffff6f7e0bffffa
  | 3, 8 => 0xee360f1b07941b050d828a078501eefdbe1edfaffedf0f6fd7ff0f0fc0000000000000000000000000000707c319e18ce2618cf0c6710cccc0444dad5ffffa9494affffc07fffddffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc94aa4a555aaaaaa
  | 3, 9 => 0xf11c9f0e4f86be4f8727c35f8787fe23b7ebdbf5d7c9f0e4f86bfafaffc4727c393e1af93e3c9f1d7e1e3ffffffffffffffc94aa4a555aaaaaa1f0fbdd7deebb1084084209555555e2393e1c9f0d7c9f0e4f86bf0f0ffffffffffffffffffffffffffffff8ff3fe79ff3df9ff38ff9cff3f3bf
  | 3, 10 => 0x66600009215540000490aaa000001403b7ebfed5d3dbf5ff6ae9fffffe227fffd252a03fffe929501ffff8111ff207f903eff903fc81f7fc03ffffffffffffffffffffffffffffffffe4a55252aadffffffffff5555557d3ed23fed4edf7bbffff77feabf833000009028a0000048145000000
  | 3, 11 => 0xfff252a929556f6fd7b7ebfa8282a3e1f7bafbdd7679cc3ce63beeeefc0000000000001b5aadad552aaaaa911ff207f903eff947fca3f7fc47f444dad5ffffa90000494a8055555555648540000a9feff6d6afd555557fffffffffffffffffffffffffffff88e5f8f2fc75f27c393e1afcbcbf
  | 3, 12 => 0xaabb7bfff6ad4ffffffb57effffba220938049c05649c024e02bc0c0fc0000000000000240a1205000a0a07ffffffffffffdb7aadbd5ffababff11c9f0e4f86bedfaf6fd75fafafffff6f7fffffadb7bfffffd6ffff303b8d83c6c1e506c1e360f281e1e0788e4f8727c35f27c393e1afc3c3f
  | 3, 13 => 0x95004a806d6ab6b554aaffabe220241012085dbf5edfaeb5555547c1e774f3baecf3ba79dd7799fffb0300004108a20000208451000000ffffffffffffffffffffffffffffeccc0001242aa800009215540000004400400020009b7aadbd556aaaaa911ff207f903eff903fc81f7fc03f
  | 3, 14 => 0x13324a54010005252a008002000002feffdabfe91ffffffffddfffeabf90100000000220000000011000000fffffffffffd6ffffedefeb7ffff1ffffffffffffffffffffffffffffc0024855242a01242a9215007e7e00006d6ab6b55480000000002aaaaa
  | 3, 15 => 0x777ffd5ffffffffeafffffffffffe000000000000082114108801111000036b55b5aaa490800000535555d800000000000036b55b5aaa555555fddffffffffebfffffffff5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa22494affffc024a57fffe03fffcc
  | 4, 0 => 0x95004a800000000000005500eec00016d6afe0000b6b57f00003fccfffd7ffebffffe1fff0fffff5ffffffffffffffffffffffffffffff777ff40ffb57fffeaffffffffaafffffffddffeeffffeefff77fffccfeaaffffffdabf7fffffed5fbfffff8fc3ce71e731d9e738f398ef3333f
  | 4, 1 => 0x4449295ffffa9494affffc07fff9de2393e1c9f0d7c9f0e4f86bf0f0fe227fffd252a03fffe929501ffff80000000000000000000000000000000000000000006d6ab6b554aaaaab776dad40000ff6d6a00007f0000cfffffffffffffffffffffffffffff80000000000000000000000000000
  | 4, 2 => 0xfff252a929556ffffffffffaaaaaa44648012400a9fed5ff6afd55555411000000014000000000a0000000000004a8025400000000000002a80fffffffffffffffffffffffffffffffffed5ff6afffffafffd7fff50ff7f7fffffffeefffffb7bf25ffffd2aa0080494a8136f57fffead55555
  | 4, 3 => 0x4840000029242000001480006600000000000009215490a801515004436f55b7aaadb7aadbd557fffffcfc92950842097fffdf7baed55555ddc01bf00df8200df806fc1007f80000000000000048400000290000440000000000000000000005200000800490aa4854036b55b5aaa5fdfd5
  | 4, 4 => 0xfffffffffffffffffffffffffffffffedbd56deaffffeafff57fd5c0fffffffffffff5bffffffffffffffe8ff3fe79ff3df9ff3cff9eff3f3ff4449295ffff80494affffc07fff98220938049c056dbd56deaabd5d5fc0036b55b5aaa40000000001555557ff9295494aab7fffffffffd55555
  | 4, 5 => 0xe0f8622c31144c3116188a219800199bffffffff01ffffffffa9fffff47d9e730fb9cfcf3987dce7f9999f8f87deebef75dbef75f7baefffffffffedfaf6fd7fffb57fdabffad07fe2393e1c9f0d7cbf1e5f8ebf1f1fdddfff57fffffedb816deaffd5d5ffffffffedefeb6deffffff5bfffe4
  | 4, 6 => 0x110cbd165e8ab24e0127015f1717fddffffffffffbfffffffffdfffffc3b8d8286c14506c1e360f281e0a030300004108a200002084510000000000095004a80004a802540007f81fffffffffffff252a929556aaaaabfffffbbffddffffffffffffffbbf800000000000036b55b5aaa555555
  | 4, 7 => 0x99849ea24e02b24f5127015e0607e00000000000000000000000000003fffffabffd5ffffd5ffeaffff81fb33ff207f9abeff903fcd5f7fc03f000dad56d6aa90000000000555554221b7aadbd5560100008002aaaaa8000000000000000000000000000008800000000010000000000800000
  | 4, 8 => 0x9215490a800000000000151500000240a12050012050902800f0f03fffffabffd5fffed5ff6affff01f800000000000000054002a00005409f9ffff7deebbffffbef75dfffffee2c93814de2de49c0a6f16fc0c0ffffedeffffff5bfffffffffffffeefffffffffffffc94aa4a555aaaaaa
  | 4, 9 => 0x223fe40ff207dff207f903eff807e447fdabfed5fb2400920054aaaaaaaaffffffdabf7fffffed5fbffffffaa8090494aa1404824a550800000333ffd5ffeaffffe07ff03ffff57f557fffe9295a9ffff494ad4ffffc3e6727eb93e1af93f5c9f0d7e1e1f8f83ce61e731d9e520f290ef3223f
  | 4, 10 => 0xffffffffffffffffffffffffffffe889b5abffff52dad5ffffa9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff889ffff494a80ffffa4a5407fffe03e0f29079487679483ca43bcc00fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 4, 11 => 0xfffff6affb57fffffffffffffaafe221b7aadbd55649c024e02beaeafffffffffffff5bffffffffadffffe7ffffffffffffffffffffffffffff223fed5ff6afdff6affb57effffffffffffffffffffffffffffffffffc3b8d83c6c1e506c1e360f281e1e00006d6ab6b55480000000002aaaaa
  | 4, 12 => 0x660000120514000009028a000001e2393e1c9f0d7c9f0e4f86bf0f0fffffffebfff5ffdbf5edfafff5e1f8006d6ab6b554a0845042202eeeea4449295ffff806d6affffd4ffffbb416084400008904220000440000000036b55b5aaa4000000000155555666ffffffffd4ffffffffe03ffffe
  | 4, 13 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeec94aa4a415bfffffff5feaaaaafccfffff6fd75fffffb7ebafffffffffffffffffff9295494aab555554889252bffff009295ffff80ffff3088ff903fc81f7fca3fe51fbfe23f8f83ce61e731d9e730f398ef3333f
  | 4, 14 => 0xeefb7bfffffd4fffffffffeffffba00000000000000000242029000017fffffbbffddfffed5ff6affff11ffffffffffffffffffffffffffffffbfbffffffeefffffffff77fffffffe23b7ebdbf5d7c9f0e4f86bfafaffffffffffffffffffffffffffffff9f9ffeefff77ffff33ff99ffffbbf
  | 4, 15 => 0x8800440000881fffffffffffffffeafff57fffeaffffffffffffffe4a55252aad555557aaedfaedefe176fd7ffffafffff5223fe40ff207dff207f903eff807ffbbffffffffd7b7bfffffc2ffffb97d3ef77fffeedf7bbffff77ffffffffffffedefeb7ffffffffffffff5
  | 5, 0 => 0x1fffffffffffffffffdbdfd6ffffea7e7fda9f690effffefbdd77feabf80000000000000000000000000000ffffffffffffffff77ffbbffff77e0009080000052dad56d6aa95555deaac94aa4801524a552400a8000007ffffffedefeb5f7bafbddffbbbb5
  | 5, 1 => 0xdad56d6aa90000000000555555ffffed5ff6affffffffffffff55feaafb7ebd9a1f7fffffed5fbebebf80009028481400000000000028280444dad5ffffa9494affffc07fffddfffffffffffff7deebef77feeeefc0036b55b5aaa40000000001555557ffffffffffffffffffffffffffff
  | 5, 2 => 0x889ffff6d6aa99295000000555554feefb997deeffffddffffffddddfc00000009080a4000048405200007f07c3116188a2618cf0c6710cc440f550120929542edfafffff5aaaaabeabb7ebffffd7dbf5ffffebfffffd55000000254080000012a04000000f83ce61e731d9e730f398ef3333f
  | 5, 3 => 0xfbbfffffffafffffffffd7ffffffeccffdabfffffbfed5fffffdfffffd8180002084511b5abdef7daaaaaa80000000000000000000000000000fffff6affb57fdbdfffffeb7faaddfffffffffffffffffffffffffffffddfffd7fffffffec1ff6affff55ffffffffffffffedeffffff5bfffee
  | 5, 4 => 0x1f079cc3ce63b7deebef75deeeefe001b5aadad5520000000000aaaaa80004814240a000000000000141407ffffffffffeb6deffffff5bfffeca8bffff494ac4ffffa4a5627fffe000000000000000095004a80005501807fb57b7eba7fdabdbf5d3ffffffffffffffffffc94aa4a555aaaaaa
  | 5, 5 => 0xffffffffffffffffffffffffffffffffffffffffff252a929556aaaaabffffffffffffe4a55252aad555550006d6ab6b55480254012a02abfea667fed5fffffdff6aedefea7ffff5fbbffffffffd7252a929542aaaaa888ffb57fdabf7fc81fe40fbff55ffffffb57fdabffb7ebdbf5ffe943f
  | 5, 6 => 0x1eefffebfffffffff5fffffffffffc7d9e730fb9cfcf3987dce7f9999f80000000000148000000000000002f11dbf5edfaebedfaf6fd75fffffffffffffb7bfadffffffffffffffd501000000044000000002200000004cc009500000136ffdb5aaad55555
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 115 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 115 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 695 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 695 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 695 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 695 then wireAt i else 0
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
  | 5 => 25
  | 6 => 478
  | 7 => 1966
  | 8 => 1836
  | 9 => 437
  | 10 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xcf6868fdb4ad340cafbcd00aa78301e8781ce2576ff301d969b1a286697b8f27676c48ff670fbdd058f5b9185261015a474db2d545e68dac3d4063563630fbc3328b3e312feb79cc2daa548b291d8314192dba680aed39620523df3d02d47f3d01a7c757
  | 6, 0 => 0x9b3cde609784a48095d52820957e937094d4ea109309f470910bcac0870fc05080e8f0c080114d407f4533707cb05c607b556ae07b4ca6f07b114bb07a7391807a5555b074b1aa9071cfd2d071b86fe06c31d5506c297e2066d374e063869a106043cd1060160dd05f2aede05eaf51105db903d04c85c2904b2344b04af5c0704a87f4e04a19f840495f27f04638d7f043906d103c1a6910399715b03852ac4035bef23035a0314032289a2031d7f890308a99a02e35eca02bf9df5029c5872028988fa027a2ac70273fa09020fe64c01f94ebd01cafd5b017d21a5016b8a290101a17200e4a89d00dd301b00be300300aba53100a4ae5000606a1b004a80c7
  | 6, 1 => 0x16818ca1160e339b15dddb6d15da401b1597d318158a27e115679bdf155769a2154015ec150ac9d514bde348149874161481fe261463cf0d145951a11456662813ea612a13ddfe66139c5f341371ba581323411e131a6716131661321315abe212d151dc11c2d2f511b8198a11a2a97d1121617711167171110bae0c10f8fa3d10d6425a10bfd4c410b5852f10a51c68107c6ba4107b6cfc0ff7f5310fce7e350fcd6e830fb8f00c0f6713290f41b4830ed009e00ec2c1e20e332d6c0e331f310ded40890de2b6070d2c81660d13d8080d0542d00cf73ed60cec15830c9aba110c98badb0c3345a80c29e5a00c08bfa30b3ddbe80b001e870a8a836d09c13781
  | 6, 2 => 0x277b7a302779e59a26e06c5526985b0b2656a95226071f2825a603de2511209c24e9bd9824886eb6243ec29a23e63e77234878d822f884d1225f50e621d94bcd21520cc1213fbfe4211a90692101042920aaa2b4209cd4b82002d84a1f0f85161f0bfb581eb1db901eb03d1f1e0127141de671491d2751341d18fb001c9e7c701c8ac9331c8960f61c58a7b51bcd8b871b850c861b7a6f1e1b45e5d41b3e3d061ae5eb961ad85f591ac5e82a1a67876e1a1c8ec71a18f74a1a0dbb5e1a0be2f41a049e2f1996b0f9198dc78c198311c8195dca51195d3b78192431181902c96318bbf47e18b14c2f18660f521861f38c173dc097173c4241173334c51711e072
  | 6, 3 => 0x3aa095873a9b91063a7c639c3a25f30539afa5f8399d02463948ae87391a46de38c5309538a5b2aa38041ca9380263e438006d5237f36f8f3787facc37510b813704c3da35becfe035a50a7f358dd3c3350edb9d349f99133462c85c345ea83f33fe26b033d3857533c98d7b32943c6a3272cfcf31726c163135b44e30f856d030d64134308b83443053fd8f2fb9f0b92f7295872f66d9262f49f5432ddf671f2dc997b22db961562d9d4e3a2d83265f2d2d12c92d005b922cc25ab32c89de092c4cf7592c38d5ea2c204a642bc672542b556ce82adb47af2ad064ef2a92c10e2a733de42a0c2b58298cbcad296ec89d294da98028b5e9fe2891c63627c3eeaa
  | 6, 4 => 0x556b2ac5554b1c515547fb36553a878a54de855653cd1a2251a1289951947f4650f994f550a15a015054c5f14fb9ad684f7e12af4f7541124f4c73ba4f0cd8b44efbdb254ee1ff834e73d37b4ded6ef94cace2ca4cab23624c00a6834bfee4514b39e510494f8bf9493498f7492a243e47497cfa46fe366046674be34652c668460e47dd45db6d97457f8bd3452a491544f6a88d44ab218b4437465c442fb5fd442a5b8a43e9ae1343e7d3b743b061d0435be63441ad0461419daaec4143180b40f1edaf40b4ea4d407d6027407b85cb3fb673e63eb390803e5b71403df741903db2e8d83d910dbf3d8989c43d76e7513d632f873d6191163c7a60a53b471781
  | 6, 5 => 0x7a32c7a079baff9279ac446b7933927578d0198f76d1e14e768f6efd749380ad7365936272fe05c6719617dd718209fa70decea9707d7a1a701b00106fbfe80e6f6aacb56f503fda6e84931c6d9184666ca4f25f6bf8ddb86bd7a3f369ee3a9a696edaf369421ea6693dfb2768ea3cb868b52fbf67b317c26751ea1a668480d9666c3f7b65b38af16559bd216549e9d46521ffb364e353d0646d2c86637fbb056331984862ccc5a26142966a60ec3c3c60dad46360d1d74360b69cdf5ef7e85f5e07110d5c1301535aba44bf5a70bca559af492d5987ed1f597504fa5966dcc958d1e2e9584d19bd5810e87f57df66af57c1fe675794d7005776848c56f2029d
  | 6, 6 => 0xb0c79cd6b05ec419afaafd3eabd6af28aafe42b1aab9ce36a833af8ca71fa584a5d6e5eba593bba4a5363cc2a3f02898a3dfd710a2549777a214effba1ff4daaa13b20439fa704609f1a227b9eaf10599b279253994a66d89946a97898e48e9496e2ea8c966c7cd09664d23695a67ac8940fcbb293b0a070923b1b9b90f8c29890f813bd8f0a00168e127c138daa6d738d935dac8c977c688bd7b68f8b1b88548af2686b8ac59b7f8a9f8aed8a98fbfa897cdb1089309cae890010b7844928f283f429bb8360bc46834bd75c8341c60083201b7b81063e3f8014c0727f0b233b7f043e817cd360937c6fc39d7c55a4e27bd77ad07bba5b997ba705f77a3925d6
  | 6, 7 => 0xfd047fa0fc49901ef114375fec303746eb9a712de5eab54fe5d11708e3eb047be227e5b4e00fa5dbdfcc9485dc047debdaaeae07d95b38eed85b3a78d5aba695ce301b05cbac0d68cb699b17caec478fcab1ed72c9b41bedc647e137c4673d9bc0d309d2bc4d070eb9edecdeb977fd8eb290a47eb216cfcc
  | 7, 0 => 0x29f6187029c58720296e84b0280ba7a0278d243027827c70275e4da0265fdca0262cf3f025e874c0254e32b0253d90702381d550231b125022913060221eb3a0210c08b01f6a8d401eb89ef01e6bcb301e15b0901dda71f01dd052301db06fa01c9156b01aec4fc01abe9e401a8475d0176ff1201725278016ad95f016ac64e0167c485015d7474014b3f95013881ee012d08d80124bc95011fb4d50118fbb7011866cd010942f701087cee01084c0800f6b17700ee9ca500d9827900c6579200bd337000b1bbfc00aba531009bd81f009871300078e0bf007375950052f0fd0044923f004350070038c631001bb506001b5db50018e415001278ec000a03d6
  | 7, 1 => 0x50612ee04fabaef04e02bd404dcb02204d9106a04d3dd2a04b361c404aba33a04a01a50049e8624049e265f048944f504789a5c04597f0c04535c46043b1ecd0439ba800432dfb40430c5bf042fad7d042c6cf80427cc84042566fc04229b65042034b0041e97c20416f315040c4f490406833004049b1003f721e303eb305e03e62a9203ccf1ed03ca973d03c8ca4303bec91c0399da280396ae040370213b03652a72035c28640357fa5f034d681a034cf94f034aae00033f03dd03382da7033565770334ac1803343b97032ac0470313101502ecbdf702ebf61a02ea93a502e3416002dfb56302d69ca502cbf87202c751bf02c18c3402ad7a9c02a9483a
  | 7, 2 => 0x6feeb1d06e81a1d06d4fb3a06d0366506c7f1fe06c6ce2806c21c7006b182b406aefa3d06a824c606a5063e06a1cc250694884b068821d806841949067e24d5067ddc87067907da06779f6f06753969067447100659a8730651fc1f06492da90644cbe30643f62706431b2b064198c706366b8c061bb207061b48d9060cbc7806021de105f88d7f05f7300c05f707c505f5606105f5314605f509c105ec7cac05eb609d05e8083c05e74b8a05d95f5205d6871105c89b4105bf968005b5a46b05984f1d05913f860588a68d0581832305698fa60561bf7f055ef4e40551c1ed054d6879053201ad0513ec3b0513984d0510517c051026c7050e8b76050716b2
  | 7, 3 => 0xa3569f70a32b4bc0a28cac40a242ff20a1ce84e0a1af84d0a16a9650a06899e09fe038209dd9c8a09cf2f9009c1a18509a467a709a1c664099a5ec509881042097fb31b096b3d0a09678ca5096193300951cc590950d9980946d8e209392ad8092605e50921b6ac091c554b08e944b208cae58108a3b3e508a0fbdc08966771089601f0087a70210878cb860872d72a086c3a180865d727085206a0084e34c60842f7ce08375db70834409d08271d650822fc990819847a07eccf7a07e91b6e07db44f207d92b8707cc3bbf07c4f17b07b428e00796ae7f0796254f078647260780487b077d1ca5076dc9f4075c6bb40737a838072f7f9a0725f7b4070ae7b6
  | 7, 4 => 0xcedf5460ce839c60cdcaef90cc887290cc6060b0ca338720c98badb0c822d860c8024430c7e906e0c4fa6a00c4898d50c444c3b0c426b8d0c3ca7350c3b62ca0c2663ea0c1f8f640c13eb940c00bae50bf5d3bc0bf5a4ec0bf1884e0beeb3c30be307d00bda09880bd777470bbe89090bbbabd40bb2c97e0b97408d0b801f970b77da490b536d720b4a4bbc0b41edb40b3f70720b28244b0b0bfa910b0a20740b06fef90af16c790aee041a0aeb21120ae45d550ad807ba0ad52dca0ad09f050acfa63e0ace8ffc0ab9221e0ab905a60ab3c29a0ab1b6400aa48c210a9888ef0a85d6060a833ee00a6e173a0a6344ff0a5d5a700a55a7d30a514dc30a3acb05
  | 7, 5 => 0xff2ccef0fee4cc30fdf22380fdb02730fd844240fd82aa60fd24d0a0fce9f7a0fce97500fccec9c0fc482e10fc181f30f9b97dc0f9456f00f9194690f8ee2730f677f6f0f53c7a90f4c529b0f4465780f41b4830f3ad1d20f295c630f265b5f0f24491b0f0c13280f0b9e9b0f04e1a10f026a0b0ef928360ef2ede60eede1c10edf0da00ec828840ebf23400ebaa5e50eb782210eb0408c0e8b8cce0e552d0f0e4201450e3ed8fe0e32d7f50e1cc3380e1bbbfe0e14b6aa0de1899f0dd1956e0dcf58300dc63aaf0dc590c80d9a56f70d9a406b0d91af160d8b090f0d836de50d800ce10d6b68b40d59156c0d5126320d4139910d36dc9c0d23b66c0d1ec138
  | 7, 6 => 0x121fc34d1217557512142c6c11f9275a11ed677b11df013311dcc28411da156211c742f511c2d2f511bcf44111bbd93a11baafde11b3f07511a6ff3011a12e0b119e58321193ab10115e2e2c1143ff4911429799114227aa112ebfc411185160110ebcbb10fe64a310fa68a210ea6a7e10e7175b10dff2cf10d7f8a610d6f1b210d6425a10d5f86410d04f6310cd5d8810c8b89310c4104110c2f50510b9d95910b4c02510a8328f10a0b1dd109af0591094eafe1087cb7510861d001073cfe8106ccba11069070910619ab6105e8ec5104522851044af00103623f110228119101eab2d101bd273100f85a6100dc468100779e00ff665ed0ff5ca390ff39c46
  | 7, 7 => 0x157dfd821562840b15625b76155da21115490e04153ac5d815352be01532c01f1529476015217a3c151b2a3a150ceedb14fe51d014fa70a714ec43fe14bf4ab0147687b71456e900145353eb14440c7b143d22131418cab91416aabb1404d7e313ee9f0c13cf3f1b13c3806113bdb22813b8782613af1d1f139cd475139842df137d2bd2137d159a1371900a1353064b13486a62133ced7d132de2c9132d721a132be6ae1315538412f364f612dc27bf12d99f8e12d74d1a12c7533b12b7285712b38cdc12a4e5f812a4d31912a07704129e609e129968b11286bd1312745d2f126e688f124db2131241b08112365c3b122d3dfd122d11481226743612215fbf
  | 7, 8 => 0x189c37bf188ddd57188b46e3187980d9187505fe18745e941872ff1a1862bb27185d28f6184786a5183948051831ba2317fff55c17d4744a17d3348e17c8f44317b2e66617adda7b17a9fdf517a34239178bf907177e47831779477f17405cbd17206785171d444a171cbdbf1706e8aa16fab96916f5e14616eb9f5d16eac93016b28fc216b02616169a74ff168ee86f1682f05116663c871650f74b16413b55163b08331634961b16310fd8162bc700162714de1621222a161e7c20160ebae51605b4ad160040da15fe614b15fc2c4415ede42e15e7beba15e45e1215d9c98215c9321815bc73d315b9db8315af37d915abf3ba1591b00a15890167157fa136
  | 7, 9 => 0x1c27bc151c2735d01c26a97e1c0881801bf82f101be628e21bd6a9a81bc4decf1bc384641bc2d3e41bbdf8ed1bbc16ad1bb0fbb71ba25f9e1b7662061b6ddfe61b6a1b071b6690b11b6267231b4ced001b47e2e51b3ab9de1b3a21e61b175d071b1356da1b0191591afd24b91ae7f10a1ac1f80d1abe4abf1ab8e3a51ab58efc1aa557331a508fc41a38ad481a28100b1a1b8d0e1a16ab4f1a10a0791a0c69461a0b90bb1a04213919f4e0f119d0125819bfbbd019ba28a919b55dfd199030f8198fb603198852451977251a196aa9fa1963b0dc195949ad1952a8a1194ecfc5194a3e7819101d7219007d2218fb23a818f10d7218e8906f18d9bdb818b49a9f
  | 7, 10 => 0x2042480720420f2a20363e02202e0f14200ec5811ffd05d11ff5d0d41febda7d1feb8acd1fd5e87c1fb99fff1faf2f531fa38b711f5a0e701f563d4d1f4f87b91f309d8a1f10d7251f05a6631f003ebe1efc69181ef5e6361ed95d7e1eb712ea1e9f194b1e90049d1e8c16781e8561de1e7be8871e65ae7a1e3844061e37490a1e33fd131e17eba61e13cfe01df1d2641dec34ed1da0e00c1d81b4331d72670e1d68bc551d6622f91d59175e1d4f074a1d4325771d1d618f1d191c911d12827f1cf9901f1cf0bd4d1ce087421cc012f41cbadd1b1cab6c381c9e7c701c95d17f1c9526c21c92724b1c8d8d181c7280e71c6d59a51c56d5241c5348501c468482
  | 7, 11 => 0x23bf656d23bf1de6239e551c2363b72e2347e8ff233af7222339616d232d856323254f7522fdf2c922f884d122f4153222e5ec4c22e049ef22da797522d3698622d3222c22ce29d622c975f322b4ae7422b16453227d3302227b314922766caa225db0962253fc102245c4912227ba5f220a22082200fde421f2ffb921dcbdb421b671e2217e85e32177b563215ff94f215d0cf1214305a7213cb42c212a35b0212145e2211938f621086d5e2103013a2102a7ae20fe7a9320fdbdc120fc314a20f8ba4720f3490b20edbf6520e43c7b20d6cef120d44a1520cfdc1520b6215a20ae554020ac28c820971c5c2082d2d520796914206d253f2068054820653a62
  | 7, 12 => 0x2839643928383ee727ffda7e27fb4c2f27f2ac6227e9298a27d759dc27c5963c2787dfd3277a16ae276c70b12757fe682747e27c2721f01227035a9726dff88f26d13f7426cdef2926c4124826bf7b3b26b3c300269e2371269b937e26958552267f7473267a268c266fe55a26668a43265d76572647794626396b022631c4a126232687260a4a5e25fa2c2e25ea1fa725e3017f25cd14fa257461a22562d6ab25604e9325604e3425321d7c252fa5cc24f43eaa24e5ae9b24e4034f24e0ebb824d2d26324b110f424aa1050249ef67624984e76249288442480e7c4245a37a0244a1a8c2436d86624265b6724265b4c24000e5323ed223123e3942223c4ec44
  | 7, 13 => 0x2b7b1ff42b6d750e2b695dcd2b6264c42b5b1d192b4bc9ab2b3fcf892b3fbc632b1b6c892b119da72b00fa972b008acf2ad5b0662ace5c622ac3625a2abd1bdb2ab5c91c2a83e10b2a72c0c42a55e2db2a4b17672a4759902a3ad1c92a3019f72a2da2212a26a4302a1e0d562a09a7952a07373429eeb10d29ee3a5929ec80a029e3487529e134b529e0412c29c4677d29a94a6629747e1b2966b1172959e9b22959737129551ef02941bcca2923f5262915df0728fb2fd428fb1bea28fa3d6828ede03a28e1627a28d89a7328d669cb28d4953b28cc4c4428b9001028abfd0b28a8a89f289a0a272883d6442872f57c285a52372851ad652847d454283d3e37
  | 7, 14 => 0x2f830aff2f7f854f2f565b9e2f48b4222f4869622f43331a2f40a3eb2f3d51282f395de72f33a0e62f274a692f1f332d2f0b00222f014c3f2edcb4042ed2174c2ea420e62e8fb3902e68e72c2e3d2e6c2dfbf0aa2df98bb02df639702df59dbe2df4acfb2de63d6f2ddab05a2dd849502dcef4e22db7793e2d8fa4172d5c14212d51324f2d3d39ce2d39b8772d3248a42d2f13622d23c8e82d1fe9c12d093c9a2d0125432d00a7da2cfc78282cfa25622cf517122cdc39da2cbdbf4b2c9a840d2c84cfdd2c72c3252c6a4f482c3bf7a52c31cb812c25bf572c20b4092c1934f92c0e362e2bfd57fa2bd455ff2bd0152f2bcc4ca12bc752fa2b877de62b801faf
  | 7, 15 => 0x350930f434f45d3e34f0886a34e3545f34de4a4a34d2ebce34bac4ed34b194d1348b1d79344ed7743430f52d340dfc6033fcd54f33b3230633a3750533921c2c338dd666338cc8c9338981f33375686b3356f0283355e084335506e9333d330b3322236d32f4d6cc32b7967d32b394d132a1727232901516328c7a8631decb5431db9e1631d1db6931c380da31c22ead31be7bce31be2a88314ca803314c36ad3134496531338c6c31230428310904fe30fdb59830f8a76830f8a20d30d7c82d30c1874830b7f1f03088fb52307c89fe3050a8623025204f3024b8ca30162ade300f302b3000c3ad2ff50def2fea24322fdbf05c2fca65242fafb89a2f95ad72
  | 7, 16 => 0x39797f66396aad593963f036395ff07f39595964392d6646391ddf013913734e38ee789738c7ff4638b585b138ae3a30389c9776389773323869a9e7385e6c1d38519930383bb16738160e5e38104a9f37fa085b37db77fb37c56d2e37c4b04337c176d237c0fd9237b714b637b6a59c3799e466377875dd3765d45e375b7e3f3750eb45373f3b0d372faf493722491d37096de036f19c1036c5122936c340c736b9fe9c36af999336486def363a718b362c4f58361532493607e32135e7471235dbf16235d4609b35cb1efe35becfe035b0d6ba358b2c423581f4e43579f01b35758123356a5ea2355cc055354c0cfb35469185352f1c33352af923350e015d
  | 7, 17 => 0x3e877fe23e7efae63e768ba03e6dfdc63e416e883e3e81f73e36e7773e29b41e3e1f758f3dc7038f3dc395213da6c0433d8877923d83d28f3d4287a33d2715043d10c6a93d0efe2f3d0d7d963d0d65a43cf6b8d33ce4a1c93ce012cc3cd85cd23cb2e89f3ca0e1c43c7a60a53c5e3ca23c506b1c3c335ae43c25875a3c0feb293bfbfded3bf6599d3be9f81e3bbc1e963ba11b563b9ce78f3b8db6173b653b383b3fb9723b3c40b53b2e446c3b2b47fb3b1323123b10c7133b01afda3af5b6733adac7a83ac9e5163ac7be273ab0a6773a9041623a64ca1c3a496efa3a3dd32939fd644d39eb7b5039ded1b239db8cca39cfdf1739bd99323995fe1f3984b900
  | 7, 18 => 0x4371e8ae43443e7d430cd410430bc9a6430bb2e3430ab45442f05fbf42e3891442d10a6c42c642f4428bfec142880d3e427afdc542618a4f4260e8c242601f2742550493423231e14222e1bd421a853c420a0e7941f4466341d9c7a641c8de17419d320b419d023e418bcd6c41806a7b417df7634166026b41625d09414fc848414cf98e413f3aa6413de2fd41376ae9412c854040dc4c1040d7ad0a40bc164440bb6be440ae842640ac40d8409c5c4a4095e1c34093f77c409158dc4061369940473bc140364f763feea52c3fbcbe4f3fa7a1a63fa06c913f9967fe3f8d9e323f859e1c3f6326e23f5d3ac63f2abd0b3f1f0e8b3f0a73173ecec0cf3e96d869
  | 7, 19 => 0x49e000d149b324ce49a38c7f498974044987e3684982a83a497894e14949faf7491f6b14491c8b4248f4b38e48eba98648ba4a8648b53094486b857248628d5a4857a34e48471d1647d9df9647d6a49c47af64b847a1ee1f478e57f6477f1ed347720968476a5407476697a0475e95d2475d51024721772746e9987f46dc541a46a40059468fa783465efde3464c7731464af887463264974618ca0c460e47dd45fc38f145dd5cbf45c28b3d45af7d464566707d45666db44557d69745553f884536a3da450ef0b844f93c0044e2eab444a629fc449cbc28448693af4470a9a8445eedf14424478943ee0ea843e1f0e043bb38d843b590c343a20666439de46a
  | 7, 20 => 0x4f7f18d14f572e9a4f4222b24f289dca4ea373734e98dbdb4e8d41774e787a8b4e5de8f74e43a0064e4273874e2f94364e2df1d44e1a936a4e132e364df259434de23fd74ddd2f934dd39bcc4d9e62894d9289134d77efea4d77dbbb4d5713c14d2bcbe84d12a7234d05b82c4d01c5314cf1f4504ceb95a44c5dc7914c4ac2b94c38c4014c1a1c384c1758c24c12ba8f4c0286464c01b6714bf8af0d4bebf87f4be566ed4bd0d9854bcccd794bb7437f4badd5734b9d40ac4b915ac24b8faf764b8d7a3a4b846afa4b4ac0084b499aaf4b2ff9bc4b1dcbe44af5abfc4a60eedb4a54d4594a50b8934a3457e04a31998f4a1684554a09aeb249fdcd2749fa5e16
  | 7, 21 => 0x5643a83f5631d54a562f519f562cfb8a562a9cd45611d6ff55fda47555f8ee9655e5cbd155caf85a558beff5556d3cc055577aca55483a6d5531b2f254fdcf6554d00e3154886986547496d6543398e05420ac7a5405cc0f53daca3f53d4b80753945c03537f57ba533b9832533b15a053269c8e531ce53d5302871552ada3c0529776475261c6a75241d132523618535233c95d520729d151fcf38851e0ada751e00b9b51d28fb751ce9fac51a62ac3519474975181b9b0517277a451535131514aee6f5136474e512c64ae5128bd6c51036e6250f9aefa506a55515064bdd350563a525001f03f4ff1e3124fd4581f4fbbfafc4fa04e5a4f9e9e3c4f9c5c75
  | 7, 22 => 0x5df9ade75de29c6a5ddf0c915dd824b75dd062825db18dde5daa32935d687b4d5d4ffa1e5cd7f03d5cb5710c5ca9242b5c9232595c8359a95c6a0cde5c2dad915bd63ca15b8464825b817ed15b6b12525b62528a5ae666185ac952ab5a7bb80f5a7b73755a4ec2935a3920fe5a1e11185a1c36bc59fe11b559e8d12959e3cce559b303d1599cc8c9597efbf459568937594a080e5933b108592e73a2592cad0259186d4f58f9c31958c4d63158ae9e8f58a5a8cf586739a1585d360b584d19bd5833980a580fb4a85800793e57ed458c57ed1510579bd3295797a77057791fb15776848c577117e75761e2ca575514a956d3b1c856b6adeb5673c0005661e890
  | 7, 23 => 0x690e248a68fa4fd668b7737168b04b3168a70d8a6865a77a6809581f67ba0e8267b5b5606788b3f9677905836773ea976751cf3767209e1e66e1338a66c4ae3e66ab5bb8666c3f7b664baedb6632436265f52d5a65d2911265c8699c65a3f96a65377487653448a164e5cf0264e1a5fa64b306b6647f3240640f0dfd64097a4563f4241f63e0daa363932836638c296463794d07634159c76334d06562fd6a2962ccc5a262ba7c3a6289509461fa3e756147bfd9613141236111731e610840026101de8d60fd27c860ec3c3c60a75d935fff8f605fe8db155fa2fa165f8cb59a5f6f31f15f6cbfdb5f07dace5eca9f9f5ebdc83c5e796f975e384f1c5e07110d
  | 7, 24 => 0x73659362733aa88572c9bbbc72c93b057252eaf5720ac22871e5a6dd71c56ff871bd019a718d6ea070287a17701b790070145dad6ffad4406f9346a46f8ccb306f5184f16f4053b96f3cbd886f2abbde6f1dc3336ede4d536e712be16e5534eb6e50bbda6e4e1fa76e41797c6e2a30c46e232e456e026f156dd475796dc9ac696db604526d4504996cd715586cc7947e6c93f18a6c8c0a586c8b00e06c629ead6c34a82a6c02d4b26bea76b46bd46a726bd405cd6bd2504b6bb00fcd6b545a2c6b0be2706aeef31c6ae8e6ff6a6f2c7c6a4276966a3607bf69f5f51969f5565469e97b3969ddd47969b55df06962a4de695097196948effe6931b3fe691242d2
  | 7, 25 => 0x7fa2ad497f58b18a7f359c627ebd748f7e6e4f727e2c277f7e0989707d5d0bd67d5632ee7d1390537d0c4a167cea86a77cd2d0637caa01507c61ad377c2351327c220e967c1ad69c7bb5d1627bac9c307ba352d07b8d468e7b7e3a017b6c38ee7b441b917b1337cb7b07ec787aeee8947ac44e6a7a8ccb757a50d1b57a165e9f79caac1a79be2f697996c16479924cb679776fec794e3d0278d7622378a293b6786f435c7823558277cf2def777c9cf07779487e772eb19d76f6dc3d7690817a766fd1c375d43b2975ae762f7577b3927503eb197502eb1574e8f19b74c32af674bbb5ee74ba4c7b7492766274836356746f70fc74105340739f608b7372832a
  | 7, 26 => 0x8e272b8e8de5814d8dcde8208d5831068cf6d0d78cf33dfb8cdd49138c9eb6b78c977c688c779ffb8c2912c78c08bd6a8bbcbf638b6cc2d58b64c9e78b1647718a98fbfa8a6f3fb28a6611518a07c4fc8a0077bf89c72cfb89c38c968965499388eb99df88b86641886262a5885579d58836314f88262c3d86d79ddc86a2125886822e61866dbb968632d32e86176261852414a284b6db1384a956f88499db0e841ad005840e1180839bc9d583953a6e8383f24a836a1a788325a668832039b782d57627825f4ea9825da33f821884db81e6b1c681b595bd81aeb1c681aa6ea6812fb9d481064bb580e8624880b48e3680871d248081b4db8005da9d7ffc9d27
  | 7, 27 => 0x9d88fb429d42e8ec9d2c61719d219f8f9d0edb929ccb7ce69cbe09a09c8e87659bab54439b41ed719a89a54c9a1ae87b9a01d85099ff69dd9983301d99551ad29946953798c5962e983a8190982d325e9820429697d10d7797cb79939796d05c9793350a9791fc0b97783c50976ec8329748290a9742c2b597205a6196a12b209691a5be966cbc6795a1e4da952987a094cf56219433ea8c93e49f319305cfac92b021c1929de6e2928f3749927c4b62926c7b4b924958bc9200bdaa91fd267c919e27ad9103264790faa97290ca88429094007c90651c659058424090462124903a07b59039bc068f8991c78f53906d8f3e43d48eb635f18e8c84208e51afca
  | 7, 28 => 0xb007228dafed597eafeb5584af9e9e62af801dcfaf328990af29302faef359e3aee607b8ae42d19aae337848addc2a1eadbda73aada7e014ad08e6b4acfbc508acf7fac0acc3cb35ac0b098dab097db9ab069e6faa716afcaa1dd340aa0ab546a96b5730a8fcf1d7a8d9d6f5a89ca214a8874251a86b07e9a813ca2ea73d5469a738d25ca72bc10ea71267bca6ca158ba6a2b287a69b6feba67979a2a5a7b9efa56329cca4e1d767a4cf6fa6a47b8754a39c8005a394b244a38f903da2b9f918a25ad147a209145ca1d1286aa0f35065a0a6f993a07cc18fa053ab9f9fbbee939f65e3899ed3dfdf9ed1efef9ea565dc9e96eb3e9e8c96289e83c2f19e57715f
  | 7, 29 => 0xd1718c00d15d6873d13bd951d1082882d02f862bcef08ab9ce4c594dce1f6b34cdd8a838cca33be6cc4719c8cbb9ae30cb4340bdca83fb01ca17718ac9947895c9264669c7da975fc767e5c0c706b7d9c62823c7c600a8ebc5a4c6f9c59c208ac514db23c440c8f4c41dffb1c363542cc277d0b9bfc91f36bfc85e88bf427eb3bef51301bed167f3be221197bdd61eadbd47d8cebd000c70bcdce5bcbb08f23ebb07c84cbaf1feaabadda891ba781633ba0870b9b9b96241b87ce274b6588e02b6179d2eb60b6d3db5d60c89b4445ac6b41b8b27b34cc14ab2edb44eb2c2a8bbb2ba04e7b1a0284db19b8debb1888b7cb0e9e1ccb0af3c1bb05ec419b025a94f
  | 7, 30 => 0xffa6f53cfdeff72afcee6775f28c6b86f1d85cdeedf7eeb4eb8b4262e8c9dd65e84457bce6aa3987e6a1a93ce618bbcce4b8b81fe3416cfde32084a6e2fb8b59e2d7e341e227e5b4e0f4334de065f346dff11e0cdf2bfe5aded88f58de8d37b1dd17c9a2dcd78b1edcb88b05db1fd1b8db0a6f9adaef77a6dadac116da76f250da14652ed9335404d8c363bdd8ad3d9fd7e666eed766f278d760a5f9d74b9fccd707171ed6fa70e0d5003c08d462960fd34aac1cd25a4ef0
  | 8, 0 => 0x272f478026b6e4a02640da3026100ef025314cc0250f665024e0e17024a797b024796cd0239205002369055023009f6022c06ac02295033021e1e520218617d020efca60207384501cfc9ba01a67e0401989e2b01968eea01872a400180634a0166b3c80160c1bd015ea6d0015713d70147e53e013e38e9011bcabe011ae94c0106104e010437e400fe93ad00fa056f00e3454100ddf2a300ddacaa00c8859a00bce4cc00b8ca0a00b3358d00ae4a4c00aa0da100a4234400a3e89300860891007349080071fbf90070e797006676f3005e8839004ffdf70046f3ef002d62ae002cf9b00027446100226cab00202305001c5a73001694a80011245000044dd7
  | 8, 1 => 0x498ce1404962504048e98b5048e6b16048b8f5404871651048295c6048080dd047a8c3d04512b5a04400e85043db587043a36f9043619020429231004285a160424c02104141130040a6a5903ee423503d58c7503cc369b03bb1cdc03b5535603ac5b0803a9a623039fa6b5039e4184039c92d2039662c10383e8be038164bb037fc3130369d10503636395035cd04003428b230335e21d0334936a0328bf2d0326d9510320e637032038c903178e880311b857030a8e070304ebd10300b2c602f6ee5302eca52b02e8aec302dfb56302dc89a502d6e57702d6b59702c493c302ad76f102a66cb8029867730293834f02830780027aa30e027925ad02752d99
  | 8, 2 => 0x79a2797078b43f0076ca8b50767d691075531b2074f7bec073af61f073766a90712e89906f9e8a506e80a5306c6ce2806b7d9d306b7d86706ad0bbd069ee059069910f806702c4b0665481b06624be70656621f065351ca06534c3806393a5d06307b55061fa5300608d7680607d10b060429c905d8e9a605ccafb005bebc2205adbcb605ab8df505a3a6d205a21c7b05968ee6058a3d8e058914810581c80d05809f57057aa48b056436ac055dc37f055726990550a2c805466fc70543fdf00542e9eb053e2f97053e164d053350d305230f67051ddc18051364d00500b6b204eb3b7804e370c804ce519b04cc5c6404ca271d04c274a204bfb08a049b8f7c
  | 8, 3 => 0xa0e6ec40a0278af09fbe14d09e2a21309df583c09d63bc409d0eb3c09ca4fe409a4f021099eb89a099327c5099062db098bad04098b792c098abd56098867910979f73809784a480973a80d096053870953256b0944f3d3093bc53709362f25091aae100908571509076e19090539cd0900e51908e5d1c108e5cc1e08dc993f08cf885a08cce1a808c7817008c2e2a908baadaf08b846a808a22c0608a013600897fa0e0891d3ec089191b7089092cb08707f0e085dbe65085b0747085928f708503fdd0846faa108410b07083e4cab083cac23080ed28007f5809107f12be707ef106607de5fce07dcfb6c07d0575007ca75dc07c2c7f707aaf00e079fc8e6
  | 8, 4 => 0xc7dd4470c768bbb0c7658fa0c72f7740c58a22a0c51f0e90c48c5de0c47a4500c3cedc60c1f48ff0c1a278b0c19f0ca0c196e4e0c1578280c00f11c0bfe0a830bf2cb5a0beaacd50be99f380be1f14f0bd58bb90bd54b400bbf481e0bb75b310ba796c40b9e0ede0b96d7c30b82cd0b0b802fe30b7ef9dc0b7ab4970b73633d0b55be6a0b51ad3b0b2b6c140b26de100b22d3c80b0f40540b0c768a0affa1d50afd05d10af94dec0af4ecad0aed9e860ae1000a0ac739b40ab946e20ab35a530aae70010a7fa3d40a79ceff0a702fc60a6e173a0a452a260a413a8b0a40b7300a38c10a0a1fa6d60a1f75a40a1ce84e0a1bcdb50a1b57940a19d1db0a114cba
  | 8, 5 => 0xfe0207d0fd094f30fd07ca90f8c227f0f86ee970f86dd0f0f7d3e3f0f6ffcde0f5f18b00f5129ce0f22fa540f16d50b0f1125f50ee8a7aa0ebf39420eac12f90e9c67ca0e836ea20e6256b80e6155f90e57aba60e492cc60e42ae1b0e35280f0e3094ea0e2a78f80e1cc3380e1afb9a0e1889f10e148c420e0dad290dfe64320dfda4a10dd932e30dccdb7b0dc7f8ac0dc735110dc6364b0db099bc0dadfa5a0dab51630d9a56f70d75b4520d5a2b320d30867f0d2ca49d0d297a2b0d0dade70d09914a0cf119bd0ce73a5e0ce6dfee0ce15bee0cd7b4750cd426560cc13f960cbe7aec0cba6e830cb88f180ca29b470ca057610c93dc330c851d260c8041e1
  | 8, 6 => 0x12bc1b3612b9358512b7261012acdeed129ed2ae1297dbf81272f96d124851bf1241861912373fbc122f0f4d122cd95712244500121558a5121334091211372f120d0f3e1202fa651201799d11f9ec9f11f7d88511f60a9d11f2fca4118dc9cc118b6f0811811c6e117f81a411681b99115b227011592d331156b1671148ba5f114105e3113d35f7113351f8113184d71130462f1124d5b5111df4a01118481e1110dcbf10fe772e10ecfb3110e39c5110bb9ff310bac02a10a82d0210a6049910967d65107ed012107e34ef1072e4cd106c2987106467db105dfc3310550d8210531dc4102c72bd101ff38e100673930ff6bad50febe2800fe4afc30fe09882
  | 8, 7 => 0x1572715f15638d1f15604bcf155eb10515385c9415209faf1503b48e14ed9ed714e3466814d7e64f14bb07d914b0c712149fd88e149c0fbe148f20d4148283401482167f14759c35146fce6b1462a0c5145fb46d143d6922143b447a14380b3614354051142965f51425703a14239a8314207e26141bcee71416aabb1410503313f6a8cf13f5c8a013ecef1313ebe40013e2b36513e2976213db892813c4f7e313b9828713b61b6b13b5c8ce13ac997d13aa7fa113a793eb1399eb75139917241398ef5013975fce13753dcd136f02da136bb81113571c9c13513c36134e95b21321082f131e30fb130ccf8813090ea91302fdba12eba4d412dfe41c12c8cc3c
  | 8, 8 => 0x18e3e84518d94f5018af5a3118a30a4218958e71186ed038186c5e1c186bea86186959181866737f18539cf4184bb4b118461c8f1839030b183563f6182d10ee18280709180656f617ffa5d917f580ed17f3785a17b37a9617a55ba61790124d17726926176d90fd176c71e2175d1aeb175808f017566e3b1751ebd21751eb401733f5dd17322679172d7aa417252f95172191da1710857716f6858416f3113216e4a53a16b15c2b16a81986169cbe5716880dc5164dd70616249a98161a7094160d6be2160187df16000c9015fe8b3715fc2c4415fa8fce15f51bd915f2636a15efb7d015ecdf7b15d24e4015d10ff215cbbab215992e6015863de6157ebc6e
  | 8, 9 => 0x1be0f1111bc4decf1ba9698d1ba2939a1ba25f9e1b86d9071b82662a1b6e66521b6cc66d1b5c27161b5837d81b558a041b53b91e1b49a3a31b492da01b3431c41b1fdd0a1b0e0fc11afe9a501af16a911ae424221ae0bf181addbb2d1adbe2c01ad932df1ac3af9d1ac0a6871abe4abf1abab8251aa432631a7f192a1a74c3591a69146e1a6563481a572e131a464d441a2857ec1a283d2d1a0bfe2c1a03680319fc959c19ef291319d9378519ca3db419a3ba7c199ff519198a40a319874f1c1974f461194af0fa193bb125193520121931cffb1931313f191da0511913c14d19104026190d53741902c96319011df918f7cbde18f7057518edc86918e628d5
  | 8, 10 => 0x1f8f376a1f8ca3791f74aa8e1f57b67d1f466eee1f233dd11f1de2f31f1da4931f08df501f03fee41f03501e1efbdddb1ed62bcd1ecd97fe1ec7d0811ec652da1eaeb7041eab67381ea42c081e9f988d1e9c7ba21e9a3a7e1e9387fc1e7632cf1e755a8c1e68224b1e62fd7b1e6293a01e5013b11e4ad60b1e477c541e3f93701e3dab361e30cbdc1e0cf6411df580b81dda4f8d1dca79751dbb648d1dad68741da907421d56c4c51d56126f1d2cf3d91d16d4641d0e8e2c1d0d1e451cfae2601cf9b02b1cf81ba61cf4f1851ccba3cc1cc75f081caf01861cadccc41ca812061c93ded31c66d6301c4f9d401c4d5a531c227ac41bffe7321bf5b0b71be5404a
  | 8, 11 => 0x238cd02b238a1d5923779f58236eff1a236af2532353014e234d27bf2347e6ea2345d7b1233af72222f0b73c22ee679722e3ebdb22b506d422a46a1f229800c5227764612271ac23226da117225fee82225ee0e5225af69c2237694d223513de221f8f83221c2f82221b037f220ffb3d220ca08e220288e021ef8cbe21c729e421bbdc4821b1faec217822f52157c0af21436b5921391ee2211ed8782118a27a2110a859210d411c20e76f1520d53b2f20d47e6120d44a1520cc771a20bf63c920907bac208cd4ce2086e9f0207ec167207969142073dbac205f567a204abf4e20458b17204044352036b605202257d82014f6c61fddaa611fd0f8631f8f8d0d
  | 8, 12 => 0x2763609f275d7f38274327e3273272082726d9d5271ea9af27102fc7270a3ed426fc9faf26f7751626db30f226ccf99e26c85f7126c4124826bc66ae26b32866269c5837269b937e269acc562688649526865a6226862669267f747326759f832669b49e265d7657265590382651cbef26344e172621278c261807582617efd525e1be8e25e14ff025ce221c25c2662f25be38c925a5bb97259cc3e52569af1d255e9ba0255baff025598653254a64ef2542d95925077d4b24fabdcd24e8956e24e5ae9b24d2c75224b4e1a8247882de24533a7c244445af24246e4f23f5315323ec85e523e4a4ca23d4635e23c2094b23c0983023ba557223afe23423a5c82c
  | 8, 13 => 0x2ac0ddcb2abcfc622ab5e6c62aaef4112a92cbe42a8c93c12a72b4fb2a709c152a702b682a58072f2a4c9b462a4b17672a4ad19a2a3b70dc2a23fcd82a22e9582a1a81902a03013229f5fdd329ee3a5929dc116429ca4f0429b75d2829b63a2e29a94a66296d5f0529697d8929539c7b294a467029385fa5293681ca2932bdad2931f168292cd5a02929a63a29018c1128f6495828d669cb28d33cda28cb5cab28cab89828a985ec28a59e02289f0a302891e9e22866b410285c93d8285801d82847b24b2845915b2841b6d22840a05b28326e91282f6e7b2823bbeb2822bb83280c11b82809a95127fb74ab279bd784279a1762278efcce2774be5927700177
  | 8, 14 => 0x2f014c3f2efa42272ecb0af82eb4b9f72eb0efaf2e9351942e8915132e85d6ed2e68539b2e5b298b2e51cea52e2d2bb72e2983f72e17c79a2dfcd5272dd52d342dc78ad12dc391a12dc27bdb2da1c63a2d9ecf902d999d292d89d7ef2d868ff72d764a9b2d6e90f82d6add1a2d671b8d2d5e4d022d3c4e342d25d3642d20c9a52cdc752d2ccae22e2cc272a82cbb19562c8c02542c8797da2c5736ed2c54b4db2c53f9e62c2abdf62c2a5feb2c1ce6562c0bc31d2c06cf112bfcb6a22be00bae2ba727992b9ef79c2b9308f02b64e1bb2b6264c42b61d0852b46ea282b2c45fd2b2807ac2b244c1f2afa62812ae9ebdf2ae907422ae4550e2adb030f2ad76546
  | 8, 15 => 0x341f438d341a6896340c95ad340a2dc333e4ab3633d7eb6433b45feb3390d60c338b18793380ffa7337d984133621b0932d3d54832ca1e9532c954eb32bf879132a9999032a2d6bb32791c61327267ec326ad67e32676f6232607e9c32557c94321af5983216664231f3f26031ea8a1731e815de31dbd26331ca339331c0177c31b6299731a1089d319cf8cb317a2033315a15f131579351313912be3121c230310f3ebd310b20dd30f0d95d30eb7e7f30e893b330e2251e30dffabf30c7f0cd30c1874830ac4ed230a65a32307effd73075ae3330571f21300b7a05300a812a2fefe4322fc230b62f7295872f6c14212f5b26ba2f3d9b792f3ba28f2f261989
  | 8, 16 => 0x39bf63b839b02c1239adad11393e2975393dc047392f0d98392c4c5d39222206391d395e390d5ddc3908820a38ff25ba38e877c838c41c5538b5980338ab1dfb3846ce6d37edcefe37bec95e37bba0f437a98dbf3796403b376c2a16375c31ee37113d4836fa992636d28a9a36abf7b236a5a1a336703f8936572386362c2de93618c73b360f9dd6360e644d360b263135cbbfa835c999db35becfe035b7071935718c673563b33b35596d7d355528273551f378353d4bfc3534c6ac3517af453505b63934fa399534ea2a1a34d7d74b34cf6b7b34cc11a734c68059348d50cd347febe2347b9daa346a058c345a966f3456e6e43446ab2f343ade3b342e329c
  | 8, 17 => 0x3fdb06863f7400f13f6bf1183f3e09f93f2abd0b3f00cdbd3eea2bed3edecc023ecaa0a33e95daab3e811f303e70b6583e61e7e03e60454c3e5596783e3f71283e16fa483e0c67653e06d4c33daaba523da1925e3d93ed493d7fd1de3d6d90453d669bfd3d57fbb23d4b42323cf1a6fe3ceaceb43cc0bd3b3c9294b83c8db4783c63d1cb3c2d39ee3c26f2b63c15c0263bee47303be74c3e3be459853be15f083bd8e42e3bd6d3073ba96f9d3ba96f373b7d7eb53b56b80b3b51bc123b09aa073accc37d3acb81373ab5928e3aa8be943a9041623a8bb1503a6b17233a486f223a2e5c883a2e2c183a1e3d1d39fcd07239e950f139e493de39e33a9939d422a4
  | 8, 18 => 0x460f7327460904e445fe560445d6044a45c14a1c4598fe6e4596d49d4587507a45553f884547ad95454129cf4531a7c7451c491b4500b78044ec09c844d9d2a644d03b24449cab7f44917fc3447dfa1f446ffb37446036eb44474d234417ccad4410508a43d8bd6b43aa6b2f43a000644328eb01430f921042fabb9242edcab542dda0e1429df700429d4fbb42571c23425153024248d2cd423aaae8421b85c5421497694210592f4201362b41946ae1418d161d414c2a6e413f3aa6412f4292411034dc4110188d410cda6740c7e70740bb737440ba51ac40a9789140a58f8040a2844f4062af31406118d54035c6824033fa25401dd7233ff6d58c3fef5c50
  | 8, 19 => 0x4bc7e6684bc040c54bb2d36d4baa08594b8f85844b4d6d844b38cd064af6824f4af5abfc4abd17144a62d42b4a611a154a587b904a2d9ab64a14fb1449938c4e498ef71d49865663495c081349535e2c49446422493b44ca492e69994928922f4926744d4920daaf491ea3b24910d37d48f5e23848eba98648ce6b2848bfacc848a074f0489bc74d48818ff84881287348729a874871341c486c2553486b8572485d3356485aadf04843f1aa4836c08248262bfc4825a20147e411a447e118b647c2f50147b99dda47a5a16e475f6bbe475dbbe84740012146defc3546d50fe246c506e3469fd4f0468ed855466ebc01464c7f794647ccd9462236bd46128cd8
  | 8, 20 => 0x5377b585533fdb2a531d96cc5300750052f4ce4052ce2bc852c11d7152ada824527dd906527d5492527c85de52758f83522e72a052262e3852185da451f5e70651e5e18751d1d4a051b27c0b519544d75136474e513289e451088bd950ea69ea50cc19cb5095ad6e508ba497503fd8fd50211fec50054e3c4fdf589a4fd860234fb9e57f4f887cc74f7c41694f7b8cff4f78f8db4f34c0b54f3403454ef8d9b44ef5769a4ed6d3494ed285094ecca8324e86f3dc4e749f764e70066a4e5c30d54e5b5c594e0980844e04f6154dfd38aa4dd737ef4d9291fe4d72a31f4d6e87144d5e94d14d447a964ce532fe4cb52f924c6993604c14aa044c0fa0f94bd06679
  | 8, 21 => 0x5bc868785bb1851f5b980f6d5b956cea5b2251ec5b1e66805b104e755b083f525ae5da035ad9f5405ace8f735ab988125a6b151e5a2ffb245a25d20559fb65da59c131e959b96e77599f5bdd5969f0b459463857593f949c592222a058f9c31958c00c0d58b365cf58afec95589aa4e8589044d258854e195868242658574d8058233e3157d32386577e9b425776bca05765b8a9574ea07f573b0c605735a20b570ccfd85709eed657060b9056ff797256fc484656ebf8f656e763b256b8bfea56b3e7e05683d8715650cbc35616312655eefd0755c6e18d55b34ba6559c9ec55503a10b54db413054b2c9bb5401ef565400293f53f9fbc453af9a6d53945c03
  | 8, 22 => 0x64e60b5364e4a61b64e28eea64c7305b6486d5fa643345bf63e0daa3637ff5af63716d64636e74a662d2300862d2055a6299d26762836c94626b57b961c6985461c3315c61bb06bf61aa12fb619effe1619d587e61863d23617dc16d61185b8f60e4f34960c229ff6091844760647cc06016cafd5f69ac655f5b4d405f2f6fc85f2cba435f04a4555f02a7085f0070025efd7e075ee92fa15edc81815ecf2b1a5e9c005b5e99d1705e90800d5e8144375e717ff45dfae6475daa32935d9b7fe45d5c4e825d5432e35d1b37215cdbfa915cc364895cb2c7895ca4974f5c9c23f95c662b645c54f39b5c4f4d0e5c2fe73f5be9b45b5be611855be034cc5bcb13d2
  | 8, 23 => 0x725a2441724d34797222f87971f582b9718a0afb717a429d7163bb2271379e2e70c0b9b5708325987042136d6ffad4406ffad12e6fb4d95b6f8ab5b66eec84886ea3ec826e884aa26e41797c6e3932016e1ce89a6d7021b16d306bbc6cf766f56c72de026bf3a6846bea76b46bd0b19e6bce2a0d6bcd3d4c6b9fbbc36b7f01cc6ae44ec16ae448e86acc8f846abba6e46aa332276a50140669b55df0690b40da6906afd268fe7a1e68852cf1687be4eb686e1023686946ab6869301768632e76683ff1d0683f2026680bba606804a2a867f7f0c3677254496755c1ed67536c9b6730d33666779178661fac086612ac1d661131a565e1feff65ae5702659a3620
  | 8, 24 => 0x7dc74f6b7d97c9c07d70f13f7d35f7fb7d1637df7c50e0867be224367bdfdf597bc691fc7bb98a487b9d23db7b6077cd7b51f31e7b2d3ed67af3dc357a92bdda7a8ccb757a7fc8707a6e888c7a581df279fecb8879e4b8ee79d31b2279b38246799a837d7957f83a79340fc0784565cb7837a285781bbe8877595316769c06ac763c035a761b003275e4b2df75df99a275c9ba7775ae762f759e49ce757c98e975611d687516ed62750554c774deed7e74a16c39749a58a174957f9b748879d97469b927746569ee74649f9d744fe62d744efcae7438db527438302573e56b2773b6e8fa7365936273632d58733bdd82733149587318b35072efddde72bdf13e
  | 8, 25 => 0x90b48048908e9e6d9067aa98906305b3904481bd903a07b58f3c62d48f245da38e51afca8e089b8f8dfb607c8d7425378ca10e6e8c5d81108c56b83a8c4f20c68c46b47c8bd5dd3d8a98fbfa8a4ef6df8a4a830d8a31c075893b1c6c88f7d1a288b7e00c88a87a20885ac11487e217fd87b1826e878f7c00873a781286d79ddc86cc8d3c86577b138592aa3285838c2c852d470584f1229684c8a231848b61e284515c62841b59318396e4c483076e65830757d182f6cf8d82d8a9c482823e0c82524c1481fec16480ec660e80637ef5804b9bde7ffe6f487f6ecba77f6095c67f24fdb47f16c98d7e9c3b4b7e6e4f727e36b6c17e29734e7e0913087e068691
  | 8, 26 => 0xa81cc80ca78de538a6e89abba6c1a9a1a6b14405a5efcd55a3d0c700a3c316f7a3b9f2d3a2e7c0c8a2a7abb6a26a4d41a15c8060a11191f4a0cd52d0a0c06308a0b55e07a01ea3699fb0670f9f21b1449f0334bb9edb6ec09ecb776e9e57715f9d5b548d9c4265299ad139b39a9695149a92b2a79a89a54c9983301d993a6305992ed57398e48e94985559629815cd3297e22b8d979a2c31974aa4f9971b78fa96ebb50e96c5e3ca96a538ed94e4db9d94b467b5946c81cb9433ea8c942d521e93ef512a93e6063793df692593a00940938ebda792f817b792b759929259a6cc922ce065922cc4d7921783b4917d77d09141d56590faa97290d999c990ccaa01
  | 8, 27 => 0xc728a311c5a4c6f9c59ae5cfc5648464c55a5b14c52add9dc4c5c8ffc3eb26d0c39891ccc392b3d9c2bb0809c277d0b9c250b1edc24a4dcbbfd69af8bf7c8a10bf426830befb7c92bee0b8f1bdaf4e8cbd8a7ebebd55dc7ebcdce5bcbc708fb4bc493651bbe753c6bb547b0bbb124e53bac9d606ba48cc8eb9c93f8eb909e034b8f011d0b8cf3a4cb8aa53d2b848a0c0b7913a1fb77b3e00b732e50ab6d9a371b5b0960ab5694336b4b636c1b46c89c0b4445ac6b3fd81c3b3bc974bb3394c39b1015e51afaf2e5faf9e9e62aee80851ae5378fcae42d19aadc0bf04ad0a4c91ad030d19abf39abfab990c01aa8f5ebaaa0aa254a8e6c6bda8dae501a8d9d6f5
  | 8, 28 => 0xfd463b7df8497669f44d8a09f1895687f0889e44eefdf988eed712c4ed8d5f61e9c11186e92d25d2e8d9930de7d55390e7b46f4be763405fe4fa4eb6e4e71ac0e33924dee2ca680de2bad37ce227e5b4e1d37476e0f4334de0cfc228dd8eb18cdb9cb6badb8828b0da415f24d93214a0d92a0cd6d8b29d3fd7e23770d76f8758d7306e2dd5fe0f03d4f48d21d1dfbb6fd0076af0cfab4e32cf4b7e02ccebe8a9ccaea0ebc99205c7c95ae30ec803ed76
  | 9, 0 => 0xbbf9b690ba542880b2d4dd00b0609310afc833e0af4115b0a944c7d0a7c280e0a79ceff0a616f0f0a39e9750a39349c0a1fa6d609dadc42099b0cec098434f40968008108f35af208ef394508a4095e089092cb085b85c8083550080833f08107c4f17b072dabad071ea43a069910f8068a0226067efe5e0642e70005dedabf05d2733205a526050576d5110542e9eb053879fc04d9263804c0635404b6598804abe7cb04a8654f0449746d03f40f8503b7b653038f5dbf034b3afc029f3d030275b6fd025d084f01dbcf0801c16855019055c00164f91b0149a9e5011ae94c00ddf2a300d5075b00d286c10079ee1b00784d73004d5d9c0028e6e600274461
  | 9, 1 => 0x1a0a50b219cec22119532120194ad9ae1915790f18f6971718b837621859c37917beeb9217a4d8f81795e89716f31e5216bebe4f168f19c1160a2e8115ecdf7b15d593211487308f1480c3091472233314711596146bfc30143d7d1d143b447a1416aabb13ab5aa213753dcd12859ef01277236c121dabb8120d0f3e1201c57111f9607711f56dd811f2fca411aa665d118e5e791130462f10fb98ac1069f281102bab530fd78a7a0fc3b1df0f9b2f460f3ad1d20f0eb80d0ebf39420e65393f0e5596ce0e44058c0e4252850e1e05440e0fad290e0815b50df7229e0cf079e20cdb76c20c51f0e90c2409300c0d30c80c0824a90c0377fc0bfe0a830be3b038
  | 9, 2 => 0x2d5200f02d0125432cabd3252c54b4db2b4e1fdd2ad765462aa02e0c2a92cbe42a8c93c12a8bda8b2a709c1529c1469029a87ee2299e18fb2946da2728e43b1e28cb332a28c93b4a281f543527b71d74279654aa277001772768b49226eccf7d26a5cc4626737094262904c125f5452f25ebc9f8254a64ef2485daa4245f8e492406283b240101dd238643e122a83ace22800a9a227957f72161c5512152b306214de5611ff5d5fc1fa127401f8b13d91f233dd11f1ecd9e1e7441cd1dfcd0841dedaf2f1de811f31db95c4a1da0ad9c1d6cc1251d4925861d1de21f1cca14431ca348d61c8a2ea21c4f9d401b7555841afe2ed51ae7ca621ad4e0f81a3a788b
  | 9, 3 => 0x42a966054299077f4253599641ce8a6741bedf3841a5e610413f3aa640fbaa5140c6068640967786404f1c0b404bf19940350971402b00353fcc2e533f3c68383ee9460a3e95daab3e7de5923d442b193d421e443d08ab7c3caadeff3c82caf53c73fa773ba34caa3b975d6c3b8d1b9e3ac240543aaac2cc3a6348c13956327f38e1339038a9fcac389298603720d79136b8da2f36703f893644442c360b2631357e1dd835758c3a353ad8eb34f2412834ea46493464a5e433c660013380ffa732f7a626321af59831e4c1ee31a69105318d6ed73157935130f8a76830eda8cc2f7ff2802efa42272e96285a2e65e9f02e4d59812dbc729b2d8fa4172d869298
  | 9, 4 => 0x6589e6d064bf703964a6687d649c97a163e0daa363794d07631487cc6288b717610e9a9c610539fb6087bb9c5faa0f485f0070025dcd6a3b5d3c4ef45c7870785c4f4d0e5b642e405ab1743c5aa27c3659287c475913172258d4d8b1586cdc5d581bad715743b8f657071c38554859df536d36bc5219998251e4efb550db4ec850cb1e214fb656414edcff114ea4dd984ddd2f934c976bcf4c197ce34be66abd4b8bd0864b4f885c491ea3b2491793474881287348729a874827f46a48262bfc481b4452475dbbe84732c7a14719203d47135003470c16e746f9354b46f51a2c46b54ddb46710d2045af4082455186bb4487ef4e44474d2343baff444328eb01
  | 9, 5 => 0x93676f2d9222e77090ccaa019087ed368e51afca8e00993f8cc56b798bd5dd3d89aa20d6890870db85629b128538b80284c56d72848e733984515c6282bd2cd38262ca9e7e582d197e29b6107ddf8e827db75c1f7d7af2fe7be224367a75bc6879eed83c79a5093b78f08c7777fa70a877cf2def775fe21d7656ba3b76104223759d1920741349ff740bd91373c806ee73c1630273424b7673314958724d34797247a0e37241933371653589709007b36ecbe70b6dc9ac696d5aa46c6d24b2e96c9c95426c259e326b6945db69ccab8169a020e9698e487f698745fb691c354e68eb74dc687be4eb686b79bd673a597666a00faf668492776591c777658d4dec
  | 9, 6 => 0xfb9dadddf995f551f333378cf23c1a87f0c94cbfe9c11186e92b4938de94ef80d9379031d8b53d35d871b4d9d6d9413cccaea0ebc87dfbd2c5a4c6f9c401c7bcc097c0f1be137c31bd1587e2bc493651bb8c1028baf6b536ba6412eab681ee9cb42bc77bb2f317fab04c4683ae42d19aadd2a1dcaca2e0ceac905a35ac0707d9ab618a65ab0ab3ffaae29b29aa8f5ebaa8554d26a523e742a4fecca0a11191f4a0c06308a0ae2d00a0588d7c9fe86e8d9fc5eb309e57715f9dac62129d5b548d9c9227ce9a24df759983301d9980045f95f65e11
  | 10, 0 => 0xbe137c31b2f317faac905a359222e770586cdc5d475dbbe83d421e44227957f715d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1584544030300114621513010014c1000a302001cc50440301000000440a2000015154040303000406341230100114621153010000405855303001cc1440430100000000000040000010016202000161000a301001883450c300541c845440402000c93644030100099364403038211510114401871151011440100188344d030082115540404038211510150402850dd264404018311510114403851d93244040385191640404021711460151402541d854440402001844350c30000184344d0300101c8455144031015c42490403
  | 1 => 0x1cc45440302000000000000000000520d1200001d0614c9303001d51000a303000004000a200000003000e200000404600e302000000000e10000040344163020004003816303001c845514303000d81015030200040048163010018c10114301001c814404301001cc454403030011834440303001513404030200040650d1303000002040a2000001206840302000d545440301000161000e303000162644030300114611513010000036440201001cc45440301001c40641230300000100122030011510114302000121000a303
  | 2 => 0x488120000040058123020000005412200001d910012303001c134440302001180484030300040434d0303001d06544030200000038122000004002812303001c85455030300012364403030001636440301001cc414043020018c10115301000121000e3030011805840303001c850440302000400281230100000500d1200001d464440301001146111530200040068c93010000004840201000d51000a3020001265440303001c04551430100000510d1200001c804440301001c1454403010004046015302000004504d200
  | 3 => 0x1cc544403030015c41404301000001001220100000038102000015c64440301001c845440303000120684030300000008062000004046095301000400440e303001d84244030200000048062000014c068403010009c6544030100040261143030000052105200001d026440303001c845440301001c845440302000005004d200000400691530200000531092000011c65440302000dd1000a302001cc54440301000001508d2000004003812301000400691530300040530123020001634040302000dc654403010004005812303
  | 4 => 0x3811200000002340c200001cc65440302000121000a301000dd1000a3030001e1000e3030015c1000e3030000025051200000c910114301000404540a303001c9454403010004036412301000dd64440301001d442440302001d935040303000000180a2000001535040302001cc42440301001d0364403010011c3544030300118544403030000045002200001d015454302001c935440302001cc2444030300004560513020001e26440303000041540a30300016048403010000020441200000121000e3020001226440303
  | 5 => 0x1210016302001cc25440302000000480a20000151101143010011c1000a3030000010016203000400280e301000403241230100040350163020011c25440303001d834440303000005109120000000104812000009c644403020000004802200001cc2544030300000040122000019565040302000000540e2000009c34440303001d845440301000000400e200001181000e3020015164440303000400581230100012100163030015c068403030010c048403020004056091303001d842440301000004508d200000161000e301
  | 6 => 0x99101143020011505440303001c4455143020011510114301001d854440302000004340c2000009c51404301001d4324403010015c100163030001a0484030300158048403030001e65440303000d910114302001cd24040301000000000610000040641493010000030006200001d11000a303001d42644030300191340403010011d35440301000d8101143020010c0684030100000038062000001236440302001cc56440301000dd048403010000446141301001151011430300012324403010011506840301000400280e303
  | 7 => 0x1645440301000d91001630100000048d12000001606840302000dd10114301000000480e200000403240a302000d91011430100000530912000009d1000a3030010c100123020001e364403010011c1000e3030001e100123030010c1000a3020001205440303000000480c200001d905840303000121000a30200040261143010000036440203000dd1000a30100040650113020001e1000a3020004065091302001d910114303000003500220000040460d53030000034406200001d9101143020001e1000e302001d825440302
  | 8 => 0x1c853440303001d8454403030015c46440302001c8464403020009d101143030001645440303000005204d20000000350512000001e1000e301000000180e2000011d6544030100000434c0200000d9264403030004004816303001c845514302001d42444030200040048d1302000d9324403010009910114303000dd65040301000d910012301001cc4551430300004068113030000040012200000404540e3020010c2444030200000344d020000040068d53020011c06840303000c906840301000000380c2000000004840203
  | 9 => 0x1e1000a3010019c101143030001e1000a303000000080e2000019d04840303000d90684030100000050d02000000004810200000004350c200001c83544030300115540403030001665440303001d8244403010009c354403030001e100123010011c65040301000d5068403020010c1000a301001151000a301001cc4244030200016068403010015805840303000000380d2000000035091200000001040a200000d9324403020000e06840302000d910012302000000080a200000403241630100115450403020015c42490303
  | 10 => 0x380a20000000028042010000035006201000005210d20000000058402020000003802200000000004d100001c5244043030000000812202000005240e200000006444020300095068403020000020412200000000000610400000455142020000035040202000002044020500000000000030001205440302000001000e20300000520c5200000000100a20300000144502020000054440203000001540420300000000d01000000001016203000dd26440301000003450c200001d9324403030000a06840302001c845514301
  | 11 => 0x12100000000000000100000164162030000004840202000000009010000000008d02000000015091200000005408d20000000054402030000000000005000000000a10400000400d120000000264402030018d100163010000010054201000001000e202000003500220200016144043030000000081100000004600620300000324402010000034004203000003001220000000000021040000060151201000005205120000000244402030000065440203001d11000a302000002444020100000340402010000020440201
  | 12 => 0x44605530300040650c5302000122544030100000034062000000045440201000000010d10000000631152020000060095201000004000e20300000344022000000005840203000001011420100000000111000000064440201000161000e302000400380a303000000584020100000214042030000045514203000001540420200000620d52030000003412200000c906840303000005440e200000002504020300000044402050000006840201001c8054403020015c64440302000003140420300000244022000000034440203
  | 13 => 0x28d0200000004000e20000000454042020000a0100e30100000454042010000025440202000d11000a301000003040e20000000000d1100000161000a3030000000010100000000100e20100012101503030000004806201000001000a201000001000a2030000010016201000126544030100000101502030004002914301000005041220000000144042010000060490203001d824440302000004544020300000344402010000004440203000001000a2020000031412201001c045514302000000010c1000000010050201
  | 14 => 0x488d2000000064081203000003244020200000364402020000000000002000000000c100000003440a2000011d6544030300000214042010000000041100000000440e20000000610912010000001812200000000100e203001c1048403020000032416201000005000e203000000181620100000058022020000006406201000000390c20000000144042020000021412200000006210520100004204123030000063091201001c804440302000002040e2000000006840202000003004d20000000254122000000001012201
  | 15 => 0x350162010000041016203000406541230300000101142030000002840201000003140a2020000064015201000005000a203000121000e3010000024406200000006508520300000460952030000051404201001d0324403010000041012203000005305120000000204402030000034040202000000000a100001c545404303001c8544403030000043051201000000008d1000000030440201000001000e20100000454402020004003914301000000000d1000000036412202000550100a303001cd058403010000035040203
  | 16 => 0x640402010000041404201000001011420200000000c0100000951000e30200000460152010000063011202000000390d200000003544020100040068c5302000004244020100000038402050000054040202000005341220000185010163010000025040202000005044020300000164022010019d10016301000000180a20300000500d5203000006011520200000611092020000006840203000000641220300000000021000000421416302000c50100a302000005644020200000544402020000056011202000850100e301
  | 17 => 0x430162010009d6544030200000640952010000032404203000003041220100000000501000000406881303000000010010000000354402020000050051200000001340220000000054402020015c2444030300012264403010000005802201000002404020100000008162030000062440201000000080a2020009c64440301000dc24440303000002644020200040640c53030009d6444030300000620552020000005812201000003141220300000560402030000061115202000005110d20000000264402010000005802203
  | 18 => 0x3540220200040068d530300000611142030000004851200000003440e200000000081220000000430912010000050440202000006414920200000048852000000000812203000004540a20100000048402050001224440302000001440e200000000100e202000003540420100189100163030018910016301000000480d200000dd64440302000005301620100000340042010000001012203000004609520200000010162020000025440201000400580e3020000062115202000000080a2030000430416302000002504d200
  | 19 => 0xdd2444030300016344403020001206840301000126444030200000351152010000000016103000000480420100000640402020000005840205000006341620100000434d02000000035040201001c535404301000000280e202000400480e301000006510d20300000344402020000005900203000000494c201000000081220100000101502010000050016203000000281620300040058153010000010412200000000580e2010000041412200000004300a201001c505804303000005451420200000654402010000032402201
  | 20 => 0x41151203000006109520300000000161010011506840302000006504020100000530122000000034040203000001015020200000450402030011d65440302000d1068403030000010006202000004000620000000038162020000054040203000163244030300000068c920100040068d1301000121015030100000620d12030000002816202000000580a2030000060091202000004249020300000100122020000045514201000000000e1040004006815301000006211520300040058d5302000510100e3020000054040201
  | 21 => 0x48112000000042440202001c936440303000000440a20300000364162020019d100123030000065440202000c11000a30300000314042010000032404201000191011430100000068c12030015110150303001811001630300000650402020011d35440303000006214d2030000046145202000003244020300000511092000000010006201000003544020300000240402030000065091203000000280e203000951000e3030009d1000e3020000002812203001c90584030200000314042020000003812203000550100a302
  | 22 => 0x380620100000058d520200040644163020000025440203000004344020100016068403030000001012202000000340a200001cd05840303000000480220300000214022000000005812202001951001230200000028062010000023440203000000080e2010000003851200000000001210200000344402050000046040203000000580a2020000005812203000001011520100040068913010000050012203000004301620200000049512010019d10016303000004540e203000400480e303001c1324403010004064016301
  | 23 => 0x161000a30200000524402020000026011201000005444020500000351152020000056002203001d0364403030000010115202000000080a2010001e65440302001d51000e30300000234402050000063440202000004341220000000214042020000023406200001d424440301001c934440301001c132440303001d9048403010000004416203000123544030300000640c920100000000c11000000004816202000005010d20000000164122030001a10114301000005600e20200000414042030000014404203001c125440302
  | 24 => 0x1cd048403010004004816302000406401630300000048d0200000dd264403020000062115201001d11000e3010000062011201000000380a20300000404402030000036114202001d904840303000002040e203000000581520300000611152030015c344403020001e10114302000001440a20000000038162010001e3644030300000000911000011c6544030300000404122000000034002202000000480e20100000018d0200001d43644030100000049512030000056440203000006311520300000304022010000056091201
  | 25 => 0x1c9454403020000061115201001901001630100019101143030000063440201001c5454043010000032514201000400580a303000000481620300000631512030000000012101000040685530300000000121030004002914303000001000a20500000028122010001a10114303000003540a2020000000105100001cc5444030200000000851000000034416202000005040e20000000614c9203000000580a20100000044062000000025440205001c8544403020001e10114303000d9101143030000043440203000004600e201
  | 26 => 0x630952030000000114102000002140e2000000000145102000000009110100000000401010000000085102000002444020200000000d510100000000061030000000002103000000008c100000000000610200000000c5100000000000e1010000001816203000000000a103000000000410300000000d510200000000c110300115068403030019510012303000003240a20200000100d02050011d354403020009910114301000003140a20100040048d13030000063412201000005400e20000000454022010019410012303
  | 27 => 0x1041030000000012105000003440420300000000401030000015412203000000101620100000000c1102000000009110300000000811030000000011101000000009510100000000d5103000000000e10300000000c510100000000c11010000000004101000000000210500000000021020000004804202000000004c100000000008510300000144162010000026412203000000004010200000001141030000000051100000000180e201000000100a20200000354062010000000016102000000000a1010000000004102
  | 28 => 0x4802201000000000a10500000254122020000035412202000001540a2010000056011201000000000410500000048042030000001812202000002641220200000001501030000000040105000000000e10200000048d12020000001914203000000100a2010000000011102000000180a201000002540620100000000d4103000000444020200000214122030000000091102000001040e200000002041620100000000c9102000000010c1010000000150101000000540e202000000000610100000244162030000030440203
  | 29 => 0x49101000000005010100000000d0103000000080e203000004540a202000000000a1020000000101100000000009010300000028122020000000002101000000014c10100000000d11030000006416201000000001010200000028162010000003812202000000480a202000000014d10300000154042010000000109100000000591420200000000c9101000000001410100000000c5103000000005110300000204062000000032412203000000280e2010000002812200000000011410100000029142030000030412203
  | 30 => 0x1812201000000014d10100000650122030000001114203000000280e20000000000851010000000015102000006401620100000000c9103000003040a201000003241220100000054402010000000054101000000011510200000001151010000005914203000002440e20200000000511020000005895201000006541220100000000951030000032404202000000010c1020000000049100000003540420300000000151030000000140103000000001110300000058152020000000054102000000580e2020000000914201
  | 31 => 0x10d102000000388d200000000481620100000654122030000064440202000003540a201000006311520100000001511030000000100103000000291420200000000c51020000000115103000002040e201000002440e20300000001501020000000094101000000080e20200000000d110200000000d11010000035402203000006041620300000260552020000023402200000000495120200000048d1203000004609520100000000551010000000090102000002044020200000545502020000000149102000000000e105
  | 32 => 0x5110100000001511020000000055103000000008d103000004540e20200000545502030000005855203000004540a20300000364852030000003914201000003240220300000001011030000036412201000002540e2000000045402203000002140e20300000304812030000000081101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 52 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x120200340681101c0400400f0100380680c0160280480800e0180280400600800800
  | 6, 0 => 0x5c0b41602b0540a41401504e098128240460881082003e0780e81c0360680c81802e0580781502804c09002
  | 6, 1 => 0x921202384608a110218420821000603f07c0f41e03b0740081c83806e0bc1b0350680cc190310600541782a
  | 6, 2 => 0xc818c1d0620c21802f8030bc1742e02202a16c2d0590b015c0a8560aa150298520a21402784e09a1302584a
  | 6, 3 => 0xfe1f80707d0f80543d87a0f21e03b8760ea1d0398720041c43806f0dc0f80406d0d81ac350690d019c33065
  | 6, 4 => 0x12a0f82283e07a250098931242444808f11c0f84688c1161fc4508911021c4303e10a0304208307c20840880
  | 6, 5 => 0x158110318ab1542a4540a714c2944d03e1480dc1f0a31440fc508a013e2784e89c1362684c83e1300904b896
  | 6, 6 => 0x17c2f45e0bb1741f05c8b816e2b41385d0dc2d80a8b51682cc0a81502a2c8588ab02a2c0578ae0dc05456820
  | 6, 7 => 0x1a6348688d019e338668cc0a00546585d1863280a8c907c3201f0c718c314620c31841706083e134090600bf
  | 6, 8 => 0x6e394278e418038c298e20dc384678e01be0306f02c1ba3706d8da1b20f86c0d705e054300ad1ac3546a02f
  | 6, 9 => 0x1ec1400a8f50680f8580f41e634c790f11e03bc770100f43b4760eb18626c7502110a054748151d039c7303e
  | 6, 10 => 0x212420839021b84184b10506e1f46e1042060d0811012003fc7f0fd1f83ec7d0f90180f86983d1f03dc28015
  | 6, 11 => 0x23430c8c91802a45c8b11507c450899120b834c0a8212223240a80c01a29c8810f21c2745890d21842c85108
  | 6, 12 => 0x24c30c0a8572443e85007b24a4902992302011091121156480750c323e478558f4042474898b22382ac6991b
  | 6, 13 => 0x26e0f87293620a124811352684cc7b1322624c08112f02a0543c92e25a4b0958bb2544a4731050b826c94127
  | 6, 14 => 0x6184c07c510a194220a3001f03e282300a004427e4f88293d2782e49d8ea02026c3003e2744e41f138
  | 7, 0 => 0x2b055cab0152aa0f48015420054c411522442b41f03e2a24bc0a15029e538a683729852ca514929051ca3145
  | 7, 1 => 0x2d81f45896b2d45a44f1682ce598801652c84fcb196228e5841b9602be4581115e2ba0f80a83d2b856cad159
  | 7, 2 => 0x1741e0be0152f60f8bd17902a3e81f1781f45dc688dc2ec5d4ba0402e65c8b88ba07c3e8b816f2dc538b6848
  | 7, 3 => 0x142634c603e316628c0189104620c387a30c538c29840902c4a517f306414c118104a33cc017f2f45f87d17d
  | 7, 4 => 0x2a2344d095b34067ccf19d33866ca883e334664cc19732c65411194326648c88e32b65dc2219031e0f8c703d
  | 7, 5 => 0x2a6c4221b019e6bcd714c1725ecca9ad358370bf9ab3546a4aa8c83505e4841a734c0f8d290534868c4e1a2
  | 7, 6 => 0x34e400ca8ac3720f85e8200e8554dc1b702a0548b9b61c25ccb983e36a0f8da0481f8608d99732aa6c8af95a
  | 7, 7 => 0x392720e38441740e8e3169324714e21bf386708ab090382270d29c037e6f8de8ac2466f0dd83e06e6e8aa83e
  | 7, 8 => 0x3b4764ec16506e6c01f9d701e120a81d63aa344ea1d33a4744201d002873c3e83e39c2d0e69cc396518a81ca
  | 7, 9 => 0x1f47a4f41952be79cf31b729878cf29e43c66e8c99e2376198f09e00cc77c4d1053bc0f4ee9dc07c76cb9928
  | 7, 10 => 0x7c7d0f998e3e42600a0b23e27c01f17c3047bcb59743da7b8f683e07c054729ec2f8698b21eb1580dcf501b
  | 7, 11 => 0x2a40f8bf9fd2000f8bf1a73f866cfd9fa07c0f87c18f1740f8e81f90447e00d9f73ec690bd9642ca7d41f100
  | 7, 12 => 0x34e1d07d1ca34a820c687407c81cf783e3f86bd0309640a8110194c3625641f2020f0805001ef2e07fc1f1fe
  | 7, 13 => 0x4264147d21207c844b5965080798a321013e6150620f41c834a803e06e4d0b220c1d6531058ba41475d048b4
  | 7, 14 => 0x3244141f17307c5f10d2061868646017f294860c28572001a4fa21742c854bfa142f85d8d81af0743005c837
  | 7, 15 => 0xf8698112240bc4e41b96b446120689a72f2568cda224428810e1160fa5cd0f92343c8181f21d2a08710d8eb
  | 7, 16 => 0x2b48b91683e3c80f9041ed2528b01f22b4540f9148e345079ca287d02a5f81e8900ae89c0aa2644a4000a9e7
  | 7, 17 => 0x2b68ed1d2392fe6551c03e2d68dcd09f429c8d8302354688cccd8fa168394e9a323d28c51803e2948bc1f1b7
  | 7, 18 => 0x394320e187d48c2684324520491121a4230a3d08b18034c904949ee4805f91f83e36e5d91f0ff47a7b40aa3c
  | 7, 19 => 0x2a61466a4f07c0dc0a9000d49392697f49853125a4a2909251224816263c1e8fd174698a8a1748e820c415f
  | 7, 20 => 0x19e51c302580183f01f09c3ba6912b9db42e4a52b1b140c9552a1b14a6054d39954a450cb483e20a944bfa50
  | 7, 21 => 0x19e988f32611a25f43e8b44c097cba83e2d631d2f19b4667992ea5c174400d20a120096d2d03e2d66bc72a59
  | 7, 22 => 0x4d86980a94e3860941f1643489ad350bd28c9a41f2684ce178ca9a733699812a6520a8dc1e96838679932263
  | 7, 23 => 0x2469c83c01536061420a7107c0941b94e4e02b0e7a1c34c6d5379ed28e370f39554dc7b91b9dc1b805ca326d
  | 7, 24 => 0x4f09813b84c02856c1f1002f22713b1004ea63cc2a7433491450a024e68e12e17c07c5ac828ba07c730be020
  | 7, 25 => 0x1907a02827f0500f8ad20802a088221761a20507d27e35e2c8bf9500449f4bfa7c2fe0f83ea7b4f49e48d1af
  | 7, 26 => 0x50c66d118eb07c6c142825120a110e18d506a08ed91734c820c6a1d3626f81414c502a001f1cb43e774eda56
  | 7, 27 => 0x10a874ed97f3fe9a4f8a083ee0dd46a8c51638c7428a5121d14414e386650d818f07c2c90b8fa2da5854386d
  | 7, 28 => 0x2465ad0317f522820ca83d07c9c903173520554c78c02faa3c2e98530e3453228e2e00507e89f0540f8139db
  | 7, 29 => 0x15a5cd4b95a186a583a295528344d094c36e2e8128482ea79c1f1611c44ac0aa931b8654ea9b002aa48bf269
  | 7, 30 => 0x2fc3e82a2a14626901f17f54048cf69e953e76d4f09c53a1f54e29b34aa68c885753263ca318535ea608022f
  | 7, 31 => 0x506aa55410528c6bd5387d190a982403e02a6555296440c8201283e54869151aa24107b4f694807c0f89383e
  | 7, 32 => 0x55aab0a383f2f20f81f2ab30a59142aaa07a2b4779e431e5fc108484ee91cbf99b29c4f4a326f32c2e8ed03e
  | 7, 33 => 0x2c8a485884c3360f8842b607c1e55a8ed53e1755a0153380dca32b35545d40aab25620f8dbab006eabd571c3
  | 7, 34 => 0x2f279d41abc05e088ce1b05764ad5d21a07c63cec83705eae50b83e3f86c0d817331e5fd432b856e584daa8b
  | 7, 35 => 0x2b80f9510902984395f16b06e1f4d82b657a6140a18c2aa130bfaa207c414a810034c0f8b203d07c51c0a8e5
  | 7, 36 => 0x58a9e1620eb0902ace294e586b08842611143f4fe1a51646c160815360b001f10502a768ca83717a38d2d2bf
  | 7, 37 => 0x59a81883acc2787995c98507cb2d6526f2fc4f1648282440f9642a815a5302203d07c58563ac62f20dc1f0ad
  | 7, 38 => 0xc00f96921d5a27f01f03736e131682cf2fe61548ace0ae530bf8ba07c5fcce18f2c85fcf21b02100f921995
  | 7, 39 => 0x3ce6156c2d72feb5882ad520ab28bf97f36a8e8ada0806eb509583e3cea445a1fc07c18091ad3200840dba87
  | 7, 40 => 0x7cb7ce81612b4b796e9764f066cb80ba5b8b6cd79d63b863d041085b45fcca94c47015cb98372feb64b5a36
  | 7, 41 => 0x3b8ba173964362055730b15ca94cd2ae44e8479719a744c0f8d02e212e5b57081506e240c01055c07701f146
  | 7, 42 => 0x3dabbcc99d03ba0f5772865da0f8260375d8bac1ca4c1b46543e95a5d4985749aa34883888037376240bf9b1
  | 7, 43 => 0x2febdc71af650ebd493af432a461711953ce0bc1eaf35e4bc5780bd07c5907a10535e4a0f316b07c2281f03e
  | 7, 44 => 0x4300f9042e93b8ae4828493280dd3d0225f89902e83e31e4b57dafa5f2179009a7044be0f20eb34e9141f015
  | 7, 45 => 0x2d68b08289b1f40543eb022aa1e4741c507cc04d0ad532a2b5801792e66c0a703e42e4f57fafe2aabf50b822
  | 7, 46 => 0x7c5380a94e29c69c82a980fa4a4da97f2fec183003e2d60f91b8a007ca9d82a0f0a6c106a03727ac0d1a822
  | 7, 47 => 0x7ec34ad9dc1d40f98603e6168a95db0a5aa5ad0403e2fe69584b0834aa3093b070982e8ee9a44de5cca607a
  | 7, 48 => 0x62405588a0f07c0f8ad9936206c1041fc07c6c50117f02a38ccb132044a696620661e6dcf387861c0f965100
  | 7, 49 => 0x7c648e29172e60dd0e21d07c79d8c3175b40898b2a762a3441f15a120bfcf70786285c01f313562538ed94e
  | 7, 50 => 0x50a8201b890426c7c242b930a46c1f14663cc758e1a728c0551031b20a401030466345ad8cada2fc240e183e
  | 7, 51 => 0x12029cdb98d3600541f0ba1cc569549b0142588cd83d40c055921756467f00a96464466d90b2024c2e89f874
  | 7, 52 => 0x26e70c0aa53288ca01f0251625f86186e31a530d083e1865fd939a709070d930492240f8d20fd64aafc82939
  | 7, 53 => 0x6648a85d331660590d39a52fecbc262da55aa3c1f32e200cb4a317f1f42bc8295a658584eea91656ca81f329
  | 7, 54 => 0x3605cc1f03e214654cb17f32a70ca733450eb68bf9e72981ad999d62ec10c5c96d3607f01f1322fe0f81f302
  | 7, 55 => 0x7c30c8283e6625d81e90034e084a633720a5cc1f1e72e60f99b19443a0f81e94066a6c00a9a63622e9789e4
  | 7, 56 => 0x4425f8fe22666e0f94398531a6c4ca0fa6763e812a662fe6b59d2ad3480f8d80b934c6559cb2b5cace07514e
  | 7, 57 => 0x680ab48299b0446559fa53634cf8d801507c1b41b8c307c1307d996634520b99b50bccf55683e1f484c0ab3c
  | 7, 58 => 0x1a2cf88014e3f8c08d3b45688cf81f97936e6344db4331a5e8129c3684874b9aad498d04da9321747b41f314
  | 7, 59 => 0x2fecacd38ba06e2c4b29a72fcd1cb83460dc70c1f2ad3866c0600a707c6c1489d63b65cc829fc07c659042ca
  | 7, 60 => 0x4c0a181f03e06e0f8fe1000c89800a9a7694d24a62bd04ad201b9462ec408cd82f2e63e8d386034e054f31db
  | 7, 61 => 0x195b4b0982400a9b734e5fc261e707c7688283e
  | 8, 0 => 0x6a2d61abb556acd541f26c6a80f81f1466a6d481bb51656d40bf1d65ce5fcbf83e53ad3da71e453ad34f6b4c
  | 8, 1 => 0x2fc0f8b6b5e6ba65570b0b06ed69ae0d1336131ad8372500dd99b5a3b60ddaca2107c0dcbf9b428cd38eb335
  | 8, 2 => 0x34e5fd47b2b1f4519b33666ca0f9b217f6c6985b115540c5fd9b97f2fe70db0a216c0d441f35b07c8e80ab5f
  | 8, 3 => 0x6e0cd54d18d2320dc68b6f6dc9a41f03e4a276db683e6d80f8dbb6b28cda9b495904ada19a83e69c0ddb3a7a
  | 8, 4 => 0x7cd58bf1e440cafdad1a469c76cc9b771a2a75bb3752fcd85ba1ed6e6dc8edb7107c0f8689a559cd3daa9db
  | 8, 5 => 0x6fa5fc0a9b739adf1bd97c6b05fdab1af516820cd0376dcd595a03e6f40ddbc8153003441f3352b4de1b1255
  | 8, 6 => 0x3d2e08eeb8107c539c035a3acd44ca83e29cd4c568253c8dc0689db28cdfdab3683745fca737e69c1219a837
  | 8, 7 => 0x6ce798bf34e44076cc9b882fedf01f12370ee19a783770ad69be3334f45fc1f17e36e5fc243843c86f5c1815
  | 8, 8 => 0x4b47b4bb2083bad69b439002ad45b5b8f572d3d5b83771ce34edb8c2fee2c75b60714cd4c70ba6ace181f389
  | 8, 9 => 0x59ce54bf03e318539ca148726548a73927040ddc88372fe819a73621f40dcaf81536a818bf3682fcd38beb04
  | 8, 10 => 0x730cccbf8eb29476db083e02a0f8a736640ca85cba0602ae3cf203e4185f8dab9607c539999596a60f81f17f
  | 8, 11 => 0x742d681f1597409e83c1da088e7c68b7073c5fca72d973a0dc1f36829c0f8d839c29c0dcbe39b7340f9ccb8e
  | 8, 12 => 0x2da5ccbfb7c6f8920a3366746344bd27a6d06d0bf03e07c538a31466b45fdd10372fe0f91033506e0f81f37c
  | 8, 13 => 0x3b6e9c688b306e5f9b117f74cdcdd2adc29c769a9ba46a25cd9583e6f85cca714629c5fdcb8152fe7b4ed9e4
  | 8, 14 => 0x666da01f3ab29cea8bf1b76cad44cd36c07c76ccd37a36e345d49766a2dccbb03728cea01f21d71e7b4bf1ed
  | 8, 15 => 0x4545fce9bb0120da16a32b75ee01a79235b08199583e6f8790a73ae59c65599bad29ceb16703e4de6501f037
  | 8, 16 => 0x2fcec9b303e3c8ec4b80d12c0344dfb792fe0f81f0d12fe8181f0d10fa64c1bb936dc9e9ad24240c79ca8994
  | 8, 17 => 0x3d2d65b017f1a2ee5dc37c76e9e9db14674e64d3d03702aed5da1ef3d0dcc1b8487665b57bb6e07c698c983e
  | 8, 18 => 0x6665fcf6b5a02a0f9de367190791d13683b4eecd0b66542d3cd83ba69e538edb6640cd301f36129c0dc1f30b
  | 8, 19 => 0x6f40881f1d63487b4bab753ac6c0a71b128c38cbf38b2ecd44bfa9d6aee4c1b9826f8519df20606eef41f03e
  | 8, 20 => 0x6f8565be20636e0f9e09653346dcbf97f354ccde01512fc5481f30d77edb81f2894d8818bf83e360d681f17f
  | 8, 21 => 0x3c8f15e203e36e5f8a703e1a2df16a98d70cccdcf2ce6b4f0c1f16206ed300a96029cc2c68adc616f0999b75
  | 8, 22 => 0x6aa5d8bf3353ba6dcbf1a13ce9681f27a2daa75b434e78e9e8bf2ce3da518eb335514819bd0374f4f19b08d1
  | 8, 23 => 0x28a5f90317f3d0518ed83e6f80f8bf2065ee345e63cb6a2a75b93ba6e6791e514e2fcf25e437069ed88b103e
  | 8, 24 => 0x7c759be03753af401f03e20aee4fa037162f3cbf17f35e121e730b762e51e6b663ac0dd99b954f45fcf2123
  | 8, 25 => 0x6eda19aae17545f9b303e3c87b4bfb4f7465fdaf03e2da5fdb0ba23aca28bfb5a40c9e8b6bd47a6f49e894e
  | 8, 26 => 0x6a6ccd0ebc929c874edb6740c7b5b42d01a2dc1be3626ce5189e03e59c0f8e904836ed38bf83e542f558597f
  | 8, 27 => 0x7cf5dec03e7aeda13d0374840f8c9b681a25f8eda177ac0ddab2876e05896703e07c5fddd37c3c8344c01ed
  | 8, 28 => 0x3ac518cb1e32da954aab622e0768a71e93da5f9ad17f6e6df1151a12fed89ab14c29cb50dbb683b65cdecb7c
  | 8, 29 => 0x1740f8bf98d07cdf1b61ed48a5fc1f0d129c0f9edb4f342da19997e07c5fded3802fe3440a95961a0f93d35e
  | 8, 30 => 0x3ce85c1b8376d05f9998ba1fa8ddd8a7a66676deb83e53adf9b11053420ddb40377b815dbe1c02c80f90334f
  | 8, 31 => 0x29c5f99597f07c519b43e176cd89f013c3b6d84b59753da9e9d41d67becd41f3616dc6dcbbaca174d39ef3dd
  | 8, 32 => 0x3ccdd40aa7a6b46c1ad176418f88e597f6dc345240376bc5b41f1db06e8dc802066dcf5dbfb762eed55be206
  | 8, 33 => 0x66a819f197e362819dc17f7b67581bb2b6dce093d37c75e0f9ad03e06e5d8dbb5a5b864d0330d770ccc0ab61
  | 8, 34 => 0x2ecddca7015698d44eb1464d8f98babe507c0f90317b7c8e510bb5a3f8519959ed3ac6dc82b373da985b41e4
  | 8, 35 => 0x666414a734e06ed9cf6b5a1f453995b6207c5d9bd3627d2fa01f36e59c6541f33507c908f783e02af9d3d1b1
  | 8, 36 => 0x3005181f13c6d079cdbb6228cdf1033eb2c0771b432b666db0f683e6f0fa91e3336d05fde922f2fe7b4f697f
  | 8, 37 => 0x78cfbcaab7c07cdadca03e59cfb8dbb336ce345a8bed07c0f99583e02a345a70487545b5be14e2fcfb1be2a4
  | 8, 38 => 0x36adf01f35106e5157815b53a76dad36e6c464c1b83e07cd3d959b729ca8868a483288181b97e6160f81f26f
  | 8, 39 => 0x3b6565672a106ef5daabba32a0dd1097f66676cca34f6bc0f8bfa6628c6dd10b714f4a9dad1b52fe5fdd4226
  | 8, 40 => 0x20a518aa94640c6d595bd12d6d3dbe1464767b4689db7e6054eda0607cfc8bf3f12b2b95f81b729cf191303e
  | 8, 41 => 0x6f8a7517bf67e8cad3d3906a60f8ee17e07c5d9be03770cfd41f03e32ad61c317f6e08180a83e29c538bfbf4
  | 8, 42 => 0x66669dad03e2f8af0ca83e34e519b436e732d68d81fc02a980f69466ce5f9b9a063b6818a717e7b85fcedb5a
  | 8, 43 => 0x7f20f81f03e298d553d37c3c876dad19a06e240bf97e7f05d8bf3705b8fddbe03729cb29e903736edf174b4f
  | 8, 44 => 0x7c5d59ab332b2df01f0377680ddfa1db7f86dc3e8376c45fd033686e60f8bfba27f6054a71766f0eb5d23fa
  | 8, 45 => 0x6edcca71b03c8ffca727a2fe345be37029cff81f01506ecaca734f72ad85b132b29c0dca73747fa0f93d3a2
  | 8, 46 => 0x7c6e9dd03e2aacd4f39d5605000bf03e656df0f2351326779859e6544b44a8b5a02ad55a99b707c054eb372
  | 8, 47 => 0x7c0f9aab733c869cdba9d69edf1d3b7c76d00a00b7c754d041f1b74f4e898983e7484dd041a4634819f19db
  | 8, 48 => 0x7c5fcbb0373c89e8eb14e36eda01f3fb6b40f81f03e40ce41999db6b4dd0d38376f80f81f22f6d0dcde92e1
  | 8, 49 => 0x2d6cdcdab822fef494e900806cf8d6af72fe34556b0b174df195a9d6d0df01f3557e8874bf9767f69e8cabc4
  | 8, 50 => 0x62e62195ace07ca181f03e07c6d5ad37c40c0f999c073866960335a07ccce02b5e40c0f8f21b080853999b7c
  | 8, 51 => 0x6e5181f4092fedf0a73ed3b7020ed83e2fecd556b7c07c9e9be3f455a9e8b031129cdf1caa021a26ddd103e
  | 8, 52 => 0x6f80f8dbb684c05aca73ed754539e898d36eccc5d3e053aa9dd217f06edf1b994e6d1029b9b6104accdad35a
  | 8, 53 => 0x6edf19994607c5f9b7a8681679151037754ed8b9b7c4f4a7468b866f8759b094e6e6e51b803e02adf1b4206
  | 8, 54 => 0x36e519be2066f8cade89dd07c790483f83866dc1f37c31a054cdb6754e0f9db3682e6649ca1db3b6d69b135a
  | 8, 55 => 0x3f8df1a783e02a5da0683e55a519d403e28cd9c4834f6f8d881f351656cccd3b6829c555b43d16f80fa063d7
  | 8, 56 => 0x36e69dfa3946f8b28bf35a4100dcfe14607c055be3f43b6d395699b3c85d9e918540cfd19c81529cdf0a740e
  | 8, 57 => 0x6cefd07d2ad3f8539ad3676aa3e9d5394
  | 9, 0 => 0x656f6a0797e07c0f8a71b72fcf38a717e29cf2cc983e6ee0f8edb6b6f00f9a733540cf19acb5a59c0f9b734f
  | 9, 1 => 0x6ecf39b11db3b7000ed9db3b65381f03e66a5fa0814e3c80f81f3c407cf941f03e07c538bf1ed1a27581f14e
  | 9, 2 => 0x3b60f8a70d13d2df0bf37c6e80f81f03707c76ca714636f0001f3a77ae539b59db3d2538a703e2fcf5c1b83e
  | 9, 3 => 0x7c76dd517e07c0f8bf14e6e65381f35907ce4cbf27a2fcd341f34c29cda0edb3307c6dc1f17e81efb8ed959
  | 9, 4 => 0x40cf641f14e3b6539b43c46c45381f3672fccaca33cb29cea8a703e2fcfb41f03e6d65f8bfbaa07c5381f03e
  | 9, 5 => 0x2ec0fa003622b2df1a717e6d0fb41b9ed07c76ca717e2da76ced9db07c5fc1f3aa6d664d9983e2fe0dde7366
  | 9, 6 => 0x6aade5c32ce07cccc1f27a07c0f81f14e07cd341f36229cdb8eda9d3425f8edb896cc0f81f01507c0f8bf03e
  | 9, 7 => 0x69876dfa3603b60f9b414e3c8ccdb9b5329c668a71db53a5380ab2b2fc5d81f14e6f05fc1f3d207c0f8a735b
  | 9, 8 => 0x712ed93d01507cdcc1f1e47740f9ad03e7260ddad3626ce5381f14e02a64c1b83e7680f8ed94e07cd381f17e
  | 9, 9 => 0x2fc0f99983e29c5381f36706e759af3556665da07bd129c818bf14e7a2d79eb83e6f80f81f3ed2fc0dc1f03e
  | 9, 10 => 0x751044a314e4f4f5db403e6f0d9c1f17e02a5381f371712759dd1db6a25d8a73f428c0f8a70152ec818edb82
  | 9, 11 => 0x69c539ad03e3b6fe0eda7a3b6538edbf4656d541f3897ea538bf03e6e25394e83e3b6cadf8bd107c5f8bb34f
  | 9, 12 => 0x6c25381f14e07c5381f03e3b65381f03e07cd78ed96d6e25381f37c07cd6c1f14e29c0f9dd14e29c0f81f27a
  | 9, 13 => 0x14e36efd0a703e6ab038ed97e2ecd9daa94e744df1a897e07c0f8a703e
  | 10, 0 => 0x7c0f8a714e07c538bf14e2fc0f8bf17e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 8 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 9 s ws hint
  | 3 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 4 => checkCutEntry dom_120 roots_120 6 s ws hint
  | 5 => checkCutEntry dom_103 roots_103 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 11 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 28 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 28 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_496 : ∀ i, 496 ≤ i → i < 503 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 496 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 503 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 z6_496)))))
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
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1214 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 1200 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1214 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592)))))) (range_split (range_split (range_split (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 (range_split z7_720 z7_736)))) (range_split (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816))) (range_split (range_split z7_832 z7_848) (range_split z7_864 (range_split z7_880 z7_896))))) (range_split (range_split (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 (range_split z7_1024 z7_1040)))) (range_split (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 (range_split z7_1104 z7_1120))) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 (range_split z7_1184 z7_1200)))))))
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
private theorem z8_880 : ∀ i, 880 ≤ i → i < 895 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 880 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 895 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split z8_336 (range_split z8_352 z8_368)) (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432))))) (range_split (range_split (range_split (range_split z8_448 (range_split z8_464 z8_480)) (range_split (range_split z8_496 z8_512) (range_split z8_528 z8_544))) (range_split (range_split z8_560 (range_split z8_576 z8_592)) (range_split (range_split z8_608 z8_624) (range_split z8_640 z8_656)))) (range_split (range_split (range_split z8_672 (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768))) (range_split (range_split z8_784 (range_split z8_800 z8_816)) (range_split (range_split z8_832 z8_848) (range_split z8_864 z8_880))))))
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
private theorem z9_128 : ∀ i, 128 ≤ i → i < 144 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_144 : ∀ i, 144 ≤ i → i < 160 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_160 : ∀ i, 160 ≤ i → i < 176 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_176 : ∀ i, 176 ≤ i → i < 192 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_192 : ∀ i, 192 ≤ i → i < 205 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 192 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 205 → Z 9 i = true := (range_split (range_split (range_split z9_0 (range_split z9_16 z9_32)) (range_split z9_48 (range_split z9_64 z9_80))) (range_split (range_split z9_96 (range_split z9_112 z9_128)) (range_split (range_split z9_144 z9_160) (range_split z9_176 z9_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_0 : ∀ i, 0 ≤ i → i < 16 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_16 : ∀ i, 16 ≤ i → i < 17 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 16 = true)
private theorem z10 : ∀ i, 0 ≤ i → i < 17 → Z 10 i = true := (range_split z10_0 z10_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366366187190201117477055942885376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩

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

end PEqualNP.Outside.V_meta_114091__k12_aux

theorem PEqualNP.Outside.V_meta_114091__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366187190201117477055942885376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366187190201117477055942885376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_114091__k12_aux.upper, PEqualNP.Outside.V_meta_114091__k12_aux.lower⟩
