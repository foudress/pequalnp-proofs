import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102210__k11_aux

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
def goal_125 : Nat := 0xffffaa00f00000000000000000000000ffffaa00f00000000000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffc000f0c00000c000c00000000000ffffc000f0c00000c000c00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffea00f0c00000c000c00000000000ffffea00f0c00000c000c00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_125
def pairsG : List (Nat × Nat) := [(28, 92), (29, 93), (41, 105), (45, 109), (48, 112), (49, 113), (52, 116), (53, 117), (56, 120), (57, 121), (60, 124), (61, 125), (73, 105), (76, 92), (77, 93), (77, 109), (80, 112), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (96, 112), (97, 105), (97, 113), (100, 116), (101, 109), (101, 117), (104, 105), (104, 120), (108, 109), (108, 124)]
def r1sG : List Nat := [28, 29, 41, 45, 48, 49, 52, 53, 56, 57, 60, 61, 73, 76, 77, 77, 80, 81, 84, 84, 85, 85, 88, 88, 89, 89, 96, 97, 97, 100, 101, 101, 104, 104, 108, 108]
def r2sG : List Nat := [92, 93, 105, 109, 112, 113, 116, 117, 120, 121, 124, 125, 105, 92, 93, 109, 112, 113, 92, 116, 93, 117, 92, 120, 93, 121, 112, 105, 113, 116, 109, 117, 105, 120, 109, 124]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [111417045376112, 93790902251612, 111382819008617]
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
  | 0, 0 => 0xffc000ffc003ff0ff3f03c0ff0fce03ceccb0db32daaeffffff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffeab9ffcab7ff6ff3f4bd4ff0fce17ceccb5db32daaefffffffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 46), (22, 86), (28, 92), (30, 62), (30, 94), (38, 46), (42, 46), (44, 46), (48, 112), (50, 114), (52, 116), (54, 62), (54, 118), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (70, 86), (76, 92), (78, 94), (78, 110), (80, 112), (82, 86), (82, 114), (84, 86), (84, 92), (84, 116), (88, 92), (88, 120), (90, 94), (90, 122), (96, 112), (98, 114), (100, 116), (102, 110), (102, 118), (104, 120), (106, 110), (106, 122), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 22, 28, 30, 30, 38, 42, 44, 48, 50, 52, 54, 54, 56, 58, 58, 60, 60, 70, 76, 78, 78, 80, 82, 82, 84, 84, 84, 88, 88, 90, 90, 96, 98, 100, 102, 102, 104, 106, 106, 108, 108]
def r2sG : List Nat := [46, 86, 92, 62, 94, 46, 46, 46, 112, 114, 116, 62, 118, 120, 62, 122, 62, 124, 86, 92, 94, 110, 112, 86, 114, 86, 92, 116, 92, 120, 94, 122, 112, 114, 116, 110, 118, 120, 110, 122, 110, 124]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [99188483698288, 112538047360624]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd19c7bab
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x155540001555400015554000155540002aaaaaaaaaaaaaaa800000000000000055555555000000005555555500000000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255550000555500000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x2668d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc3ff1effffff00003ff0003ffe0f83c0ef83771c0e3f1cbf36b06d369ec00ffc00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2b7ffdfff1effffffadc5bffa963ffe9fa3d0efa3f75c5ebf5cff76b0ed76beeb7ffdeb716
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(14, 46), (15, 47), (22, 86), (23, 87), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (38, 46), (39, 47), (41, 105), (42, 46), (43, 47), (43, 107), (44, 46), (45, 47), (45, 109), (48, 112), (49, 113), (50, 114), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 120), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 62), (60, 124), (61, 63), (61, 125), (70, 86), (71, 87), (73, 105), (75, 107), (76, 92), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 112), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (96, 112), (97, 105), (97, 113), (98, 114), (99, 107), (99, 115), (100, 116), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (104, 105), (104, 120), (106, 107), (106, 110), (106, 122), (108, 109), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 15, 22, 23, 28, 29, 30, 30, 31, 31, 38, 39, 41, 42, 43, 43, 44, 45, 45, 48, 49, 50, 51, 52, 53, 54, 54, 55, 55, 56, 57, 58, 58, 59, 59, 60, 60, 61, 61, 70, 71, 73, 75, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 82, 83, 83, 84, 84, 84, 85, 85, 85, 88, 88, 89, 89, 90, 90, 91, 91, 96, 97, 97, 98, 99, 99, 100, 101, 101, 102, 102, 103, 103, 104, 104, 106, 106, 106, 108, 108, 108]
def r2sG : List Nat := [46, 47, 86, 87, 92, 93, 62, 94, 63, 95, 46, 47, 105, 46, 47, 107, 46, 47, 109, 112, 113, 114, 115, 116, 117, 62, 118, 63, 119, 120, 121, 62, 122, 63, 123, 62, 124, 63, 125, 86, 87, 105, 107, 92, 93, 109, 94, 110, 95, 111, 112, 113, 86, 114, 87, 115, 86, 92, 116, 87, 93, 117, 92, 120, 93, 121, 94, 122, 95, 123, 112, 105, 113, 114, 107, 115, 116, 109, 117, 110, 118, 111, 119, 105, 120, 107, 110, 122, 109, 110, 124]
def mpG : Nat := 0x7ffffffffffffffffffffff
def pool6G : List Nat := [67307864610350, 113641870732912, 100189695012950, 111417045376112, 93799605760086, 99188500541296, 66204058081070, 93799521874012, 65005863654958, 93592661798486, 119139879252060, 113590432198761, 113504026521705, 67204785008686, 99085888481622, 100309485377136, 112538064218480, 87115347406441, 91703178258800, 113642358529136, 90392404909168, 49921836996142, 91496685055574, 65005864244782]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 2
  | 5 => 37
  | 6 => 669
  | 7 => 2650
  | 8 => 1367
  | 9 => 63
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd1e282f075e0a19d
  | 5, 0 => 0xfe7f672efe23a1e6fcde07bafb2c8948f928528ef52ed6b7ef01cd2cee11f947e879fd15d62ada2ed11b2cc1d117cee8c1dc5c1bb97355c4b7778a63b651b1dea6525d2ea59729a1a2732dcd97bf512a979db0a67a36c70c7a0bd79669fba0ae602f0f1f5fd0eee252bb73024ac457ab3c4e99c432d61a462d1d0e142c1f15c21f98fb9416cee0900b58bcb702f2be2d0220f058
  | 6, 0 => 0x175fd78d16df4e4e15c294d6153f82b114f19b6114ade0e814a3a33114820ea51464375713fd8407137581df133958aa1291398d125b4dc711f49c3411cc76e711ae9f9911a990e1118c3d021182fb2510459ded0ff0a8d40f4255c90f1f2dc00f1a39050e08a2bd0dfdc9e40d33a37d0cf95e9b0bcde6b30b3ffe5f0b34832c0ad7278f0ac187ab0a7ef3b00a29735c09fbc1ce09e56bda0942a952086ef330081451000750ceff074053eb073320c706fa4a6e0484cf77047c4d100478d71c03eb20ac03da3af103875c5b0374b56b036fecb2035107b0033e34e90315128502d73438023b238b01c6b55201b1e65200d1b4c500a68ee70096297c004069fe
  | 6, 1 => 0x309e2fa1307309c3304cfc812fcbabee2f89c1482f4399db2eede3de2eeb65fc2ecbc4e12e962bfe2e87766e2df886382d266f0c2d0da1722c81572b2c5aabf92c0753bf2ae3114c2a7904972a5fe5f22a36ace929f44e1c295071f829473fab2927534328b482ba2868bc6c2835123127f142c026a3039d253c766323ff9fe52382cb8b234c636822d942f821fe232b21b7d7222182f9b2212b4d1c20e21f3c209f8b41204b9eb51f6138fa1e9dd8941e708c311db701da1d992a8c1d6016c51cd9d73d1cb119d01c8bfb3f1bf0b8ef1b2700e71a7d98101a52723219d7d27919b9fb2b19ab145d1849ce9517f6bf5a17f66e3217ec337017e4f42817b4c2dd
  | 6, 2 => 0x4861fa1f47bae54847b12b48478a9a1e4777826c473c678346f2989c4600f19c454981f3450bfd8d44ab2f4a442f1a90441ee50342b36fd24188c3bd4113725d410af242405b80503f9373333f65e7f43f50df383ef7ceb33ebf3d6f3e7d06283dc53ec43d8e5ba93ce114f33ca552ff3c1d33f03b9d99893b1209703b074faf3b0740603ad360143a9979e93a7f170239e7fd533929c79338d17250389318a6386e5ce637e92c8d37e1ea7f378053da377a83083701c371368cab0d361139cf35f67f5f35c6311a3598a20b351a2db434e3dcaf34dac27333f6a3d833f544f533354f0432cd53bd32b28e1e329481533204159c31489f18311e6e9a30d6b87e
  | 6, 3 => 0x63b09752632bafbb62e2ced76268fef162661149622bb4b8620ddd6a61e1a280614dcc0b60cce5f660207f93600a0bd55ff6521a5f0090775ea01e925e4f72a25e2d49515e0cd01e5d481d4d5c7e2d605bbe0abb5bab3b2c5b458e435b3a94025a0d639959cd019e59c9e3a9594311d4591f97da591270ca586ed32e581892de57ef3e9f57cc0bcb575b64a1574dcfc5568aacd95684191256460370562be53354b4c9d35476762e5393e09e53029e4a52bb73025192e158518aa4185040eafa4ffb64624ff73f4c4fa765794f4f83984f11b9d84e7cffe54e39904a4db3b1f74c5840254abb23554a722e714a219f004a0a28994973901c487fd16d486797c7
  | 6, 4 => 0x7a431d817a11cc4479f5db2079a616a37922e6d878d3608f78cacdd3789afcba7889bb93784c4c49782e74fb76b3c6867680a13d761707ee7616abbf75f409db75b9ee20756cf26374fc901a74f4312e741a191f735478b6733145cf72f1c87072b5eaa1727356a67250b166721714f371882c8370d9a7497033695b7009635a6f757dd26f6ce1206f617d356f54b3406f3f10b66f04cbd46e95811f6e3c2a196dfb31fe6d6b677e6d50e5576d36c0376d2c10ad6d17509f6cfcd7956c99978d6c342e1c6b9505566a5a632369eb281869b4782f6986089d68fed83368c0ccc067b257b6675c983866bc0e2766b92f2c66489a8a64476677643327da63f959da
  | 6, 5 => 0x9041d7c2901fd973900e6e2d8f8b0c388f2c8d618ed83e4b8e8cc4648e570bd28df247078dd883318dc05ec28dad28318d18ba498cf978fa8cdb9e198c98cfbe8bf897b48bda503b8b72df238a2da072899e4532897eaa8988abdbf98865cc268756b368874f4123874a8b0c86b3ee7f86740abf862515b88603639585b60a38853e1f6184c119e584b558c683f60577834b9a9a828f47168271fb06824b71b98246d528820dbeac819f7753817bd17a80d6296580a051e980863406802fb1347fe8ce9e7f6b7a267ed0f1177d3b331e7d35ad147d2ca0077ce0433d7cd0a2357cc5a4227cbf41307c5ddf6b7c5bb0eb7b8065917acc78117aa696437a7fede9
  | 6, 6 => 0xb12fcaf3b08e2a1fb0856746b027bcafb014c01caf7e2859af516600aea6c858ae8fc05aae5895bdadf4fb33add56d27ad2ea661ad1d1fd6ac9c22c6ac404dbda9fe4452a9b096d1a7fe0acba7fb4144a66d0d72a62a523ca5c99a1da58fd4dfa502f0daa4beaab3a48026daa4241f81a39c3022a33609c6a2cb935da26647dea1fea663a13f706ca035049b9d84e3ab9d3a01dc9d12ad999ce25f549c2a25b49bf8e44b9be5d7fb9b1ef55199923d1b997bfcfb994df256991f833098fab280971a0d2596f6698996dfc8f29685e2be95bbaa9495932e60955448fb952dab8094d8c0f69444500c94317fce9416f07f9349d722932c8343927e76fc9077ff1f
  | 6, 7 => 0xc9439cb4c8d88206c84ba81cc7e62fc6c775d92ec74e229ec73967edc730a21bc6e7d77ec64cd4cdc60a40d2c5b118f6c50b14f9c50315ecc4edcd4ac4b985c3c49bd631c430696fc405e489c3ad0fe4c39a5b9ac3631f65c34bd081c343b7b8c3112b71c2dbc266c2ad72aec26da56cc259306fc22b1171c20b2509c18e893ec058d8c1c01d4c69c001035dbffcdfcabf91000dbf778c79bf740300bea84087be57dd98bd9e8bbdbbd4a6a3bb884394bb40ceb2badc8891ba71b891b96108cfb8b6a54fb8a6d252b8775904b8595edbb79b0798b5fcfb75b5e0c637b5a4c796b528f8a2b517805bb460b986b36cc8c7b21dcc14b2066f8cb1c59835b1c02771
  | 6, 8 => 0xe04287ace024a241df4548b4df2812dddeebb076dee1cfa0de9f8875dcafa99fdc8b5b22dbb183dcdb520551db35c75fda99e5c6da6c9583da299502da0df6aad9bbffe4d98f84e0d88e0cb0d830616bd6b16d70d690940ed674c702d608e532d5ddbf54d5dcd083d4f1d992d4ecb1fdd4a997d4d4813268d46d1391d3eb1226d2e91e4cd26ab654d25b2aa3d229b5d1d1fe8ff3d1eb2a93d12d4ba0d0b7c383cfcf2610cf0844ceced0073ace778140cdd83c61cdbe9439cdad8ca9cd7e540fcd64c8c4cceef96bccb4b489cc7069c4cbc55f27cb68ef47cb6394b1cb023439cab14746caa0a1b8ca2c70deca2017aeca024060c9f52c19c9c92c99c99aa4f6
  | 6, 9 => 0xf4155b45f3cbeec7f35cf643f33c7986f2f67e75f2f0831ef2d35537f28e4b8ef219fef5f158d64af152a4f4f115a460f0d31065f0ba736cefb6cb8aef29d698eef0108aee93231aee73d8c5ed7c8831ed734f7ced679388eb0d498eeafbfc99eaec1e49ea85c2f9ea83aa0cea821e51ea76b31ee9e51155e9d760e1e8df3628e88b373fe86049dbe83b0c22e7ac0757e7a26240e7577508e74f12ace704dad0e6c36d6fe69a245be69783bde605e1f4e53c11ebe50f4970e508611de4524261e426bdc4e426ba26e3bb0ba8e3a55859e2e43e0ee29fc211e28af75fe25761e2e1b43b4de196985be14d36a8e0d0e7cae0ca2196e0c5cb08e09eb70ee06d9729
  | 6, 10 => 0xffaaac6ffee587c9fed3f6a6fe95b867fe73a906fe3eed2ffe24a9defdfbf72cfd262a8ffceb8d8bfcc1865cfc3258c9fc1353b2fbfeb414fb305bf4fac57446f8c1fb0cf86e75a2f7d3bbd0f7d0388df7912afaf7776a03f68e2ebaf68596d3f5d78a13f4c9566bf490ecd5f4731587f41d824a
  | 7, 0 => 0x6702c4b065e0f150630f1ee060034db05fab79005f4b6be05e0128305d54973059c0ea3059368410587632c057d9fd9056c0a580562d82e054191a105386cf7052a474c052519cc051def1405097b7404c274a204b784ae04b67adc048b09aa045ad5920409a9b203ffb21a03da3af103d14905039fdf87037b898703688d65032be6350307533203037fac02e9ed8102e3c52702d6b59702c3a51a02b5072002af43b602a5da0702884e510230888001db182601d9bbc601c8edaf01c0a2e7017af4b101688d9601626240014b17eb0145ee08010daddf00e3454100d8554d00ca600300c98b4100bd3370009aa86a002734cd002483ea001c95860009e06e
  | 7, 1 => 0xb4e86960b4507a70b37ca880b35b8ad0b31ff410b2989630b1365b80aef37990aec1de60a91bd830a7fb23b0a6e173a0a6d8a830a61ec200a5779500a4627ff0a448bfe0a3ba75e0a3b04730a3ab76a0a35e04f0a3338700a15f3e709e8b8d709e6949509c352630990f8f6098f4acd097dd11a0975d7d2093c1ffd09380fd4092e377c090d595f08ff05a508f199e808d2564308aec669089a90f10891d3ec08809e490827c1c50819a56c08145100080ed28007c812d807b3f6a507a3a9d607986884076ca8b50769d0c807682a9a0752c675072f7f9a072b8fbc06eb86ba06eb5efe06ea8bbd06e6829306cf1f8106cb4f9006931115067fba6506795472
  | 7, 2 => 0x12595b24124bebdf124b489e12373fbc120d0f3e11ec4a0911bef23911baf47f11a24094119b4df51184775f1129b4bb10cb24df10c2f50510a51db71090d49310820ec2106f59aa10667ef81050cf871038fd3610215d4f1019c3b4101631ce0fd04d310fa26a3a0f7709dd0f682ec40f51ff090f1bbb400f00ef090efe9d130e9bbe830e9ae28d0e7231730e6fa2b50e150fb00ddfc2d80dba13390da8d0900d69f8b30d05d0f30cebf57e0ce706bd0cdaac260cd661dd0cd582ae0cd062b30ccacdd60cb169890ca67d530c902a490c703de10c5e15e80c56ccd00c51f0e90c18f2de0bffd62a0bfa5d7b0be626c50bda75390bc14fd20b691bf30b66c6c6
  | 7, 3 => 0x19147db7190d62d619011df918ee90b718d47d7e188ddd571881bb0a187ebe00187aa23a1874ded01823ad111815c0da180d010817e67a6017d0b1b817bf34b4179f56e0178e88c9175808f0174d9cd01726493817115e6916db87d5166030cc165ad6cc1651f184163d2d17162a77ff1625dedb161db57d160187df15e1007b15cf7b8815c9631715bcb092157da31b15622a0e153bfe36152e337514fe3c5e14e9bf2214e04d8314c20e4a14ba806414b6dbab14a27132149b4fdf14918ffc149189b6146ac20b146759381441992f13fc7e5d13fb9da313f1825713a885501385109f137d159a13525e14130d36ff12e3be4f12b1bff2129de70a1288ee5b
  | 7, 4 => 0x1e502afe1e4bb9171e164d8a1df8bd821df2033f1de50b0d1dc68fde1d992a8c1d63285b1d4a22ce1d3c2d0e1d1043301cf51ab41cd9d5571cbc460c1cb72b1e1caf01861cadccc41c71e4881c60ea6b1c58d3871c545b141c1b4f211bf5e1041bd03fd31bbca6341bb5f8361baa94c31b7c88eb1b6db82a1b5175891b0c98891b072cbb1aefe2661ae187861ad7126d1ad303bf1ac96d751ac91fd31ac5485f1abab8251aa030a61a8af6b41a7d1fc81a7a907b1a756e8c1a64ce491a609bfb1a3b5f241a1c587a1a05dbac19f6988819c15bb219b9fb2b19a37236199b8946198d37cb196927d3195e111b195cd32619542f8a193520121931313f19233267
  | 7, 5 => 0x241b425324115f1d23f4142323daaaca239e1706238c1e282378220f2372d72e236c03ce236a0c92233d998e233cdc41233bb589231f235d231c17d7231151c222ee679722cbbd5722c9928a22bed46022bd47b222853e74227764612272eecd2266d55422508b892238671a222d056d22296db42225308921dde09f21b8a3e121af3d4421833ea12174f9112121cb372116864820fa014820ec95f420d44a1520cf6a4720b904b820b3af6f20ae5540208e2214208cfc252086e9f0205b4efb205258932014f6c6200418632003596b1ff036351fd811c61fc8aafc1fc4db351fa8382e1f714bb31f60d3be1f5c86281ef8e0651ec773911ebb6f221e99ebb2
  | 7, 6 => 0x29cea10f29c542c329b8cb43298ce105297d8cc3293a71f92931c0292922ed282919955229019fa529018c1128fb3b4428f77bf628e7344628c747de28b5cf0b28a985ec2899f5ac2879f2b528727a4428681886285c4dd9284d8d95283e12892831dca627e6f2c827daf61927bd0b26279ef905278bc27427848d53274327e3270442b326bde4b62690bff9268b581726668a432665a62326653d7e265ef0f4265d76572634f4c4263428a326089d152604191425fbf88525ea264325d99be225d0e70c25b8ea7e256d331d25615580254d36b0253c7663252fb73d251ff9a02514ff3e24d1ae5b24a7126b2490f636246cacb82457c9732434e1ee241e76af
  | 7, 7 => 0x2f2ce4cc2edfd7012edc79862ea2529b2e8eee022e6b717c2e6adfe22e44bd4a2e30869a2e2d98992e2af0ab2e1b1a982e17c79a2e10974f2e0e63d32df7d7e62dd1e7c02dcef4e22d964cd22d920e5c2d7813492d46e0c92d3b36c72d36a8552d25b5b72cd3970b2cc663a72cbc7aba2cafab932c8ff57a2c5edd722c46766c2c1954252c15a8582c0e6a0c2bf013192bc41b672bc090202bbf38c12bba257a2bb31bf82bb16ccb2b92157d2b8feb6f2b7649282b6264c42b57f9062b57d14a2b2ee6b12b03cfe62ae907422adb17f52ad2b0012aafe87f2a9d14172a6230c02a5c92ff2a5397032a23f4e02a23497e2a11350a29ffda8d29ecf39b29e34875
  | 7, 8 => 0x35182b3f350338fa35001e8d34fd8f9434ee810e34dbcbf634b1ebf2347febe2347ab70e3466b384343c79b933d34bc133aaa62733a2557d338d7ef4335a973e3352c39633444f003334c9633329e308331534613302765532f0501732ca9fd232bf0662328181fc328060c9324a0f43322ea591322aa14b3226858531fa49f931e4095e31d1dc0f31cb1f3231b1172131af5226311e6e9a30fc9c9530f8a76830ea050630e893b330c1874830c0c03f30be63353096061d3070eca3306c4876305d900f302e068b300a61342ffe65202ffdb8462ff316df2fa77c282fa1bc442fa12ac32f9746aa2f96fda92f8cd8d72f8b44352f89bf642f8054412f360500
  | 7, 9 => 0x3c7613233c1d729a3c1464d73c10a32f3bdd40a63bce382f3bb7bdcc3b93f4723b8dcaae3b89c3ea3b7d12d03b6eb6af3b56b80b3b4a39333b38293d3b3596cf3aa542783a969e1f3a6dfa2b3a15bdcf39cd456f39cae2fd39a231d3398eef70398866643976a0a9395d73d239319ee83927368d391d2efe39042787390150a338fac1bc38dddf4338b4604b389862be386169bc383173ce380135dd37e3a95837b0367136d04aee36c96b7d36c2c61036afe01d36ae235836a54b32368252be367e9fd236630e69365c1b033652973f364a85543633f712361b784d35d8f16f35d77e8e35d2ac5935bd0c7535a094a83582d567357a787a35286c363524f826
  | 7, 10 => 0x424f6c81424d757f424d1e51422a4e4241dca50e41d8006341c2214a41c1df4a41ba6c904192d613417fc0944173eeaf41597799414eaa504128b8584109846a40fe280f40f3479240f24ed140bdba3d407c88214062af31404f3bbe40445748403878c83fed202b3fd7371e3fcdf0de3fc23a413fb322fb3f81091f3f7e665d3f66c3a93f61959f3f4384b93f3f760b3f0ca2f23f0028873ed82e5f3e956d863e7a741d3e4b1ee13e2281c93e02b9c43dcb5fbb3dbcd7213db5a0413da1925e3d6d90453d57ec1e3d49fa513d46296d3d2edc593d24bfa33d1eba793d1524cf3d0b30453ce114f33cd70c963cd1237f3ca515ab3c87c1cc3c766e513c763adf
  | 7, 11 => 0x4924aa35491384b748eba98648d1af4748addaa048a0f85a48977e174884a17c4861fa1f485b9b8f485aadf0484b38dc48471d16483e998a480faa5d47f4ffc147bfe51347bc7a9a47b4076a478b049c4776b23b47555d4e472c79c2472b46ac4729b9fe4723f69446ec3db946e3fac846a7880d464e6ea446401453463da08d463687bd461ee80045cebaee4598f8e745791cda45553f88454df6fc45434052452b12f5452a8d1e44eb0c734482dbe7446036eb4458916443ffd6d243eedd4143dd4b3943d6326943c3903843a169a24398d6e64371260e4361a93f434e2aa44345535f431e0f9142e5da0542d0432442b5b8a04299814b428bfec142749ce7
  | 7, 12 => 0x4e04f6154e04851c4dec75334deb8f024dd5058a4db7fa7f4daf738d4da34dc14cdeec904cd089404cafc42b4ca055284c83a5fa4c645d534c3be6884c30b8a94c26d1e64bf834c04bef3d264be803844bdef1464bd606374bd2fda94bc22b444bb054c54ba432784b9d19a84b81d44b4b7e2cae4b5b35714b55cbb84b4903c74b49022a4b0b215c4b032b994afb42544af7ca634ac5b9a74ab6d7b14aa582d64aa167104a9105ab4a87cdac4a77870c4a476bf94a1ccfee4a0ee0714a011a0449f3b1cf49dd75b749c3ddf949b6447f499efa2a4991c11b498c6bec4982a83a497468f2496f69e7495d7fa1494dc8ea494aa0a1493c112549372780492c378c
  | 7, 13 => 0x555b6abc553fd7bd5510b39e54ff352254ff0d6654efd2e654e40c8854c5c3a154ac18085497707f54819ad65476faa35462dc165442c475543192965422d80d5410e65d54096d6653fe502253e2c52953da855c53d69f4a53be1ef9539de95c536a91e2533f520a532dee8453274ea55302960f52b0354c529eb812529265b7525c0700521abe4551f992f851f84f4f51bceae651aa5b7b516870d551614c23515f6346510d252c50d16ca850636c5f5025c54b4fdeef984fdc9dd44fd735c54f9b58fd4f95f2914f8361d94f55e7254f475a144f3dc68f4f369fa44f30de944f2366ae4eec50ff4eddeff44ec9c2a14ec40e8a4e4f973e4e3b135b4e0cadc6
  | 7, 14 => 0x5b2f385c5b1e81915b0ba4045a9e3d925a9269665a87a3155a82492a5a6609ad5a659f515a3f1ea55a25d2055a1e2c7e5a1bbdbb5a04736659fde2ca59e968a859e6eac659c7dc1a59b96e7759a76ea15991bd9f5991b0c85982fb38597b1e445973576b596704bc593190ac5913de8958fc3f3e58952d38586b5a9a585f81d55835900e5821f3d657efe95c57d52eec57bbc01057b36da45795859a578f333a57896fd0577cac465744d1d6571ac8f056cf2e8f56c6a0c756b5b48c56b5173b56b3e7e056b3893556a319c95686da4c56832d615682f50d56351a405633a51755eca32755e8acb955e5f96d55e3890655cf124055999c045596417f5565e3aa
  | 7, 15 => 0x60f3955360ad96c6608021b660674cdf603d677f60171ebd5fe8db155fe26b085fd6dc105fd6473d5fbf91bb5fb94ce95fa9889b5fa49b895f57bf115f4ccf1d5f24d4995efdb0f25ef28c9d5ee1b02f5ec9c80b5ec9502f5ea479365e84028c5e7eeda35e7a70745e3f459e5e21f32a5e085db15e0501665dfd2e695dde03f45ddd22a35ddd122b5dd4e3c05dca229c5da43b845d87d5f55d8215b45d81b6995d4a518f5d448e255d3cf1d25d12ded65cf5910d5cc3198c5ca815a85c8581a55c79e6b45c7829765c6f06355c5e381e5c4564965c4423e25c13b8715c09abb45c071ca95beec3b25be9bf4c5bd03aab5bc1c96e5bc0aead5b73dee65b5bdba7
  | 7, 16 => 0x67e0b6ac67ba188f67b06867679e9220679d2e7c679287cf67886c8367828600673ef015672b96f967280c6a66fc8cd366f82ec766e9484066d972c266991e536689ded7664bf56966411bde6602d4796602c52a66028f3c65a550f965a3f96a6548fcf3652db7966501af0364e7d4c564e4a61b64cfb05664bc79c5647e4f7464243833641f14036401096263e7f16763d7187c63d616fc63ccf71a63b3586e637cb3906370652b630a18df62e9a1cf62d1bbfe629bae856289c89c626611496259bdeb6236c44d62369c916219dbb5620ddd6a61d1e1fc61c56d4a61c4ca0961c4729c61b8fef361b2090b6181971b617bcd0261164ceb6105ed176101f15c
  | 7, 17 => 0x6f11c6f56f0d31046ee49ddb6edcaf6d6e94f23d6e93a4626e6c0d696e6a39356e57fb536e2d7e216e295eb96dff6f096def1a866de78ef06dd475796dc9ac696d6340dd6d3d6c7a6d294f9c6cfe579d6cf31dd56cf2899a6cec92016caaddd26c99d2e26c8448876c543ca86c0ef7276bc734426bbfb3af6b956cd36b9178b06b7f01cc6b7c236d6b7b391f6b64cf8e6b644fa86b606f4e6b34f9f16b2975c86b12ba756b0f69a26b04a4196af397156a9942516a93f15c6a7750716a5e80fa6a5d6d8d6a1c89146a09992e6a061bbb69fa57be69f72db069d17f0b6983ba13695d1848690244c168c9207468c8312968631a7e685310e86810f87c67fe4364
  | 7, 18 => 0x7655c9c176547652762e75cc762ce7f97625c9ff7609b24c7603029975d6697375ae762f759330d275904a58758df98c7570a5497567283f75517b827516bf6674ffc07c74e59f8174e09eff74c34c0c746f70fc746f14e6743ee0ce73fad5ba73a2ad45738459b973631c91732c3d9a731dec5973199b927318b350730835df72e38dfd72bf372772bce2ca72b66a1272b5eaa172854a2d727356a67265fc2772562a0c722e46e5722530ed72226be5721be5d971f0a60171ee1d6671cd02fa713c407e713b168570f06965709b34bc709007b3708c04e0705baf72705a60a2705096567047e444703d20ac702ed8587029b86d7001187e6feafa706fe36aab
  | 7, 19 => 0x7bf5e21c7be6b32d7bd4fcb57ba893367b9f24317b92d5907b7562417b6994847b4e4f277b4e07a07b35e3317b35cfc17b2cdee67b286e4b7b22aca07b2246947b205a2c7b0f8c157af6e92c7ae2c92f7abdbb327aa2ea437a9af9cf7a9013887a4c316c79f31e1879cdee2c79b41a4379a807f87996a38a797c24ca7974d16b79507ed4792b563279269ed07907e91678e6f50e78af36c178a704ad78975718787a557c786ac26e78431196782e74fb7814626177fcaf7477f5cd5477eb28e977d7ebe677ccf2b177c14bf17780c70b776a2bd9775bb9297756b3d077552b707753c4ef774daf857713c9a176cf6a3a76abe47e768628ac766efcd77664c19b
  | 7, 20 => 0x82184463819f7753819bc4298168d1ec816145a2815d8ac98159c9f08142ead88141899c812d36fe81123de180d6296580b06233809d161e8094519480761e00805b9837802d20f9802b49f280295af18015345f7ffa9d427fefb15a7f7740317f6653577f480f877f1aac2e7f172dab7f0d5c5f7ef0b9af7eeebb767ebd748f7e9d75847e938a6b7e92f75d7e8f65687e8830077e86ee8c7e738c597e5bbcb07e36f1407e1cc0b37e0913087e014e3d7dfe23147dd0fff87dcb65a27dc3de7e7dbea5f77dadb6747d87add67d7f39fa7d78da657d573e807d4e079d7d06107c7d033f977cfc958b7cd4ce537caee35a7c8e66227bfd909a7bfbffca7bf6f8de
  | 7, 21 => 0x876543ae875cc5a7875bae1687243b5d86e9adc286d4761386d2dcde86a6bff68698f625868e9052868b433b868ac88b8687d549864f6fe9862515b88624ab3a8612a8a98611d76785caad4c85c8c0fd85b558cd85ad787d857af38a854b18bd85325e86852ed94084e4bebb84c8866884b558c684b54a5f84a63bd98490abad848f9194847892e484554d61844e15b2842ce847841b5931841b1ca4840328a083d5cc5e83d55b4e83c67bf483c1538f83bdb7d783b3d10983a36f5383a1def08395fa12837f849f8374db65836a57f883420aeb83089a6582f8317e82eac36982c7909582b9ab5582af60f18271fb068269d18282649a2082483f678246d528
  | 7, 22 => 0x8d9a8b918d98777c8d5a4e2c8d4c72af8d44168d8d391bff8d31ab898d2739828d0962348cdd274a8cd964bb8cb4192a8c8f94688c7f0e558c4661908be421fe8b5110288b46c07c8b34b7658b313f378b0637128b05909f8adf24788ac96ee18ab1aaa88a6a21f38a5f09208a55d2268a420c138a11c34589fc154189f3052f89da4aa789ce26c389c6808589b5f81089a49466898c180c8973e9a4896d434e8959ec9e89517772890870db88eb1ddf88dc4f8288d88a2d88d4e9c988cdd0f988cd444288a5e1be889abdb488856b3a885e78c28850a225884a06e788100a5d880cee8687f7e5ee87ef607b87e6404787e4af5d87c77d8587bd0df28799327c
  | 7, 23 => 0x92addc8092ac19a9928f3749925b576292581d029254013c9248a43491efb2f691d10b0191c827d091b217d391ad297d91abe7fd91a1805b919a97cf91976bd291945fd99185352091519451914b90ad9148ac6d913fc5b2913362cd911dc0439117501e9113a2ba9112ac209110daea90fc68cc90fb7e4b90faa97290f27a0090f0952e90eacf4990e847ba90e37b6190b431a1906cc8fd90660a749035c38c90274c78901e67d39004c8ca8ff1716e8fae9acb8f9568fc8f7116658f4736618f3d7c9e8f156fc48f0ac03a8ebddac68e999fa78e78471a8e6864ad8e51afca8e40b9f28e1bccad8e0bc07a8df3f5888deb1aab8dde53a18dc931fe8da15e9c
  | 7, 24 => 0x9a552cae9a53094c9a4611429a3e72399a1f04419a1ae87b99ffa31e99d39a8b99a96ef69997dd09999572f6993a63059932bd7e992c23bd991a769d9900379898f6b6c898f0df7498c4880898a64574987b95bc983c5c479832d1d797ed280797ec0a0897b63d41979656a2977748ed974ec90197457b0a972ba9739709c6759708ce5c97047a5c96dfc8f296db3fa7969f2afe96908a20965f42d8964e272996319dc496306b779575994b95738f3a955aa24e95567c7d9555e7ed951ba7e4950e31d494d077fd94b8725694b4569094a40e8993e5cbe993da54a193c53f1393ab894c939971f6937bc7e493646bf09334d6a1932c834392c712f792b856d6
  | 7, 25 => 0xa08cbf2ca0801229a0761805a0254276a024f546a00816c69fd08e859fac8b849f6431509f4f3b7b9f473ef19f3b1ca49f3780289f3403d49f2dd7079f19e2ab9ef6fc089ef5815a9eeddbd39ecddde99ea443139e6b8d929e5a14da9e57715f9e5494c79e4b06549e3c8ef89e1e2fe69dede79d9dbfc3e49d94ea5e9d65f69e9d4ee79a9d4c36309d2587949d1ccf2c9d1992669d1299bd9d0b531e9ce383e09cc42ee09cbc98229cb2a2349ca0039b9c96a6b49c8253ef9c6c5b109c542b6c9c523b7e9c1b8ba89c1267809c0c158e9befbcf09bab27c59b8fb2109b680f909b4af1969b0f5f309b0d9c679a9a9c9d9a74c3bf9a71029c9a5ec6779a5d01ff
  | 7, 26 => 0xa8929e0ca82e5aaba80cf453a7dcc229a76d6ab2a76b286fa7596435a75735b5a7506f60a7466edca6e34638a6d67604a6b712faa6a8f0bfa69dcc48a6971700a67dce7da67bea5ba644d71fa638dc61a626a7f1a616e4bfa5feb2c4a5fb676fa5f5ae79a5ecd2b1a5b70c88a541e7aea53e5d47a5131d6fa500c3e0a4dbffbda4d55030a4cde5cda488fc3ea45d8df3a454e127a44f2b4aa418a43da3f7377ea3f275a7a3c6529da39daa41a37e26e0a3638401a3120dc9a30438a1a302407da2ff69a9a2feb719a2fad4a3a2d4b0bba28ae4e9a279b444a23591f7a20951b7a1d49452a1bba7cca1af4b50a17419bfa13bc272a12ecd69a0b123dca090fe0b
  | 7, 27 => 0xaef18a41aec6dd05aec5fbf8aec19b9faeb1f0d4aeac7f4faea20834ae996afaae536968ae46bcf3ae322b3fae320383ae0157b3adf88a58ade9067cadc84d9cadc0bf04ad97e07ead87244fad7f21a5acbd1471ac9d4b7eac910fbfac72f642ac65e7a8ac5bd2c7ac564c50ac52b293ac523555ac2ccb35ac2c6002ac05a4c8abfd1f61abf60691abd1ae2fabc4f88baba17a17ab90ada9ab8d39dcab88b128ab5dfb1eab4a57d0ab40e85fab392a54ab2b35feab1e6490ab0b0b7baafa63baaaf7b587aaab4b85aa85986baa1d5a1ca9cc75e1a9c19100a9b78b09a9b0b1b9a978411ba964a337a94a50bea93de178a92d2baba8dd8e65a8dc3fafa8984b13
  | 7, 28 => 0xb5574195b54488cab5386053b529253cb5179399b50cda0bb500b7beb4f05d68b4e0e22ab4dfd255b4acccbbb48a66c7b45d2689b3d7dd0cb3acf199b399a7ccb363f10bb35d4953b34f9867b34e3acdb3467aafb2df2d80b2de4f3db2d0ee38b2b73e45b2b65ccfb2789a5bb2754e97b2706b53b24ac5edb2115aa0b21132e4b1c24a7fb1aaa775b1935d20b17be717b16f8f89b1575fe5b151df95b12b8a76b12126ffb11cd10cb1108cb0b0b93c27b0adb362b08b28f8b07fffe4b06b73f1b043c31db03607c1b010d0e0b0040d53afdf39f1afdc4ec2afbc9eafafb0dd90afa095e0af91e392af7e2859af7c2f46af586127af4035c7af30a67baf1e1cf4
  | 7, 29 => 0xbcb499b3bc9dbe19bc7c18cebc6cb3e9bc62989dbc4b637fbc42ac35bbed455bbbd9aa7dbbc864ccbbc3745abbbb3b4dbba7e2a8bb887c7fbb884394bb70eca8bb3418a8bb30dd3ebafc974ebace1b3bbabe8c3aba7e2584ba71b891b9f98eaab9f6a34fb9d3c315b966b376b951b987b9012b50b8ec665fb8dfe71fb8d96d0bb8b484ffb89c9b0fb89a4bd5b84bc6d0b846c6edb8154242b80c81d9b801eb92b7c8b347b7b5fe2fb7ae08a2b7abe818b7a1f54db78e6097b77ce8bdb777c4cfb76678ceb7559e16b754e947b739b4d9b732f888b725aa10b710088cb6b87180b6b77083b6a0808bb678c9cab60de1c1b5f12616b5a4d64fb5663557b55bb435
  | 7, 30 => 0xc24e5a2fc244f79fc227d23ec21e179cc21db6f2c1ef4465c1e6d52bc1d83ae8c1bd966dc18604b2c17e92afc16ce0f6c1609695c153693cc1322c55c1275bc5c10ff2eac1031900c0c99b53c0ad0e6bc0979772c07bc497c05b6139c049af93c047c27ec041c7fec03c5ecdc029304abffec577bffe1095bfee87bcbfb78c9abfa191c4bf9f4a40bf9a88d3bf975f7ebf96f89dbf602095bf4c849dbf3fd4d6bf3a9d18bf16cc31bf127549bf071140bef15d26bed35d5dbebb03bdbe8e421abe455becbe08d541bdc48788bdbe8c31bda6d551bd9f2fcabd816734bd7b3ee4bd67066dbd5c6637bd56e148bd482c64bd3c256ebd0920ddbce80808bcd86f7e
  | 7, 31 => 0xc89102e4c8844109c861f688c83e3575c81d73e1c813aa97c80e3263c80901c9c7f61b65c7f433a2c7e261f9c7dde41ec7d6f5bac7d6cdfec7d422b1c7adb006c7a849aac719b769c6e45b3bc6ccbd27c6c5b6d5c67ed741c639282cc61e73d1c5fce653c5f8d7a5c5ce7ccec5c6048cc5a1e9dcc57678aac56630fac55a2346c5464492c537b917c5321e52c53154c8c5248bebc522a6e1c50741ccc506b13dc4e64adfc490a242c47e3942c47709d4c463f80ac45af3f8c4497720c427aa15c42598aac3ec82f8c3636e54c3487105c33a5035c3246cf4c31e1ff9c313fc70c2d5e48fc2ac51bfc2a9caabc2938dd3c2931cfdc270b2cbc25f340dc25696b2
  | 7, 32 => 0xce2a00c4ce229952ce21b9b5ce1efd4ace143b7dce0d0bd6cdfef3fbcde4a846cde31b98cddc2cc9cdd53e1bcdd1fc9ccdc71827cd9d804ecd8b460ccd88ff95cd88a925cd886acdcd7b9949cd7830fccd679067cd3d5fe9cd2dcdf1cd1e72efcd0b20fecd092c9eccfa1e18cceb452accb4b489cc9c318dcc8c7c48cc88d239cc669e25cc493475cc3ce952cbedf5bbcb82671bcb40666dcb308965cb214f4fcb1b72d4cb03894ccb034330caeb4cdecad67017caaacbaaca6e87b7ca4e20e1ca3e3972ca2017aeca100e84ca024060c9efa668c9dbe0cfc9bcb42bc9b8d592c952a32ec945605bc9172d44c90df1b9c8ee1036c8ca003fc8c84686c8a5f2a2
  | 7, 33 => 0xd45d71fcd43ee6d4d40d082cd4035e0ad3e51f19d3c8e790d3aca813d39c51fed3984e2ad30e7a80d2f72a3ed2d12ce0d2c617f7d2bf91f9d2b1965ad2807de2d271b2e9d25c038fd25b286bd240b5b8d2218c4dd1d9204fd1d4c5dad1c1258dd1b12bfdd1adceddd1a91410d1a46025d16d7dc2d168923cd15ac8aad144a0a0d140a754d130158dd1154594d10f5981d0f9b3c2d0e8f49cd0e5cc5ed0d19668d0c77b1ed0af28cfd0aad1dcd0a2f2ecd0563805d045cd86d02833bad0100f4bd008803ed0070b00cff07d63cfd519a2cfcce651cfb91ec9cfb41cb4cfa4cb5dcf8088dccf407144cf27579bcf1008b0cf007eb0ceec91bdce860bb7ce85770a
  | 7, 34 => 0xda208f12da17b84ada1725a7d9ec8cf9d9e84218d9c529f5d9c18a4bd9b7986dd9adeb45d9a24d22d98f84e0d98405e5d969bdaed9541a87d92f797bd8c55910d8c49050d8c02ba6d8b3a6c1d899d53fd8444f58d83d9c09d83a5d53d825779ad8233b4ed818a4a0d8124109d7b762f6d7a57b10d79fc674d786c149d76134f7d750733bd74fbb92d74b9fccd73a597fd72631afd723b091d71006a7d6ecf6dfd6cee20ad670a0d3d66a4724d65bff9ad654ba97d64c5e49d63f6913d633f60ad624b7ebd621e117d6132763d6076318d600bbaed5fe0f03d5c22955d5b7f70fd5858dc8d582a74bd4f474f5d4ac1b9bd4a41cafd4a27a0dd4820b5bd466244c
  | 7, 35 => 0xdfbfa474df7e4a35df739917df56673fdf358e02df30909bdf281c36deea97d0dedfcd84deb32517dea7fa4ede635fcdde562c78de50faa1de495e59de4894d4de1a2cf5de096a95ddf1c139dda7b50cdd8c6fafdd6ea5dadd5f9754dd4169eedd23eededd1f7e3fdd1950dedd191330dcda2a33dcda0277dcd3cf97dcc11cffdca64ce1dc9f5b07dc97c0ccdc8ee90edc198727dc185a64dc02a276dbfccd39dbef145fdbc2816ddbbe72bfdbb49797dbb46fdbdba99926db8b9fa6db8828b0db80ec10db6cb036db57c61adb5565aedb2656a1db234179dae8fa02dad63e3adaa84752daa51e55da79ad23da78f9f4da551fa4da4d867dda49790bda222d67
  | 7, 36 => 0xe5ba54d6e5abbc3ae592816be58bbf71e5840e29e56d3d5be5661d35e53031e4e52a800ee4fa7372e4d7559fe4cb9d88e4ae3a4ae48c223be485ba91e4524261e43165f4e403b329e4002b32e3f14ce3e3f062c0e3e115d3e3d9d697e3bbf1cfe3aa4360e3a8b6b2e3a2571ce354e3a5e329c42fe31ab5a9e316bd54e2fbba84e2e25028e2c2be6be2a5312be243d4c0e2269ec9e2134819e2087bfbe1ee79a3e1e899f6e1d46842e1b677b2e18e4544e18005fce17f25fde144e1cae13cfe9de13c0a65e123dac1e0f8803fe0d92635e0cf0ae9e0a04c60e05786c3e02fe6a6e02ea024e0277a65e01c9ac7e0103df9dfdf8bdfdfdd4bbcdfc332e7dfc005fc
  | 7, 37 => 0xebcdba36ebc656c8eba62559eb8a2c20eb795483eb7388ebeb477ce2eb0a9791eaf18009eace742aeab89a10eaa3ed8bea993233ea86bbddea80d8dfea72a264ea4dbb54ea2c7e8aea2a57a9e9d6bf0ce9d2a346e995ccebe97b99cce97720d0e96612c8e9615dc4e95de944e92cd22be8bdf12de8b96856e8773174e8439837e83f0724e83af8b5e8314373e7ff7344e7f9ecdfe7e1bd1ee7d186bee7ce666ee7cad107e7bf7392e7889a4fe77f22e3e776c717e74256dbe716cb7ce6e9c486e6cc7cd7e69c1567e670b23be668c321e65dfd23e63a5bb8e6249c66e619fd63e603d098e602ac70e5fce83be5f06855e5eb0704e5e8cc9de5e5d6b4e5d3c32d
  | 7, 38 => 0xf2366f09f234ecb7f1ee5b8bf1e57f38f1a0a60ff19ff405f180fe26f1710cb0f0f635b8f0f5b7c2f0e6f45bf0c94cbff0c5b5e6f0b3b958f0af8180f08ed41ff0804fb8f0759afdf05a6807f05630cdf00a7f76f008d9a9eff5c473efd50b66efb6ebeeef8f0254ef3ef130ef2bee39ef23c38bef189e53ef03871eeefdf988eeefc172eeddb2bbeecda8f8eec41471eeaa9cb3ee9f484bee95e064ee936416ee893859ee5ea42fee5c41c7ee587d50ee0f2c2aee0badebedf84031edb5ee6dedb4ffc6edb1d2a7ed8889f2ed784389ed0991efecd489f7ecb0f16cecad6d1ceca30d89ec63bf3bec4ed445ec296628ec1a55b1ec0b206bec007132ebf02b58
  | 7, 39 => 0xf7f624edf7f4781ff7f01294f7d05fdbf7aedcd5f7ae3510f7a09d8df76c416df76bee8ef766e720f76190cff7481018f6be1b59f6ba9977f6a56695f685e5c2f6819ca5f665e77af65f197bf64e45d9f610d0d1f5ef30d3f5e03c05f5c84f53f59feb74f59c2682f55cc17ef55246cef52def05f523895df51d45bdf51b9b1bf4fcfb72f4f61812f4dc82a0f4d3bca8f4cad83af4c4b163f4b52652f4a87c20f494a606f48dc47df481db33f47c8197f4737d4cf4694b06f427b907f425906ef4216b0bf41548bef40e2feef3f55c56f3e928d1f3d87f7ff3c3f0e4f3ba0ee0f3667e36f335e1abf30616abf2967310f2713c5bf264f621f26323a3f2536c16
  | 7, 40 => 0xfdc22a3efd9c6aa0fd903369fd75bc15fd3b8b21fd1e2335fd0886c5fc86c718fc7bcbd9fc79fb90fc792c06fc6a6169fc5978d2fc37d61efc2fd53dfc2ab10dfc23983dfc16a82bfc09642efbeca637fbec77adfbb3eaeffb9fd784fb9a5ceefb7b65c8fb4c067bfb44f4a7fb34167ffb3400ebfb1d43cffb1c6b0bfb0e9d19fb0291e7faed274afaebec65facdb0a8fac0a2e2faa06856fa77f12afa73d564f9ff19d6f9dc8960f9d88315f9c94e43f992519bf968ac25f9573119f93ef3d4f90b2011f906bdb1f905cab7f8d54773f8d3c12bf8cd7327f8bf6ecff8b68fc1f8ac6ee8f8aa079bf87c35dcf8604d8ef85763bff853768ff8444d2df83a85ff
  | 7, 41 => 0xffed5e5cffe836c7ffdf9f6affd52eb8ffcfb59fffbd4488ffa8cb86ff8e117aff797c13ff6babe3ff68985bff56714eff0e5f39ff083842feff169ffefc7330fef68ba2fed01455fec191f0feb05e48fe8e9fb3fe6a0aaffe611dbdfe0093cffdfbf72cfde4a316
  | 8, 0 => 0xb66c6c60b0609310adca4e30abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a7084620a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109d68ccf09c00ece09b19a350958a75709362f25090539cd08f35af207db97c807c4f17b078c2302072f7f9a06f8520306eb5efe06cf1f81069910f8068a02260630f1ee0611f02b05dedabf0542e9eb05133d1404f0cf2c04c06354048b09aa0455b2390449746d03b7b653039fa6b50335e21d030b9f2e02c61e3b02b2e7c002b1b26b029f3d03022591170207384501dbcf08019e5401012c952501203cb5011ae94c00ddf2a300cfb35b009aa86a0028e6e600274461002734cd
  | 8, 1 => 0x168f19c1165c071915ecdf7b15c9f8f41526407d14e4c6381472a59a14675938143b447a13fb9da313f2b34813f1825713e03d4013d5d67113b9b29913a0aeff1398ef50137f559c13741cbf13525e1413172ba712dcf80212d340b412afea6012859ef0127e084312125046120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f710bf01891082a12f100673930fd78a7a0fc3b1df0f4b63b70f3ad1d20f3808bd0f0eb80d0ebf39420ea43b7c0e0815b50dcb36fc0dadfa5a0d82bce40d3268a60d1f0d050ce9471e0cd5cba30cd062b30ca67d530c96cc030c8c6ab90c773f860c5d09e50c51f0e90bfe0a830b8bc350
  | 8, 2 => 0x252c39f925050bbd247c3e7f24582c842406283b23d4433c23c8f7f1237cdf7523511c7e22cbe4a522a83ace227957f7224ab559217a73ff211ed87820e76f1520d53b2f20d44a15209f67772073dbac20413c611f714bb31f6c42e51f598dcd1f233dd11f1de2f31e6c691a1df557b81dedaf2f1d6cc1251d29cf891d12c60c1cf51ab41cca14431cb620801c4f9d401c4397801c429a3b1bfa5e071b7a5e6c1b5837d81b2c93f61b23c1681afe2ed51ac0a6871ab270b81a8a871e1a69146e1a64ce491a19358c1a0a904719d9378519cec22119adf713198c7073194af0fa191da05119056fde18f6971718d249fc1884162217d0b1b817beeb92179e9253
  | 8, 3 => 0x2ee480802ed6cecf2ecb0af82eaf12402e8161812e5ad0f42e4d59812e1d54c32de250752dc2dfc42d9c2f0a2d964cd22d85324f2d616a342c76797b2c6d94d32c6412602c54b4db2c1b908a2c07c3d52b7606152b6edaf12b61d0852b57d14a2b1fd4852af013f42adb030f2a92cbe42a709c152a4383fa2a2e847a2a23fcd82a134ad92a03bd0c29cf964b29c1469029bd37e2299e18fb2993b03c294880552946da27292cd5a028f77bf628e43b1e28e371b928d33cda28c93b4a28501ec7283e128927b71d74279ef9052795f4ba278bc2742770017727335ae826e82b0126404a90263c19f42629e4ba2617efd52603f20d25c7729b25b8ea7e254a64ef
  | 8, 4 => 0x3b6203c23b26574a3ac240543ab903833a93fdb63a909cad3a5d6d8d39b9f00639b5888339a40a0839a231d33958a0f3394fb8b4392c4c5d391d2efe38e1339038b59803386f3fd637db8c59379bce5137839df337599ab23758d8c136c21e2336b8da2f36703f893670394336650291362d840b360eea82360b263135d77e8e35d682b235a63ddb357b3705351f28e73517af4534fd8f9434f2412834ee810e3415ef49340a2dc333fa8a6f3380ffa7330fd5ca32f7a62632ebe777326090e2322fe9df321af59831e4c1ee31e4095e31caa44b31b1172131a90883316461b0315b8c3831579351311e6e9a30f8a76830ef0df930be63352efb36e42efa4227
  | 8, 5 => 0x462e36a1460f732745c4a49d4553225e455186bb454ab35b451c491b44fac76444cc331244a1f912449bf73f4464ac9d43ce3f714328eb01431145a443007ac442a96605429afbc44299814b428f55044273a13c426ce242422334834210a9cf41f729fd41dca50e41bedf3841a5e610416b83fa4157e95441579f7d4129e34b4123d2d441082a1640fbaa5140cb005240bb7374404f1c0b404bf1994005044c3ff68f7c3fb6052e3f96d4a93f6bf1183f3c68383f22939f3ea9d6383e95daab3e8e344a3e70b6583e26646d3dd5d1c13dc259163d79f0be3d5b38783d421e443ceb48163c82caf53c7335f03c5a87423c1a0eb13bef7fd43b7a38d33b6409d3
  | 8, 6 => 0x548865cf547a381d53af9a6d53ad0ab153a138d5536d36bc52f4ce4052d9dbb352c743405288adbf528778155259d3f6520cb61851e8ca4851b693ab5169f3c25146eedb50f2b44d4fd860234fb656414f8361d94f47666b4f3dc68f4f23b3f54ef8d9b44ea4dd984ddd2f934d8b8bdc4d654bd94d625a1e4d1f0d0a4d0926484c976bcf4c197ce34beff0934bb054c54ba432784b9d19a84b8bd0864b7de2204afeb5044a46c8134a3e12424a225d604982a83a497468f248c49ed04884a17c4881287348729a87485d335648262bfc4824f9f147b4076a47aa8650479eb2bf475dbbe84747e7a84729fcca4719203d46a7880d467d24f3466ebc01465f8381
  | 8, 7 => 0x61437d3a6123ef47611f4c9560de9ed75ffebdc45fe8db155faa0f485f42f66a5f0070025ee1b02f5ed814615ec4e5225ec0a0d45e7a70745e7a48b85e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d7a22bc5d2960755d2251fb5d220a4f5d16d8ca5cf92bd15cd9d4965ccd19515c99a7b05c83f2055c4f4d0e5c4564965c2d31435c19f3645c09abb45c0969285be9bf4c5b642e405b104e755b0a368f5b03cc9f5ad971495abc8ed05ab1743c5a9e160e5a659f515a3189ca59e10fc758d9d41758afec955843cc14583fe4dd57b36da45709eed656f6dacc56e8bb2356cab36256bc14ea561f193b55802c59555817c955432b3054faa4b65497707f
  | 8, 8 => 0x6c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916bc50eb06ba28d866b6945db6af34b896ad2bbe86aad1ab56aa615616a9e979869a020e96992b6f76990f250698745fb696c7d4d6905f1de68cac957686b79bd6820446d6810f87c67fe436467fd978d67c38335679d2e7c6718f764670c27f966a00faf668492776633c4bb661c891c65b7cff065a9e55465a3f96a659bd6d4658d4dec6589e6d0657e3cb16548fcf3653f837665386bc565141a55650d0185648b31c7642c250c641f1403640b0b2163edca6b63e0daa363ce40ab638ebfe46379968f632cf89862e4a82462df2e226256236e623d59bb61cbcfb861c4ca0961aab76f619d587e615fcb71
  | 8, 9 => 0x7656ba3b7646b1b37610422375f5044775d9148e75ae762f75a33844757c98e9757993917546e97a7506df3b744b2fc67433b9e77432ac4a74202eff73f2d57473effae773e2a59b73d8428573d6544573c806ee739aba4d737eae2a7349f80672f0848b72de8bd97265fc277261ed79724be98d723112c2722f1a6071d9b716716e180b712eded37124643070c409cc709f29e0709007b3701382ee6ffb47d66ff842d26fe72bac6fe334a96f96aa0c6f18262b6efb5b9c6ecbe70b6e9f6f316e99fac66def1a866def14606ddf9bf86ddf391b6dc9ac696db13d6a6d9071996d7021b16d58edfc6ce1db266ccba2d86caaddd26c9dac1a6c7230226c6fb538
  | 8, 10 => 0x80761e00805cdfa18059a252802bb5fe800163fe7fd0a08c7faddb687f4e6f717f3218677f1aac2e7f07cb617eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e22d36f7e1a41d17dc3de7e7dbe67387d8efbe07cd1c3137caee35a7cacc4a47c6652a27c64df8a7c5cd0ed7c5b23ec7c5139427c35fc257bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a915ed17a7d51517a73dcc57a72d5957a4dbe1a7a4c316c7a4a86af7a32246e7a0189a879eed83c79eac4a4796de2c778bbf1df789c2ad678684b4e781bbe887761408c775fe21d7703944876f5200b76ce827376808453
  | 8, 11 => 0x8e53f6198e51afca8d8d8c8c8d7d2b808d7050208d6196138d1ef3018d0962348cf9d90f8cf5db518ca08ee28c11d1b58bfe1f158bf9ac1f8bf8ef468bd5dd3d8b44b64e8b313f378af104c38aebb8cd8addefd28abc432d8ab1aaa88a80765f8a59084f8a31c07589bf6639891d8b73890870db88d988be88d6de54887fc317887d9a7e8836d17687d44ae6878f7c00873abcfc873a7812869920c38679d8ee863e8dca85e9baae85d3cf8785618e7785096e7584a4eb09848e733984833e2e84554d6183a2a3aa8379858d8335bccb8319792382d244e082bdd06b82912c538269d1828245fc6c81a96b4a81825f16815d8ac980f8674380bf2f29808328c3
  | 8, 12 => 0x9ac5a49b9a74c3bf9a6fb1559a24df759a1f04419a1ae87b99f3538199e605dd99a889eb9980045f99563c299953801d98a02c33988a940b9856c76d9838f144980b9786975a855b973ed5bb971b78fa971b0b0c971576b396bfd52d9676bde9960e6f8095f6170295beaa369575775e9501a08594a40e8994964da3943c37c094354ce0942285489403e07a93ef512a93bc1949936e5d7d92e0a5cc92c712f792b76c1d925f47ca924c0e4492271bc392251e769223913491d4f78c9193bfe8916cbbed913ca0a89117501e90e558af90bdf75290bb5efa906cc8fd9052b663904481bd9016997d8ff294fe8fd5b8278f7e85b78f532f108f50254b8f07ff29
  | 8, 13 => 0xa7b45779a787170ba7451c10a7325707a729c84aa6cad64ca6c36e48a69ea38aa641cd3da6132c8fa5b90342a5979a20a570bcdca54897d8a53e5d47a51d260fa5131d6fa4c972f6a4b1058ea477a994a45d8df3a4219285a3bc95ada381d7eaa37e26e0a2dc573ea2bcd0bba2856c09a250b03aa23a47c4a22ad984a1f93924a1227608a11191f4a0d911b6a0cdf1f5a0580e3aa02f27bea01ea3699fdffdca9f796eda9f7083209f665d639eb37de09e7fde839e6b37349e57715f9e3da5289e2ebeaa9ddc40279d9b0b2d9d99e6009d7dd3be9d74f3089d5b548d9d4e86f59d4346a79d31aa1e9d1ccf2c9d128b879cc887c49c702a6a9b2729919af4a614
  | 8, 14 => 0xb21132e4b1e4d48fb1b9b89cb1aaa775b1935d20b1835a13b12b8a76b1209a82b0ba412eb02a5e0aafe6373aafb0dd90afb0ccd5af1e1cf4af18598aaedf1bd4ae42d19aae320383ae13f666adeac070ade478c5ade1302badb40031ad59fbe6ad3efc7bad0ecbffacd12ef0ac905a35ac857047ac72f642ac6a2aeaac36fad4ac0707d9ac040c56ac03c689abd1ae2faba938e9aba72f48ab8d39dcab8343f3ab80dad7ab658904ab623f55ab5143c1aaf8f363aaab0016aa913bfaaa8f5ebaaa83b7faaa0ea173a9fe99aea9dcb0daa9873909a9167427a8f285a3a87d0737a86d7689a854886da850758ba8249728a81cf1a1a7d86a90a7d6ccb2a7b6a8d1
  | 8, 15 => 0xbf043721be9151c1be46a967be3cff8dbe33af47be28080dbe137c31bdadf2e6bda79e73bd919daabd343ab3bd29a123bceb6dddbcd86f7ebca839f7bca76cc7bc61b383bc493651bc358b80bbec2fc5bbe65413bba1d803bb73ec4ebb314856bb004d94baf6b536bac7e909ba84f501ba7e2584ba6412eaba5dd02cba193071b94a71c2b917cd8fb91526ddb8acea46b8a6039ab893fc46b873dd03b7f3667ab77b7096b777c4cfb7304f88b6e81122b6c6f64cb6b87180b6ad522db64c94f2b5f3d32ab5c96880b54ee1f2b5416367b521d7e2b3a73663b398956eb38bd90ab36f1e86b359fd8cb34f9867b3491b5db3294770b2eae545b2840b19b270e6df
  | 8, 16 => 0xcaada87dcaa8a944ca5fb61aca4e20e1ca247a61ca024060c9eba3e0c9d64155c95ae30ec93813c2c8ca003fc89dcc01c88e04d1c8056c20c7d6cdfec7ca2bc0c7a1eb60c78ef939c74fc98cc749d4ecc705df31c6d9260ec6baaf4ac665ab70c65c11b6c5d12534c5bd75a7c5abd254c57678aac56e85b2c541960cc4fea445c4c3a943c439c78cc401c7bcc3fbbc62c3c94e1ec397ce49c37a77fbc35c2706c31a71ffc30c1d85c2f82f95c29e68eec2938dd3c2797b39c25b793ec24a4dcbc22f99e2c2054b3fc1c961a3c1c7c6d9c1a17268c1905420c188a4c0c1162fb5c0ded9e4c0b1d38bc05ae385c01f313fc007f3c7bffa6377bf604b5fbf45b7d7
  | 8, 17 => 0xd702bf77d6d9413cd6cc961cd64c5e49d621e117d6069045d5e16ecbd5a17579d5785759d56e1b5dd54dbb4ed54d50f2d513ef94d4f48d21d4950c5cd46d5c29d4029aa7d3360f72d3261dd9d303e22ad2ffd68cd2ef6187d2ef3c3dd2e7ae7fd292fa8ed271b2e9d220727dd1bae1c4d18f0176d170931fd134612bd0cad57cd0a58c92d0a04b2ccfe6e6c3cfe6bf07cfd519a2cfa4cb5dcf7e006acf2bfc21cf1e1ca8cee4c0d7cecdbb2dce88a557cdfdc547cd8669b3cd75390ecd3d5fe9cd2c68a3cd221a8cccf611f9ccaea0ebcc48fdc4cbeb459bcbc2a3a1cb9ed109cb644391cb56f0a8cb56e80ccb4cccc0cb0bf4d2caff024acaea6e3dcacc134f
  | 8, 18 => 0xe1b418c1e1693461e145aa89e144e1cae11b01c6e052c65fe02ff8c6dffc3c88dff6d8e6dfdf8bdfdfdc66f4dfdbee33df995cf2df80c0bcdf7e4a35df752a01df6958f2df632782df3590d5df333469df3041e7df281c36deea97d0ded08536dec9a6b6deb32517de635fcdde2301cdde1a2cf5ddcd7784dd836026dd2676c2dcdb46dbdcda0277dcae7700dc400327dbfc84aadb9cc1d4db6181a4db34880bdb22e5a3db1f1e4fdb194a79db1011a3daaf06cdda79ad23da67937eda3e4308da3bba91d9d7a6ccd980a4dad96314cbd92f797bd909a4cbd8bf007fd8a058a1d866e599d8233b4ed76b586dd7575791d744e4e4d72c1efbd7202886d70629eb
  | 8, 19 => 0xef602a22ef56e089ef463ff4eeddb2bbee9ef714ee936416ee5c5056ee43f5cfedd61869edc89cd9ed4cb68ced235708ec4d3744ec49cb77ec02065ceb9a0147eb6e52dfeb693e5be9ece1f0e9c11186e9b0e5b2e9ac4e8ae98d012ee98519f3e955a311e945017fe93f53c7e90c618ae905cf20e879b903e857eb01e815afe5e7f270b6e7b46f4be7ab06f8e7a23e5ee79942e3e7919837e7489cb8e7484ecae6c9add1e6b6c017e646e807e642a797e60659a2e5b9d19ce5b3348ae59728e6e56d3d5be548998ee5439b84e4fa4eb6e4f1973be4ee52bee4c3df4fe48b24f7e3e7eb29e3db6be9e39c45fae2b31bb3e2699555e25122e0e2409462e1daa23b
  | 8, 20 => 0xfb7f6cb6fb692170fb443382faea3f8cfa551912fa46cffdfa3b72c5fa15893bf9f4cbb4f9305a69f886cad6f83aaf27f8213c27f7e6f7f4f7e43a7df7705476f6e3b16bf6ba45b7f6b1a46cf685e5c2f65cc7a3f65a6128f649ea54f5fca222f5d284e5f589f083f50052a3f4eb2b32f4ea3e47f4e5aef1f4a87c20f45aea18f43ab31cf425906ef42190f3f412b20ef3f7ad9df3e99500f3af6996f2d80fa1f2d2750bf2b86089f2806609f2721ab8f2301733f1c13b9ff1b3c92ff16dda4df1585dc2f1551f9cf0fd7c3cf0cb414af0ca0198f0c94cbff0c1a738f09d6ea6f09436cef0787967f02010b5f00a7f76efced22eefa70086ef8f5aa1ef83ac5c
  | 8, 21 => 0xffdc5800ff6babe3ff42f187ff26a433ff1600c5fea82cddfe2600bafe1aa226fe120a71fe02d276fdcbb131fdae81a5fd7c02acfcfd74c7fc959272fc566e63fc481500fc1715cdfbec77adfbd7cab9fbb7c077fba678c4fb8c9ad2
  | 9, 0 => 0xfbec77adfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fe2409462dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378515d593211467593813753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000f0f000000000000000000000aaaaaaaaaaaaaaaa0000000000000000eac0eac0eac0eac0c0c0c0c0c0c0c0c0ffff0000ffff00000000000000000000ffffffff00000000ffffffff00000000f000f000f000f000f000f000f000f000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffaa00ffff00000000000000000000
  | 0, 1 => 0xffffffff00000000ffffffffffffaa0000000000ffffaa0000000000ffffffffffffffff0000000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f00000ccccccccccccccccccccccccccccccccffffaa00ffffaa000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xf0f0f0f000000000f0f0f0f000000000ffffaaaaf0f0a0a00000000000000000ff00ff00ff000000ff00ff00ff000000ffff0000f0f00000ffff0000f0f00000ffffaaaaffffaaaa0000000000000000ffffff0000000000ffffff0000000000ffffaaaaffff00000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 3 => 0xff00ff00ff00ff00ff00ff00ff00ff33333333333333333333333333333333f0c0e0c0f0c0e0c0c0c0c0c0c0c0c0c0ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000ff00ff00f000f000ff00ff00f000f000aaaaaaaaa0a0a0a00000000000000000ffff0000ffff0000ffff0000ffff0000
  | 0, 4 => 0xffffaaaafafaaaaa0000000000000000eaeaeaeac0c0c0c0c0c0c0c0c0c0c0c0fafafafaf0f0f0f0f0f0f0f0f0f0f0f0eeeeeeeeccccccccccccccccccccccccffffaa00ffff0000ffffaa00ffff0000fffffafa00000000f0f0f0f000000000f0f0a0a0f0f0a0a00000000000000000aa00aa00aa00aa000000000000000000
  | 0, 5 => 0xfffffffff0f0f0f00000000000000000ffffffff00000000f0f0f0f000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0000055ff0000ffffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0a0a0f0f0f0f000000000ffffaaaa000000000000000000000000f0c0c0c0f0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 6 => 0xcccccccccccc0000cccccccccccc0000ff00ff00ff00ff00f000f000f000f000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ffff000000000000ffff000000000000ffffffffffff00000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 7 => 0xcccccccccccccccccccccccc00000000f0f0f0f0f0f0f0f0f0f0f0f000000000cc33cc33cc33cc33cc33cc33cc33cc33ffffeeee00000000ffffeeee00000000ccccc8c8ccccc8c8c0c0c0c0c0c0c0c0ffffaa00ffffaa00ffffaa00ffffaa00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffffaaaa00000000ffffaaaa00000000
  | 0, 8 => 0xaaaaaaaa888888880000000000000000c0c0c0c0c0c0c0c0c0c0c0c0000000005555555555555555ffffffffffffffff55555555555555555555555555555555ffffffaa00000000ff00ff0000000000fafaaaaafafaaaaaf0f00000f0f00000cccccc88cccccc88cccccc88cccccc88aaaaaaaa000000000000000000000000
  | 0, 9 => 0xffffffff00000000ff00ff0000000000f0f0f0f0f0f0f0f00000000000000000eaeaeaeaeaeaeaeac0c0c0c0c0c0c0c00000555500005555fffffffffffffffff0f0f000f0f0f000f0f0f000f0f0f000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffaaaaffffaaaaffff0000ffff0000f0f0e0e0f0f0e0e0c0c0c0c0c0c0c0c0
  | 0, 10 => 0xffffeaeaffffeaea0000000000000000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aa00aa00aa00aa00aa00aa00aa00aa00eaeaeaeaeaeaeaea0000000000000000f0f0f0f0f0f0f0f0c0c0c0c00000000000000000ffffffffffffffffffffffffffff0000aaaa0000ffff0000aaaa0000
  | 0, 11 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaa0000aaaa0000aaaa0000aaaa0000ffffffff00000000cccccccc00000000ffffaa88ffffaa880000000000000000fa00fa00f000f000fa00fa00f000f000ff00aa00ff00aa00ff00aa00ff00aa00f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a00ff00ff00ff00ff00ff00ff00ff00ff0
  | 0, 12 => 0xfff0fff0fff0fff0fff0fff0fff0fff0ffccff00ffccff00ff00ff00ff00ff00ccccccccc0c0c0c0ccccccccc0c0c0c0cc00cc00cc00cc00cc00cc00cc00cc00ffccffccffccffcc0000000000000000fff0fff0fff0fff00000000000000000ff00ff0000ff00ffff00ff0000ff00ff3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f
  | 0, 13 => 0xffff0000ffffffffffffffffffffcccccccccccc8888cccccccc00000000c0c0c0c0f0c0f0c0c0c0c0c0f0c0f0c0ffffffff00000000c0c0c0c0000000000000ffff0000ffff0000ffff0000ffff00ff00ff0fff0fff00ff00ff0fff0ffffafaaaaaf0f00000fafaaaaaf0f00000aaffaaffaaffaaff0000000000000000
  | 0, 14 => 0xcccccc00cccccc00cccccc00cccccc00fffffafafffffafaf0f0f0f0f0f0f0f0ff00ff00ff00ff000000000000000000ffffffaa00000000ffffffaa000000000fff0fff0fff0fff0fff0fff0fff0fff00000000ffffffff0f0f0f0ffffffffffffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f00000f0f000000000000000000000
  | 0, 15 => 0xaaaaaaaaaaaaaaaa8080808080808080ffffeeeeccccccccccccccccccccccccff00ff00ff00ff00c000c000c000c000fffffffff0f00000fffffffff0f00000ff00ff00ff00ff00cc00cc00cc00cc00cccccccccccccccc0000000000000000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5aaaaaaaa00000000aaaaaaaa00000000
  | 1, 0 => 0xffffff00ffff00000000000000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffaaaaffffaaaaffffaaaaffffaaaafffffafaf0f0f0f0f0f0f0f0f0f0f0f0ff00ff00fc00fc00ff00ff00fc00fc00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcaa55aa55aa55aa55aa55aa55aa55aa55cccccc88cccccc88cc00cc00cc00cc00
  | 1, 1 => 0xaa88aa88aa88aa88aa88aa88aa88aa88ffff0000ffff00000000ffff0000fffffc00fc00fc00fc00fc00fc00fc00fc000000000000000000fffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0fff0aaa0fff0aaa0fff0aaa0fff0aaa0f0f0f0f0f0f0f0f0f000f000f000f000ff00ff00ff00aa00ff00ff00ff00aa00
  | 1, 2 => 0xfffff0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaa00000000aaaa000000000000ff000000ff000000ff000000ff000000ffffff00ffffff000000000000000000ffffff00ffff0000ffffff00ffff0000ffff0000ffff0000aaaa0000aaaa00000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffff0000ffff0000f0f00000f0f00000
  | 1, 3 => 0xffccffccffccffccffccffccffccffccaaaaaaaaaaaaaaaa00aa00aa00aa00aaf0f0f000f0f0f000f000f000f000f000ff00ee00ff00ee00cc00cc00cc00cc00ffffeaea00000000ffffeaea00000000aaaaaaaaaaaaaaaaaaaa000000000000ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0ff00ff00ff00aa00ff00ff0000000000
  | 1, 4 => 0xffffffaaffffffaaff00ff00ff00ff00ff00aa00ff00aa000000000000000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffffff0000000000ff00ff0000000000ffffaaaaaaaaaaaaffff000000000000ffff0000ffff0000ffffffffffffffffcccccccccccccccccc00cc00cc00cc00ffffaaaaffff0000ffffaaaaffff0000
  | 1, 5 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf55ff55ff55ff55ff55ff55ff55ff55ff00ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffaaaaffffffff0000000000000000ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000
  | 1, 6 => 0xffffffffffffffff00000000eeeeaaaaeeeeaaaa0000000000000000f00ff00ff00ff00ff00ff00ff00ff00fffffff00ffffff00ffffff00ffffff00ccccc0c0ccccc0c0ccccc0c0ccccc0c0aaaaaa00aaaaaa00aaaa0000aaaa0000ccccccccccccccccc0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0
  | 1, 7 => 0xeac0eac0eac0eac0eac0eac0eac0eac0aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaa55555555aaaaaaaa55555555000055ff000055ffffffffffffffffffffccaa88ffccaa88ffccaa88ffccaa88f0f0f0f0f0f0f0f0f000f00000000000ff00aa00ff00aa00ff000000ff000000ffff0000f0f00000f0f00000f0f00000
  | 1, 8 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ff00aa00ff000000ff00aa00ff00000055555555555555555555ffff5555ffffff00fa00ff00fa00f000f000f000f00030303030303030303030303030303030fffff0f000000000fffff0f000000000ffff0000ffff0000ff000000ff000000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0
  | 1, 9 => 0xaa80aa80aa80aa80aa80aa80aa80aa80cccccccccccc0000cccccccc00000000000000000f0f0f0fffffffffffffffffffffaaa0ffffaaa00000000000000000ff00ff00ff000000ff00ff0000000000aaaaaaaa00000000a0a0a0a000000000cccccccccccc8888cccccccccccc8888fa00fa00fa00fa00fa00fa00fa00fa00
  | 1, 10 => 0xffff0000ffff0000cccc0000cccc00000000ffff0000ffff0000000000000000f000ff00f000ff00f000ff00f000ff000000ffffffff00000000ffffffff0000ffff0000fcfc0000ffff0000fcfc0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a055555555ffffffffffffffffffffffffffffffffcccccccc0000000000000000
  | 1, 11 => 0xffffeeee00000000cccccccc00000000fffffffff0f000000000000000000000c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0cccc3333cccc3333cccc3333cccc3333000055ff0000ffff000055ff0000ffffffffaaaaffffaaaaaaaa0000aaaa0000aa00aa00000000000000000000000000aaa0aaa0aaa0aaa00000000000000000
  | 1, 12 => 0xffffaaaaff00aa00ffffaaaaff00aa00f0f0f0f0f0f00000f0f0f0f000000000ffffffffff00ff000000000000000000cccccc00cccccc00cc00cc00cc00cc00aa00aa00aa00aa00aa000000aa000000ffffffffffffaaaaffffffff00000000ff00ea00ff00ea00ff00ea00ff00ea00f0f0f0a0f0f0f0a0f000f000f000f000
  | 1, 13 => 0xcccc0000cccc0000cccc0000cccc00000000aaaa0000aaaa0000000000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0aaaaaaaaaa00aa000000000000000000aa00aa0000000000aa00aa0000000000
  | 1, 14 => 0xaaaaaaaaaaaa0000aaaa0000aaaa0000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffaaaa00000000ffff000000000000ffaaaaaaffaaaaaaff000000ff000000aaaaaaaaffffffff0000000000000000ffffaaaaffffaa000000000000000000ffffaaffffffaaff0000000000000000ffffccccffffccccffffccccffffcccc
  | 1, 15 => 0xfffffafa00000000fffffafa00000000ff00fa00ff00fa00ff00fa00ff00fa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaffaaffaaffaaff00ff00ff00ff00ffaaaaaaaaffffffff00000000ffffffff0f0f0f0f0f0f0f0fffffffffffffffffffffffffffff0000ffffffffffff0000ffccccccffcccccccccccccccccccccc
  | 2, 0 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaaaaaaaaaaaaaaaa000000aa00000000005555000055550000ffff0000ffffffffaa00ffff0000aa00aa0000000000ff00ff00f000f000f000f000f000f000aa88aa88aa88aa880000000000000000ffffeeeeffffeeeecccccccccccccccccccc8888cccc88880000000000000000
  | 2, 1 => 0xffaa0000ffaa0000ffaa0000ffaa0000ffffaaaaffff888800000000000000000f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0cccccccccccccccc3333333333333333fffffffffcfcfcfc0000000000000000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c30000ffff0000ffff5555ffff5555ffffccccc0c0ccccc0c0c0c0c0c0c0c0c0c0
  | 2, 2 => 0xf0f0f0f0f0f0f0f0f0f0f0fffffffffaaaaaaaaaaaa00000000000000000000ff00ee00ff00ee00ff00ee00ff00ee00cccc8888cccc8888cccc8888cccc8888ff00ff00ff00ff0000ff00ff00ff00ffffff5555ffff5555ffffffffffffffffffffaaaacccc8888ffffaaaacccc8888c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0
  | 2, 3 => 0xcccccccc33333333cccccccc33333333ff00ff00f0000000ff00ff00f0000000aaaaaaaaaaaaaaaa00000000aaaaaaaafffffffff000f000fffffffff000f000fa00ea00fa00ea00fa00ea00fa00ea0099999999999999999999999999999999ffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00
  | 2, 4 => 0x55550000ffffffffffffffffffffeeeeaaaaeeeeaaaacccc0000cccc0000aa00aa00a000a000aa00aa00a000a00000ffff0000ffff0000ffff0000ffff000000ffff0f0fffff0000ffff0f0fffffeeee0000eeee0000eeee0000eeee0000ff00ff00f000f000ff00ff0000000000ffaaaaaaffaaaaaa0000000000000000
  | 2, 5 => 0xaaaaaaaaaaaaaaaa8888000088880000ffffffff0000000000000000ffffffff5500550055005500ff00ff00ff00ff00aaaaaaaaaaaaaaaaa0a00000a0a000005555555500000000ffffffff00000000ea00ea00ea00ea00ea00ea00ea00ea00f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffff0000f0f00000ffff000000000000
  | 2, 6 => 0xccccc8c8ccccc8c8ccccc8c8ccccc8c8aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0ffffffff00000000f000f000000000000000aaaa0000aaaa0000aaaa0000aaaafaf0aa00faf0aa00faf0aa00faf0aa00
  | 2, 7 => 0xf0f0f0fffffffff0f0f0f0fffffffffffffff00ffffff00ff00ff00ff00ff00ff000000ff0000000000000000000000fa00fa00fa00fa00f000f000f000f000fffff0f0fffff0f0fffff0f0fffff0f0ffffaaaaffffa0a00000000000000000ffffaaaafafaaaaaffffaaaafafaaaaafafaaaaafafaaaaa0000000000000000
  | 2, 8 => 0xffffffffffff0000ffffffff00000000ffff0000000000000000000000000000aaaaaa00aaaaaa000000000000000000ffff5555ffff5555ffff5555ffff5555ffffaaaaaaaaaaaa0000000000000000ffffaa00ffffaa00ffff0000ffff00000000ffff0000ffffffff0000ffff0000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0
  | 2, 9 => 0xaaaaaaaaffffffffaaaaaaaafffffffffafa0000fafa0000fafa0000fafa0000aaaa5555aaaa5555aaaa5555aaaa5555fffffffff0f0f0f0ffffffff00000000ffffccccffffcccccccccccccccccccccccc0000cccc00000000000000000000ffcceeccffcceeccccccccccccccccccffffaaaaffff0000ffff0000ffff0000
  | 2, 10 => 0xffffeeeeffffeeeeffffeeeeffffeeeeaa00aa00aa000000aa00aa00aa000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffff00000000cc00cc0000000000ffff0000ffff0000ffff5555ffff5555fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000
  | 2, 11 => 0xaaaaaaaa88888888aaaaaaaa88888888ffffffaaffffffaa0000000000000000c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f00f0f0f0f0f0fffff0f0f0f0f0f0fffffffff0000ffff0000fffff0f0fffff0f0cfcfcfcfcccccccccfcfcfcfcccccccc55005500550055000000000000000000ffffffffffffffffff00ff00ff00ff00
  | 2, 12 => 0xaa00aa00aa00aa00ffffffffffffffffffffff00ff00ff00ffffff00ff00ff00a0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaafcfc0000fcfc0000fcfc0000fcfc0000000000000000ffffffffffffffffffffaaaaaaaaaa00aa00aaaaaaaaaa00aa00fafaaaaafafaaaaafafaaaaafafaaaaa00005555000055550000555500005555
  | 2, 13 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888ffffaaaaffffaaaaffffaaaaffff0000ffffffffffffffffffff0000ffff0000fafafafafafafafafafafafafafafafaaaaaaaaaafafafafaaaaaaaaafafafafffff5555ffff0000ffff5555ffff0000aa00aa00ffffffffaa00aa00ffffffff
  | 2, 14 => 0xaaffaaffaaffaaffaaffaaffaaffaaffffff0000ffff0000aaaa000000000000aaffaaff00000000aaffaaff00000000aaaaaaaaffaaffaaaaaaaaaaffaaffaaffff0000ffff0000888800008888000033333333333300003333333333330000ffff0000ffff0000a0a00000a0a00000f0f0f0f0f0f0f000f0f0f0f0f0f0f000
  | 2, 15 => 0xffffffaaffffffaaffffffaaffffffaa0000000000000000ffffaaaaffffaaaa5550555055505550555055505550555011115555111155551111555511115555ccccccccccccccccccccccccffffffffffffffffaaaaaaaaffffffffaaaaaaaaffffaaaa00000000aaaaaaaa000000008888aaaa8888aaaa8888aaaa8888aaaa
  | 3, 0 => 0xffffffffffffffff000000000000ffffaa00aa00aa00aa00a000a000a000a0000000aa000000aa000000aa000000aa00f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0aaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0affffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaa00ffffaa00aa00aa00aa00aa00ffff0000ffff0000c0c00000c0c00000
  | 3, 1 => 0xf000f000f000f000f000f000f000f00000000000000000aaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffff0000ffff0000ffffffffffff0000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffeeeeffffeeee0000000000000000aaaaaaaaaaaaaaaa8888888888888888
  | 3, 2 => 0xffffffffffffffffccccccccccccccccfff0fff0f0f0f0f0fff0fff0f0f0f0f0ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc0f0f0f0f0f0f0f0f0f0f0f0f00000000fafaaaaafafaaaaaaaaaaaaaaaaaaaaa55555555ffffffff55555555fffffffff0fff0fff0fff0fff0fff0fff0fff0ff
  | 3, 3 => 0xf0f0f0f0f0f0f0f3f3f3f3f3f3f3f3fffff0000ffff000000000000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000c0c0c0c0c0c0c0c0c000c000c000c000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffffff000000000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffcc00000000ffffffcc00000000
  | 3, 4 => 0xfffffffffffff0f00000000000000000fffff0f0fffff0f000000000000000000f000f000f000f000f000f000f000f00fa00aa00fa00aa00fa00aa00fa00aa0000ffffff00ffffff00ffffff00ffffff0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0fffff0f0fffff0f0fffff0f0fffffffffcccc00000000ffffcccc00000000
  | 3, 5 => 0xffff5500ffff5500ffff5500ffff5500ffff0000fafa0000ffff0000fafa0000c0c0c000c0c0c000c0c0c000c0c0c000ffffaaaaffffaaaaffaaaaaaffaaaaaa0000000000000000fffffffff0f0f0f0ffffaaaaffffaaaafafaaaaafafaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaabbbbaaaabbbbaaaabbbbaaaabbbbaaaa
  | 3, 6 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0f000f000f000f000000000000000000055555555ffffffff0000000000000000ffffaaaaffffaaaaeeeeaaaaeeeeaaaaff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000ffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0
  | 3, 7 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0c0c0c0c0c0c0c0c0ccccccccccccccccfffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0eaeaeaeac0c0c0c0eaeaeaeac0c0c0c0aaffaaff00ff00ffaaffaaff00ff00ff
  | 3, 8 => 0xffeeaaaaffeeaaaaffeeaaaaffeeaaaaeeccaa00eeccaa00eeccaa00eeccaa00aaaaaaaaaaaaaaaafafafafafafafafa05050505050505050505050505050505aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a00000000ffffffff00000000cccccccc
  | 3, 9 => 0x55555555555555550000000000000000cfcfcfcfcfcfcfcfccccccccccccccccd5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5ffff0000ffff0000ff00000000000000ffffaaaaffffaaaaffffffffffffffffaaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0
  | 3, 10 => 0xffffaaaaffffaa00ffffaaaaffffaa0055ff55ff0000000055ff55ff00000000ffff0000ffff0000fff00000fff00000ffffffffffffffffcc00cc00cc00cc00ffffffffffffffffff000000ff00000033333030333330303333303033333030aa00aa00aa00aa00aaaaaaaaaaaaaaaaffaaaaaaff000000ffaaaaaaff000000
  | 3, 11 => 0x55005500550055005500550055005500ffffaaaaffffffffffffaaaaffffffff111111111111111111111111111111115555555550505050555555555050505000ff00ff00ffffff00ff00ff00ffffff000000ff000000fffffffffffffffffffe00fe00fe00fe00fe00fe00fe00fe00aaaaaaaa00000000ffffffff00000000
  | 3, 12 => 0xff00ff00ff00ffffffffffffffffff000000000000000000ff00ff00ff00fffffffffffafafafa000000000000000033333333333333333030303030303030ccccccccffccffccccccccccffccffccffaaffaaffaaffaaffaaffaaffaaffaaff005500ff005500ff005500ff0055000f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f
  | 3, 13 => 0x55555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500ffffffffffffaaaa0000000000000000faaaaaaafaaaaaaafaaaaaaafaaaaaaaffffaa88ffffaa88ffffaa88ffffaa88fffffafafffffafafffffafafffffafaaaffaaaaaaffaaaaaaffaaaaaaffaaaa
  | 3, 14 => 0x3030303030303030303030303030303ffff0000ffff0000ffffaaaaffffaaaaffffffffffffffffcccccccc00000000aaaaaaaaaaaaaaaa0000aaaa0000aaaaffffffffffffffffaaaaaaaaaaaaaaaaff0fff0fff0fff0fff0fff0fff0fff0ffefeaaaafefeaaaafefeaaaafefeaaaaffffaaaaffff0000aaaaaaaa00000000
  | 3, 15 => 0xff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f00000f0f0f0f0f0f0000f0f0c000f0f0c000f0f0c000f0f0c00005ff05ff05ff05ff05ff05ff05ff05ff0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cffffffffaaaaaaaaffffffff00000000ffffaaaaeeeeaaaaffffaaaaeeeeaaaa00005555000055555555555555555555
  | 4, 0 => 0xffffffffffffffff0000555500005555ffff0000ffff0f0fffff0000ffff0f0feaeaeaea00000000eaeaeaea000000005500550000000000550055000000000055005500ff00ff0055005500ff00ff00ffff0000ffff000000ff000000ff0000ff0fff00ff0fff00ff0fff00ff0fff00ffffeaeaffffeaeaffffeaeaffffeaea
  | 4, 1 => 0xcccccfcfcccccfcfcccccfcfcccccfcfffffffffffffffffc0c0c0c0c0c0c0c0ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaa00000000ffffffffffffffff00ff00ff00ff00ff0fff0fff0fff0fffaaaaaaaaaaaaaaaaaaffaaffaaffaaffeeeeeeeeeeeeeeee0000000000000000
  | 4, 2 => 0xffff000000000000ffff00000000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f300000000000000005555555555555555ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000ffffffffffffffffcccc0000cccc0000aaffaaffaaffaaffffffffffffffffff55555555000000000000000000000000
  | 4, 3 => 0xfffffff000000000fffffff000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaaffff0000ffff0000fcfc0000fcfc000015151515151515151515151515151515aaaaaaaa00000000aa00aa0000000000fcfcccccfcfcccccfcfcccccfcfccccceeeeaaaacccc0000eeeeaaaacccc0000ffffffff0000ffffffffffff0000ffff
  | 4, 4 => 0xc0c0c0c0c0c00000c0c0c0c0c0c0000055555555000000005555555500000000ffffffffffffffff0000ffff0000ffffffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f00000003333000033330000333300003333ffffffffffffffff00ff00ff00ff00ffffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 4, 5 => 0xffffffff0f0f0f0fffffffff0f0f0f0ffffffffffffffffff0f00000f0f00000fff0fff0fff0fff0f0f0f0f0f0f0f0f00000ffff0000ffff3333ffff3333ffffee00aa00ee00aa00ee00aa00ee00aa00fafafafaf0f0f0f0fafafafaf0f0f0f000555555005555550055555500555555ff00ff00ff00ff00f000f00000000000
  | 4, 6 => 0xffff0000ffff0000aaaa0000aaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000aaaaaa0000000000aaaaaa0000000000ccffccffccccccccccffccffcccccccc00ff00ffffffffff00ff00ffffffffff33333300333333003333330033333300aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee
  | 4, 7 => 0xfafaeaeafafaeaeafafaeaeafafaeaea00000000000000003333333333333333ffff0000ffff0000f0f0000000000000ffff0000ffff0000cccc000000000000aaaaaaaaaaaaaaaaffffaaaaffffaaaacfcfcccccfcfcccccfcfcccccfcfccccf0000000f0000000f0000000f0000000ff00ff00ffccffccff00ff00ffccffcc
  | 4, 8 => 0xffff0000ffff0000ffffccccffffccccfffff000fffff000fffff000fffff000f0f0f000f0f00000f0f0f000f0f00000aa00aa00aa00aa00ff00ff00ff00ff00ffff0000ffff0000ffffff00ffffff00cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaff00ff00ff00ff00ee00ee00ee00ee00
  | 4, 9 => 0xffffff00ffffff00ffff0000ffff000055555555555555554444444444444444f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffaaaaffffaaaaffff8888ffff8888ffffffff00000000ffccffcc00000000f000f000f0f0f0f0f000f000f0f0f0f0ffffaaaaffffa0a0ffffaaaaffffa0a0fffffffffffffffff000f000f000f000
  | 4, 10 => 0xaaaaaaaa000000008888888800000000aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00ccccccccaaaaaaaa0000aaaaaaaaaaaa0000aaaaf0f0f0f0f0f0f0f0f0f0f000f0f0f000fafafafafafafafa0000000000000000
  | 4, 11 => 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000fffffffffffffffffffffffff0f0f0f000000000ff00aa0000000000ff00aa0000000000ffff0000ffff0000ffff0000ff000000ffaaffaaffaaffaaff00ff00ff00ff00ccccccccccccccccccffccffccffccff
  | 4, 12 => 0xfaf0faf0faf0faf0faf0faf0faf0faf000fa00fa00fa00fa00fa00fa00fa00faffffccccffffcccc0000000000000000aa00aa00aa00aa00aa00aa00000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffff00cc00ff00cc00ff00cc00ff00cc00
  | 4, 13 => 0xffffffffff000000ffffffffff0000005555555555550000555555555555000000ff00ff00ff00ff00ff00ffffffffff0f0f0fff0f0f0fff0f0f0fff0f0f0fff00000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00
  | 4, 14 => 0xf0f0f0f0f0f0f0f0c000c000c000c0000000550000005500000055000000550033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc000000ffff0000f0f00000ffff0000f0f0aaaaaa00aaaaaa00aa00aa00aa00aa000000aaaa000000000000aaaa00000000f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0
  | 4, 15 => 0xff00ff00ff00ff00ff33ff33ff33ff33f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f000f000f0f0f0f0f000f000ffffffffffffffffff00ff0000000000ff00aa00ff00aa00aa00aa00aa00aa00ffffaaaaffffaaaaffffaaaaaaaaaaaafcfcfcfcfcfcfcfccccccccccccccccc00000000f0f0f0f000000000f0f0f0f0
  | 5, 0 => 0xffff0000ffff0000ffff0000ffff0000f0000000f00000000000aaaa0000aaaaaaaaaaaaaaaaaaaaff00aa00aa00aa00ff00aa00aa00aa00ffffffffffffffff000000ff000000ff000055550000ffff000055550000ffffffffffff000000ffffffffff000000fff0f0f0f0f0f0f0f0f0f0f0f0f000f000
  | 5, 1 => 0xafafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affff0000ffff00000f0f00000f0f0000ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccffffaaffffffaaffffffaaffffffaaffaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaffaaffffffffffaaffaaffffffffff
  | 5, 2 => 0xaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffcfcccfcccfcccfcccfcccfcccfcccfccff00ff00ff00ff00cc00cc0000000000f0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffff00000000ffff000000000000cecececececececececececececececeffffffccffffffcc0000000000000000
  | 5, 3 => 0xfffffafafffffafa0000000000000000ffff0000ffff0000ffaa0000ffaa0000ffff5555ffff5555ffff0000ffff0000fffaaaaafffaaaaafffaaaaafffaaaaaffff0000ffff0000ffff0f0fffff0f0ff0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffff00ff00ff00ff00ff000000ff000000
  | 5, 4 => 0xffffffff00000000faaafaaafaaafaaafaaafaaafaaafaaa00005555000055550000000000000000ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0fafafafafafafafaf0f0f0f0f0f0f0f0
  | 5, 5 => 0xffffaaaaffffaaaaff00aa00ff00aa00ffffffffffffffff000000000f0f0f0fffff0000ff000000ffff0000ff0000000000ffff0000ffff0000fffffffffffffff0ff00fff0ff00fff0ff00fff0ff00ffff0000ffff0000eeee0000eeee0000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff
  | 5, 6 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000000ffffffff00000000ff00ff0000000000aaaaaaaa00000000aaaaaaaafffffffffff0fff00000000000000000000055ff000055ff000055ff000055ff0f0f0f0f0f0f0f0f0fff0fff0fff0fffffffaaaaffff8888ffffaaaaffff8888eeeeaaaa00000000eeeeaaaa00000000
  | 5, 7 => 0xff00ff00f000f000ff00ff00f000f0ffff5555ffff55550000000000000000fffff0f0ffff0000fffff0f0ffff00000f0f0f0f0f0f0f0f000000000000000000000000ffffffff00000000f0f0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00
  | 5, 8 => 0xaafaaafaaafaaafaaafaaafaaafaaafacccccccccfcfcfcfcccccccccfcfcfcfffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000ffffffffffffffff00000000ffffffff0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f00000000032323232323232323232323232323232
  | 5, 9 => 0xff000000ff000000ff000000ff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f055ff55ff55ff55ff0000000000000000ffffaaaaffaaaaaaffffaaaaffaaaaaaffffaa00aa00aa00ffffaa00aa00aa00eeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaaffffffffffff0000ffff0000ffff0000
  | 5, 10 => 0x555555550000000055555555fcfcfcfcfcfcfcfc0000000000000000ffffffff00000000eeeeeeee0000000000000000ffffff0000000000ffffff005544554455445544554455445544554455555555555555555050505050505050aaaaaaaafafafafaaaaaaaaafafafafaaa00aa00aa00aa008800880088008800
  | 5, 11 => 0xff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcfaaaaffffaaaaffffaaaaffffaaaaffff00ff00ff00ff00ff0000000000000000fffffffffcfcfcfcfffffffffcfcfcfcff00ff00000000000000000000000000ffffaaaaffffaaaaffffaaaa00000000
  | 5, 12 => 0xffffaaaaffffaaaaffffaa00ffffaa00ffffffff00000000ffffcccc00000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ffff0000ffff0000aa000000aa000000ffff5555ffff55555555555555555555ffffffff00000000ffffffff00ff00ffc8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0
  | 5, 13 => 0xf0c0f000f0c0f000f0c0f000f0c0f000aa00aa00ff00ff00aa00aa00ff00ff00ffff0000ffff0000cc000000cc000000ffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa0000000000ff55ff00ff55ff00ff55ff00ff55ffffffaaaaffffaaaaf0f0a0a0f0f0a0a0eeeeeeeeeeeeeeeecccccccccccccccc
  | 5, 14 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333fffffffffafaaaaaaaaaaaaafafaaaaaaaaaaaaaffffffffff00ff00ffffffff00000000c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc000f000f000f000f000f000f000f000ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ff00ff00ff00ff00ff00ff00ffffffff
  | 5, 15 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000000000ffffffffff000000ffffffffffffffffffffffaaaaffffffffffffaaaaffccffccffccffcccccccccccccccccc00005555555555550000555555555555aaaaaaaaffffffffaaaaaaaaaaaaaaaaffffaaaaffffaaaacccc8888cccc8888
  | 6, 0 => 0xff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000aaaaaaaa80808080aaaaaaaa808080800f0f0f0f000000000f0f0f0f0000000005055555050555550505555505055555ccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000
  | 6, 1 => 0xaabbaabbaabbaabbaabbaabbaabbaabbff00f000ff00f000ff00f000ff00f000ffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffff0000ffff0000ffcc0000ffcc0000ffffffffffffffffaaaa0000aaaa0000ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 6, 2 => 0xffffffffccccccccccccccccccccccccffffffffffffff00000000000000000055555555444444445555555544444444ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaaccccccccccccffffccccccccccccffffffff0000ffcc0000ffff0000ffcc0000c0c0ccccc0c0ccccc0c0ccccc0c0ccccfafaaaaa00000000fafaaaaa00000000
  | 6, 3 => 0xff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0faaaa0000aaaa00000000000000000000ff00ff00ff00ff00ff00ff00aa00aa00ffffffffaaaaaaaa000000000000000000ff00ff00ff00ff00cc00cc00cc00ccffaaaaaa00000000ffaaaaaa00000000
  | 6, 4 => 0xccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffaaaaffffaaaaffffa0a0ffffa0a0aa00aaaaaa00aaaaaa00aaaaaa00aaaa33333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff000000000000000000ffffff00ffffff00
  | 6, 5 => 0xfff0fff0fff0fff0ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c00000ffff0000ffff00ffffff00ffffff0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00ccccccccccccccccffffffffffffffff
  | 6, 6 => 0xfcccfcccfcccfcccfcccfcccfcccfcccff00ff00fa00fa00ff00ff00fa00fa000000ffffffffffff0000ffffffffffff0000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafff00ff00ff00ff00fa00fa00fa00fa000000000000ff00ff0000000000ff00ff
  | 6, 7 => 0xaa00aa00aaaaaaaaaa00aa00aaaaaaaaffffffffffffcccc0000000000000000aaaaaaaaaaaa0000aaaaaaaa00000000ffff0000ffff0000fafa0000fafa00000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0acccccccc00cc00cccccccccc00cc00cc
  | 6, 8 => 0xffaaffaaffaaffaa0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff000000000000ffff0000ffff0000cccc0000cccc33303330333033303330333033303330ffffffff00000000ffffffff33333333
  | 6, 9 => 0xf0f0c0c0f0f00000f0f0c0c0f0f00000ff00ff00ff0fff0fff00ff00ff0fff0f00000000ffffffff00ff00ffffffffff00005555ffffffff00005555ffffffff0000000000000000ffffffffffff0000cccfcccfcccfcccfcccfcccfcccfcccf00550055005500550055005500550055ffff555500000000ffff555500000000
  | 6, 10 => 0xaaaaaaaa00000000aaaaaaaaaaaaaaaaffffffffffffffff0f0f0f0f0f0f0f0f33333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0c0c0c0c0ccccccccc0c0c0c0cccccccc00aa00aa00aa00aa00aa00aa00aa00aa
  | 6, 11 => 0xffff000000000000fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a055555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffaaa0ffffaaa0ffffaaa0ffffaaa00000555500000000000055550000000055555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 6, 12 => 0xeecceecceecceecceecceecceecceeccfafafafaaaaaaaaafafafafaaaaaaaaaff05ff05ff05ff05ff05ff05ff05ff05f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f300ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff33ff33ff33ff33fff0c0f0c0f0c0f0c0f000f000f000f000ffffffff00000000ffffffffffffffff
  | 6, 13 => 0xffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeeecccccccceeeeeeeecccccccceeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeee00000000ffffffffffffffffaaaaaaaa00000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 6, 14 => 0x33333333000000003333333300000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffccffccff00ff00ffccffccff00ff00f0f0000000000000f0f0000000000000ffaaffaaff00ff00ffaaffaaff00ff00ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0
  | 6, 15 => 0xffeeffeeffeeffeeffeeffeeffeeffeeff00ff00ff00ff00aa00aa00aa00aa00fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffffffccccccccffffffff0000000044444444444444444444444444444444ffccccccffccccccffccccccffccccccffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffcccccccccccc
  | 7, 0 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafaffffffffffccffccffffffffffccffccffffffffaa00aa00ffffffffaa00aa00fffffffffff0fff0fffffffffff0fff033330000333300003333000033330000f000f00000000000f000f00000000000
  | 7, 1 => 0xffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffff0000cccc0000ffff0000cccc0000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefeffffccccffffccccffff0000ffff0000
  | 7, 2 => 0xff00ff00aa00aa00ff00ff00aa00aa00fff0fff000000000fff0fff000000000fafafafa00000000fafafafa00000000ffffffffc0c0c0c0ffffffffc0c0c0c0ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfcff88ff88ff88ff88ff88ff88ff88ff88ee00ee00ee00ee00ee00ee00ee00ee00
  | 7, 3 => 0xffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaa33333333333333330000000000000000
  | 7, 4 => 0xfcfcfcfc00000000fcfcfcfc00000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafff00000fff00000fff00000fff00000ffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00fafaf0f0fafaf0f0fafaf0f0fafaf0f0
  | 7, 5 => 0x33003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffcc50505050505050505050505050505050ffffffffffffff00ffffffffffffff0022222222222222222222222222222222
  | 7, 6 => 0xfff0fff0ff00ff00fff0fff0ff00ff0055550000555500005555000055550000ffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffffccccffff0000ffffccccffff0000ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffffffffffffffaa00aa00aa00aa00fafafafafafafafaaaaaaaaaaaaaaaaa
  | 7, 7 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ececececececececececececececececffffcc00ffffcc00ffffcc00ffffcc00f0f0f0f0000000000000000000000000fffffffffffffffffffff0f0fffff0f0
  | 7, 8 => 0xfffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffffffffffa0a0a0a0a0a0a0a0ffccffccccccccccffccffccccccccccffffffff00000000aaaaaaaa00000000ffaaff00ffaaff00ffaaff00ffaaff00ffffffffcccc0000ffffffffcccc0000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
  | 7, 9 => 0xffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000fffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000ffcc0000ffcc0000ffcc0000ffcc0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0201404400c02004004
  | 5, 0, 0 => 0xc180201d04d41c06c1002800500c180680104d4030200101c1950600805c0a0594030201002800500c150400a0014030200b00409500c140200104d40302010014045048080400a0454080400a03c005038080300a0354030200c02809500c0b0080a0254030200101c065
  | 5, 0, 1 => 0xc080a0040194120201002800500c140200109d4030201009804500c08094240114030201000400500c1a004040194030600800416500c23008010354180202202821500c02004040814030400a07c00500c18008010254030201007800500c100080a00140305410028095
  | 5, 0, 2 => 0x2c00c080400a50201702807065403060020140d500c080282b0014180202a028295
  | 6, 0, 0 => 0x3060100f43003580000c18068010c00d60003c060080400a04d80000c18020100ec13600c0806c1002813011c0000c3a0200b0040d600003060080e40a04d80000c100041f01006600038060080403703580000c100d80a010066000350d010028300cd8000c8150400a0c03160000306008040010258000600805c010c02f600018020100b80a04d80000c180200a0b4136
  | 6, 0, 1 => 0x30200a1282b01180000c080400a044046000030200a0ac1301180000c490201007804600003060080284804d80000c14020011100d600003020100280411d800060080f8460c03360004500c080400a011800060080f80a11033600018020430400a04d80000c080404202804600003060080404104d80000c080400101040600035020100fc300cd80000c180203e028136
  | 6, 0, 2 => 0x3060340400a04d80000c080400101053600003020100040408180006008028520c033600051060080f80a0c180000c140201002827600003140080400a04d80013003060100281f60000813c100280401980000c490400a07c046000180b8360283013980002017028300bc0760001402017028300bd80000c080400a1340460004c00c180201007980000c180204b028136
  | 6, 0, 3 => 0x180203e0283310180000c18020100285c600003020100280d001800060080400103c13600003020010104e01980000c23020100040d6000030605b00430035800060080f83f0c033600003060080403f04d80000c18168590280d600003060080402603580000c18028301600d600003060080400115d80000c18068560040d6000030605500454035800060340f80a0c0336
  | 6, 0, 4 => 0x3060670080a04d80000c660400a0100660001802017194300bd80000c101903001063600003060080282b04580000c080400a0240460000805c0a0c02f011800060080f83007833600003060080401e04d80000c0200454034046000030080a0c004189800060610400a0c00d6000030601a0c06003580000c140200117c0d60004c00c080400a179800060080400a174136
  | 6, 0, 5 => 0x3060080406e04d80004818008010c00d600003060081b4300358000c808040370c0316000180d0100fc300cd80000c18020011102f600008040011b03001180000c080400a1ac116000030200a0ac6b04d80000c140043007c0d60000308c080400a00180000c18004301a80d600003060081a4010358000603e0283007c33600003060100281f04d80000c100281f010686
  | 6, 0, 6 => 0x3060080287903580000c180200a0ac096000180203e028780cd80000c080407701006600003060081d80a08580000c020043001075600032054100dc3003580000c080782b0100660000305410028040198001d0180201002813600003060011507303580006008028301c84e600003060080a03003580000c081c40a1c00660006f00c080400a01980000c080400a01c066
  | 6, 0, 7 => 0x3020100286b02580002017028301ac2f600003060080408004d80000c02004541ac0d600003060080045f0bd800020100284a03c04600003020100047f011800020100280f04c04600003060080407e04d80000c080282b01040600003040011f4300118001f032020010c00d6000030282b07c0401980000c14020011e00d6000140681702830035800060101747b0c07a6
  | 6, 0, 8 => 0x8b00c180200104d80000c180200c02813600003060080400a001800060080b80a138066000030608a0080a03580000c082240a01006600003060880400a04d80000c8502010028876000180203e028860cd80021418020170282f600003060082100a04d80004823020100280d600003060830043003580000c082080101006600003020100280401980000c180400a2040d6
  | 6, 0, 9 => 0x8b020170280401980000c080400a25804600003060080042f06580000c9512c0a0c09460004c00c180201000580000c93168100280d600003124080400101180000c080400a248136000180200a0c09103580000c180043007c2f6000080b8900283013980000c180e46423c0d6000180202e0285413980000c080400a0c08e6000030608d004540358002300305008004306
  | 6, 0, 10 => 0x30601a0044403580000c082740a01006600018020100280f04580004895040770c00d6000180200a0ac0f04d80000c180400a2701360000308c080282b03580026c18020100040d6000030605a0407703580000c080400a268046000180202e0283013980000c99060080040d600003060980400a04d80000c080282b01020600003020970280401980000c080400a0a4046
  | 6, 0, 11 => 0x3060080400104d8002a408040a801006600003060a70400a29980000c1802010294136000a40400a0c0041d580000c18020102841360000328c080400a01180000c180400a1ec136000a200c080400a04d800020100286b03c1360000306008004780bd8000604f040a10c07560001806817028300bd80000ca0020100289460000327c101900401980000c100281f278046
  | 6, 0, 12 => 0x3020102c40401980000c08028b001006600003020af02804019800060080400a03c096000030601a0045f035800060020045403c0d600003020950400a025800020100780f01006600003020102b80401980000c18008012b40d600003060ac0400a0c1800060082ac0a0c00d600018020100280f2a980000c0804037010066000180203e004300cd80002010174300107a6
  | 6, 0, 13 => 0x3020010ac04019800114030201007804600003020102481e01980000c3a02010028316000032d0080400a0458001bc03020100284a600038060080300a0358001bc030201002813600003050080400a04d8000e018220100280d60004c00c080400a011800020100280f0104060000000c080400a0014000400a07c0f0100660000306008040b304d80000c080400a2c8046
  | 6, 0, 14 => 0x30201002c0a025800060080400a2f40d6000bc00c180201002980000c1802010180136000180202e2c430139800114030400a07c04600003060bb0406403580000c100289207c06600018020ba028300cd80000c082e41002804600003020b8004300358002dc18020100283060000302010028042d980000c182d40a0c00d60001c06c100280401980000c18020100140d6
  | 6, 0, 15 => 0x302010028c501180008c080400a03c0d600003124080282b01180000c18040c402813600003020100284a0118000203e028300cc04600003020100281301180000c08040c3010066000c20200b0287803580000cc1040a10c075600003060083000a04d800020100280f01020600003060022fc0103580013c1002830010756000030e8150400a0358000c8080300a2f80d6
  | 6, 1, 0 => 0x3060080400a33180000c080f80a01006600003020390280401980032c10028300cc0460004c00c080400a1ad800060080b80a3284e60000306008040c904d80000c18320c70280d6000080402e0280401980000c080282d010066000030600802c0104d80000cb4318100280d600012060080400a04d80000c1802010194136000030601a0047803580013003060080282b6
  | 6, 1, 1 => 0x30d80a0c00413980000c18320013480d6000340400a0c03301180000cd3020010c00d600003020010c02f01d80000c14020010c02f600003060c8294d2035800344030201002804600008040a80c0d001180000c180080133c0d600003060100781f04d800230030601a00430600003060080041308580002010338300cc046000cd0600805c0a0c180000c3a060020040d6
  | 6, 1, 2 => 0x302010028043618000c8080300a0c0316000030605b004780358001bc0302010078066000080405d35c301e980000ccb0400a01006600018020100880a04d80000c180200200413600003060080400a04580000c180200a0ac136000030204b02804019800020100fc300cc04600003020100281335980000cd5004301ac0d6000180200a1b03013980002010028303500d6
  | 6, 1, 3 => 0x6f00c080400a101800060080b80a1104e6000030400a1781f04d8000600805c0a0c0de60000306002374540358001bc030400a07c066000030d0100280401980000c08040dc0c00d60000302010028db0358000203e028301ac33600003020100286b04d80000c101ec300107a600003020103380401980000c080400a36804600003020101781e04d80000c080400a010d96
  | 6, 1, 4 => 0x3020103900401980000c080400a38c046000080400a1740401980000c85050080040d6000e2060080400a0a580000c1802010028aa60001802017028540bd80000c18384100280d600003060083800a04d8000c8150300a0c00d600003020010c02f011800020100040f01006600003020100fc04019800060080400a37c13600085060080f80a0cd8000600805c0a0bc066
  | 6, 1, 5 => 0x3060080400a09d80000c8902830010756000030400a07c0401980000c670080a010066000e70601b0400a035800020e6028300cc04600003060080400a02580000c080940a0104060001802017028300bd80000c080400a01c19600003060020045403580000c18168101040d60000302010078040198000e018020c00280d600003060c80400a04d80006c1002830394046
  | 6, 1, 6 => 0x3020e60280401980000c180681002813600003060080400a3ad80000c080404d0040460000306008040ea04d8000e018020103240d60000302010028043a580013018020100280f6000122544b02830035800124080400a03c0460006f00c080400a08180000c18008013a00d60004500c080400101180000c080400a01040600003020100049201980000c181684b0280d6
  | 6, 1, 7 => 0x32740a0c0041d580000c1802010028f2600003060080400a3c5800048a0020100280d600003020100280406580000c080400a010a66000030501a0043003580000c23054100280d600003050020285403580000cf0020103bc1360000302010028d704d80000c18020ae0ac1360006f00c080400a3b980000c083b40a0c00d6000ec0201002830035800060080b8300784e6
  | 6, 1, 8 => 0xf90c8080400a04d80000c08040f801006600018020100280f04d80000c080400a3dc046000030600215060035800048950400a0c09460000306002004f603580000cf5020100280460000321418020010bd80000c083d01002804600003060080400a15d800020100280f010f3600003020100280414d80000c080400a01020600003020010c06b0bd8000602e0283007c4e6
  | 6, 1, 9 => 0x3060fe0400a04d80000c18008013f40d60000302010028fc01180000c18008651500d6000180202e0287813980022c0302001010066000030200c0280401980000c08004041c006600003060100041f04d80000c1a0043003404600003060100d80a04d800050080043003c0d600003060081640a04d80002010028fb03c046000fa060080b80a0c180000c080400a010ee6
  | 6, 1, 10 => 0x3020100290601180000c080400a414046000180204f0400a04d80000c080400a4100d6000080282b03c0401980000c18068010c02f600003061030043003580000c180080a1502f600003020100280440980000c08040011781360000306008041014018003fc18020100281360006f00c08040010198001d018168100280d6000080400a1b03001180000c1035c7b0c07a6
  | 6, 1, 11 => 0x18020010c00f0bd80000c080400a1fc0460004500c080282b01180000c100287d0c0046000030200a2482b01980000c080400101006600003060080043042d80000c08040a50100660006f00c490201002980000c08040a101006600003060084283003580000c180200104c4e600003020100290901980000c100287b01006600003020104200401980000c1802107004136
  | 6, 1, 12 => 0x112130030201002980000c08040b30100660011106008040a803580000c0804110010066000f900c080400a02580000c100284a07c04600014020170285f03580000c100281f04c0460000343c080400a04d80000c18020100290e600003214180680103580000c180210d02830600003020101281e01180000c1a004301ac0d600003020100781301180000c18020100c10c6
  | 6, 1, 13 => 0x30611b0400a03580026c18020100280d600003060080411a03580000c080a0300340460000302010464040198000600805c0a1102f600003460100280401980000c9302010028136000180200a0c1170cd8000702306c100280d600003020100280445980013003060080400a6000180202e0043013980000c18454104500d600003124080400a01180000c180400a0c1136
  | 6, 1, 14 => 0x3020c10400a04d80000c080400a011206000180201047c3003580000c18478010c00d6000030201018004019800020100280f4740460011c0601b0043003580000c18020101dc136000f9038080400a03580000c18008ea1500d600003060d50043003580000c1802010078116000180203e0283301980000c180201e0ac13600003060150400a04d80013cc10400a0c0756
  | 6, 1, 15 => 0x30400a0c12403580000c180e4641500d600003020010c12303580000c080401e1ac13600003060100080a02580000c14020011500d60000302010028043cd800448030201002813600003060c841c0a03580000c180400a07c116000030600a0ac1f04d80000c080412202813600003061210043003580000c080409002813600003050080040d019800060080f80a150336
  | 6, 2, 0 => 0x12020100280401980000c080043003407600003050080043003580000c080400a3ec046000030400a07c6b04d80049c03060080400a60000302010194040198000500805c0a1e00d60001813c89028301d580000c080400a49804600003060082080104d800060080f80a0c033600003060080400a04d80000c3a02c020280d60000302010028041a180000c18068014940d6
  | 6, 2, 1 => 0x34ac080400a01180000c900d80a0c04e6000030e8080300a03580000c180201007809600018020170c01e0bd80000c180092a0040d60000306008028304a58000601a0043003c0d600003040e40c0041d58003340306008004306000030200a1782b04d80000d28020010c00d6000030200b0040401980000c18020890281360006f00c080282b0198000600805c0a17c2f6
  | 6, 2, 2 => 0x30400a07c0410180000c080282b01006600018020170282f06580000c100080a010206000032d0950400a04d80000c18008ea3d80d600003060020043025180000c180400a07c0960001805c0a0c01f0bd80000c080401e01040600045020100280f0118000202e028300104e600003020100292c011800020100289203c066000030401e07c0401980022c1802017028136
  | 6, 2, 3 => 0x3061300080a03580000c080400a4bc0460001802010028304b980024c38020100280d60000306008004540bd80000c1846caf0280d60000302010090041018000f018020104500d600003060080042f01980000c18020010c0de60000308c100080a03580000c14020560040d6000990600805c0a03580000c1827c10190136000030212d0400a01180000c0800801010066
  | 6, 2, 4 => 0x18021320283013980000c080400a4c413600003060080400a05980000c180400a07cf160000302010078040818000600805c0a1e02f600038060150400a03580000c18020100dc13600003061150400a04d80000c18008bf0280d600003060020040d08180000c14020301800d6000120605a0400a03580000c0804001128046000a906008040a804d80000c080400104c046
  | 6, 2, 5 => 0x3060082bc0a04d80000c183f9070280d6000180202e0293613980006010028304d40d600003320100280401980000c180202a0281360000330489028301d580000d340400a0c00d6000030400a07c04081800060081742d0c07a600018020100780f04d80000c23020100780d60000306008040ae04d8000c8080300a1e00d6000030200a0c13303580000c18020010c02f6
  | 6, 2, 6 => 0x30c8080400a045800060080046c0c04e600003060080400a4e980000c080400a278046000030605a00801035800214180202e0284e6000080b80a0c06b1398002300306002004546000034e414020010358003fc18021070280d600018020e6028300cd80000c080400a011386000180400a07c0f04d80000c230400a07c0d600003060080413704d80000c18020102c4136
  | 6, 2, 7 => 0x3060085000a04d80000c10028fc07c046000180200a0c13f0bd800020100285e03c13600003068100280401980000d3e0400a4f40660000306008158010bd80000c95040770c09460006f020100280f01980000c104f00a0100660001c0601b0400a04d80000c180201000411600003060080042b04d80000c08040ea010066000180206d0c00f03580000d3b0200b028136
  | 6, 2, 8 => 0x147020100294601980000c18384100040d60000306008040c304d80000c080400a01145600003060080c0600bd80000d4402010028136000030201002943011800020a40400a01006600003508080400a01180000c08040011ac13600003020100291d01180000d410201002830600003020ae0ac040198000d4080f80a0c0336000030d4080400a04d80000c0806c10028006
  | 6, 2, 9 => 0x2300308c080400a6000030214e0400a04d80000c080400a5340d60000302010028133b980000c18068011500d600003040a10c0041d580053018020010c0336000080400a03c0401980000c080414b52806600003060080414904d80000d4802010028046000451bc030201002980000c1806801034066
  | 7, 0, 0 => 0x30201002864010067000030201002854010757000030e018020100780d70001802010174300780d70001802010029530c00d700003548080400a0c00d70000306008544300784e700003060080401e03440700003060080400a1502f700003060082bc010c00d7001500d4080400a0c0337000030600802c010c00d700012060080400a0c00d7000030200a0ac6b4c40d700003020100294f03404700003214100281f034047
  | 7, 0, 1 => 0x3060100080a0342070000306008040300789470000306008568300ac0d700003124180201002813700003060080400a0355970000306158028300ac7570000302010028301ac31700018040010c01f03c0d700003060100285f07c0d70000355c18020104500d7000f90e018020100280d700003060150400a5580d700018040360283003c0d700003060100fc3007c0d700003060101501e07c0d70000355410028305500d7
  | 7, 0, 2 => 0x180400a1743007c0d700003060084b4100280d700003214180201002831700003060080080103406700003061510283007c4e700003060100281f034407000030200a1e02b03404700003060080282b0340670000306015028300ac0d700003060080b80a0c04e70001c00c080400a0100670000000c18068010c00d60008c060080402e02830700003020100280d018d670008c00c180200a0b43070000344418020100280d7
  | 7, 0, 3 => 0x306067008300780d700003060080e40a23c0d700003060080400a0c02f7000030201002854034d67000080400a1100f03404700003510080400a5800d70000302097028300340470008b020170283003404700003020100295f03404700003060081dc300ac0d700003060080400a0c15e700003060080295d0c00d7000030600812c0a1e00d70000306008028305700d7000030e0180400a07c0d70000356c080400a0c00d7
  | 7, 0, 4 => 0x1660601b0400a0c00d700003060080f80a2180d70000306008008011500d7000034ec0802c010c00d70000302090028300ac0d700003060100c01e07c0d70000302010029651ac0d700003020c1028300ac0d70000306008028540ac0d70000306008590010c00d700003060100283007c9470000302010028300107570016300c180201002830700018020100296203c0d700018021610400a03c0d70008c00c1802039028307
  | 7, 0, 5 => 0x35b418020100280d70000324c85020100280d7000035b0080400a1280470000306002028540344e700003060085ad070280d70000306008318100280d700003060080400a5a80d70000356010028301ac757000035a418020100280d700018020100296803c0d70006f00c18020100280670000011403020100280460008b0600805c650c00d70016723003060080400a70008c00c180203e0283070000000c080400a248066
  | 7, 0, 6 => 0x306010029771500d700003020102400a4d80d70000302010028305d80d70000302010028f603404700003020300782b1ac0d700003060080400a5d40d70000305410028301ac0d700018020100297403c0d70000302010028305cc0d7000030600802cb30c00d70001c0601b040010c00d70000306008040305c80d70000302010028305c40d700003060085c00a0c00d700003060080400a17813700018020105bd6e03c0d7
  | 7, 0, 7 => 0x3020101dc301ac0d700003060080400a5f00d700003060080417b0c00d7000032d018168100280d70000804017028300cc047000030209d028300340470017a00c080400a01006700003060080400a5e40d7000032141856010028757000f90c8080400a2f80d700003020100281f0100670008c00c180201002844700003020101580a0340470000302010029781ac0d70001802010028be03c0d700003020100286b034067
  | 7, 0, 8 => 0x34e414020100280d7000030d408040010c00d70000302010028541ac0d700003214180201e0ac0d70000321418054100280d70000302010028041e80670000327c10190300340470000306008028300ac0d7000035fc18168100280d70000306008028e80ac0d7000032157e060080400a700003060340400a1e00d700003060080400a5f40d70000306008040011280d7000030600804001034137000030201002830034d67
  | 7, 0, 9 => 0x3060080403f1e00d70008c00d82060080400a700003060080400a6040d70008c00c180204b02830700003028300ac1f1ac0d700003060080401e0342070008c00c08028300ac0470000321418020101dc0d7000fa00c18021510283070008b00c18020011100d70000351018020100780d70000302010029800c00d70008c00c1804002028547000b4048950400a0c00d700003060080300a1100d70000306008008010c00d7
  | 7, 0, 10 => 0x3060080294f0ac0d700003214180282b07c0d70000327c080400a01006700003060100d80a6180d700003060080400a3bc13700003020100286b6140d70008b0600805c0a0c02f70000321408041220280d700003060086100a0c00d70000302010028921100d700018020100047803c0d70000321408040900280d7000030605a040020280d7000030600802c560040d70000321408304100280d70000306008029830ac0d7
  | 7, 0, 11 => 0x3020106280a03404700003214180201002989700003214080401e1ac0d70000302082004301ac0d70000302010028301ac0d700018020100285d1e00d700003060100281f0342070000302010028e81ac0d70000302010028130100670000302010028d76200d700003060085440a1e04e700003060080400a0c187700003510180400a07c0d700150060080f80a0c03370015000c1802010028137000034ec0802cb30c00d7
  | 7, 0, 12 => 0x321418020820040d700003061900283063c0d70000321418020100280d700003020100dc3003404700003020100283063804700003060080400a0100670000306008040780780d700003060080400a1e094700018020100298d03c0d700150060080400a1103370018c00c18020100280d70008c62c03020100283070008c00c180201002931700003060080400a0ac13700003060c80400a034067000a9020102a030034047
  | 7, 0, 13 => 0x8c00c85020100280470000302089028301ac0d700003060080400a6480d700003060080400a035387000a2230080400a0c00f7000030e808254100280d70008c00c180201007806700003060c80400a1500d70008c00c180d010028307000030605a0400a1900d70008c00c18020100299170018c2300302010028047000030600802c301800d700003060340400a2180d7000030201005c0a01006700018020010c00f0344e7
  | 7, 0, 14 => 0x8c00c18020100fc3070008c00c18020101501e700003060080403f2180d70000306196020010c00d700003020102b83003404700003060670080a1e00d70007c0600805c0a0c00d7000180200a1102b03c0d70000302010654306500d70003a060080400a03c0d700003020100294f1ac0d700003214100281f1ac0d70000302010028fd034047000030600a1ec2d0c00d700003060080295f0ac0d700003060080283064c0d7
  | 7, 0, 15 => 0x3060080400a5b81370008c00c180400a07c067000032d095028300ac0d700003060082259c0c00d700018020100b8010c00d70001866c080400a03c0d700008040300780f03404700003060080b4010c00d70008c06008040010c00f70008c00c18020100285f70000321418020890280d700003668080400a0c004700003020100299903404700198060080400a0c00d700003060100287807c0d70000306008041976207a7
  | 7, 1, 0 => 0x306008004306940d70000306008690100280d70000306008168100780d7000032d0100283068c0d70000302010028301280470000000c180201007813600003060082b8306880d70000306008004306840d7001a0060080400a1e00d700003020100283004c04700003060080283067c0d70000302010028306780d700003060080e4a80c00d700003214080285e0ac0d700003060086740a0c00d700003050080080a0c00d7
  | 7, 1, 1 => 0x8c00c38060080400a70008c060080400a17430700003060080400a6a00d7000030200a1e02b1ac0d700003060081580a0ac0d700003020102c430034047000034ec080400a010067000030200a2c03003404700018020100298803c0d70000306008028f60ac0d700003060080400a0c1a770008c00c180201002840700003060080400a69806700003020af0283003404700003060c80400a0c00d700012060080400a3f40d7
  | 7, 1, 2 => 0x35b0080400a1100470000306008040860780d7000515401802010028307000100283007c0f034047000a200c080400a1100d700003060104f00a034067000080400a1106b03c0d70008b02017028301ac0d700003021aa040900280d700003020100295f1ac0d70000306008040ea0340670000306010029a907c0d700003060080e4010c00d70008c00c180400a1501f70000306008008560040d70008b00c180200117c0d7
  | 7, 1, 3 => 0x8b21418020170280d70000306008040a11100d70000306008040ea1500d700150060340400a0c0337000030601a0400a034067000030605a0400a07c0d7000030600812dad0c00d70000000c180400a07c136000036b008304100280d7000030601a028010c00d7001ab00c180201002830700003060100287b1100d70008c00c18020100c01e700003060080408f0780d7000030609f190300ac0d700003060080f8010c00d7
  | 7, 1, 4 => 0x30601a0400a1500d70008c00c1819c02028307001b2060080400a0c00d70014c060080400a0c0337000033c008040ef0340670000302010028d70340670000302010029b103404700003060082b82b03406700003060086c0300780d70000306008040011100d7000030e818020100280970000306008030300780d7000036bc18020100280d70000306010028fc07c0d7000036b8080400a0c00d70000306008040a51100d7
  | 7, 1, 5 => 0xf90c8080400a0c0317000036dc0802c0a0c00d700018020100283003c317000030600800430035b67000032d085254100280d700003060080400a035b570000306008008301800d70008c00c180400a0c01f700003060086a8100280d700003060100288f07c0d700003020106d00a35c0d700150060080403f0c033700003020101580a1ac0d700003060100288607c0d700003061b30400a0c00d70000302010028f61ac0d7
  | 7, 1, 6 => 0xa9060082a0300ac0d700003060080400a03543700003061ac020100280d700003060086280a0ac0d700003020010c02b034047000180201005c0a0c02f70000327c10190301ac0d70000350818020100280d70000306c1002830010757000033c008040ef1500d70000302010028d71500d70000306008041b90280d700003020100c0920780d700003060082b8540ac0d70000306010008011500d70000306010029b807c0d7
  | 7, 1, 7 => 0x3060104f00a0c00d70001802010028307000d700003060086fc0a0c00d70008c00c08028300ac6b70000360818020100040d700150060080400a0cc4070008c00c18020106f8307000030600812c010c00d70008b00c180043007c0d70004c00c85060080400a700003060086f4010c00d70001c06c1002830034047000030600c0283007c0d7000030207102c0a0c00d70000306008004306f00d700003021bb028306e80d7
  | 7, 1, 8 => 0xc2060080400a1e00d7000030601a0400a0c00d700003020100284a0340470000306008714100280d70000306008028d27100d7000001bc0302010028066000030e8080400b0280d70018c23003060080282b700003020100280d04c047000032141827c101900d700003060080dc300ac0d7000080400a1ad3103c0d7001c300c18020100280d70000306008029c20ac0d700003060080416f0281370000306008029c10ac0d7
  | 7, 1, 9 => 0x306008041cd0040d70017a06008040780780d70008c00d44060080400a70000306008028fd0ac0d700003021cc0400a0c00d7001cb2888c00c080400a7001ca00c18020100280d70000000c080400a178136001c900c18021c80283070008c00c85060080282b700003061c7020100280d7000030400a0c09207c0d70015006008040300783370000306008041971e80670000306008041c60280d70000328018020100780d7
  | 7, 1, 10 => 0xa9020102a0301ac0d70000306008040b31100d700003020106280a1ac0d70000306008029990ac0d7000030601b008010c00d70000306008041971507a700003061d0020100280d700003060080400a035cf70000306008041ce0c00d70000306008040014c40d700003060080401e5800d70000352018020100280d70000302010028d70c00d700003060082b8300ac0d70008c00c180201002820700018560100283003c757
  | 7, 1, 11 => 0x306008028300ac1370000306008040016440d700003280180400a07c0d7000030216b0400a0100670000355c1802010028137000030601028430034757000f90c8080400a034067000080400a1e00f03404700003060320201002813700012060950400a0c00d7000f90c8150400a0c00d70008c00c1802010029d1700018020100280f03406700018020300782b03c0d700018054100283003c0d70000306008008650c00d7
  | 7, 1, 12 => 0x3060082c4300ac0d7000a921418020102a00d700003754080400a0c00d70018c23003020100286b70000321408040010340470000306010029d40c07570017a060100287807c0d700003020100dc301ac0d700003021d30400a0c004700018020a40400a0c00d70000306008040307480d700003060bb020100280d700003060080400a0c011700018020101dc3003c0d70000306034040010c00d700150060100283007c337
  | 7, 1, 13 => 0x321418454100280d7000034f8080400a0100670000302010028440cc0470008c00c85020100286b700003050080400a1100d700003020100283039404700008040900283003c0d700003060100281f5800d70008c00dd8060080400a70000375c18020100280d7000f90c8080400a1500d7000a900c180201002813700003060080400a7580d70018c00c18020100298e700008304100283003c0d700018020100285403c0d7
  | 7, 1, 14 => 0x306008041770780d700003060080400a7700d70008c00c1802010028787000180400a1747b0c00d700003060080400117c0d700003020102b8301ac0d70006f00c080400a1100d700003060100d80a03406700003060080412a0040d700003060100283076c0d700018028300ac1f03c0d70000321418020100dc0d700003020100c0c3034047001da00c180201002830700003061d90400a0c00d70000302010028fd1ac0d7
  | 7, 1, 15 => 0x3061e2040540780d7000a200c08040300780d70000339c18020100280d700008040300786b03c0d70000306008784100280d700c180201b0400a03413800003020106341e03404700003060082e80a0c00d700003060080400a2f83170000302010029991ac0d70000306008028307800d70000306008041df0780d70000306008040b14d80d700003060100041f0340670000377818020100280d700003060080416e7740d7
  | 7, 2, 0 => 0x3060080400a0c1e570008b00c18020011e00d7000030e018020100040d700003040900d80a0c00d700003060080300a1e00d70001802010174010c00d70000306008040307900d70008b0601a05c0a0c00d70000321418020102b80d700003060101ec300780d700003060100d80a1500d70000306008041e30c00d70000306008544010c04e70000302010028301ac137000030600804001034407000035b00804030078047
  | 7, 2, 1 => 0x32141802010028137000030500805c0a0c00d70000306008040ea3d80d700003060100297707c0d70000306008040010c09470000000c080400a01006600085060080401e03c0d7000f90c8080400a0c00d700003020102c4301ac0d700018020820043003c0d700003060100283079875700003060080080a0c02f700018020100283003c0d700003020af028301ac0d700003060100045407c0d70001802010028e803c0d7
  | 7, 2, 2 => 0x3060080400a7a00d70000321418020102c40d700003060080400a63406700003060080400a078137000035b0100283007c047001e700c080400a0c00470000321418020af0280d70000302010028782480d7000a200c100283007c0d7000100283007c6b03c0d7000080402e02830034047000030400a6341f0340470000306008040420280d7000030200a0b4300340470008c020100283003c0470000306010029df07c0d7
  | 7, 2, 3 => 0x306067008010c00d70005100c080400a0c004700003060102943007c0d700003060100d80a0c00d700018020100294f03c0d700085060100281f03c0d700003060102843007c0d700003020100285e5800d700018020890283003c0d700003060080400a1500970000321418020104dc0d700003060101540a1500d70008c00c180205a0400a70001c0601b028300ac0d70000306008040441800d700003060081640a0c00d7
  | 7, 2, 4 => 0x8c00c18020100288f7000030203e0283003404700003060080400a7b80d70008c00c180201002886700003060080400a7b40d7000032141802010029ec700003060087ac100280d7000037a818020100280d700003060100043007c0d700003060080284a0ac0d700003060080400a034117000037a418021070280d700003060150400a2f80d700003060080282b0341370000302039028300340470000312418020100780d7
  | 7, 2, 5 => 0x306002004301500d700003020010c02b1ac0d700003060080400a7cc13700003061f2028540ac0d7000185604f0400a0c075700003020100c01e01006700003060087c4100280d700003788080400a0100670000308c0806c100280d700003020100280413806700003060080400a1340d7000030d408028300ac0d70000302010029f003404700003060080400a7bc0d700150060080400a1e0337000030605b0400a0c00d7
  | 7, 2, 6 => 0x306008004300cc4e70008c00df60201002830700018020100295f03c0d7000180204f0400a03406700003060080400a0c009700003050080400a17c0d70000306008584100280d7000034ec850200b0280d7000180200a1e02b03c0d70001802010029f50c03370001c06c10028301ac0d70008c22c030600800430700003020100286b7d00d700003020100284403404700003124180400a07c0d70008c00c180200c028307
  | 7, 2, 7 => 0x180204f0400a1500d70000302010028330104070000306008004307dc0d7000030400a0c01f01006700003060fe0400a0c00d70008c00c080400a0c09270001c2141806c100280d70000351018020100040d700003020100284a1ac0d700003040020285403404700003060084c0100280d70000306158020100281370000306008040651100d700003060080400a5a00d70000321418020010ac0d700003020100286b034137
  | 7, 2, 8 => 0xb4254100283003c0d700012060080400a1100d700003608080400a0340470000306010028307f00d70000306008028307ec0d7001fa00c080400a010067000030204b0283003404700003060080c0c30ac0d700003060080400a5d00d700000060080b80a0c04e6000037e418020100280d70000306008040bf0280d700003060080400103453700003060080400103420700003060080400a7e00d70000813cc10400a0c00d7
  | 7, 2, 9 => 0x3061ff0400a0c00d700150060080400a218337000080400a1e06b03c0d700018020101580a03c0d70001802010028f603c0d700003060102cc3007c0d70000321435020100280d700003020100c01e0cc0470000321418021400280d70000305008040300780d70000332c1002830034047000ff060080400a0c00d7000030600802c011100d70000306008028307f80d700003060087f40a0c00d700085020100285e03c0d7
  | 7, 2, 10 => 0x3060080400a8100d70000321408040011ac0d700003060080400a80c0d7000a223003020100280670000306010028301a80d70008c5e8180201002878700003060081a4100280d7000030400a0c01f8080d700003060100287b1e00d700003060080040d138067000035b0080400a1e004700003062010400a0c00d70006f00c08040300780d70000380018020100040d7000a200c080400a1e00d70008c00ca0060080400a7
  | 7, 2, 11 => 0x3060080400a81d6070000306008004540344e700003818080400a0c00d700003050100283007c0d7000180204f0400a0c00d700c1806c02028010c00d80000306008040a51e00d7001cb00c18020100280d700018020104c80a0c00d70000302010029310340470008c00c18020100296070000306008040a11e00d7000120600812c0a0c00d70000302010338300340470001827c101903003c0d70000306008042050040d7
  | 7, 2, 12 => 0x3020100780d0100670008c00c18020100040670000306010028308280d70006f00c100283007c0d7000030d0100283003404700003020100299103404700003060080400a1102f700003060080400a8240d7000030600202830034627000a22300302010028547000180202e028300ac0d700003020100c0c31ac0d70000302010028300120870000306008040011e00d70008c06008028300ac0f7000030400a0c01f0cc047
  | 7, 2, 13 => 0x8c00c1802010004547000030600841c010c00d700018020100b80a4d80d7000180204f2240a0c00d700003060080400a0340970020d02010028308300d70001802017028300342f700003060080400a12804700012060100080a0c00d700003214180201030c0d700003060080400a04c0470020b23003060080400a700003060101101e07c0d700003060101580107c0d7000030201002844010757000033c01802010028137
  | 7, 2, 14 => 0x8c00c1802010029df7000030400a07c0d0100670000306008004300344e70021100c18020100280d70008c00c180201002977700003060080400a03610700003060080420f0c00d700018020106280a03c0d700008040010c00f03404700003020100285f0340470000306010190300346370000306008838010c04e700003060080400a6340d700003020100fc30034047000033c0082bcef0c00d700003020101501e034047
  | 7, 2, 15 => 0xf900c080400a01006700018020100dc3003c0d700003060080400a8540670008c00c18788100285470000306008168100040d7000080402e028301ac0d7000030201002844034d67000a223003020100283070000000c180201000413600003060100281f03468700003850080400a0c00d7000030200a0b4301ac0d70008c02010028301ac0f70000384c080400a0c00d70008c00c080400a634047000030201002a120c0047
  | 7, 3, 0 => 0x3060100c06007c0d700218020100283085c0d700003060086ec010c00d7000030e0080400a034047000080400a1743003404700003060088580a0c00d70018c23018020100280f70000306008028440ac0d7000030e818020100280d7000030600805c0a0c02f700003060080406517c0d7000f90c808040370c00d70000321408538100280d70008c00c180400a1ec3070000302151028300104e700003020100280d010407
  | 7, 3, 1 => 0x3061e2168100280d7000180204f0400a86c0d700003061900043007c0d700085060080402e0280d70001802010028fd03c0d70008c00c180201029430700003020103903003404700003214180200a0b40d70008c21418020100280f70000306008868010c00d70000302010028300102070008c00c18020102843070000306010028541cc0d7000030400a1501f0340470000306008042190280d70000306008008011100d7
  | 7, 3, 2 => 0x18020100046c0c00d700018020102b83003c0d70000306002028540ac0d7000030621e020100280d7000030c8080300a0c00d7000030221d0400a0c00d70000304002028300107570000306008040b31e00d7000030619b020100280d700003020100c01e0340470008c00c180201000430700003060080400123c0d70000306008040018700d70000302010028302500470000306008040012180d70000302039028301ac0d7
  | 7, 3, 3 => 0x3890080400a0c00d70000306008030010c00d70003c21418020100280d700003062230400a0c00d700c850201b0400a034048000032d018008010c00d700003608180200a0ac0d70000321418020390280d700018020100299903c0d700003060080400a0c406700003020103bc308880d700003060150400a0c0317000030203e028301ac0d7000030400a0c22107c047000038800802c010c00d70021f060080400a0c00d7
  | 7, 3, 4 => 0x18020102c43003c0d700012060080400a0c0947000030400a0c01f0340470000306008032270c00d700018020af0283003c0d70000302010028441ac0d70000302010028780cc04700003060080400a1503170000306008042260780d700003050080400a1e00d700003214180203e0280d70008c00c49060080400a70000319c020283003404700003060080400a89406700018020100283003c1370000306008008ea0c00d7
  | 7, 3, 5 => 0x328032020100280d700003060080422b0280d700003060088a8011e00d700003060080282b4c40d700003060101943007c0d70000304002028541ac0d700003060080400a17c2f7000030400a190300107570000321418020101040d7000030201002931034d670000302010004302480d70006f00c080400a1e00d700003060080400a8a40d70001206008040300780d700003060108a00a0c00d70007c0c8080400a0c00d7
  | 7, 3, 6 => 0x8c00c18020108c00a700003060080e4640c00d70000306034028300ac0d700003060830400a0c00d700003060100d8b10c00d70000306008029910ac0d700012060100283007c0d70022f00c18020010c00d700003608080400a1ac0d7000030204b028301ac0d700003020108b80a0c004700003020820400a010067000030601002a2607c0d7000030622d0080a0c00d700003061580400a1d40670000302010028308b00d7
  | 7, 3, 7 => 0x3060080407703406700003510080400a0340470000303818020100280d700003560c10400a0c075700003061580400a15075700003060020043003475700003214080282b0340470008c00c18020102cc3070015006008040010c033700003060080400a0c03170000328018020100040d70001c06010028308c80d70000306008040308c40d700003060080782b034067000030600b0043007c0d700003060150400a034067
  | 7, 3, 8 => 0x3060080fc300ac0d700003020c10400a03406700003060081501e0ac0d700003020100c01e01075700003060150400a1500d70000306008040015800d70000306008158010344e700003020100280d01020700147060080400a0c03370000306008040300782f70013b0200b0283003c0d700012060080400a8d00d70000306008040372f80d700003214180204b0280d70000306008042330c00d70017a06008040011e00d7
  | 7, 3, 9 => 0x188e0100283003c0d7000030600a0ac1f0340670008c00c14020100283070008b00c18020100281370000306008040771500d700003020100286b4c40d700003060c80400a1100d700018020010c02b03c0d700003060080285f0ac0d70000306008041f30780670000302010028308dc0d700003020102400a03406700003060080400a8d80d700003020e6028300340470000306008040781800d7000038d4080400a0c00d7
  | 7, 3, 10 => 0x18020100280f03413700003060100283007c2f7000030d010028301ac0d70000321450020100280d70000302010029911ac0d700003060080282b03440700003060100047d0c00d700003020102400a1500d7000030201002a3c0c00d70006f23003020100283070008c00e3b060080400a700003020c10400a1500d700003060088e8300ac0d700003060088e4010c00d7000030608d0400a1500d7000032d19b254100280d7
  | 7, 3, 11 => 0x35020100283003c0d700003020100c01e034d6700003060080400a1ac13700003020108f40a0c00d700003060080415a0c00d70008b00c14020010c00d7000030600a1502b07c0d7000030400a0c01f01075700003061580400a0c075700018020100284a03c0d70008c00c18020101101e70008c00c1802010158017000030e0180200a0ac0d7000180200a174300ac0d700003020100786b0340670000306008040011fc0d7
  | 7, 3, 12 => 0x306008040015dc0d700003060080400a0bc19700003020100fc301ac0d700003020101501e1ac0d700003020100287803404700003060082080103406700003214180d0100280d700003060080c01e0ac0d700003060088fc100280d700003060080b4300347a700003060150400a0c00d700003060080c0600344e70000306008040308f87a70000306008028300ac947000035f818020100283070000306010029f307c067
  | 7, 3, 13 => 0x30200a35c2d0c00d7000030400a07c6b03406700003061e2040011500d700003060100297507c0d70000306008042420c00d7000a200c08040010c00d70008c00c080400a0100670000306067028301cc0d700008040010c06b03c0d700003020100285f1ac0d7000030201002a4103404700003020100058d0340470000306008041b40280d700003060080400177c0d700003060109000a0c00d700003060085440a4d84e7
  | 7, 3, 14 => 0x8c00e4302010028307000030400a0c01f034d670000306008041360780d700003020102400a0c00d7000034ec085840b0280d70000321418020100fc0d70000306008208011500d70000326418020100280d70000306008040651e00d700003020c10400a0c00d700003060101ec010c00d700003061582240a0c075700003060080400a03c1370008c00c180400a1101f7000180204f0400a6640d7000035b008040010c0047
  | 7, 3, 15 => 0x30600802c011e00d70000306008040ea1100d700012060080400a1e00d700003060020043007c0d7000030400a1501f1ac0d70008c00c18022440400a7000030600a0c02b07c0d70008c00c080400a150047000030e0080400a1ac0d700003060082240a034067000080400a174301ac0d70008c00c18020100c060700003060080400a2a013700085060080400103c0d70000302151028301ac4e700003020100286b034407
  | 7, 4, 0 => 0x30205a0400a03404700003020c12240a0c00d700003060082240a1500d700085060080400a1740d70000000c080400a04c04600003060080400a00413700003060080400a0c189700003020100c01e1ac0d700003020103e030034047000039180802c0a0c00d70000321418021510284e700018020100c0c303c0d70000302010028301ac9470000302010028041d42070001c0601b0400a5880d700003060089140a0c00d7
  | 7, 4, 1 => 0x3060080400a6341370000321418020100780d7000030600865c2d0c07a70000393018020100280d70001892c080400a0c00d70000321418020100289470000312418020100040d700003060080401e010067000180224a0283003c0d70000392418020100280d70018c00c18020100780d7000030601a0400a1100d700003060100293607c0d700003060109200a0c07570008c00e47020100283070000000c080400a128046
  | 7, 4, 2 => 0x3060080400a1e02f700003060080400a0c08770000393c080400a0c004700003060080400a0342970008b0600805c0a03406700003060080400a9380d700003510180200a0ac0d7000030400a0c01f1ac0d70008c00c080400a0c004700003020100288f034047000030201002886034047000033c008040ef1100d70000319c02028301ac0d70000302010028d71100d700003060082b8440ac0d700003060089340a0c00d7
  | 7, 4, 3 => 0x8b00c0800430034047000030201002a521ac0d7000030200c0283003404700003060089440a0c00d700003060082240a0c00d700003060100281f01006700003060101e01e07c0d70008c00c1802010194307000032141819c020280d7000030201002830012507000030201002878010757000180200a0b43003c0d700003020010c00d0107070018c00c180400a07c0d700003020100043001006700003060080282b034207
  | 7, 4, 4 => 0x395410028309500d700003060c8040300780d7000180201094c3003c0d700003124080400a01006700018020390283003c0d70008c00c180200b004307000032d095040770c00d70008c048180201002830700003020c10400a0c075700003060080400a010407000032d0950400a0340670008c00c180201002a2670008b0600805c0a1500d7001c9230030600800430700003060080400a53c0d700003214180400a07c0d7
  | 7, 4, 5 => 0x3968080400a0c00d700003020100280d358ee700003964080400a010067000e200c1802010028137000030600806c1002813700003510080400a1ac0d7000180203e0283003c0d7000032d0950400a1500d70000306008042580c00d700018020100285d95c0d700003214080282b1ac0d70000306008041971107a70000306008041a80780d70000302010028785d80d7000030601002a5607c0d700018020100f80a0c0337
  | 7, 4, 6 => 0x30625f008010c00d70000302010004300cc0470000306008008011e00d7000180201002a5e03c0d70000305008040010c00d70001802010028309743370000306008040370c03170000306008028780ac0d700003060100080a2b40d7000030609f0406403406700003020100286b03420700003060100281f2780d700003060089700a0c04e7000030201002878034d67000030600896c100280d7000180402e0d80a0c00d7
  | 7, 4, 7 => 0x17a020100287803404700003020100283098c0d7000030609f040641500d70011c00c18020010c00d70008c00d5b0201002830700003060080400a9880d70000306008042610c00d70006f00c08040010c00d70015002010028300cc04700003280080400a034047000f90c8080400a1100d700003062600400a1500d700018020100284403c0d70008c00c180200a0ac067000030600825c0a0c00d70008b0600805c0a0c00d7
  | 7, 4, 8 => 0x3060080400a9a80d700008028300ac0f034047000030601a0400a17c0d7000035b01802010028137000032d0950400a0c00d70008c00c18040300781f700018040020285403c0d70000306008028309a40d70014c0600805c0a0c00d70008c00c180200a1502b70000306008028309a00d700003020100296003404700003062670080a1500d70000306010028309980d700003060080400a99406700003060340400a9900d7
  | 7, 4, 9 => 0x4c00c180201002830700003060081680a0ac0d7000030201052cef0c00d7000a906008040a80340670000000c180201002811600003020100040d0100670000000c180200a0ac1360000302010028781ac0d7000f960832020100280d700003060100d80a1100d70008b00c18020010c02f700003020100286b034ee700182060080400a03c0d7000180204b0283003c0d700003060a3020100280d700003124080400a0c0047
  | 7, 4, 10 => 0x3060080400a9b80d70000302010004540340470000306008544100281370008c00c080400a0c0d670000306010028309b40d70000306008040370340670000306015040370c00d70000306008028309b00d70008c00c080400a1ac0670000302010028300106270001802010174300347a700003060080400a25145700003060082740a0c00d70007421418020100280d7000030200b028309ac0d700003060100044407c0d7
  | 7, 4, 11 => 0x302010029f32480670000306067008ea0c00d700003020100286b9c40d70008c00c180200200430700003020100297703404700003060080400a0102070008c00c080400a1506b7000030600802a700c00d70008c00c180200a0c02b700003060080288f0ac0d700003062670080a0c00d70026f0601b0400a0c00d7000030601a040300780d70000306008028860ac0d7000080400a174d70c00d7000a906008040a81500d7
  | 7, 4, 12 => 0x30201002a720340470000302010028045180670015000c080400a0100670000378810028540340470000302010420300340470000306008040773f40d7000030201035c300780d70000302010028ef0100670000306008040ae0340670000306008040ad0780d700003060103a83007c0d70000306008040371500d700003060082b8010c00d700003061580400a6647570000302010029df03404700018020100293103c0d7
  | 7, 4, 13 => 0x85020100280f0340470000308c18020100280d70000302010284300340470000302010028309cc0d70007c00c18020010c00d700018020100780f0340670000306008254100281370008c00c1802010029367000030205a0400a1ac0d7000180d0100283003c0d700018020100299103c0d70000000c080400a1ac1360000306067020100281370000302010028304240d700003060080401e035cf7000030400a1ec30034047
  | 7, 4, 14 => 0x18020100fc3003c0d700018020101501e03c0d70000306008040b1034067000030200a0c0920ac0d700003060c80400a1e00d700003060082bc0a03406700003020c10400a6640d700003060088fcaf0280d70000302010004300340470000306008040309d40d700003020100282b0100670000306008040ae1500d700003062740400a0c00d700003060080400a04c0670000302010838010c0047000030201029430034047
  | 7, 4, 15 => 0x18020100285f03c0d700003060080400a7080d700003060100281f035cf700003020102e00a0c00d700018020010c00f9e00d700003061150400a0c00d7000180201065c5d0c07a70008c00c080400a0c06b700003020100288f1ac0d7000033c0103bc3007c0d7000030400a35c3007c0d7000030600802a770c00d70000306010028ad07c0d700003060080400a9d80d700003060ae0c02b07c0d70000302010028861ac0d7
  | 7, 5, 0 => 0x302010240b10c00d700003060089f80a0c00d700003060089f4010c00d7000180227c0400a0c033700003124080400a0340470000306008040b11500d70008c00c18020101e01e7000030201002a7b03404700003060082bc0a1500d7000039e818020100280d7000030c80802c010c00d70018c23003060080400a7000180400a07c0f03406700003060089e4010c00d7000034f8100283001075700003060080400a150137
  | 7, 5, 1 => 0xf900c3a020100280d700003214180201002a07700003280180200a0ac0d70004c00c18020100280d700038060080400a03c0d70001206008040010c00d700281060080400a0c00d70000321418220100280d70000306008a000a0c00d7000030627f0400a0c00d700018021510283003c4e70008b00c08004301ac0d700018020100280f034407000030200c028301ac0d70000306008040018980d70008c00c85060080400a7
  | 7, 5, 2 => 0x8b00c85060080040d700018020100283003c94700003214180200c0280d700038060080400a2a00d700c0806c100298d03404800003060080400a0cc13700003060089200a0c04e70017a06008028780ac0d70000306008a10100280d700003060080400a0c28370000306008040ae0c00d700003020950400a0c0947000180204f0400a1100d700003060080400aa080d7000180400a1501f03c0d70015006008028300ac337
  | 7, 5, 3 => 0x34e418020100280d70000000c18008011500d600003214180201007813700003060105dc1e07c0d70000324c950400a0c00d700003060080400a0c0137000030601065c3007c7a7000030d4080400a0c0337000034ec0802c0a0340670008c00c180400a1e01f70000302010a180a0c00d70000000c080401e010066000f90c808040300780d70006f00c080400aa140d700003060080282b5800d700018020100c01e03c0d7
  | 7, 5, 4 => 0x1819c020283003c0d700003060080400a04c29700003020102cc300340470001c0601b0400a034067000030601002a8907c0d700003060080400aa200d700003214080400a2480d700003060080042b0340670004500c18020100780d70000306008028b00c00d700003060085acd20780d70000000c180201002809600003060082bc0a0c00d7000a200e870201002830700003061510d80a0c04e7000000600805c0a0c02f6
  | 7, 5, 5 => 0xf90c8100283007c0d70015002010028301ac337000180400a0c01f03c0d700003280080400a1ac0d7000a906008040a857c0d700003060080282d6200d700003060080400a034b6700003060080400a0c29070000306008040ea1e00d7000030600802a8fa380d7000030200a0c02ba340d70008c00c183201002830700003060082240a6640d70000306010a3030a2c0d700003a2818020100280d7000034ec0802c0a1500d7
  | 7, 5, 6 => 0x306008a44300ac0d7000030601a0400a1e00d70001c0601b0400a1500d70001802010028301c80d7000a2230030201002844700003060080400a0c1ec700003214180400a07c1370000306008004540ac0d70017a02010028781ac0d70000302010004300107570000306008004440344e700003060082e4100280d70000000c100281f01006600003060100d8300780d7000180201053c1e03c0d70000306008040010c02f7
  | 7, 5, 7 => 0x30601002a940c00d70000306008a4c0a0c00d700008028300ac6b03c0d7000030200a6342b0340470000306010029e807c0d70000306008029df0ac0d70015021418020100283370004500c180400a07c0d7001e700c1856010028307000030616b028d207c0d70000306008029770ac0d7000030d4080400a03406700003a48080400a0c004700003020100286b5800d70000000c080400a0104060000306008040017cc067
  | 7, 5, 8 => 0x3020101580103404700003020100046b03406700003060080400b028137000180400a53c1f03c0d700003022980400a0c0047000030600a1ec300ac0d700003060080400aa5c0d7000033c008040ef1e00d70000306008a580a0c00d70000302010028d71e00d7000035b008028300ac04700003061e2028540ac0d700003060082b8780ac0d70000306008a54300ac0d700003060080400a6c40d7000a200c08028300ac0d7
  | 7, 5, 9 => 0x306008294300ac0d7000030600804101028137000030201000430034d6700085060080282b03c0d70000306008068010c00d70000306008284300ac0d700003a6c080400a0c00d70000306008041620780d70000306008584100780d70000306008a680a0c00d7000034ec0802c0a0c00d7000030d4080400a1500d700003a64080400a0c00d70000305008040650c00d700003020101101e0340470008c00c1802010004447
  | 7, 5, 10 => 0x3020105bc0a0100670000302010005800c00d700003a7418020100280d70001c0601b0400a0c00d70000302010004541ac0d700018020100280f0342070001c0601b0400a3a00d7000032d0950400a3f40d70000306008004300ac0d700003060080400a1e0117000030201046430034047000030629c020100280d700003460100283003404700144060080400a03c0d70001813c10028300347570000306010029ee07c0d7
  | 7, 5, 11 => 0x306008040014d80d700003022a00400a01006700003214180201002a9f700003060100296207c0d700003a78080400a0c00d700003061610400a07c0d70000306008040be0780d7000180203e0283003433700003060080400a0341370000306008040c30340670008c00c18020103a8307000030400a1101f0340470000302010029df1ac0d7000030201002a850340470000302010029771ac0d7000380600806c100280d7
  | 7, 5, 12 => 0x3060080405430c0d70008c00c180681002830700003060080400a04c2170008c00c18021c50400a7000a263003020100280d7000030e818040020280d700003020100c060034047000030d4080400a0c00d700003214080400a1781370000306008041971e07a7000030400a1ec301ac0d700003060085000a0c00d70000306008a840a0c00d700003124180200a0ac0d70008c70c03060080400a70000378810028541ac0d7
  | 7, 5, 13 => 0x3a88080400a0c00d7000030200a0c02b0100670008c00c18020ae0c02b700003050080400a0c02f7000032d018020100281370000302010004301ac0d700003214180400a1ec0d7000030c8080400a01006700003061f20400a1500d7000030608a020100280d7000032156c0201002804700003060105bd6e07c0d7000a200c85020100280d70000302010294301ac0d700085020100286b03c0d70000302010284301ac0d7
  | 7, 5, 14 => 0x180204f040300780d700003062a60400a1500d7000f90c8080400a1e00d700003060c80400a3480d700003060080f80a0c033700003060080400a036a570000334c080400a0c00d70000302010028300bc07700018020100287803c0d70008c00cf0020103bc3070008b00c180080a1500d70000306010028be07c0d700003a9018020100281370008c00c080400a35c307000180201702830a8c0d70008c00c1802010028ad7
  | 7, 5, 15 => 0x18020100b80a034067000a900c080400a01006700003060080283045c0d700003060080400101006700003060080282d0340670008c060080400a03c0670000306008aa40a0c00d70000321418020102940d700003aa0080400a0c00d700003060080400a1103170018c00c18020100040d70008b00c18068010c00d700003a9c080400a0c00470000321418020102840d70008c00c1802010029cf7000035fc1802010028137
  | 7, 6, 0 => 0x18020100b80a1500d700003060080400202813700003060080282d1500d70008c060080400a1500f700003060080403030c0d70000306008abc100280d700003060082cc300ac0d700003060080400a0c2ae700018ab41b0400a0c00d700003124080400a1ac0d7000030201002830ab00d700003062ab0080a0c00d70000302010aa80a0c00d70000000c080400a0102060000321418020100040d700003040d5028301ac0d7
  | 7, 6, 1 => 0x3ac418020100280d70000305008028300ac0d700000060080400a03c136000030605b0400a1e00d700003060089280a0c00d700003060080f80a03406700003060080418d0780d70000000c23020100280d600003020101943003404700003060100047807c0d7000080402e2400a0c00d70001813c100283007c0d70000306008042b00280d700003060100d80a1e00d700003060080e40a034067000030600804197028137
  | 7, 6, 2 => 0x18020102a030034d0700003060080f80a1500d700003060c8040010c00d7000030200b004300340470006f00c08028300ac0d7000a223003020100c01e700012020100283003404700003060c8040a50c00d700003060080400a04c75700003060080e40a1500d700003061580400a110757000030201002a26034047000030200a0c02b0cc047000030600802830ac80d7000180205a0400a03c0d7000a200c080400a0c0047
  | 7, 6, 3 => 0x8c3e432020100283070000306008040771100d700003020100281e01006700003060100298d07c0d700003060080282d0c00d70008c060080400a0c00f700018020100288f03c0d700018020100288603c0d700003060080400a0c2b4700003060080400aacc0d700003020102cc301ac0d700003060081101e0ac0d70000306008158010ac0d7000030e818020100780d700003060150400a1100d700003214080400a010067
  | 7, 6, 4 => 0x32801802010028117000a2230030400a0c01f700003020102400a1100d70004c00c18020100281370000321418020102cc0d700003020c10400a1100d700018020100285d6200d7000030619b020100780d700003060010c01f0344e70000306002028011500d70008c00c180400a5dc1f700018020100294fad40d700018020100b80a0c00d70000306036028300344e700003060080400a190137000180d01002830034337
  | 7, 6, 5 => 0x31241802010028047000030600812c0a0340670000306008154010c00d700003060080e40a0c00d7000030600a1102b07c0d700018020100fc30034337000030e8180400a07c0d70001c00c1802010028137000030600802830adc0d7000f90c8080300a0c00d70008b060080043003c0d7000180201002830ad80d7000030200a0ac0d010067000180200c0283003c0d70004523003060080400a70008c00c180216b028d27
  | 7, 6, 6 => 0x30200a1502b03404700003020101101e1ac0d70000302010158011ac0d700003060080c0600ac0d700003060080400a7c00d70016700c18020100280d70008c00c180403602830700003060080f80a0c00d7000030600812c770c00d70008c060080400a53c0f70000302010028300bc047000180201002aba03c0d7000030601019030ae40d700003062b80400a0c00d70000306008041880780d70003c060080400a0c00d7
  | 7, 6, 7 => 0x306008041b90040d7000030601002830afc0d70000306008040650c02f70006f00c080400a01006700003060080400a036be700003af40802c0a0c00d70000302010029f3010067000030600812c0a1500d700003214080400a0cc047000080400a0c09203c0d7000030619b0400a07c0d700003040300781f034047000030600800430036bc70008c00c18040010c01f7000180201002830aec0d70000321414020100280d7
  | 7, 6, 8 => 0xa0060080400a03c0d70008c00c18021610400a7000030201002979034047000030400a1101f1ac0d700003560080400a0100670008c00c080400a110047000180204f0400a1e00d7000034ec08028306840d7000030600802830b080d7002c1060080400a0c00d700003060101ec300347a700003060100298807c0d70000306008208011100d7000030600804030b000d700003060a7020100281370006f00c85020100280d7
  | 7, 6, 9 => 0x34f8950400a0c00d700003060082240a1100d700003020100c0601ac0d7000030200a0c02b03404700003b140802830b100d7000030600804030078317000030601a040010c00d70017a00c1802010028137000fa00c18020010c00d700003060340400a034067000030400a35c7b0c00d700003060100080a1500d700003060080400a07c1370008c00c180201002962700003020100298d1780d7000080400a0c2c303c047
  | 7, 6, 10 => 0x3020100298103404700003060080403f034067000030201002ac903404700003b20080400a0c004700003060340400a1500d700003060cb0400a0c00d7000030201035c010c00d700003060080400ab1c0d70000306008040012b40d70000306008042c60c00d70008c00c18020105bd6e700003060080400a04c7a70000360818020100280d7000030600812c0a0c00d700018020100296003c0d7000030200200430034047
  | 7, 6, 11 => 0x3060100080a3a00d700003060100283007c3170000306008004780344e7000030600802a260ac0d7000039e835020100280d700003020100786b4c40d70000306008004300342f700018020100040f03406700003060080400a036cc70000302010029360340470000321418020101800d70008c00c1802010028be700003b2c18020100280d700003b2818020100280d7000030600804001035cf70000306008194300ac0d7
  | 7, 6, 12 => 0x18020100297703c0d700003060085acc70280d70000321418020c00280d700003061580403007875700018020100285d034067000030601065c7b0c07a700018020100045403c0d70018b00c080400a0c00d7000030600800430b100d700003060085440a138067000030609f0201002813700003060080300a2f80d700003060108cc3007c0d7000a2230030201002878700003060080403f1500d70001206008028300ac0d7
  | 7, 6, 13 => 0x3020101e01e0340470008c00c180201000478700003060080401e03406700003060085440a1504e70000306015040300780d7000080400a6340f03404700003060340400a0c00d700003060080400a2500670018c00c080400a034047000030400a07c6b4c40d70001802010029df03c0d70008c0600813c100283070001806c1002830034e57001cb23003060080400a7000033c0080400a0100670008b0600805c0a1100d7
  | 7, 6, 14 => 0x32d0950400a1100d7000030201002a261ac0d7000030609f0e4640c00d7000030600804017028137000180400a1ec3003c0d7000032541002830b3c0d70000306008040770c094700003214080400a034047000180201002830b0ece70016c020100283003c047000030201002830b340d700018788100285403c0d70000302010194301ac0d700018020100285d1500d700003021512400a0c04e7000a2020100283003c0d7
  | 7, 6, 15 => 0x3060670080a034067000030200b004301ac0d700003060080412a0280d70000306008004309e00d7000180201002ad103c0d70000321418020101940d70000306008028300ac2f70000302010240300780d70001202010028301ac0d700018020102943003c0d700003020c1040300780d70000306008040540780d700003060100287bb400d700018020102843003c0d700003060080400a150947000030201002992034047
  | 7, 7, 0 => 0x321418020100041370000306008029f30ac06700003060100057707c0d70008c00c18020100298d700003060080400ab4c0d7000030400a1e01f03404700003060890283003475700003060100281f03406700003060300782b07c0d70000306014020010c00d70000000c080400101006600003060080400ab480d7000f90c808040010c00d7000030200a0c02b01075700003060082bcef0c00d700018020100043003c0d7
  | 7, 7, 1 => 0x32d09512c0a0c00d7000030e018020100280d700018020100285d0c00d7000030609f040641100d70004500c18020100040d700003060085ac013480d700003060670080a1500d700003060085440a0c04e700003214180200b0040d7000180201002830b500d70008c00c18020010c04e700003060101dc3007c0d70001221418020100280d700003060080423a0c00d700003060085aca53480d7000030501a0400a0c00d7
  | 7, 7, 2 => 0x321418020103240d700003060100d8010c00d700003060080400a0c094700018020100054f03c0d70000306008040e80780d70008c00c180200a1102b7000180201002878b5c0d70008c00c3a060080400a7000030200a0ac6b034067000030600800430036d6700003040900283007c0d70001802010b540a0c00d700003320100283003404700049060080400a03c0d700003304100283007c0d700003060100285407c0d7
  | 7, 7, 3 => 0x80400a0c00f0100670008c00c18878080400a700003020100298d2480d700003060080404d0040d7000030200a1502b1ac0d70008c00c1866c080400a70008c00c080403007804700003060080400a1e0317000030201002830012d9700003020710400a01006700003061580400a1d420700003b6018020100280d70000302010028301ac2f7000030200a0c02b034d67000034ec18020100281370000306008004301cc0d7
  | 7, 7, 4 => 0x6f00c080400a0c0d6700003214080400a0107570000306008224300780d70008c00c180201002988700003060100080a3d80d70000306010028e807c0d700003060080400a0c2de700003060670080a0c00d70000321418020100282f70000306008042dd0c00d7000030201002adc4c40d70000321418020100295e70000302010029f31ac067000030601002830886db7002da00c18020010c00d700003040300781f1ac0d7
  | 7, 7, 5 => 0x30601b0e40a0c00d700018020100294f1e00d70008c00c080400a1106b7002e1060080400a0c00d700018020102cc3003c0d70000306008040015880d70000306008042e01e00d70000306008584100040d700003060080414f0780d700003214180401e07c0d7000a906008040a81100d70000306008029360ac0d700003060820043007c0d700003062df0400a0c00d700003020100044403404700003060100283007c0d7
  | 7, 7, 6 => 0x3060890283007c0d70000306008040bf0040d70000302002004301ac0d7002e500c18b901002830700003061580400a1e0757000030200a0c02b1ac0d70000000c4902010028046000030201002854b8c0d7000032d0a0020100280d700003060080400a034a670000306008040371100d700018020100b8b10c00d70008b0600805c0a17c0d70000302010028303400470008c00c100283007c047000030201002ae2034047
  | 7, 7, 7 => 0x306008042e90280d70000302010ba00a01006700003b9c18020100280d700003060080282b01006700003060081e01e0ac0d70000306008040ae1100d700003060150400a1e00d700003214080400a034d670000306008040012f80d7002e6060080400a0c00d70018c00c180200a0ac0d7000080400a0c00f0cc04700003060100294f07c0d700003020103a8300340470000013003060080400a600014020100283003c0d7
  | 7, 7, 8 => 0x3060080400a0345370000302010028041c0067000030681002830034047000034f810028300353d700018020101101e03c0d700018020101580103c0d70008b0600805c300780d70000306008040771e00d70000302010029361ac0d7000080400a2a0300cc0470000321418020020040d700003060080415f0780d700003060c80416f0280d7001cb28803020100280d70006f020100283003c0d700003214180200a0ac0d7
  | 7, 7, 9 => 0x302010028ad03404700018022ec0400a0c00d700003060082bc0a1100d700003020ae0c02b03404700018bac080400a0c00d7000030201002830b8c0d7000030600812c0a3f40d700003060083d0100280d700003020102400a1e00d7000180204f040a10c00d700018020100280f034f3700003060080400aba80d70008b00c080400a01006700003020c10400a1e00d700003060083980a0c00d700003060080400a110137
  | 7, 7, 10 => 0x8c00c080400a1ad317000080400a03c0d01006700003062f00400a0c00d70000306008bbc0a0c00d7000180201002aee03c0d700003214080405e0780d700003060080300a0c031700003020100280d011cf7000032d095040300780d7000030600a1e02b07c0d7000180204f040010c00d700003060f5020100280d7000032d0950400a0c0947000030601a040650c00d70000306008040b11100d7000030201002aed0c00d7
  | 7, 7, 11 => 0x2f40601b0400a0c00d7000035b0080400a63404700003020100286b0100670000306010bcc3007c0d700003020101e01e1ac0d7000030600202830bc80d70000306008040f60780d7000030600b0080a1500d70000306008234010c00d7000180400a1101f03c0d70018c00c080400a1ac0d70000306008bc40a0c00d70008b060170283007c0d70000380018020100280d700018021bd05c0a0c00d700003060100295f07c0d7
  | 7, 7, 12 => 0x180201002af903c0d700003060080400abe00d7000080400a1500f034047000030201002830010d6700018020100c06003c0d700003060080400abdc0d700003060100080a3f40d7000180201002830bd80d700003060c8028300ac0d70000306008bd4100280d70000306008042050280d700003214080400a1ac0d700074060080400a0c00d700003060085ac100281370000829010028300340470000376018020100280d7
  | 7, 7, 13 => 0x8c00c180541002830700003060080400abfc0d700018022fe0400a0c00d700003060080400a9040d700003020100280f010067000180201002830bf40d70000306008040016340d700003060670080a3d80d7002fc00c18020100281370000306010bec640c00d700003060080400abe80d70017a0e018020100280d70000306008208011e00d700003214100285e07c0d70001802010028fb03c0d7000036dc18020010c00d7
  | 7, 7, 14 => 0x30601040c0a0c00d700018020100b80a3280d7000a223003020100043070014702010028300354670000302010028a80100670008c00c18020101dc307000034ec0802c0a1100d70001802010c0830c040d7000030400a1e01f1ac0d700003060101580a07c0d7000030201065c300107a70000306010028f607c0d70008c00c080400a1e00470008c00c18020100280670008c00c18020300782b700018c00080400a0c00d7
  | 7, 7, 15 => 0x332010028301ac0d7000030600802a0e0c04e70001c0601b0400a1100d70008c00c0804090028307000033080802c0a0c00d700003060080400a6a40d70008b00c1802001034067000030601a0400a0c02f700003060082240a1e00d7000030201052c300354a70000306008004440ac0d700003060080300a0340670008c00c08304100283070008c00c1802010028547000030e818020100040d700003060150300a0c00d7
  | 7, 8, 0 => 0x3060080300a1500d700000060080f80a0c0336000030619b020100040d70000000c180201002813600003214080400a04c04700003060100287b6200d7000030400a5dc1f0340470000306008040f80c00d70022f0600802830c100d70008c00c18028300ac1f70000806c10028300cc04700003060080400ac0c0d7000030201002801010067000080400a0c00f034047000030d4080f80a0c00d700003060080400133c0d7
  | 7, 8, 1 => 0x18c23003060080401e7000180201002a2603c0d70000306008040016200d700003060083a8300ac0d7000030d4080400a1100d700003020100298d01006700003060080400a3f00d70008c00c08040300786b70004500c080400a03404700018020101943003c0d7000030216b028d20340470000321418320100280d7000030600804001c140d70000302010028920340670008b00c18020011500d70000306008168100280d7
  | 7, 8, 2 => 0x3061f2028306940d700003060080400a0c30970008c00c85060080401e7000180200b0043003c0d70008c00c18020820043070008c00c18020100283070000306008c200a0c00d700003060080400a8700d70000302010028921500d7000030403602830034047000080400a53c0f0340470008c00c1802010028e870000000c14020010c00d600003063070400a0c00d700003020100280452806700003060080400ac180d7
  | 7, 8, 3 => 0x30601a028300ac0d70008b0600805c0a1e00d700003060080400a6e00d7000030600804107028137000a9060102a03007c0d700003060080400a0c20770003806008040170280d700003060106280a07c0d700003040010c01f034047000038800802c0a0c00d700003060880400a0c00d70000306008040fd0780d700018020100286c0c00d70000302010004441ac0d7000030201002830c2804700003060080400a3f4947
  | 7, 8, 4 => 0x306008544b10c04e70000306008028ad0ac0d700003060086c00a0c00d70008b00c18020010c00d700003060100dc3007c0d70000306008041990780d700003060080400a04c4e700003060080300a0c00d7000030630e0400a1500d70030d060080400a0c00d7000030e018020100281370000306008c300a0c00d70008c00c100283007c6b700003060080043003470700003c2c080400a0c00d700150060080400a0cc067
  | 7, 8, 5 => 0x3060080400aae80d700003060080400a0c10b70000306008040300781370000302010c44301ac0d70008c00c1802089028307000032d0950400a1e00d700150060080400a150337000030c8080400a0c031700003061e20201002813700003060080282b035cf70000306008c40100280d70000306008738300ac0d700003060080400ac3c0d70018c23003060100281f7000033c0083bc300ac0d7000030200a35c300ac0d7
  | 7, 8, 6 => 0x302010028302480d70014c00c18020010c00d7000180200a5743003c0d70000306008043130c00d700003060082bc300780d700003c48080400a0c00d700003060080404430c0d70000302010029620340470000306010028fd07c0d700003021610400a03404700003020103a8301ac0d700003020100298d0cc0470008c00c18020100294f7000180200a0ac0f0340670008c00c85060100281f7000030627e0283007c0d7
  | 7, 8, 7 => 0x306008040dd1500d700003060080400a0c316700018040300781f03c0d70000321418020103a80d70000306810028301ac0d7000180200a1502b03c0d7000080400a0c00f0107570006f00d6c0201002830700003060100299907c0d700018020100283003c2f70000306008040010c03170006f00c080400a6340d700003060080400ac540d70000306314020100280d700003060102b83007c0d7000030201b0400a010067
  | 7, 8, 8 => 0x30201002830b0c0470000328018020100280d700003020100046b4c40d70008c00c180200a1e02b700003060af0283007c0d7000030d4340400a0c00d70000302010028ad1ac0d700003020ae0c02b1ac0d70000302010028be0340470001802010c5ca80c00d700003060100283007c13700003060080400a4140d7000030609f040641e00d70001802010029f303c0670000302010029f803404700003020105bd6e034047
  | 7, 8, 9 => 0x3060080400a04ca6700003060080282d1100d70008c060080400a1100f700003a28180400a07c0d70008c22c1802017028307000080400a1ac0f034067000030601002830c640d70008c00c18020100295f7000030627c0400a0c07570000306318020100280d700003020100286b035cf700003060085840b0040d700003060102c43007c0d700150060080400a0c03370000321418068100280d7000030600865c300ac7a7
  | 7, 8, 10 => 0x30631b0400a0c00d7000034ec0802c300780d7000030d4080403f0c00d70001802017028300cc4e7000080400a0c00f034d67000033c085020103bc0d7000030201002830c6804700003214080400a35c0d700003060080400a5800d700003060100287b0340670000321418020ae0ac0d7000035b0080400a01006700018020100b80a1100d70000306158040a10c075700003060080400a0c5167000a200c080400a034067
  | 7, 8, 11 => 0x8c00c85020100285e7000035b0080400a15004700003060080400a4501370008c00cb4254100283070000813c1002830034047000030600802830c744e7000a200c080400a1500d700003020100298d0371c700018020020043003c0d70000306008040a50340670000000c080282b010066000080400a1506b03c0d7000f90c808028300ac0d70000306008040a1034067000180200a0c02b03c0d70000306158040010c0757
  | 7, 8, 12 => 0x4500c180200a0ac0d700003c801802010028307000030631f0400a0c00d7000030201002830a340d70020b00c18020100280d700003060100287d0c00d70001c0601b040300780d7000a906008040a81e00d7000030601002830c780d700003020100047803404700003060080400103406700003060100287b1500d700003214180200a0ac13700003060080e40a1100d70000306015040010c00d7000030600a5dc2b07c0d7
  | 7, 8, 13 => 0x3060080f8460c00d7000034ec0b0283007c0d70006f00c080400a0c00670000306008040371e00d7000030600804030c880d700018020100293603c0d70000306008040a51500d700003021510400a010067000030201065c301ac7a70008c00c080400a1e06b70008c00c18020101580a700003020c1040a10c00d70000306008040a11500d700018c841b0400a0c00d70008c00c1802010028f6700003060080f80a1100d7
  | 7, 8, 14 => 0x3060080400a5dc0d7000030d408040300780d700003061960080a0c00d70008c00c1827c10190307000030609f0406423c0d70000306036028300ac0d7000180200a53c2b03c0d70000302010240010c00d700003c9018020100280d700018020100b80a0c04e700003060080404a0780d7000030201002b231ac0d700003020c1040010c00d70000306008040011500d700003060080400a0c29f700003060080401e034137
  | 7, 8, 15 => 0x3020010c00d0104e7000035b0080400a0c00470000306008040ae1e00d70000306008042950c00d7001470c8080400a0c00d70000319c080400a010067000a200c080400a0c00d7000080400a0c06b03c0d70008b06008028304fc0d700003020100298d03404700003060080400a04d00700003060080400a77c0d70008b00c18020560040d700003060080400ac940d700003214180201065c7a700003060010c02b07c0d7
  | 7, 9, 0 => 0x4500c080400a1ac0d7000030216b028d21ac0d700003060100284a07c0d700018020100280f01006700018020101e01e03c0d700003060100281f03413700003060100d80a4d80d70018c060080400a03c0d700018020102a030ca80d700003063290400a0c00d70032800c1802010c9c30700003214080400a1ac13700003060100287b0c00d7000030400a5dc1f1ac0d700003020950400a0100670001802326028309e00d7
  | 7, 9, 1 => 0x306008cb40a0c00d700003060082bc0a1e00d7000030201002830cb00d7000030600812c0a1100d70000306008029620ac0d700003060085840a0ac0d7000f900c18020100281370000306008040013a00d7000030d4100283007c0d700003060080400ab440d700003060080400a1e0137000030200a1102b034047000030e8080400a034047000f921432020100280d700085060080400a03c0d7000030600802830cac0d7
  | 7, 9, 2 => 0x30632f0080a0c00d700003040010c01f1ac0d70000306008cb8010c00d70008b00c18020301800d7000030613e0400a0c07570000321418020590280d70008c2a418020102a03070000366c080400a0340470008c00c18020106280a70008c00c08040010c00470000306008040b30340670000306008041100340670000304036028301ac0d7000080400a53c6b03c0d70000306008040b11e00d70006f00c080400a0c0337
  | 7, 9, 3 => 0x306008028520c00d700003060080400acc80d70008c00c18020100dc307000030611e0400a0c00d70000321418040360280d70000312418020100280d7002fc0e018020100280d700003063310400a0c00d70011c0601b0400a0c00d700003060080400a9ec0d70000306008224a10c00d700003060085bd6e0ac0d7000180400a1e01f03c0d700003060103540a0c00d70001806c1002830cc00d70000000c18020010c02f6
  | 7, 9, 4 => 0x3050080400a03406700003063360400a0c00d700003060080400153c0d7000f90201002830cd40d700003214180400107c0d7000080400a0c00f6780d70000305008028010c00d7000030201002830cd00d700003060340f80a0c00d70000306008040b31500d70000306008224010c00d700003060081d8100281370000306008028be0ac0d7000030201002988034047000030601b168100280d7000030201002830ccc047
  | 7, 9, 5 => 0x306201028300ac0d700003060100c0c307c0d700003060082c4300344e70000306008cdc010c00d70000306008030370c00d70000302010029621ac0d7000180200a1742d0c00d700003021610400a1ac0d700003060081681002813700018021510b80a0c04e700003060086f40a0c04e70000319810028300340470008c00c1802010028fd700018320100283003c0d700003020100283301006700003061210400a0c00d7
  | 7, 9, 6 => 0x180204f028300ac0d700018020100b8300780d700003020100283048c0d700003060080b4300780d70008c06008040300780f700003020100298d010757000030616b3200a3480d70000302010028540cc04700003020100285e034137000034ec0802c0a1e00d70008c00c180201002999700003050080400a1500d700003060340400a1100d700003060080f83f0c00d70008c00c18020102b83070006f00c080400a034067
  | 7, 9, 7 => 0x30233c0400a0c00d70008c00c18020af0283070000302010028be1ac0d70001c0601b0400a1e00d7000030601a0400a4940d700003060080403f1100d7000030201002830cec0d70000306008004780ac0d70004500c1802010028047000030201002830010637000030601002830ce80d70006f00c080400a1500d700003060080282bce40d700003020105bd6e1ac0d700003060080400a2480670000306010ce03007c0d7
  | 7, 9, 8 => 0x30201002830d080d70008c060100283007c0f7000030600804030d040d700340060080400a0c00d7000180201002b3f03c0d700003060080e4300780d700003060080400a0c33e70000302010028308080d70000302010028300c404700003214183f8100280d700018020100044403c0d70008b0600805c010c00d70008c00c18020102c4307000030600820810028137000030201002b3d03404700003060080400157c0d7
  | 7, 9, 9 => 0x32d095040010c00d70000302010028300cc04700003020100283003407700018020100285d1100d7000030d4080400a1e00d700003063450400a0c00d700003060080406003406700003050080400a0c00d7000ff21418020100280d700018020100280f4740d700003060085440a1104e7003440601002830d0c0d700003060080f8300780d7000180402e0283007c0d70014702010028300cc047000030600a0b43007c0d7
  | 7, 9, 10 => 0x3060080400a110947000930c8080400a0c00d700018020103a83003c0d7000034a0080400a0c00d70006f00c080400a0c00d70000813c10028301ac0d700003d2018020100280d7000038ec18020100280d7000030201002c0a010067000030201002830013477000037a4180201002813700003060080400a0352070000321408040011780d700003060080298d0ac0d7000030625f0080a0c00d70000306008d180a0c00d7
  | 7, 9, 11 => 0x3061180400a0c00d700003060080400a034f37000030603e0283007c0d7000030e8180200a0ac0d700003060088a8010c00d700003060080434a0c00d7000030201065cd70c07a70000302071028300347070000306008040541800d7000a2230030200a0c02b7000cd00c18020100283070000306008040440780d70000302010004781ac0d700003060390283007c0d7000030601002854d240d70000306008040013d80d7
  | 7, 9, 12 => 0x30619b0200a0ac0d700003020300782b0340470008c00c18020010c02b700003054100283003404700003060670080a1100d7000180c8150400a0c00d700003060080400ad300d700003060080400abb80d70034b00c18020100283070000306010008540780d7000030600800430a8c0d700018068100283003c0d70000356010028300107570008c00d3b0200b028307000850600813c100280d70000306008041190c00d7
  | 7, 9, 13 => 0x3060080407830c0d70000360818020100780d7000030634e0400a0c00d700003020100298d1ac0d7000030600812c300780d700003060080400a034687000180201002830d340d700003060100284407c0d7000f0020103bc3003c0d70008c0701806c10028307000030600812c0a0c0947000080400a35c3003c0d70001802010028ad03c0d700018020ae0c02b03c0d700003022e40400a0c004700003020100280d010067
  | 7, 9, 14 => 0x306008d480a0c00d70008c00c18020100281370000306008040650340670000306008029880ac0d7000030201052c0a01006700003060340403f0c00d700003020010c06b0344e70000390c080400a0c00d700003060080400a58013700003060080400a4980d70001802010d443003c0d7000030601002977d400d700003020101dc3003404700018020109700a0c03370000306008d3c0a0c00d700018020100280f035cf7
  | 7, 9, 15 => 0xa26308c00c080400a700003028300ac1f03404700003021bb004301ac0d7000032d0080400a010067000030200a1102b1ac0d70008c00c3502010028307000030e8080400a1ac0d70000306008640010c00d700003060080400a3ec0d7000030d4080400a2180d70014700c080400a01006700003060080400abe40d70008c00c18020100284a70000306008910100280d70000321418021070040d7000030201002854034047
  | 7, 10, 0 => 0xa223003214080400a70008c00c180201002b577000030600802830d5abc700003608180400a07c0d7000030600802c010340670000302010028308840470000306008040651500d7000030600804030d540d70000302010028044f4067000030604b0283007c0d70008b0500805c0a0c00d700012060080400a03406700018d501002830d4c0d700003060100080a0c094700003060080400a3481370000321418020010344e7
  | 7, 10, 1 => 0x3060080400ad640d70006f00c080400a0c0757001de060080400a03c0d700018020100b80a1e00d700012060080400a1500d7000180201065c3003c7a700003060080282d1e00d70008c060080400a1e00f700003060083000a0c00d70000366c080400a1ac0d700003060100285463c0d70008c00c08040010c06b7000030601002ac707c0d70001206008040770c00d700003060080400ad600d700003060080401e4c40d7
  | 7, 10, 2 => 0x8c00c85060080400170000302082004300340470000302010029881ac0d700003020100080a0100670000302010028300340470000306008d780a0c00d700003060080400ad740d70000302010028e80340470000306008d700a0c00d700003d6c18020100280d70000306034040300780d7000030600802c011500d700003060080400ad680d70000306008041910780d7000030201002a0e0c00470018c2300306008040017
  | 7, 10, 3 => 0x306008028010c02f7000030201002830894d6700003060080400a0c0de700003060080e40a1e00d70000306008040a16640d700003060100281f4c40d70000306008028300ac3170000306008d840a0c00d7000030201002a251ac0670000306008040013f40d700360a9c1802010028307000180201078c3003c0d7000320201002830d7c0d7000030201065c0a01006700003020100298d04c04700003214080401e034047
  | 7, 10, 4 => 0x3060100781f034067000030628702010028067000030601002830d8c0d70000302010028041d4067000030601002830d880d700003060100299107c0d7001c900c18020010c00d700003060080405f0780d700085060080400a03c13700003060080f80a1e00d7000180400a5dc1f03c0d700003060080400a0bc0670000306008040016640d70008c00c18020100c0c3700000020100280f010066000034ac18020100280d7
  | 7, 10, 5 => 0x45060080400a03c0d7000180202e028300344e70018c00c1802010028067000180216b028d203c0d700003063650400a0c00d70000306008040010c0137000030208902830034047000032150f020100280d70000306008d900a0c00d700003060080400a8980d7
  | 8, 0, 0 => 0x35b018020100280d01a00000de20201002830034048000a900c18020100284403600000c1802010d9c0a1500d80000306008043020283003600000c080400ab70301ac0d80000302010028300340413a00000c18023660400a0c00d800003060080400a0c2c3036000060080400a1903003c0d80000306008028301102b03600000c3a060080400a0c00d80000000c180200b00430035c0000c180c8080400a1100d80000306010028300ac1f03600000012060080400a0c00d7
  | 8, 0, 1 => 0x306010028305b81f03600000003060080400a0c02f700003060080400ada47803600000c1802010cb80a0c00d8000030600806c100283003600000d6c060080400a1500d8000030600806c10028e803600000c180216b028300ac0d80000000c180200a0ac0d019c0000d8206032020100280d80000306008208100043003600000c1802010da00a0c00d80001c060080400a0c00f03600000c1802010028300371a8000030619b020100283003600000c1802010028308880d8
  | 8, 0, 2 => 0x306008cdc100283003600000c180201031c0a0c00d80000302151040900283003600000c1802010da80a0c00d80000306008544100285403600000c180201002830d0c0d8000030600813c100283003600000c85060080400a1100d80000306008040890283003600000003060080400a7cc0670000306008043670283003600000003060100c01e07c0d70000306008544100280d01a0000000306008028540ac0d70000000c080400a0c0041d5c0000c080400a0c0441ac0d8
  | 8, 0, 3 => 0xc080400a0c00d359c0000c080400a0c06b85c0d80015000c18020100287803600000c18020950400a0340680017a060080400a0c00f03600000cf006008040ef0c00d800003060080400a35c3003600000c085ac10028301ac0d8000035b018020100283003600000c1802010028ef1e00d80000023003060080400a111c0000003020100286b03406700003060080400a1101e03600000c1802010dac0a0c00d80000306067020100280d01a000060080400a0c01f03c0d8
  | 8, 0, 4 => 0x3060080416f0c01e03600000c1802010029f50c00d800003060080400aa3c3003600000c1802010db40a0c00d80000306008254100285403600000c1802010028780ac0d800003214180216b0400a0360000000306008008010c00d70000000c080400a1506b035c0007003060080400a5880d80000306067020100285403600023003060080400a0c05e8000030636c02010028300360000000306008028300ac0d700018020100283003c0d1ea0002888c00c080400a0c00d8
  | 8, 0, 5 => 0x306008dc01002830036000ca003060080400a0c00d80001c0600806c100283003600000c180201002830ccc0d80000388018020100043003600000c1802010004303480d80001827c080400a0c00f036000dbc03060080400a0c00d800003060080400a7cc44036000bf00321418020100280d80000000c180201002936035c0000c1802010db80a1e00d80000302010028301ad3103600000c18021510400a0c00d80008c00c18020100043003600022c180201005c0a0c00d8
  | 8, 0, 6 => 0x15000c18020100288603600000c180222a0400a0c00d80008c00c1802010028ef0c20000018c00c18020100280d700003061e20200a0c02b03600000c18dc8080400a1e00d8000030616b320100283003600000c180c808040300780d80000306008254100283003600000c18560080400a1100d800003060080400a0343301a0000000302010028301ac0d70000306008028300ac0d13a00000f71060080400a0c00d80000306067020100283003600000c180416f0283007c0d8
  | 8, 0, 7 => 0x3060320400a0c01f03600000c1802010dcc0a0c00d80008c00c1802010028300ae00000c180201002830034638000a900c18020100c01e03600000c180201002830a8c0d800003060080400a1500d0ce0000000321418020100280d7000180201005c0a0c00f03600000003060080400a010067000f900c080400a0c00d0120000000306008040780780d70008c54003060080400a0c20003e4180c8080400a0c00d800003060080400a0c21503600000c080400a0c078034048
  | 8, 0, 8 => 0xc183201002830035c0000c85060080400a0344e8000030600802c0a0043003600000c18020100283003433800003021bb0400a0c06b03600000c180201002830b5c0d80000321438060080400a03600000c18021900400a0c00d800003060080400a0c2250360002a403060100283007c0d80000306008041970298803600000de202010028301ac0d800003214180201041c0a03600000003060100287807c0d70000302010028301ac0d13a00000c180201002830034318
  | 8, 0, 9 => 0x230030600804030079c0000c180201002844035cf80000306008a98100283003600023003060080400a0c16e80008b00c18020020283003600000c18023760400a0c00d800003060080400a1100d01200000c8506008040300780d800003061f2020100283003600000c85061e2020100280d80000306008043750283003600000cf0060080400a1100d80000306374020100283003600000c180201002c0a03406800003060080400a0c00dd1e0004ec18020100283003c0d8
  | 8, 0, 10 => 0x1c900c1802010028300360000008c00c180400a0c01f70000306010028300781f03600000c1802010c5c0a0c00d8000030606702010028f60360000000306008040011100d700003060080400a53c3003600000c85060100283007c0d80000306008b90100283003600000c180201002830c100d800003060080416f0287803600000c0820810028300340480022f00c180200a0c02b03600000c18560100283003475800003060080400a0c2f203600000c180201002c0a1500d8
  | 8, 0, 11 => 0x32d018020100285403600000c1856008040300780d8000032141802010029140360003e40306008028300ac0d80000306008028301e02b03600000cb406008040770c00d800003060080400a0c2210360000000306008040ea0c00d70000306032020100287803600000cb4060080400a0340680000306008040af0283003600000c180201002c0a0c00d80000306008041f30c01e03600000c1802010004301780d80026f00c18020100283003600000c180201002830ddc0d8
  | 8, 0, 12 => 0xc18020100280d73dc00000033c008040ef0c00d70000000c080400a35c30035c0000003060080400a2b40d70000000c18020ae0c02b035c0023003060080416f0283080000306008041970280d01a00000c18020100080a03406800003060080080a0043003600000e46060080400a0c00d80000306010029f30c01f03600000c180201002a0e0c00d80008c00ea7060080400a0c20002a403060080400a1e00d80000000c180681002830035c00060080400a0c04403c0d8
  | 8, 0, 13 => 0xf900c080400a0c06b03600000c18020100280d1d406800003de018020100283003600000c080400a0c0781ac0d80000306008040560283003600000e5502010028301ac0d80000306008041970285403600000c18020100080a1500d8000034ec080400b02830036000060085ac100283003c0d800000060080400a03c0d019c0000c18560100283007c0d80015000c18020100043003600000c180201052c0a0c00d800003060085901002830036000230030201002830034048
  | 8, 0, 14 => 0x3060080400a1500d1d60002300306032020100283080000321418020100287803600000c18de8080400a0c00d8000035fc18020100283003600000c1802010028300353d8000a223003060080400a0c200000018020100285403c0d700003060080400a0c32a03600000c1802010004300ac0d800003a9018020100283003600000cb4060080400a0c00d800018020100283003eb503600000c1802010de40a0c00d80000302010028303480d01200051c03060080400a0c00d8
  | 8, 0, 15 => 0x8b00c18020100284403600000c1802010028641500d80008c2a403060080400a0c200000c18020100080a0c00d80000306008040300780d01200000c1802082028300ac0d800003060080400a1137b03600000c1806c950400a0c00d80036000c1802010028300360000000306008041970c07a70000306008544102c4300360000008c00c1802010028787000033c018020100c01e03600000c1802010028780780d800003060080400a1900d01a0003e40321418020100280d8
  | 8, 1, 0 => 0x3214180205a0400a03600000c1802010028441ac0d8000030610f020100283003600000003214180201002813700003060080400a0c00d1d600000003060100297707c0d700003060080418a0283003600000cf0060100283007c0d80001c00c18020100285403600000c18020340400a0c00d800000000030201002804019800000f90c8080400a0c00d70037c00c18020100283003600000018020100283003c0d70001c00c18020100280d01a00000c180201065c0a0c00d8
  | 8, 1, 1 => 0x306008df4100283003600000c18560080400a1e00d800003060080400a07c0d01a00023003214180201002830800003060080400a1100f03600000003060100d80a0c00d70008b00c18020170283003600000018020100294f03c0d700003020820400a0c06b0360006308c00c1802010028308000035b018020100284a0360002300306287020100283080000011403060080400a035c0000003060085ac0a3480d700003060080400a7cc7803600000c180400a0c01f034048
  | 8, 1, 2 => 0x8c00c180200a0c02b0360005e803060080400a1500d800003060080400a1501f03600000c1802010028309ac0d800018788080400a0c00f03600000c18020100280d1e806800003060080400a0c31d03600007003060080400a0c00d800003060080400a2a044036000060080400a0c00f0344e80000321418020820400a03600023003060080400a0c01e8000180201005c0a0c00d0ce0005e803060080400a0340680008c00c18020107200a0c200000003060100043007c0d7
  | 8, 1, 3 => 0x30609f020100280d01a00000c080400a0c05e034048000030637f020100283003600000c1802010028300366580000306008028303482b03600000c18020100286b4c40d800003060080400a0b43003600000c1802010028540347a80000000c180201002962035c0000de921418020100280d80000000c18021610400a035c0000c180201002830df80d800018020100283003e0c03600000c18658080400a0c00d80000000c080400a1100d011c0000c1802010028011100d8
  | 8, 1, 4 => 0x3060080400a0c00db6e0002300302010028301ac0d8000033c01802010028780360005e803060080400a0c00d8000030609f020100285403600000003060080400a2f80d70000306008040390283003600000c18020100283007c0d80008b00c18020100285f03600000c1819c080080a0c00d800003060080416f0043003600000003060080416f5b80d700003060080400a0c1a503600023003060080400a7cc30800003060080400a0c1a103600000c93060080400a0c00d8
  | 8, 1, 5 => 0x302010029f30c092036000e0c03060080400a1500d800003060082b80a0c02b0360002300321418020100280d80038200c18020100283003600000c080400a0c0d21ac0d800003060080403007b8103600000c85060080400a5800d8000030600804380028300360006308c00c18020100280d80000306008040170280d01a00000c18cbc080400a0c00d800003062ad020100283003600000c1802010028780340480008c00c18560080400a0c200000c18020100f80a0c00d8
  | 8, 1, 6 => 0x32141802010028d203600000c080400a0c00d0114680000000c180201000478035c00540030201002830034048000030600806c100284403600000c18020104880a0c00d80000302010028ef0c00d012000e1003060080400a0c00d800003060080401702854036000000180204f0400a0c00d7000030600804090028300360002a40306008040a80c00d80008b00c18020100c01e03600000c180c808040010c00d80000306008304100283003600000c1802010028309740d8
  | 8, 1, 7 => 0x306386020100283003600000c18023850400a0c00d8000034ec18020100280d01a00006008544100b80a0c00d800003060080404b0283003600022c03060100283007c0d800003060086f4100283003600000c1802010028306f00d8000032d01802010028fd03600000c18020100c01e1ac0d80000302010028300ac0d01200000c180201002830034138000a900c18020100043003600000c1827c080400a0c00d8000030619a020100283003600000c180201002830035b68
  | 8, 1, 8 => 0x3060100283007c6b036000060080400a0c07803c0d8002e500c18020100283003600023003060080400a0c0048000034ec1802010028540360000000306008004300344e7000035b018020100284403600000c18020100c01e03c0d80000306008040170283003600000c180201002830d7c0d80008c00cf0060080400a0c200000c180200a0c02b6880d80000000c18020100298d035c0000f88060080400a0c00d80038300c18020100283003600000c180201002b870c00d8
  | 8, 1, 9 => 0x302010028301adba03600000c18023890400a0c00d800003060085441002844036000000030619b020100280d70000000c08040300780d011c000008c00c18020100043070000306008028301782b03600000c180400a0c01f03c0d80000302010028305b80d01200000c1806c100080a0c00d8000030625f020100283003600000c8506008040010c00d80000000c180200a1102b035c00000030e818020100280d7000f9060080400a0c00f036000000a22300302010028307
  | 8, 1, 10 => 0x302010028301786b03600000c1802010005f30c00d80038c00c18020100283003600000c18020950400a1100d80000000c100283007c0d011c0000c180400a0043007c0d80000000c080400a1106b035c0000c1819c080400a1100d80038b00c18020100283003600000c1802010028307100d80000000c180201002988035c0000d3b060080400a0c00d80000306008e28100283003600000c1806c10028300347580000306010028a80c01f03600000c180200b0080a0c00d8
  | 8, 1, 11 => 0x3060085ac100280d01a00000c180400a0c01fd400d800003060080400ab703003600000c1856008040010c00d80000321418020100285e03600000cb4060950400a0c00d80015000c180200a0c02b03600000c180428c0283007c0d800018020820400a0c00f03600000c180200a3bc300ac0d800003061580201028430036000070030601b0400a0c00d80008b00c18020100287803600000c0804195028301ac0d800003060089f0100283003600000c18021510400a0c04e8
  | 8, 1, 12 => 0x30601b0400a0c01f0360005400302010028301ac0d80000302010028ef0c06b03600000c18020100287803c0d80000000c080400a1ad31035c0000c1802010028440343380000306067040020283003600000c180216b0400a1500d8000030638d020100283003600000c180201002830034e5800003020105bc0a0c00d0120003e403060080400a2f80d8000030600874c100283003600000c1802010028781ac0d8000030600806c100c01e03600000003060080400a0c0317
  | 8, 1, 13 => 0x33c018020100043003600000003060080400a0340670000000c18020300782b035c0000c1802010028011e00d80000000c180541002830035c0000c180200a0c16e0ac0d80008c22c03060080400a0c20005400321418020100280d8000030c8080400a0c00d01200000c1804002028301500d80000302010028300ac6b03600000c180230e0400a0c00d8000032141802010028ef03600000003061580400a0c0757000035b018020100c01e03600000c1802010028a81e00d8
  | 8, 1, 14 => 0x8c00c1802010028301ae00000d6c060100283007c0d8001e700c18020100283003600000c1802010028307dc0d8000a900c080400a0c00d01200000c1802010004300340480000000c18020101dc30035c0023018020100283003c0d80000321418020100282b03600000c1802010028308f80d800003060080400a0c21703600000c180400a0c01fd0c0d80000360818020100283003600000c1802010028300cc4e800003060085ac1002830036000000030201002878034047
  | 8, 1, 15 => 0x8c00c18020100283003e00000c180200a004300344e80000302010028305b86b036000e3c03060080400a0c00d80005100c180201002830036000000030600a0c02b07c0d700003060080400b0284403600000c180238e0400a0c00d80001802010028303480f03600000003020102400a0c00d7000030613e0201002830036000bf003060080400a0c00d8000030609f06c100283003600000003020c10400a0c00d70000000c180201002854035c0000c1802151040300780d8
  | 8, 2, 0 => 0xc180208200430035c0000c18e44080400a0c00d80000000c180201002830035c0000c8502010028300340480000000c1802010028e8035c0000c85060080400a5b80d80000306008040300780d01a00023003060080400a2a030800003061e2020100280d01a00000c18544100283007c0d80000306008254100c01e03600000c18020100280d1380680000000c08040300786b035c0000c1819c08040300780d800003060080402e0283003600000c1802010e400a0c00d8
  | 8, 2, 1 => 0x3060950400a0c01f03600000c180201702c0a0c00d800003060080400a1ec30036000000030400a0c01f1ac0d7000030600806c100287803600000c18020100c0540780d800003060670400a0c01f03600000d55060080400a0c00d800000230030201002830011c0000c18788080400a1500d8000030600865c0a0b43003600000c080400a0c01e0340480008c00c1802010028010c200000ebd060080400a0c00d800003060080400a1500d13a0000000321418020100780d7
  | 8, 2, 2 => 0x306008028300ac0daf200000c180400a0c05407c0d8000030e018020100283003600000c1802010028305500d800003b14180200a0c02b0360007e803060080400a0340680000000c18020100294f035c0000003214180400a07c0d70000306008041070283003600000cb4060080400a1100d80000000c180208902830035c0000c18020100280d0cc40800003060100283007c0d01a00000c180201002830b3c0d800003060085bc0a0c02b036000060080400a0c00f036ce8
  | 8, 2, 3 => 0x3020105bc0a0c06b03600000c180201065c0a1100d80000306393020100283003600000d3b0600802c0a0c00d80000306008040020284403600000cb40600812c0a0c00d800003060086ec100283003600000c180c808028300ac0d80006f00c080400a0c00d01200000d6c060080400a1e00d800003e4818020100283003600000c18788080400a0c00d80000302010029f30c00d01200000c080400a0c06b9500d800003060080400a0c00d13a00000c18020100c01e034338
  | 8, 2, 4 => 0x321418020105bc0a03600000018020100284403c0d70039400c1802010004300360002a40306008028300ac0d8002f400c1802010028300360000008b0600805c0a0c00d700003060080400a0c00d82200000003060080400a57c0d700003060100283007c0d0ce00000d58020100283003404800003061900400a0c01f03600000c180201002830ae40d80000000c180200a1e02b035c003e403060080400a0c031800003060080400a0c20c03600000c180221a0400a0c00d8
  | 8, 2, 5 => 0x3060080400a1904403600000c180d4080400a0c00d8000030c8080400a0c06b03600000003214080400a1780d700003060080403007b77036000000032d0950400a0c00d70008b00c18020100043003600000c18e58080400a0c00d80001802010028301780f0360007e803060080400a0c00d800003060080400c0283003600000cb4060100080a0c00d80000306008544100287803600000c1802010028440347580000306008e541002830036000230030600806c10028308
  | 8, 2, 6 => 0xf900c18054100283003600000d5721418020100280d800003060088a81002878036000230035b018020100283080000306008028300aec40360002a40302010028301ac0d800003214180c8080400a03600000c1802010004301ac0d800003060080400a8483003600000c18020950400a1e00d80000000c080400a1e06b035c000000306008040560280d70000306067020100287803600000c180201002c300780d80000000c1802010028f6035c0000c080400a0c00d0131c8
  | 8, 2, 7 => 0x3060080400a0c00d25200000c18020100043003c0d8000030601002c0a0c01f0360002a40321418020100280d8000033c0080400a0c00d0120000008c00c180200a0c02b7000030639902010028300360008bc03060080400a0c00d80000306008028300782b03600000c1802010028300379880000306008e5c1002830036000000030609f040640c00d700003214180200a0c02b03600000c1802151028300344e8000f900c18020100280d01a00007003060080400a1100d8
  | 8, 2, 8 => 0x32d018020100c01e03600000c180201002878034338000032d018020100283025200000c8502010028301ac0d80039b00c180201002830036000060080400a0c02b03c0d800003060080400a1743003600023003060080400ac9c30800003060080400a0c33503600023003060085441002830800150060080400a0c00f03600000c180400a0c22107c0d80039a00c180201002830036000060080400a3bc3003c0d800003060100080a0c00d1d60003e403060080400a1500d8
  | 8, 2, 9 => 0x8c00c18020950400a0c200000c180201002830d240d80000306008538100283003600000c18954080400a0c00d8000002300302010028301adc0000c180239c0400a0c00d80008c00c1819c080400a0c200000c080400a0c01e1ac0d80017a00c18020100284403600000c180200a7cc300ac0d80032823003060080400a0c2000000a906008040a80c00d70000306008042390283003600000c18020100284407c0d80000000c18020106280a035c00000030201000430034047
  | 8, 2, 10 => 0x306008208100280d01a00000003060080400a3f40d700000230032141802010029c0000c1856008028300ac0d80000321418020100281e03600023003060080400a0c0068000006308c00c1802010029c0006008041970285d0c00d80008b00c14020100283003600000c1827c080e40a0c00d80000306010028640c00d1d60002a40306008040640c00d800003060080400a1100d1ea0000000306008040370c00d7000030639d02010028300360003e403060080400a0c00d8
  | 8, 2, 11 => 0x6008040300780f035c0000da0060080400a0c00d8000030609f02010028440360030600806c10028300340490000000c180201002999035c00060080400a0c16e03c0d800003020710400a0c00d01200006354020100283003c0d80008c00c1802010028301520000000306008040ae0c00d70039f00c18020100283003600000c180201065c300780d80000306008040020c01e03600000c180239e0400a0c00d8000032d0180400a0c01f03600000c18020108b80a0c00d8
  | 8, 2, 12 => 0x60100283007c0f035c0000c180201b040010c00d800003560080400a0c06b03600023003060080400a0c0338000032141802010029f303600000c180201002c0a1e00d80000000c18020102c430035c0000c18041970283007c0d80000000c18020af02830035c0000c18040020283007c0d80000306008168100283003600000c18020100c01e0347580000000c18020100283004dc0000c080400a0c06b6500d80000302010029f30c06b03600000c18020820400a1500d8
  | 8, 2, 13 => 0x8c00c18020100280d01a000e9003060080400a0c00d80000306010028640c01f036000e8c03060080400a0c00d80000306008028300ac0d01200000c18c84080400a0c00d800003e881802010028300360000700306008040300780d8000033c0180200a0c02b03600000c18020820400a0c00d80000321418560080400a03600000c180400a0c01f03475800003060080400a0c18f03600000c18e84080400a0c00d80000306008040170284403600000c18023a00400a0c00d8
  | 8, 2, 14 => 0x306008043a6028300360000001c0601b0400a0c00d700018020105bc0a0c00f03600000cb4060080400a1e00d80008c00c18020100285403600000d3b060080400a1100d80000000c18020010c02b035c0000c18e94080400a0c00d80001c00c180400a0c01f0360007248c00c18020100283080008b00c080400a0c00d01200000de9060080400a0c00d80000000d3b0200b02830035c0000d6c06008040010c00d8000030201002830034041c20002300306008b9010028308
  | 8, 2, 15 => 0x33c085060080400a036000000030d4080400a0c00d70017a00c18020100c01e03600000ca0060080400a0c00d80000306008e9c100283003600000003060080400a1280d70000306008544100043003600000003060080400a0341370000306008040300781f03600000c080400a0c06b0340480000330818020100283003600000c18020100280d1d42080000306050020100283003600000cf002010028301ac0d80008b00c18020101943003600023003060080400b028308
  | 8, 3, 0 => 0x17a00c180400a0c01f03600000e4f060080400a0c00d800000060080400a1e00f035c0000c1802095040010c00d800003060080403007ba803600047003060080400a0c00d80000000c08040010c06b035c0000c1819c08040010c00d80008c00c18020100283003600000c180201002830cc00d800003020100283003c0d01200006032020100283003c0d800003060080400a0c16003600000c180201065c0a1e00d80000321418020100280d01200000c18020100080a1e00d8
  | 8, 3, 1 => 0x306008040010c05403600000c1802002028300344e80008b00c1802010028300be000230032d018020100283080000302010028010c00d01200000c1802010bec0a0c00d8000030609f020100c01e0360000000321418020100040d700003060100283007c0d1ea00000e20060080400a0c00d8000a9060080400a0c00f03600000c18020100283003650800003060100283007c0db6e00000c1802010028780347580000306008040010c00d01a00000c080400a2a030034048
  | 8, 3, 2 => 0x8c00c18020100080a0c200000c080400a0c00d0114a80036023003060080400a0c2000ea403060080400a0c00d80001c00c18020100287803600000c180201005c300780d8000030609f0400a0c01f03600000c18964080400a03406800003020100298d0c00d012000d1003060080400a0c00d800003060080400a0c1df03600000c1802010029770c00d80000312418020100280d01a00000003060080403030c0d700003060080400a190780360003e40306008040370c00d8
  | 8, 3, 3 => 0x7c00c18020100283003600000018020100b80a0c00d70000306008eb0100283003600022c0306008028300ac0d80000000c180200a0b430035c000008c060080400a0c00f700003063ab0201002830036000060080400a0c01e03c0d800003060080400a0c3aa03600000c180216b0400a1100d800003060080400a0c00db3a00054018020100283003433800085060080400a0c00f03600000c18020102b80a0c00d80008c00c180201065c0a0c200000c180201000430034338
  | 8, 3, 4 => 0x17a00c18020100287803600000c18020109e40a0c00d800003060080400a1e01f03600023003060080400a19030800018020100283003e7803600054003060080400a0c03380000306008028300ac6b03600000c0806c1002830034048000034ec18020100c01e036000060320201b0400a0c00d80000000c180203902830035c030600806c10028010c00d90000312418020100283003600000c080400a0c06b034d680008c00c1802010028301d600000c18040170283007c0d8
  | 8, 3, 5 => 0x34ec180400a0c01f03600000003060080400a1100d700003060080400b0043003600000c18eb4080400a0c00d80000306008028300ac0f03600000c18020c80400a0c00d80008c07003060080400a0c200022c0302010028301ac0d800003060080400a1e00d1ea000060080400a7cc3003c0d800003060080427d0283003600000c320201002c0a0c00d800003060080400a0c00d18a00000c1802010028306e80d80000000c180203e02830035c0000c18964080400a0c00d8
  | 8, 3, 6 => 0xc180204b02830035c0000c18020100282b03406800003060080400a3bc5403600000c1802010838010c00d80000000c08028300ac0d011c0000c180200a004300ac0d80000306008041950283003600000c1827c080400a1e00d80000000c180400202854035c0000fae060080400a0c00d80015000c18020100280d01a00000d6c020100283003404800003060080400a3bc0d01a00022c0321418020100280d800018560080400a0c00f03600000c180200a2a0300ac0d8
  | 8, 3, 7 => 0x302010028a80c06b03600000c180200a0c3560ac0d800018023260400a0c00f0360002317a00c180201002830800003060080400a1502b03600000c08544100283003404800003060080400a1100d13a00023003060080400a0c01f800003060080400aec03003600000c080400a0c06b03c0d800003060080400a0c36903600000c1802010029d40c00d80000321418020100286b03600000c180201002830ebc0d80000000d82060080400a035c0054003060080400a1500d8
  | 8, 3, 8 => 0x15000c18020100283003600000c85060080400a2a00d80000319c080400a0c00d01200000c080400a004301ac0d80000000c180201002931035c008600302010028301ac0d8000032d018020100043003600023003060080400a0c07a80000321418020100280f03600023003060080400a0c18e800003ec818020100283003600000c18020100c0440780d80000306008040560043003600000c180201002bb11500d800003061e2020100284403600000c180201005c0a1e00d8
  | 8, 3, 9 => 0x3060085ac100c01e03600000fb5060080400a0c00d80000306010028301101f03600000003060080401e03406700003060080400a0c1e6036000060080400a0c00f0340480000000c180d01002830035c0000c180201a0400a0c00d80000302010028300340401a00000003060080400a6440d700003060080400a0c3b403600000fb3060080400a0c00d8000030601065c0a1ec300360003c018020100283003c0d800003020950400a0c00d01200000c180201002830035468
  | 8, 3, 10 => 0xc18020100fc30035c000000306008040540780d700003060080400a0c0c303600000c180222d0400a0c00d8000034ec18020100287803600000c080400a0c054034048000030600806c0a0c02b03600000c180201065c010c00d800003060080400a0c3b103600000c1802010008010c00d8000030600805c0a0c00d13a00000c1802010028300ac0d80008c00c1827c080400a0c200000003214080400a034047000030609f020100288f03600000c85060080400a0040d8
  | 8, 3, 11 => 0xc180400a1501f035c0000c080400a0c00d0cc048002e523003060080400a0c2000000030e018020100280d700000060080400a17430035c0000c18a48080400a0c00d80000000c180215102830139c0000003060080400a0344070008c00c180201005c0a0c200000c180201000430034758000030616b0400a0c01f03600000003060100281f03406700003060080400a0c1dd03600000018020100043003c0d70000000c18020100285f035c0000c1802010db80a0c00d8
  | 8, 3, 12 => 0x30600802a8f0c02b03600000c850600806c100280d800003060080400a0c09203600000c180201002830ed80d80001c00c18020100043003600083418020100283003c0d80000000c18020100c01e035c0022c030601a0400a0c00d8000030201b0400a0c06b03600000c18022980400a0c00d80000000c180201002830251c00061580204f0400a0c00d80000359818020100283003600000d6c06008028300ac0d80000306372020100283003600000c18d50080400a0c00d8
  | 8, 3, 13 => 0x306008040300780d13a0003e403060080400a1100d800003554180400a0c01f03600000c18020105bc0a1500d8000035b0080400a0c06b03600000c18022a00400a03406800003060080400a0c13f03600000fb8060080400a0c00d800003060080400a5dc1f03600000003060100283007c0d700003060085440a0c02b036000230034ec180201002830800003060080400a0c22603600000003060670080a0c00d700003063b7020100283003600000c18020105bc0a034068
  | 8, 3, 14 => 0x3060100283007d5403600000c180201002830037b980017a00c18020100043003600000c18020100283068c0d80000306008028300ac0d01a00000c18020100043007c0d800003060080400a0c25403600000c180c8080400a034068000032156c060080400a03600000c1802095028300ac0d80000306008040360283003600000c080400b028300340480000000c08028300ac6b035c0000c1819c08028300ac0d800003061e2020100c01e03600000c18021510400a4d80d8
  | 8, 3, 15 => 0x306008040550283003600022c18020100283003c0d80000306008028301502b03600000c18788100283007c0d80000306008043bb0283003600000003060080400a03420700003060080416f0283003600000fba060080400a0c00d8000a900c18020100280d01a00000c180c8080400a1500d80000000d44060080400a035c0000c180400a0c01f0344e800003021510400a0c06b03600000003214180200a0ac0d700003060085ac100287803600000ea7060080400a0c00d8
  | 8, 4, 0 => 0x14700c080400a0c00d01200028803060080400a0c00d80008c00c180201002830112000060080400a0c06b03c0d80000302010028301ac0d01a00000c18020100298d034048000030609f020100043003600000c180201002830036bc8000030201052c0a0c00d01200000c0825410028301ac0d80000306008a80100283003600000c6702010028301ac0d8000a900c18020100285403600000ec5060080400a0c00d8000030609f020102a03003600000c8506008544100280d8
  | 8, 4, 1 => 0x3bc00c18020100283003600000003060080400a1e00d70000302010028301506b03600000c85060080400a03406800003061f20200a0c02b036000060080400a0c00fd4c0d8000030201002830034044f600000d57060080400a0c00d80000306008208100284403600000c8506008254100280d80000306032020100283003600000cb402010028300340480000000c85020100286b035c0000c8506067020100280d8000035b018020100283001200000c180200a0c02b034338
  | 8, 4, 2 => 0x3060080400a1501e03600000c180200a0c02bc100d80000304818020100283003600000c080400a0c2251ac0d8000030201065c0a0c00d0120002d012060080400a0c00d800003020100080a0c00d012000060080400a2a03003c0d8000032141802010028540360003e803060080400a0c00d80000306008040170043003600023003060085ac100283080000023003060080400a019c002a403060080400a0c00d800003060080400a0780d01a00000c18020100c01e037988
  | 8, 4, 3 => 0x18c00c18020100283003600000c18ef4080400a0c00d80000321418020100280d0ce0000000306008168100280d7000030628702010028300360000000000c180201002813600003060080400a1e00d13a00000c080400a0c00d01075800003060080425c0283003600000c1802010028300342f800000020100283003c0d011c0000c1897c08040010c00d80001802010028010c00f03600000c080400a0c06b0343380000023003060080400a151c0000c18020102b8300ac0d8
  | 8, 4, 4 => 0x3060080400a7cc5403600000003060080400a23c0d70000000c180201002886035c0000c18020107200a0c00d80000302010028640c00d01200000d3b06008040010c00d8000032141802010028300360003e40306008040300780d8000030600899c100285403600000c180201002830b100d800003060080400a0c00401a00000c18020100c0780780d800003060080400aef83003600000c18788080400a1e00d8000030600802c0a0c02b03600000c1802010029f3034068
  | 8, 4, 5 => 0x30201002c0a0c06b03600000c1802010028309e00d80000356008304100283003600000c18560080400a1500d80000022c030600800430035c0000003060080300a0c00d7000f900c180400a0c01f03600000c180400a0c07807c0d8000a900c18020100295f03600006008043020283003c0d80001c00c080400a0c00d01200000c1802010028308c80d8000180201002830b0c0f03600000c18560080400a0340680008c00c1802010028440360000008c00c1802010028307
  | 8, 4, 6 => 0x8c00c18788080400a0c200000c180216b0400a3480d800003060080400aefc3003600000cb406008028300ac0d800003214180201002c0a03600000c18020100284477c0d80008c00c18020100283013a0001bc03060080400a0c00d800003060080400a7cc300360000000302010028302480d7000180201b0400a0c00f03600000c1802010028300cc0480000306067020103a83003600000c18050080400a0c00d800003b2018020100283003600000c18022670400a0c00d8
  | 8, 4, 7 => 0x3060080400a0340401a00000c180201002844ea80d80000306008040010c04403600000150060080400a0c03370000000ca0060080400a035c0000cf0060080400a0340680017a00c080400a0c00d01200000c1802082040300780d800003060080400a0c073036000060080400a0c00fc040d800003020100283007c0d01200000c18560080400a0c00d8000034ec18020102cc30036000540030d4080400a0c00d800003060080400a0c00db5a00000c18023c00400a0c00d8
  | 8, 4, 8 => 0x306008028300ac0d1d600000c180216b040a50c00d800003060820400a0c01f03600000c1802010028540340480000006008028300ac0f035c0000c18560082240a0c00d8000032d0080400a0c06b03600000c180400a0c01f63c0d8000033c018020100285403600000003060080400a5800d7000030600865c0a0c02b0360005b018020100283003c0d8002da00c18020100283003600000c080400a0c00d0107a800003060080080a0c02b0360000017a060080400a1e00d7
  | 8, 4, 9 => 0x3020100080a0c06b0360000000306008040011500d70000306008028640c02b0360003e403060080400a1e00d8000035fc85060080400a03600006008544100283003c0d800003a9085060080400a03600000c9f020100283003404800003060100283007e8b03600000c18f08080400a0c00d8000032d085060080400a036000f0403060080400a0c00d800003060085ac10004300360000000306008040010340670000306008c98100283003600000c180200a0c02ba380d8
  | 8, 4, 10 => 0x30201005c0a0c00d01200006008254100283003c0d80000321418020100080a0360000700306008028300ac0d800003063c40201002830036000000a200c080400a0c00d70000002010028301ac0f035c0006067020100283003c0d800003060080400a0c00d01200000003020100298d0340470000000c1802010029df035c0000c180201002830f0c0d80000000c180201002977035c0000cf0060080400a0c00d80000306008042480283003600000c0804197028301ac0d8
  | 8, 4, 11 => 0x30600805410028300360000000306008040a50c00d700003060080400a0c3c503600000085060080400a03c0d70000000c180201028430035c00060080400a0c00f034068000030615802010028301d60002300306008040300780d80000302010028301ac0d1d600000003060100287b0c00d700003060080400a0c00db6600000c18544100d80a0c00d800003060080400a0c00d73e00000c8506008041970280d80000000d6c0201002830011c0000003061e20400a1500d7
  | 8, 4, 12 => 0xc49060080400a035c0000c180201002830035a680008c3e403060080400a0c200054003060080f80a0c00d80008c00c1802010028301e20000700302010028301ac0d80000321418020100286403600000c180200a0c02b6940d800003060080400a0c00d34200023003060100283007c0d800003060082341002830036000060080400a0c05403c0d80000302010028640c06b03600000c85060080400a0347580000000c180201000430035c0000c18020100c0d20780d8
  | 8, 4, 13 => 0x306008040010c00d13a00054003060080400a1100d8000f900c180200c0283003600000c18020710400a0c00d80000306008042e80280d01a00000c180200a0c02b0347a80001c00c85060080400a03600000c1802010028ef1100d800003834180201002830036000060080400a0c00f0343380017a00c180200a0c02b03600000c18020820400a1e00d8000036dc18020100283003600000c180400a0c0d207c0d80000306008028300ac1f03600000d3b0201002830034048
  | 8, 4, 14 => 0x3020100283007c6b0360000000306008040b30c00d70008b00c18020100280d01a00000c1802010028440ac0d800003063c9020100283003600000c1802010028300107580034400c180400a0c01f03600000c18f20080400a0c00d800003063c7020100283003600022c0306008028010c00d80000321418020100283004e00000c180400a5dc3007c0d800003061e202010004300360000000302010028300100670001802010028a80c00d0ce000f1803060080400a0c00d8
  | 8, 4, 15 => 0x306008042e802830036000060080400b0283003c0d80008c00c18020820400a0c20000000302010028300cc04700003062ab020100283003600000003050080400a0c00d70017a00c85060080400a03600000c180201002830034d680000328018020100287803600000c85060080400a07c0d80000302010028301ac0d1ea00000c18020100286b0340680008b00c180201002854036000060080400a53c3003c0d80017a00c080400a0c06b03600000c1827c08028300ac0d8
  | 8, 5, 0 => 0x3063ca020100283003600000c9f02010028301ac0d80000306008584100283003600000c1802010028300347080000306008041970c00d1ea0000000306008040440780d70000000c180201015801035c0023003060080400a1e00d800003060080400a0c38103600000c080400a0c04403404800003060080400a03c0d01a0000006f00c080400a0c00d7000030600805c0a0c02b03600000c85060080400a0347a80039400c18020100283003600000c1802010028541ac0d8
  | 8, 5, 1 => 0x14c00c18020100283003600000003020100280d01006700003060080400a2a0540360000600806c100283003433800003060080400a1122603600000c180201002801034068000032141827c080400a036000f2c03060080400a0c00d80000306008040301781e03600000c0804197028d70c00d800003060080400a1500f03600000c180201002844ed80d80015000c180d0100283003600000c1802010028a80340680008b00c18020100283003600000c18560080400a6640d8
  | 8, 5, 2 => 0x34f8080400a0c00d01200000c180201002830d4c0d80000306010028301781f0360000000302010028540340470000000c18020100c060035c0000cb4020950400a0c00d800003060080400a0045403600000d3b06008028300ac0d800003f3018020100283003600000c0804017028301ac0d800003060080403007baf03600000c85060080400a03413800003060080400a0c06b03600054003060080403f0c00d80000000c180400a1101f035c0000c085ac1002830034048
  | 8, 5, 3 => 0x8c00c18020100283034a00000c3a060080400a1500d800003060080416f0284403600086003060080400a0c00d8000030619b020950400a0360003e40306008040010c00d80015000c18020100c01e03600000c1827c08040640c00d80000306008040010c07803600000c18022600400a0c00d800003060080400a0c30a03600000c18021610400b0280d8000f900c32020100283003600000c18020100283003c0d800003214180201005c0a0360002d018020100283003c0d8
  | 8, 5, 4 => 0x15000c180400a0c01f03600000d3b21418020100280d800003060080400a6343003600000c18020100c01e30c0d80000306010028ef0c01f03600000c180201b0400a034068003cf00c180201002830036000f3803060080400a0c00d8000033c018020af0283003600000c18020100c01e0ac0d800003060080400a53c0f036000000030201002830034047000180201065c0a0c00f03600000d3b02010028301ac0d800003f3418020100283003600006008040020283003c0d8
  | 8, 5, 5 => 0xc180201b0400a1500d80000000c180201002a26035c0000c1802010a300a0c00d800003060085ac105bc0a03600000c180201002830d580d800018020100283003c0d1d60000000306008040650c00d7
  | 9, 0, 0 => 0x18020100283003c0d700c180201065c0a0c00d800c18020100080a0c00d800cb4060080400a0c00d800c180201002c0a0c00d800c18020100283003433800c1802010028301500d80000321418020100280d700c18020100283003406800c18020950400a0c00d80000302010028301ac0d700c1819c080400a0c00d800c18021510400a0c00d80000306008028300ac0d700d6c060080400a0c00d800c180201b0400a0c00d8
  | 9, 0, 1 => 0xc18788080400a0c00d800c1802010028300344e800003060080400a0c00d700003060080400a1500d700c180216b0400a0c00d800003060080400a03406700c1802010028301100d800d3b060080400a0c00d800c180201005c0a0c00d800c1827c080400a0c00d800c1802010028300347a85e803060080400a0c00d800c18020100283007c0d807003060080400a0c00d800c1802010028640c00d800c180201002830034758
  | 9, 0, 2 => 0x3060080400a1e00d700c180c8080400a0c00d800c18020105bc0a0c00d800003060100283007c0d70000306008040300780d700c1802010028305b80d800c1802010028300ac0d854003060080400a0c00d800c1802010028ef0c00d800c1802010028301780d800003060080400a1100d700c1802010028303480d823003060080400a0c00d800c18020820400a0c00d83e403060080400a0c00d800c1802010028301e00d8
  | 9, 0, 3 => 0x3020100283003404700c1802010028010c00d800c1802010028a80c00d800c18020100283003c0d800c1802010028301ac0d822c03060080400a0c00d80000306008040010c00d700c18020100283003404800cf0060080400a0c00d800c18560080400a0c00d800c1802010029f30c00d80008c00c180201002830700c1802010028300780d800c85060080400a0c00d82a403060080400a0c00d8
  | 10, 0, 0 => 0x3060080400a0c00d7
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
  | 0, 0 => 0x7e00000000000000019b6cce32cdc000000000003c0198001fbc00f0007e7800003ffffc000000000000fffff80000000fffffff801c000000000fe1e0001c0fcc03c0000001e0c00f0007e7800003ffffc000000000000
  | 0, 1 => 0x7fffffff00000007fe0000000000001fffffb4003ffffffffffffc000000000707f0003f0000781f870ffc00000007e0000f03f0007f839e38f003cf161e7983bf3c00001fffff9b00000000007f8003fc003fe7fe007f3f3
  | 0, 2 => 0xe0fe000000000f03f0e1800019b600fc0cc40000000003fc001fe000003ff003f9f800000003f00007ffff803fc00cdb7ffffe6e0000000001fe00000000001ffffffc0000336dffffe000000000000707f0003f03f9f81f870fff
  | 0, 3 => 0xfff807ff803003ff01819c61c70ffc30e9e1867c40c003c0000001f8c00f0007e7fffffffc003fe7ffffffff3ff00000000000ffc00fe001fe00000000fe1ff801fcfcc0336c01c01988000000000000003ffffc007ffff803fc
  | 0, 4 => 0xcdb667f966e000000000001fb600000f060078003f3f83fec01f81fcfc0fc387ff8e7efbc00f3c5879e60efcf000007ffff800fffffda7f9c1ff600000001e07e1c30000330001f8198800000000000000330003360000000000
  | 0, 5 => 0xfffff807e07f30000000001fffff00000001e07e1c300383f8001f81fcc00f0007e7fffffc00003ffffffffffff1f01fff81f80c0fc0f1e001c1fc000fc0cc5e07e1c30000336c0000000000000000000780000003c1801e000fcf
  | 0, 6 => 0x1cf1c7801e0000f3cc1df99fe000ff000ff9e0001c0fcc00001ffffe003ffffc00007f8003fc003fe7fe007f000fffff8000000000000000000000000000001ffffe00003fffffffffe0000000000000066db338cb37665956db2a
  | 0, 7 => 0x1cf1c7801e78b0f3cc1d801c1fc000fc0fe7e07e1c30007038fe1f87e203c0cc71e18e7ef800000007ffffefc0000f187801e78b003c001f9e00000fffffcd9fffffb4ffb83c0000001fcfc0f0387ff8066d800000007ffffed800
  | 0, 8 => 0xcdb6001860a000000000001e0000000f060078003003fcc926639a647fffffffffff9924cc734c899a6a924d5ffcdb00000000ffc00fe000019b6ccff2cdde07e000ff073061e0079e283cf3075e78066d800000000000000000
  | 0, 9 => 0xfffff80000000ffc00fe001c1fc000fc0fe6000000000003f6d99c65fbc00f0007e7ff992400000c8ffffffffffe0000007e07f0f03f0e07fe019b6cce32cdd9965400ca00336dfffff9bbffffc01fe007e0003f03f1801e000fcf
  | 0, 10 => 0xfdb7fffffef000000000001fb6cce32fdf997d5b7fbf8330001c01fcbc0c8385fd8000033000336664006d32200fdb667197ef0000000001c1fc000fc0fe6007800300000001fffffffffffffffff800003338c8007ffff80328
  | 0, 11 => 0xcdb00700662ccb2adb65400000cce320019965400ca3ffffe000000003cf3076000060c3fffff370000000000e0000000007f0fc800fa7e600000ff000cd9ff801b4fcb8330001f81fcbc0fc385ff8fff03fff000787ff80fc0c
  | 0, 12 => 0xfffe07ffe07ffffff0ffffffe000ff03cff9ff801fcfcc73c7000001e0c3cf3077e78e0003c0003c4078000e3c3fff1c7f81e7ff0000000001fffc0fffc0ffe0000000003fc00001ffe00fff003f8067f87ffffffc3e7fe1fff030
  | 0, 13 => 0xfffff800007fffffffffffe39e38f003cc141e7983b00003c0000001fcc00f0007fffffffc0000000001e000c00fffff800007ff00000ff80601ffffffff01e007fe030300336c01f80003f2feb6dfe007fff33fff378000000000
  | 0, 14 => 0x1c0007801e7880f3cc1c79fc1ff6ffffffffe07e1c3ffffc001fe001ff00000000007fe6d800000007ffffff8001fffffffff80f0ffff1f81800000fffffffe1f81e3cfff83f81ffffffcfc0fc387ff80000003f00000000000000
  | 0, 15 => 0xcdb6671966e003000161439fbef003cf161e7983bf3ffc001fe001ff00000001e1fffffc03f00007ffffffffcff0007f8007fc0f0001c78639e38f003cf1600000000007f31267c1b98b0dc9715950066d80000000665956d800
  | 1, 0 => 0xff0007ffff8000000000000019b6cce32cdd99655b60000336dfffff9bbfffff6dff707fd803f03f9f81f870fffff000780007f8ffc00fe7e7f9ff8f0ffcff7fe7f9fbffc00c939839b9b7323576b930e60c3c00f3c5078000e3c3
  | 1, 1 => 0xc186601866eccb08db65400000fffff00000001ff00ff0001e0001fe3fc003f1f980000000000007ffffffffffffff807e07f3fffffffffe01980fffc0cddfffe1b6ffb83f8001f81fcfc000381f9ff8003fc003367fe007f3f2
  | 1, 2 => 0xe0fe0007e07f3f03f0e1ffe019b600000001996540000000001fe000003ff00001f87f8003ffffffe0000000000ff0007ffff800ffffffe7f800000fffff0019965400ca07c07e01f81fcc3f03c79ff800003ffffc00781f8003fc
  | 1, 3 => 0xfff1c7f81e7fffffccffffe019b6cce32cdc00654020238000001f81fc3c000381f98e0003fc003f6078000e3c300fdb00000000fffffdb800019b6cce32cdd99654000000336c01f8198bfffff6dff7f8003fc003367fe007f000
  | 1, 4 => 0xffcdb7ffffffeffc00fe7e600000ff000cd8000000000003c6180061e2c30f2067e7ff800000000007fe007f00000cdb6671966efffff0000000000fffff001fffffffffc73c71e0079e2c3c00071e18066dbffffc007ffffedbfc
  | 1, 5 => 0xf00007e0783f03f001ffe3fe3fff03ff1e1ff9e3ff3fffffe67ffe64ccdffc966e807ffc03ffc01ffe007f3f3e0fe07f81f80cf03f0e1800019b6fffffffe0000000003fffffe0079e2ffffffffe78e78e00000000079e60ec00
  | 1, 6 => 0x7ffffffffffffff800019b6fce3ecdc00000000038007e0007ffc3c003f81f9ff8003ffffffe7ffffff3ff00f007801e7830f3cc01f9e00000cce32cd99965400ca073c71e0079e2c00f0007e780780003f03c1801e000fcf
  | 1, 7 => 0xf00660007efccbc0dbfde019b6cce3200199655b6ca00336c6639a64732cab6c6afffffc00000c9ffffffffff00c187f81e66efffccdb7fdc1fc000fc0fe7e0001c000000001fe0019b3ff00001f800000003f0000781f8003fc
  | 1, 8 => 0xfc0007007e3c03e0c1fde00000ff000001ff801b4fc3fcc926639a644cd357fe6bf00003fc003fe78000703f3e00e0007e0070f0030e0061c1fc000000001fffffc300000001ffffe003ff00001f8707f0003f0331781f870ffe
  | 1, 9 => 0xc006600066eccb00db65439e38f003c0001e7983b00000001fe07e033fffffffff806603fffff370000000000ff0007f800000ffc00fe000019b600000001806418200073c71e00798283cf3077e770000330003fe7e4007d3f3
  | 1, 10 => 0x7ffff8000f3cc00799fffff00000ffe0000000003fc00000001ff3c0003f9f9ffffffffffc00000007fffc00000787fe000fffff007f80198000e00cc58064182cabfcc93fffffffffffffffffffffffc00f3c58000000000
  | 1, 11 => 0x1cfdf000000000f3cc1d801fffff00fc0000000000000003c0180001e2c30f0067e7f1871fc00f03a079e6713ccfffff800007ff0000025806019b6fffffcdd9965400ca0000000000000000000000000660333803370000000000
  | 1, 12 => 0xcdb7f80066cfffffdb7e5c1fc000fc0001e07e1c3003ffffffe001ff00000000000e0003c00f3c4078000e3c3000006600066ccc80000641ffffffffffcddfffffff00000001fe001fb3ff00369f9f0660003f03f978000703f3
  | 1, 13 => 0x7801e0000f3cc00798019b600000cdc00000000007c07e01f80033c0fc079fe00000000003fffffff8000300cdb6671966e334d5249aa39e00f0000f161e7803bf3c0336d980019b00000000000000000000000664006d000
  | 1, 14 => 0xcdb66719000ccb2a0065001980cce00cdd99641b6ca80336c00000003ffffc00000066dbff8cb377fe00003f000cdb7fffffff0000000000019b6fffffcd8000000000003ffffffff9bc0000000000e78e3fffffc5fffff8efff
  | 1, 15 => 0xe0ffb00000000ffffffb801c0000ff000ff9ff801f4fcc0000199c659b332cab6995007fff33fff37801ff80c0c00cdb7fffffff00000007fe3e03fff03f019fffffffffffffffffffe003ffffffffe0e78e3fc0f3c5879e60efcf
  | 2, 0 => 0xcc0007e0662f03f0c17fc019b6cce32cdd9900000c83fcc920000064400003fe01800003ffffc00664006d000ff000000007f0f0000e07e601830cc030cdc000000000073f7dffffffbc3cf3077e78060c3c00f3050000000000
  | 2, 1 => 0x7ff19000fff2a007f0019b6fffffc1400000000007c07ffe07e033c0fc387ff8e78e3c00f3c5f8619f1030ffffff87fe7fb000000000007e070f003f0e01f8607f3fffffe00001ffccd357fe6b807803c00f3c1801e000fcf
  | 2, 2 => 0x1f01fff81f80c0fc0f1e7fe019b6cce32000000000000070001fe001fb3ff00379f98060c3c00f305079e60cbceff0007f8007fc003ff01819fe649fffff323fffffffffc0336de007982bfffff6de70078c3000c3c5801e000fcf
  | 2, 3 => 0x1cf1c07fe18740f3cc1d861fe00000000001ff801fcfc00336d99c659b80000001957ffffc00003f87ffffffff300000660007ecfc800da7e7c7871c31f1c3478e3272c6873c71e0079e2c3cf3077e7ff8003fc003fe7fe007f3f3
  | 2, 4 => 0xff324800007fffffffffffe019b6fce3ecdc1e79800f3000000000019833200369917f800003ffffe001ffff00ffffffff81ffff00000ff80600000fce3e0019f7dc00fb3fc00000001fc3ff003f8000066dbff8cb370000000000
  | 2, 5 => 0xcdb6671966e0c30800611fffff000000000000000ffffc00066000643ff003f9f98066db338cb376019000328ff32480000000fffffff80000000cc000fd999001b4f8f83f8001f81fcc3f03c780000000003f00007ffff80000
  | 2, 6 => 0xf187801e78b0f3cc19f9e019b6cce32cdd8064182ca803ffffe001ff000ffc07f9807ffffc00001ffe0000ff0e0fe07f81fff30fc0fe1807fffff00000001e0001c00000336c000019b8000036c0100000333f03367e5f86d3fe
  | 2, 7 => 0x1f01fffffffff0fc0f1e7fffe000fffffff9ff801fcfcc00001fe00000000000000070000330003fe78000703f3e0fe07ffffff3fffffe1ffe019b6fffffcc400000000000336d99fe59bbfffff6dff0066db33fcb370000000000
  | 2, 8 => 0xffffffffff800fffffff800000000000000000000000000000199c659b00000000007f9927ffffcc8fffff927fd00cdb6671966e000000000000000fffffcd9ffffe00ff3ffffe00001fffffffc01fe007e0003f03f1f81f860fff
  | 2, 9 => 0xcdb7fffffffccb2adb7fe00000ccff2001f97f400ff3fcc9399c6464732ca89394fffffc03f03f9fffffffc001cf1c7fffff8b0f3cc1df9e00000f003c000000000000073c71fe079fbc3cf3077e78066dbffffc007ffff803fc
  | 2, 10 => 0x1cfdf7fffffeffffffdfffe00000cc00000199001b4c8003fffffffe00fffffc07fe00000003ffc00001ff8000cfffff800000000f0001c00000000fffff001ffffe49ff7fffffffffffffc0fc387ffffffffffffffffffffffc00
  | 2, 11 => 0xcdb6001860accb2adb615ff9b6fffffffc000000000003c0001f81fcc00f0007ff8f80fffc0ffff87e078f003000007ffff800fffffe1ffe3fe3ff003cf161ff9e3ff3ffc000660006400000000007ffffffffffffffe007f3f3
  | 2, 12 => 0x6600066cfffffffffffe000ff000ff9ffffffcfcc0336c01c019bb00c836d95000003c3ff0007f9fe003fc00000000007fffffffffffe019b6cc000cd999655b6c880336d99fe59bbf2feb6dff7f992400000c88000012401
  | 2, 13 => 0x1cfdf7e71f7efcfbeedffde01830c0030c141861032c280336dfffff9bbfffff6dfe7fffffffffffffffff803fce0ffb667f97fffcbfafbffe019b6ffe3fcdd99655b6cabfcc93ffffe003ffffc93fe000003fffffffe64006d3ff
  | 2, 14 => 0xfffe67ffe6fccbffdbe5c00000fffff001996540000003ffe0000000332fff6e000066dbff8cbff665956dbfb000007ffff8000c30800611c61c70ffc3001e1867c40c000001ffffe00300c800194707f0003f03f8781f870fff
  | 2, 15 => 0xffcdb7ffffffefffffff7fe0000000000001fffffb6ffbfcc8066380644cd340926aff99240c704c898208924111cf1c7801e78b0f3cc1dffffffffcce32cddfffffffca80336c0000000332cab6c000066db000c337061846db0a
  | 3, 0 => 0xfffffffffffff000000000600000cc000cd98000180c8800000000019b000003680100780000003c1f81e000fff00cdb6601900cccb2adb000019b6cce32cddfffffb6ca800001fffff9b3320036991000003ffffc00001e0003cc
  | 3, 1 => 0xfe0007e0003003f001818000000000000199655b6ca80336dfffff9bb32cab6d950066db338cb377fffffffff000007ffff800fffffffff8019b6fce3ecdd9f7ddb6fb873f7dffffffbc0000000000066db338cb37061840cb0a
  | 3, 2 => 0xfffffffffffff0f3cc1df9ffffc000fc0fe7fffe1ffffffffffe0079ffc3cf33ffe78e78e000003c5800000ec031f01fff81f80c0fc0f1e000019b6ccff2cdd99655b6cabfcc93fffffffccd35493fff07ffc03ffff9f81fff0fff
  | 3, 3 => 0x1f01fff81f80cffc3ffe06000000fffff0000000000ff383f8001f81fcfc0fc387fe00780000003c180000003c300cdb7ff1966efff2adb7f5fffffffffffffffffe000000336d99c659bb3200369917ff8e000000007ffffffc00
  | 3, 4 => 0xffffffffffff30000000001c1fc0ffffffe600000000007c001fe0000303f000780000000330003367e4006d3f2fffff807fffff003ffff81e38038f003c0101e01838003ffffffe07fffc3f03ffe018e78e000000007ffff8ec00
  | 3, 5 => 0xff0007ffff990fffff247fa00000ccff2001ffffe00ff00000000001e0000f0001e78066dbfffff377ff956dbfa0000000000000fffffffffe019b6fffffcddf97f5b6ff803fff99fff9bf32cab6d950066db3ffcf377e79dedb3a
  | 3, 6 => 0xe0fe0007e07f3fffffe1fffc000000000fe00000000003fcc93fffffffc0000000000066dbfffff3767df76dbeeff0007f8007fcffc001c7e7fffff00000001ffffffc0000336dffc659bb32cab6d9571ff1c03f03f9f87f9f1fff
  | 3, 7 => 0xe0fe0007e0783f03f0e1ffe01e0000000f061e7983bf3fffffe01f81fcfc0fc387fff07f0003f03f9e019060b2afffff807e07fff03f0fffffc1fc000000fe600001c300c03f6c00001e0f32fab6fe7807ffc03ffc01e65ffedc0c
  | 3, 8 => 0xcdb7ff1f66efffeedb7fc00000fc03ccd99f799b4fb80336d99c659bbf2febefff8f8024cc0340001a028200000cdb6671966efffffffe54019b6ffe3fcdd9fe5fb6ca80006d980659b33202b6991000003fffffff80000003cf
  | 3, 9 => 0xff324998e699100000000003fe3fff03ff1e1e7983bf3fffc926639be4ccdf5497ef800003ffffc007fe000000000cdb7ffffe6efffffffffe019b6ffffffffffffffffff83f8001f81fcffffffffff8000000000000781f870fff
  | 3, 10 => 0xcdb7ffffe6cfffffdb7fdfffff0000000066ffe4b00000001ffffe003fffc001fe7ffffffffffff878000e3c3fffffffffffffffc00007e1c01c00ffc30e1e1867c00c000001980019b332cab6d950066dbfc000007ff956dbf0
  | 3, 11 => 0xff0001980019033400241a2019b6fffffffffffffb6fff8c08206382040c104480087f992400700c899a6a924d500fff807fffff003ff0181e01fff00000007fffffffffff0001f8001ff3fe003f9f98066d800000007ffffffc00
  | 3, 12 => 0xfff807ff803fffffffffe0000000000000007fe03033fffff99fe5ffc00000000071871c3ff0c3a78018700301cf1c7f81e7ff0f3cc1dfffff9b6ffe32ffdffe55fefeffc001fe000643ff00091f88f87ffffffc0607e1f8f000
  | 3, 13 => 0xff324998e699133400241a201fffcce32cdd997ffb7cabfcc9266000640cd3549268fffffffffff37000000000000cdb6671966efcb2adb7f401830fffffcddfffffb6ffb83fedfffffffffffffefff8066db33fff37665ffedb2e
  | 3, 14 => 0x30038780180400c030200000000fffff001fffffb6ffbffffffffffffc3cf3076000066db338cb37000006d802fffffffffffffccb2adb655fe03fff03fff9ff81ffcfcc0336df9ffd9bbfeffb6dff0066dbffffc00665956d800
  | 3, 15 => 0xff0007f8007ffffc00fe7e63e03fff03f0001f81e3c0000000001f81e03c0fc001ff8ffffccfffc0181bff82c0c1c01c7f81f8080fc0f1c001fffffcce32cddfffffff0000336df9c7d9bbfffff6df77f992400000c899a6a924d5
  | 4, 0 => 0xfffffffffffff000002480200000fffff019ffffe00ff003f6c0000000332fab6e007f8000000000019a0012000ff0007f8007fc33400247e600000fffff000007fe00033fc001fe07fff3ff03ff9f9807edbffffff7fffffedfff
  | 4, 1 => 0x1ff1ff801e78f0f3cc1ff9fffffffffffffe0078003f3c00001ffffffffffffc01ff800003ffffc0000000003fc00cdb00000000fffffffffe01fff00fff0061fffe3f0300336d99c659bb32fff6f970e7efbf38fbf78000000000
  | 4, 2 => 0xfffff8000000000000ff801c1fc700fc3fe7e07e7c3ffc0000000000000cd354926a800003ffffc007ffff80328000007ffe0000fffff007f9ffffffffffffe1e79800f3003fff99fff9bffffffffffff992400000000000000000
  | 4, 3 => 0xfffe000000000fffffff800019b6cce32cddffe55fefec00001ffffe003fcff001fe7f8124cc7340819a0a9201000cdb00000000cc800da00039e38f0ffcf17fe7f83bffc0336de00780033efbb6de67ffffc00003fffffffffc03
  | 4, 4 => 0xf0000000000003c001f99fe64900000000669aa49003ffffffffffffc00003fe01800003ffffc007ffff803fcff0007f8007f0ffc00fe7e7c61c7000000e800001c4003ffffffffffffc00ffc0606007803fffffc1fffff80fff
  | 4, 5 => 0xfffffff81f80cfffffff801fffffffffffffe07e000ff3fff81fff81fffc0fc387fffffffc00003fff8619ffc33000007e00066ccf800da7c5c1ff600fc0fe7f97f5f7ffffcc920039a644003549202ff8003fc003fe7800070000
  | 4, 6 => 0xfffff800007ff00000db004019b6cfff3cfd99655b6ce800001ffffe003ffffc01e60000000000000665956d0001cffff801e78b0f3ff1df9e01ffffffffffe007fe03fff8c0001ff861d3c30cf88180066db338cb3767df76ffef
  | 4, 7 => 0xfdb667f97effcbfadbffe0000000000001e1867c40c000001ffffe003c0fc00000000003ffffc00079e60000000cdb6671966efffffdb7fc39e38ff03ff161ff9e3bf3c0000000000003c000001f87f8003fc0f3ffffe007f3ff
  | 4, 8 => 0x7ffff800fffff1dfffc0000ffffffe1fffffc0fff8000001f80003c0fc381fe00000330003367fe007f3f3000007ffff800ffffffe7fe3fe39f303df161ef9a3bf3c0336d99c659bb32cab6d957f8003fc003fe67c006f3e3
  | 4, 9 => 0xff0007ffffffcfffff007f9fe649331cd322061880931783f0001c01fcfc0f8387ff8066dbfffff377ffff8cbfefffff80000000fffccff801c000000fc0fe7e0001c0ffc0336dfffff98bfffff6dff7fffffffffffff8000703f3
  | 4, 10 => 0xcdb000000000c3081900001fbecce3ecdf997ddb7cbbffffffe001fffff003fff9ff800000003fe000007f0031c0007801e78b0f0001c79e019b600000cdd99655b600b83f8001f81fcfc0fc381fff07fdb33fcbff8000000000
  | 4, 11 => 0xfff007f8007fffffc0ffffe019b6fce3efdf99655b6fbc00000000000000000001ffffffffffffffff81f870c000000000000000ffc00da00000000fffff001ffffe00fc3ff36dffc65ffbff003f9f98e78e3c00f3c5879ff8efcf
  | 4, 12 => 0xe0fe0667e07fffcbf0fbffe01ff600ff2006007f40303073c71fffffe2c0000000000000033000336664006d000fffff800007ff00000fe006019b6cce32cdd99655ffcac73fffe0079e2c3cf3077e78e0003fc003c47fe000e3f3
  | 4, 13 => 0xfffffff800000ffffffffe1fe649331cd000669aa4935003ffe01ffe00c00ffc07ff8ffffffc0fc0787e078fc001f01f8000000c000001e00001fffcce32cdf99655b7ca87c001fe07e0303f03c78000f80fffc0fc0607e000f000
  | 4, 14 => 0xe0fe0007e07f30000000787fe0000000032000000480078c38e1ff861d3c300388187f8003fc003fe7f8007e3f3fffff800007f300000ff80600000cce32cd999001b4c880336c00000000000036c0070780000003f9801e000fcf
  | 4, 15 => 0xff0007f8007fcffc33fe7e7c1fff00fc0fe7e07ffc3fff83f8000001fc3c0fc387f9fffffffffffffffe007f000000007f80066ccc800da644019b6fffffcddfffffb6cabf3ff1e1ff9fec3cf3077e780000003f03f980000003ff
  | 5, 0 => 0xfffff007f800000fffff001e000000fc00336c000019bb32cab6d9500000330003367fe006d322fffffffffffff0000001801fe64900000ffe000004900fffffe0000000fffffffe00707f0003f03f9f81f870ff3
  | 5, 1 => 0x1fcdffff1fe6ecff2fdf65400036cc032018190143400000001ffffe0003f03c00000e7fffc3fffc5879ff8efcf00f1c0001e003003cc0181801ffffffffcdffffffb7ff80336c01c6400b32cab6c04007ffffffffffe65ffedfff
  | 5, 2 => 0xcdfe671fe6eccb2fdb655c1fc000fc0fe7e07ffc3ffc7fc71fe079e3c3ff307fe7ff8003fc003fe078000e000e0fff807e07f3f03f0e1ffffffff00000001ffffe0000073c7df807de3c3ef387fe7fff8e3fffffff8000000000
  | 5, 3 => 0xe0ffb7fffffff000000000000000fffff001ffe5400fe3fcc93ffffe647ffffc01fe0066dbfffcb377fffd6dbfe000007ffff800fffff1e7f9c1fc000fc0fe7e1fe7c7ffc00001ffffe003ffffc07fe7f8003fc003fe7fe00003f0
  | 5, 4 => 0xfffffff801c19b6cce32ffdf9655f6feffcc92000006440000000007fffffffffffffffffedbfe000007f81f80c000000000000000fffff001fffffc4ff383c0001f81fcfc0fc387fff07fdb33fcbfff81f870fff
  | 5, 5 => 0xcdb7ffffe6effc00da7e5ffffffffffffe000000000000001fe000003ffffc01f87ffffc00003ff800007ffffff0007ffe07fcffff0fe7fe00000fffff0019f7dc00fb383f8001f81fffc0fc387ff800003ffffc007ffff803ff
  | 5, 6 => 0x1f01c7f81e00c0fc0c1e00000000fffffffe0000000fcc0000199c659b80000001957ffffffff03ff8000000000fffff8000019300000258023e03fff03f0181fffe3f0300336dfffff82bfffff6dff0066d8000000067df76d800
  | 5, 7 => 0xfff807e0003003ff01819fe649fffff322000000000383f81ffffe003fffff87fe0f80fffc0fc060000000000000007fffffff00000007fe019b6fffffcdd99655b6ff80038e01f86000000cc00007f8003fc003fe7fe007f3c3
  | 5, 8 => 0xffb667f966fccbfadbe5c39e38ff03ff1e1e7983bf3c7c07fffffe033ffffc79fe000003fc0fc0007e0780000fffffffffffff00000007fe3e03fff03f0181e01838003ffffe00000003fffff860070071833f083a7841971030
  | 5, 9 => 0xfff80000003000000180000000fffffffe0000000003ffffe00001ffc000038601fffffccfffcc9800000000000cdb7ff1966efffffdb7f400000cc000cd9fffffb4c880336df9c7d9bb32cab6d957fffffffffc007ffff803fc
  | 5, 10 => 0x198e699100000001abf9ff8f0ffcff60000000003ffffe000000033efbb7e00000003ffffffe00000003ffff30419806191334c4249abfe649331cd322601a0413540336d99fe5fff32cab6dff8000033000336060000c302
  | 5, 11 => 0xff0007f8007fcffc00e07e7fffc0fffffffe000000000073c71e0079e2c3ff3c7fe7ffffff338cbffe65957ff2b00fff807ff8030000000001ffffff0ffcff7fffffffffffc000000000000000000000066dbfffff377ffffed800
  | 5, 12 => 0xcdb7ffffe6efffffda7fdfffff00000001ffffe3b003fc001fe001ff3fffffffff80000000000007fe007f3f3000007ffff800cc80000641fe649fffff322669aa49357ffffe00000003ffffffe060078c000003c1861e40cfcf
  | 5, 13 => 0xe0000000007f0f03c0e07fe00000ff000ff999001b4fcc00001ffffe0003c00001e07ffffc00000007e5fd7dc00fffff80000000fff2aff001fffff00fff326007fe4b0340336dfffff9bbc0fc305ff0e7efbf38fbf7879e60efcf
  | 5, 14 => 0xcdb6671966efcf3bfb67400000ffffffffe1867c4ffc0336d99c659bbf2feb6d957ffffffc003fe7ffffffc0000f1c0001e783003cc01f9e0003f0003f0000001e0000383f8001f81fcf00f8307f7ff8003fc003fe7fe007f3ff
  | 5, 15 => 0xcdb667197ffccb2adb657fffff00000001fe7f9fb00003ffffffffffc0000007fffffffffffff377ffffffffefff1c7f81e7ff0f3cc1df9ffe649331cd32200000493540336dffffffff32cab6d950066dbfffff37079e60cbce
  | 6, 0 => 0xff0007f8007fcffc0ffe7e7fe649331cd322669aa490000336c0000180b32cab6d850f80fc000000007e078f000ff32499806991034052480239e38fffffffe1e7983bffc00001e0079e2c0000001e7fffffc00000007fff87fc00
  | 6, 1 => 0xcfbe67f9e6eccb3bdb655c0000ff000fe1ff801c0fcfffffe00000003ffffffe00707f0003f03f9f81f800fff000007ffff800fffcc007f9fffffffffffff9965400ca3ffffffe079ffc000000000707f0003f03f9f81f870fff
  | 6, 2 => 0xffffff801e78b0f3cc1df9fffffffffffff80000000003fcc9260018604cd35492628066db338cb377ff956db2a1cf1c7801e7ff0f3cc1df9e00000ff03c001ffffe00ff073c7000001e2c00f0077e78066d800000007e5fd6d800
  | 6, 3 => 0xff0007f8007fcffc00fe7e001fff00fff000007fe0303000000000000003f03c7800000003338c8000000000000ff0007f8007fcffc00fe645fffffcce32cdc000000000003ffe01ffe00c00f3006060066d800000007ff956d800
  | 6, 4 => 0xf3cc1df9fc1fc0ffffffffe07e1c3ffc0336d99c659bb32cab6dff8066dbfffff377ffffe0bfe00cdb6600066ecc800db645c61c70ffc30e9e1867c4003ffffffe001ff3ff003f9f980000000000007ffffff3ff
  | 6, 5 => 0xfffe07ffe07ffffc00fe7e7c1fc000fc0fe7e07e000ff383f8000001fcfc0fc387fffffffc00003ff801ffffc0fff0ffff81f87c0fc0ffe000000000ffc30e800000000c3fc001fe001e23ff003f9f98e78e3c00f3c5ffffffffff
  | 6, 6 => 0xfcf1c7801e7fbff3ccfdffffe000cc000ff9ff801fcfcfffffffffffffc00003fffffffffc00003ff87e07ffc03000000000000000000ff806019b6cce32cdd9fe5fbecabfc001fe001ff3f2003e9f980000003ffc01800000000c
  | 6, 7 => 0x6671966ecc800da655fffffffffff1600000000000336d99c6400332cab6c00000003ffffc007e5fd003fcfffff800007ff00000ff80001fff00fff006007fe030000336d99c659b83202868000e78e0000f001879e60ec0c
  | 6, 8 => 0xffcdb7ff197fe0000000001c1fc000fc0fe7e07e1c3f3ffc001fe001ff3ff003f9f9fffffc03ffc01fffffffc0c00fff80000000003ff01801fffff00000ffe000003b00f8c3801ff801d3c30c388187ffffc00000007ffffffc30
  | 6, 9 => 0xf00007e0000f03f001ff9fe000ff03fff9ff801fcfcc00001fffffffc00ffc07ffff9927fffffff80000127ff0000000000000fffffffff839e3ff003ff161e79e3bf3c00c920039a0040035402027f992400000007ffff92400
  | 6, 10 => 0xcdb00000000ccb2adb655ffffffffffffe1f81e3c0038c38e01f801c3c30cf88187f8003fffffffffe007f3ff000007f8007fc00000007e7c1fc000fc0fe7e0781c3ffc03c01e0079e2c00f0007e78066d8038c8010019500808
  | 6, 11 => 0x7ff0000000007c1fc000fc0fe7e0641c2feffcc926639a644cd354006a707f0003f03f9f81f870f2a00cc07ffffe6efffffdb7fdfe649000000000000049003fc0006639a640cd354906a8066db33fff37e65956db2e
  | 6, 12 => 0x1cf1c7e01e7efcfbccdffdfc1ff6cce32cddf97f5f7cabfc013fe01bff3ff017f9f9f1ff1c03f03fbf81f871fff00fff807ff803003f00181801fff00fff007e1fffc70f383c0000001fcfc000381f9fffffc00000007fffffffff
  | 6, 13 => 0xffffffe71f7efffffffffde39fbef003cf179f7ddbff3c73c71f9c7de2f3efb877f7ffffe3ffff3ffffffe7ffff1cfdf6671966ecfbeedfe5439fbe000000019f7ddbf003fffffffffffff32cab6c00707f000380331781f870f2a
  | 6, 14 => 0xe30e380000000f0c33e2001c1ff0c0ff0ff7f87f1f3fff83f8000001e0fc0fc387e7fff8e3fc003fe7ffe67fff30000000000000f03f000001ff9b6ff000ff9ffe55fefcfffc71ffffffffffffffffffe7fe3c3ff3fdf81f870fff
  | 6, 15 => 0xfffdf7ff1f7fffffeeffffffe000ff000ff999001b4c8b83f81e1ff9fcffcff387ffffffffc00f3c5fffffffc001c30418006181030c40498a39e38ff03cf17fff983bffffffffffffffff3efbb7ff78e78e3c00f3c5fffff8efcf
  | 7, 0 => 0x1cfdf7e71f7efccb2adb655c1fc0fffc0fe7fffe1c3fffffffffffffffff2febeffffffffffc0f3fffffffffffffffffe600066cfffffffe45ffffffffc0ffffffffffffc000001ff86003c30cc001870000000000007800070000
  | 7, 1 => 0xfffffffffff8bfffffffffff9ff8f003cf17fe7f9fbf3c00001e0078003ffffc01e67fffffffffffffffffffffffffffffffffffffffffffe60000000000001ff80000003f3ffdf9ffdffffeffbffff8e78e3fffffc5fffff803fc
  | 7, 2 => 0xff0006600066cffc00fe645fffc000000001fffe1ff00383fec00000003f2febee007ffffc00003c1ffffffffcfffcdb6671966efff2aff655f9ff8fffffff7ffffffbfffff061fe061ffbffc23fdfd8e0003f0003f667c006f3e3
  | 7, 3 => 0xfffffe001860afffffffe15ffffffffffffffe7f9fbfffffc7000000003fff33fe007e7f03c3f03fdff9f87efffffffffff197fefffffffff7fffffccff2ffffffffffffffffffffffffffffcabfdfdf1871c3ff0c3a0000000000
  | 7, 4 => 0xfcffc00000000ff3fcfd800399b6fce32fdd9f655befac00001fff80003fffc001fe7fffffc0003c47fffffffc3ffffffffffffffffffffe55fffffffffffffffffe3bfffffc71fe079fffff003f9f9f07f0333fcbf9fe5fd70fff
  | 7, 5 => 0xe300007800074f0c00e2061fffc0fffffffffffffffffffc001fe079ff3fff33f9ffff8003c0003c47fe007f3c3ffffffffffffffffccfffffc0640001c0322601a041357ffffffffffff3fffffffff80061833808326041161020
  | 7, 6 => 0xfffe07f8007fcffff0fffe600000331cd000669aa0035003061fffff82bffffc65ff7ffffffffffff861840cb0a1cf1c7ffff800fffff1dff801980fffffcc5fffff82ffbfffffffffffff320036991707fdb33fcbffe65956db2a
  | 7, 7 => 0xffcdb7ff197feccb2adb655fffffcce32cdd99655b6cabffffffffffffffffc3ffffffffffffffffffffffffffc1cfdc7871e7ebcf3ecddfde38000ffffff11ffffe38fff83f80000000000000000007ffffffffffffffffff0fff
  | 7, 8 => 0xffffb7fff97ffffffaffffffffff00e00cc5fffffffcabfffffffffffff00c8305957ff8e3c00f3c5fffe67ffcffffff80000000ccb2adb001fe000ffe32ff9ffe55fcfeffffffe0078003fffffffe67e7fe003f03f9ff9fe7efff
  | 7, 9 => 0xfffffffffffffffffffff9ffffffcce32001fffffffca383f81ffffffcfffffc01fe7fffffffffffffffffff3ffffffffffffff3ffffffffffff9b600000001ffe55fe00000001fe078003fff3001fe7fe603ff803ff7ff907fbfb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x92ab6fffffab3aaebf005784b9b6cce32cdd11455248a1b7d25b8ca9fbf76f03fff7c955b7ffffd59d575f802bcfffffd5495d4cfffffffa87d0a8055480fe1ea281dbfcd23c00a04a9e0d54f01b7e7dbf7fffffff7fd575fc92bc
  | 0, 1 => 0x2ab6a2b300000005796fdffaa92b899fffffb650bffffffffffffeabafe495e747f0157f53f9fa9f876fff80aa02afea2b3f53f0007f8b9e38f027cf16be798fbf3edfbfffffffbfeabafe495e7faa4bfd203fe7fea07fff3
  | 0, 2 => 0xe8fe000480540f53f0eda876fdfffffffdff55d7f24af3fd525fe901ff3ff503fff9c955b7ffffd59fffff803fcb7efffffffeffaaebf92579fffffaa92ba99fffffff50edfbfffffffbfeabafe495e747f0157f53f9fa9f876fff
  | 0, 3 => 0xab6805bf803002bf00019461c70fd830e941867040c3a3d00aada9fcfd4f03b7ffffffffff6affe7ffffffff3ff5495500054cffd40ffa87fea92ff480ff9ffa81fffcc9736d99c659ba228aa49144955b7ffffd59fffff803fc
  | 0, 4 => 0xb7efffffffeffaaebf92578dbfb6d8a76f9fbb7d5fff3fb7fedbbfedffff6febffffbefefbe29fbe7efdf77ffcfb7efffffffefffffffdb7fdfffffaa92ba99fffffff50e83b80abfa9bce80ac2015e12a24b31003364440049220
  | 0, 5 => 0xfffffffffffffaaebf92579fffffaa92ba99fffffff50fa3f80abfa9fcfd4fc3b7ffa4080000000802a8a036d431701fd501580c0ac0f12001d1fc055fd4fe7ea7e1dbffedfbff55257132abafe480064780155b53d9fa9e036fff
  | 0, 6 => 0x5cf1c7813e78b5f3cc7df9ffea92ff480ff9ffa81fffce4aadbffffeacfffffc01fe7faa4bfd203fe7fea07fff3fffffd5495d4caaebf920012556daa92b001ffffe00503ffffffffffffeabafe495e12e6db338cb37665956db2a
  | 0, 7 => 0x5cf1c7813e78b5f3cc7df9fd1fc055fd4fe7ea7e1dbffd716abe1207e217c5cdf7e1fffffeaa4aea67ffffffd435cf1c7813e78b5f3cc7df9f6fdfffffffdfffffffb6ffba3d00aada9fcfd4f03b7ffdbf7feaa4ae267ffffed942
  | 0, 8 => 0x25cdb6451964e88a2a9241091e0050254f06aa780dbf3f68c926639a645dd755b6ebed1924cc734c899a6a924d5fffffd5495d4cfffffffa874bdf6ddff6dfffb7f524ff173c71e04f9e2d7cf31f7e792e6da2208a264451549000
  | 0, 9 => 0xfffffd5495d4cfffffffa87d1fc055fd4fe74056100af1b7f6db9cedfbf76fabfff7a4080000000802a8a036d43e8fe02afea7f3f53f0edffe4b9b6cce32cdd9965524ca2dfbfffffffbffffffe49fe747f0157f53f9fa9f876fff
  | 0, 10 => 0xfffffffffffffaaebf92578dbfb6dce76fdfbb7d5fffbfa3700abd21fcbd4d83b7fd92a24b3100336664806db226dfdb6e73b7ef88aaa92559d1fc055fd4fe7ea7e1dbffc00000aada8acd54501b7ffc955b7bbced117ffff80368
  | 0, 11 => 0x25cdb6671966eccb2adb65401124cce324459965400ca3fffff55257533ffffffea1dbf7fffffff7fd575fc92bced5496ea407fcfd940fffe76e892ff480df9ffa81b6fcba3f80abfa9fcfd4fc3b7ff8bd54aaad5007857580900c
  | 0, 12 => 0xfffe97ffea7ffffff0fffffffebaff6fcffffff99ffffd73c71e04f9e2d7cf31f7e7ae2843c0003c42f8a03efc3fff5d7fb7e7ffaae8c92579fffd2fffd4fff55d6124af3fd525544a953fff503fea7db87febf6ac3e5561fc9030
  | 0, 13 => 0x6d5490000054c55140ffa86b9e38f027cf16be798fbf3d23c00aada9ecd54f01b7fffffffeaa4aea67ffffffd436d5490000054c00000ff8060156d00b7f0060057e0003297bedbbfedbfff6feb6dff12f7ff33dff37c455fc922c
  | 0, 14 => 0x5cf1c7813e78b5f3cc7df9fffffffffffffffffffffffffd525fe901ff2ab00249587ffffeaa4aea67ffffffd4317abfd55bf80f0aebf1201800000556d45660000000af3ebfdbffffffcffffffb7ffc0550157f5159d0158002bc
  | 0, 15 => 0x25cdb6671966eccb2adb655ffffffab7ff9fffffffff3ffd525fe901ff3ff503fff9fffffffffffffffffffffffff5497fa407fcffd40fffe6b9e38f027cf161451820a30cb312cdc3398b19c97259512e6da2208a26665956d902
  | 1, 0 => 0xfffffffffffffaaebf925784b9b6cce32cdd99655b6caadfbfffffffbfffffff6dff7ffffffffffffffffffffffff5497fa407fcffd40fffe7f9ff8f5ffcff7fe7f9fbffc959b798a9b9b7326576d932e78e3c09f3c5af9e63efcf
  | 1, 1 => 0x25c596631866eccb08db6552556dfffff56755d7edbafff1521ea901fe3fc503f7f980000000000002a8a036d43fffffffffffffffffffffff6fdd2fffd4dfffffe1b6ffba3f80abfa9fcfd4fc3b7ffffaa4bfd203fe7fea07fff3
  | 1, 2 => 0xfaff6fffffff3fffffedffe4b9b688822899996552440248001fe900ac3ff50001f87ffffffffffffd575fc92bcfffffffffffffffffffffff2556dfffff567ddf7e00ef05c07ffedfeafc2b03c495e4955b7ffffd59fffff803fc
  | 1, 3 => 0xfff5d7fb7e7fffffccffffe4b9b6cce32cdd11455248a3a3f80abfa9fcfd4fc3b7ffffaa4bfd203fe7fea07fff3fffffd5495d4cfffffffa864b9b6cce32cdd9965524ca2dfbfffffffbfffffff6dff7faa4bfd203fe7fea07fff3
  | 1, 4 => 0xfffffffffffffffffffffff6e892ff480df95580124ac133c61a04e9e2d74f21f7e7fffffeaa4aea67ffffffd43b7efff779de6efffff926d12556dfffff567ffffedbffd73c71e04f9e2d7cf31f7e7dbf7fffffff7ffffffedbfe
  | 1, 5 => 0xc8fa02afea7b3f53f06dffebfe3ffa27ff1ebff9efff3f6aeda677fe64ccdbfc926e8055b402dfc01aa9ffb6d4fe8fe000480540f53f0eda876fdfffffffdff55d7f24af3ffffff56fff3ffffffffe7ae78e2800a2842f9e63ed43
  | 1, 6 => 0x2ab6a2b3551406dffe6bdbefce7eddf1555d24ab3a155aaa957fc3d453fb7f9fffffffffffffffffffffff58f147813e7835f3cc6df9e4b9b6cce32cdd9965524ca173c71e04f9e2d7cf31f7e7e47d0157f53d9fa9f836fff
  | 1, 7 => 0x6df496e32a7efddbc0fffde4b9b6cce32cdd99655b6ca89736d331cd37732cab6ccb24080000000802a8a036d43b7e5d7fb7e6fffffccdb7fdd1fc055fd4fe7ea7e1dbffedd125fe901bf3ff50249f84955b7ffffd59fffff803fc
  | 1, 8 => 0x68fc02a72a7e3d53e0edfdf6e892ff480df9ffa81b6fcb68c926639a644cd355b66bffaa4bfd203fe7fea07fff3a00e002ec0070a003080061f5fedaa92ba81fffffdb50e4aadbffffeacfffffc01fe747f0157f53f9fa9f876fff
  | 1, 9 => 0x25c496630866eccb00db654b9e38f027cf16be798fbf3c000000000000154501b6a1dbf7fffffff7fd575fc92bcff5497fa407fcffd40fffe64b9b68882289999655b640973c71e04f9e2d7cf31f7e7f6aa4b75203fe7eca07fff3
  | 1, 10 => 0x92ab6fffffab3fffff007f8daa9200000a980000124003b5524aa901ff3d4503fff9b6aa4955b53ff800007febf92ab6fffffab3fffff007f84198044e10cc58864192cab68c92eefbaecddd755b7ffffffffeadffe7d575fc928c
  | 1, 11 => 0xfffffd5495d4cfffffffa87fffffffffffff55d7f24af133c21a04a9e2d74f01f7e798d2abc09f163af9e6413cc481000000010000000248036fdfffffffdffddf7f24ef0951251000113222002480012e64b33843374451049228
  | 1, 12 => 0xb7effffed5efcfffffdb7e5d1fc055fd4fe7ea7e1dbffffffffffb57ff2abafe49582e78e3c09f3c5af9e63efcf254496620066ccc90092641ffffffffffffffffffffffffd525fe901ff3ff503fff9f47f0157f53f9fa9f876fff
  | 1, 13 => 0x10a147813e2835f3cc007984a89200000898000012400216aa4abfa8affd4fc049fe4955b6aa4ac007ffff8014025cdb6671966e99a6ab6cd2b9e10f0254f16be780fbf3c9736d998459b2228aa491012a24a2000226664806d902
  | 1, 14 => 0x25cdb6671966eccb2a926504b992cce10cdd99641b6caadfbff55257133ffffe48a05be6dbffacb7f7ffb5493f825cdb6ef7b6ff88a2a925796fdfffffffdff55d7f24af2dfbfffffffbfeabafe495e6f7df7fffffddfffffbefff
  | 1, 15 => 0xfffffd5495d4cfffffffa87fea92ff480ff9ffa81fffcc9736d99c659bb32cab6d9512f7ff33dff37c455fc922c25cdb6ef7b6ff88a2a925782e03faa02b018bfa9eff50fffffffffffffffffffffffef78e3fdbf3ddfffe63efff
  | 2, 0 => 0xa0ee02afea6f3f53f0c97fc4b9b6cce32cdd9965524ca1204000000040000001b601dbf7fffffff7ff77dfedbbeff5497fa407fcffd40fffe64b8b2cc630cdd11411248a3ffffffffffffffffffffff8a70e3c09f345851460828c
  | 2, 1 => 0x928927ff592b2fff6a007f16fdfffffffdff55d7f24af05c07f540560317f53dfea1ae78e3c09f3c5851460828cfffffffffffffaaebf9257897e075a257f0eabf86dff3db55240000153044103fe21ac78a3c09f3c1af9e636fcf
  | 2, 2 => 0x1701fd501580c0ac0f120004b9b6cce32cdd11455248a3fd525fe901ff3ff503fff98a70e3c09f345af9e62cbceff5497fa407fcaac0092561b576dfffff767ffffedbffedfbfff56ffb3ffffff6de72678c3409d3c5ae9e43efcf
  | 2, 3 => 0x5cf1c52a545385f3cc7dae7fea92ff480ff9ffa81fffcc9736d99c659ba228aa49147fffffff6affe7ffffffff3ed5496ea407fcfd940fffe70d871c33b1c34d8e32b2c6b7befbf56ffe2fffffdf7e7ffffffff6affe7ffffffff3
  | 2, 4 => 0x4810000000100551406da866bdbefce7eddfbf7dd24fb095125988019b3324036d9136fffc02dfea78015fffc0f6d5490000054c00000ff8062152cfce7e547bf7dc00fb3fd525fe901ff3ff503fff9dbe6dbffacb7f55715492b8
  | 2, 5 => 0x25cdb6671966eccb2a92651fffffaa92ba9955d7f240036840066100641dd501b6e992e6db338cb376659549328da32491084900775d56da86daa92dc400fd9bb281fff8fa3f80abfa9fce80ac2015e4955b7ffffd59fffff803fc
  | 2, 6 => 0x5cf1c7813e78b5f3cc7df9e4b9b6cce32cdd99655b6ca802adaabb56ac000afc0158490003fd201587fea0003f07a556d5015d400ac0fed807fffffaa92ba99fffffff50c9512400001130000036c0152f74b77f537ffedf86dbfe
  | 2, 7 => 0x1701fffb7fabf0ac0f12579ffffffffffffffffffffffe48001fe900ac2ab000015876aa4b75203fe7eca07fff3faff6fffffff3fffffedfff6fdfffffffdff55d7f24af2dfbfffffffbfffffff6dff52f7db77fdb7fd455d492bc
  | 2, 8 => 0xfffffffffffffffffffffff2556daa92b00155d7e000009736d99c659ba228aa49146d5db7ffffdd9fffff927fdb7efff779de6eaaebf924516fdfffffffdfffffff24ff1b5524000015315450248a0747f0157f53f9fa9f876fff
  | 2, 9 => 0x25cdb6ef7b6ffccb2adb77d01564ddff6567fb7f400ff12264999c64c8b32ca89394fffffffffffffffffffffffdefbeffffffbbfffff7dffe21428f027c5061451800a33ffd75fedf9ffffff33ffffdbf7fffffff7ffffffc93fc
  | 2, 10 => 0xffffffffffffffffffffffe4a892cc400cd999201b6c8a4aadbffffeacfffffc01fe0055b402dfc018015f8000cfffffd5495d4cfffffffa872556dfffff567ffffe49ff7fffffffffffffffffffffffffffffffffffffffffffff
  | 2, 11 => 0x25cdb6451964eccb2adb615fffffffffffff55d7f24af123c00aada9ecd54f01b7ff8b80fea80ac06056078900092ab6fffffab3fffff6dffebfe3ffa27ff1ebff9efff3f68400661006408900000487ffffffffffffffffffffff
  | 2, 12 => 0x254496620066cdd940ffec7fffffffdabff9ffffffffcc9732489c219bb10c836d954855a3d7ff159ff9fe003fc0000000000000551406da864b9b6ccc22cd999655b6c8a97bedbbfedbfff6feb6dff24080000000800000012401
  | 2, 13 => 0x7dfdf7e73f7efdfbeefffde09830c0230c1498610b2c2adfbfffffffbfffffff6dff7fffffffffffffffffc93fcedffb6effb7fffdbfaffffe4b9b6cce32cdd99655b6cab6aedbffffeecfffffc93fe92a24b75b537fe64806dbbe
  | 2, 14 => 0x25effe67bfe6fccbbfdb65d2556dfffff567ddf7e00ef097bff1125713332eff6c8112e6db77acb7f665956dbba92ab6fffffab3eefbf00779461c70fd830e941867040c24aadbffffeacfbbefc01de747f0157f53f9fa9f876fff
  | 2, 15 => 0xffffffffffffffffffffffe0000000000000aa2809250b68c8066388644cd340926ae509040c6048810208924115cf1c7813e78b5f3cc7df9ffffffeef3beddfffffffdaedfbff55257133bbeff6c8112e2cb008c327261846db0a
  | 3, 0 => 0xfffffffffffffaaebf925784a892cc400cd999201b6c889512400001130000036c0164780155b53d9fa9e036fff25cdb4441144cccb2adb2056fdffeef3bcddfffffb6daadfbfffffffbffbbeff6ddf4955b7ffffd59fffff803fc
  | 3, 1 => 0xaa0005aa003002b0000180000000000000882009240adfbfffffffbffbbeff6ddf12e6db338cb376edb57ff6b92ab6fffffab3fffff6dffe6bdbefce7eddfbf7ddb6fbbffffffffffffeabafe495e12e6db338cb37665956db2a
  | 3, 2 => 0xffffffffffffffffffffffffffd2fffd4ffffffe1ffffdf7d75e04f9f3d7cf33ffe7a628400000284000003ec031701fd501580c0ac0f120014bdf6ddff6dffd9775b6efb68c92eefbaecccd354937ef47fb557ffff9fa9fff6fff
  | 3, 3 => 0x1701fd501580c0ac0f120012556dfffff56755d7e00af3a3f80abfa9fcfd4fc3b7ffa4780140953c1aa9e036fcfb7cdb7ff596fefff6adb7f5ffffffffffffffffff24ff09736d99c659bb32cab6d957ffffeaa4aea67ffffffd43
  | 3, 4 => 0xfffffffffffffaaebf92579f5fedffffffe755d7f00af05c025540000302b000480052a24b752037e7eca06dbf26dfff805bfd4f002bfff81e28038a00280101401820001fd57f540575302b03ffe01ef7df6aa4ae847ffffbed43
  | 3, 5 => 0xdabb6fffffbb3fffff24ffb2556dfffff567ffffe00ff123c00a04a9e0d54f01b7e7dbf7fffffff7ffffffedbfe0000000000000551406da876fdfffffffdfffffffb6ff897bff99eff9bf32eff6d9753e7df3fecf3f7679dedb3a
  | 3, 6 => 0xfaff6fffffff3fffffedfffd0a8055480fe14000100ac368c92eefbaecc89254015e5bf7fffffff7ffffffedbfeff5497fa407fcffd40fffe7fffffaa92ba99fffffff50edf36dffd65bfbbbcab6ddd75ff1d7ff5ffbfaff9f7fff
  | 3, 7 => 0xe8fe02afea7f3f53f0edffe91e0050254f06aa780dbf3ffffffffffffffffffffffff47f0157f53f9f21d864bbeedfe92afea7fff53f0ffffed0a8000000a8000001db00db7f6db14edf3f76fabffe792f7fe22dfe27e65dfed90e
  | 3, 8 => 0xb7edf7ff7f6fffffeedb7fc6bcbafc67cddfbf799b6fb89736d99c659bb76dabffb58900248802400012028000025cdb6671966eddb6affed66f9bfeee3bcdd9de5fb6ca89516d988459b33242b6d9100000155b515980000002bc
  | 3, 9 => 0xda324998e69912249500128bfe3ffa27ff1ebff9efff3f6bc92e67bbe4dddf55b7efc955b7ffffd59fffff803fcb7efffffffefffffffffffe4b9b6ddef6dffbb6d5fffffa3f80abfa9fcfd4fc3b7ff80000000000002a8a036d43
  | 3, 10 => 0xb7efffffffefffffffdb7fdb576d2292b20066dfe491064aadbffffeacfffffc01fe7ffffffffffffffffffffffffffffffffffffffff927f9441c50fd830e141867000c095125988019b3324036d915be6dbff28b7e7ffb56dbf2
  | 3, 11 => 0xda1001984019033440249a36fdfffffffdfffffffb6ffa08082063020408104400086d1924cc734c899a6a924d500ab6805bf803002bf000180000000000000aa280db50ff5525fa901ff3fe503fff992e6da2208a266edb57fd43
  | 3, 12 => 0xab6805bf803553ff6da9e00000000000000000000003ffffffffffffeabafe495e51871c3f60c3a50619c10305cf1c7ab7e7bb5f3cc7dfffffbb6ffeb2ffdffed5fffef68401fe900ec3ff50093f88b85feaa4ac060561f89000
  | 3, 13 => 0xda324998e6991334d5249aa4bdffccf3bcdd9977fb6cab68c9266312640cd3549268fffffffffffffd575fc92bca5cdb6ef596fefdb6adb7f56fdfffffffdfffffffb6ffbffffffffffffffffffffff92f7ff33dff37e65dfedb2e
  | 3, 14 => 0x30038500180400c03020012556dfffff567ffffe92ffbffffffffffffffffffffff92e6db338cb37445156da2afffffffffffffeefbfdb77dfeabfff4abff9ffa9ffffced7bfdfbffdbfffeffb6dff5bf7fffffff7ff77dfedbbe
  | 3, 15 => 0xff5497fa407fcffd40fffe62e03faa02b0181581e2400323e80abfa9ecfd4fc1b7ff8955b48adfc018135f8000c1601ed50158080ac0f10001fffffeef3beddfffffffdaedfbfffdeffbbffffff6df724080000000800882012441
  | 4, 0 => 0xfffffffffffffaaebfb6d7b2556dfffff567ffffe00ff1b7f6d1104553376fabfea1ed0800880008019a2012441da1003ba403b03344024de32556dfffff56755d7e00af3fd57ffe957ff3ff53ffff9fffffffffffffffffffffff
  | 4, 1 => 0x5df1d7813e78f5f3cc7ff9fffffffffffffffffffffffe4aadbffffeacfffffc01fe00000155b515980000002bc25cdb4441144cddb6affa860156d00b7f0060057e000309736d99c659bb32cab6d953efefbf39fbf7c5557492ac
  | 4, 2 => 0x6d5490000054c00000ff807d1fc555fd7fe7ea7e7dbffc0000000000000441009220c955b7ffffd59fffff803fc92ab6fffffab3fffff007f9ffffffffffffffffff24ff097bff99eff9bf76fffffb7ed192488424801124a80000
  | 4, 3 => 0xfffffd5495d4cfffffffa864b9b6cce32cddbb6d5ffdae4aadbffffeacfffffc01fe4901248c624081120a8001025cdb4441144cccb2adb205b9f78f5ffcf77fe7f8fbffcd7b7df14fdb3f7efbb6de77ffffeaa4aea67ffffffd43
  | 4, 4 => 0x48f002812a783553c06df9fb464922109200669aa49107ffffffffffffeabaffff5fc955b7ffffd59fffff803fcff5497fa407fcffd40fffe642082000000880000104003ffffffffffffeabafe495e6d7db7fffffd9fffffb6fff
  | 4, 5 => 0xfffffd5495d4cfffffffa87ffffffffffffffffff24ff3fffa5fffa9ffffffc3ffffb6aa4800002a6000007fc03354497e2006ecdf940db7c5dbff6ddff6ffffb7f5ffffd20c920029a404002549202ffaa4bfd203fe7fea07fff3
  | 4, 6 => 0x6d5490000054c00000db0044b9b6cdeb2cfd99655b6cea4aadbffffeacfffffc01fe12e6da2208a26665956d9025cfbef85bff8b5f3ff7df9e0156d55fff5660057e00af28c38e1fb061d2830ce081812e6db338cb376edb57ff6b
  | 4, 7 => 0xedffb6effb7fffdbfaffffe000000000000000000000024aadbffffeacfffffc01fe4955b7ffffd59fffff803fc25cdb6671966eddb6adb6d4bde3dfa27ff16bff9efbf3e00000aa900ac3d450001f87faa4bfdb53ffffea07ffff
  | 4, 8 => 0x92ab6fffffab3fffff6dffff5fedffffffe7fffffdbfffa3f80abfa9fcfd4fc3b7ff92a24b31003366eca07ff6392ab6fffffab3fffff6dffebde39f227df16bef9afbf3edfbffdde779bbbbeff6d957faa4bfd203fe7fea07fff3
  | 4, 9 => 0xffffffffffffffffff927f9b4649331cd322669aa49357a3f00abda9fcfd4f83b7ffdbf7fffffff7ffffffedbfefffffd5495d4cfffffffa87d0a80556d4fe7ea281dbffedfbfffffffbfffffff6dff7ffffffffffffffffffffff
  | 4, 10 => 0x25cdb4441144cccb2adb2044bdbecce7ecdf9975db6cbbfd525fe901ff3ff503fff9b6aa4800002a6000007fc035c5087812a78b5f1407df9e4b9b68882289999655b640ba3f80abfa9fcfd4fc3b7fff6ffdb77fdbffd455d492bc
  | 4, 11 => 0xfff497fb6a7fffffc0ffffe4b9b6dce76ddf99655b6eb800000000000000000000007ffffffffffffffffffffffb74495500044cffd40db2852556dfffff567ffffe00ff3ff76dffd65ffbffdabfffdae78e3c09f3c5af9e63efcf
  | 4, 12 => 0xedfe96efea7fffdbf0ffffe0156400b7600600574000337befbfffffeeeabafc415e12a24b3100336664806db226d5490000054c00000ff8064b9b6cce32cdd99655ffcad73c71e04f9e2d7cf31f7e7ef2843fd203dc7fea03eff3
  | 4, 13 => 0xfffffffed5ffcffffffffe7b4649331cd322669aa4935402ada016fe00c00afc00060b80fea80ac060560789000050090000000c00000120004b9b6cce32cdd99655b6ca85c07f540560302b03c48000b80fea80ac060560789000
  | 4, 14 => 0xe8fe02afea7f3f53f0edffe902000000020000000490068c38e1fb061d2830ce08187faa4bfd203fe7fea07fff36d5490000054c00000ff8064b9b6cce32cdd99655b6ca89512400001130000036c01747a0155b53f9fa9e076fff
  | 4, 15 => 0xff5497fa407fcffd40fffe7d1fed55ffffe7ea7ffdbfffa3f80abb01fc3d4fc3b7f9fffffffffffffffffffffffb74497fa406fceed00db7656fdfffffffdfffffffb6ffbf3ff1ebff9feffcff3f7ff80000155b515980000002bc
  | 5, 0 => 0x55140002812556dfffff567ffffe00ff09512400001131104036c815ba24bb9003367fea06db62fffffffffffffaaebf9257890200000002000000049007fffff55257533ffffffea1f47f0157f53f9fa9f876fff
  | 5, 1 => 0x37cdff771de6ecef2fdb6540a0368802201811014240024aadbffffeaceabafc015e2e7df7c2dffc5af9ffbefcf00a140013e0030028c000196fdfffffffdfffffffb6ff89736d1146513b32cab6c8512f7ff77fff7fe65dfedbbe
  | 5, 2 => 0x25cdfe671de6eccb2fdb655d1fc055fd4fe7ea7e1dbffd7fc75f44f9e3d7ff31ffe7ffaa4bfd203fe7fea07fff3e8fe02afea7f3f53f0edffffffffaa92ba99fffff2450177c7df04fde3d7ef39ffe7fffffffffffffd575fc92bc
  | 5, 3 => 0xfffffffffffffaaebf925792556dfffff567ffffe00ff36aedbffffeecfffffc01fe5bf7dbfffdb7fffffd6dbfe92ab6fffffab3fffff007f9d1fc055fd4fe7ea7e1dbffe4aadbffffeacfffffc01fe7faa4bfd203fe7fea0493f0
  | 5, 4 => 0x551406da87dbbb6ddeb2ffdfb6d5fffed20400000004000000000007fffffffffffffffffedbfe000000000000000000000012556dfffff567ffffe00ff3a3f80abfa9fcfd4fc3b7fff6ffdb77fdbfffedfd7ffff
  | 5, 5 => 0xb7efffffffefffffffdb7fdfffffffffffff55d7f24af24aadbffb56ac3ffffc01f836aa4800002a6000007fc03fffe97ffea7ffffff0fffff2556dfffff567ffffe00ff3a3f80abfa9fcfd4fc3b7ffc955b7ffffd59fffff803fc
  | 5, 6 => 0x1701d5501400c0ac0c1200000000556d45660000000af00000088c208880000001147ffffffffffffd575fc92bc481000000010000000248022e03faa02b0181581e24002dfbfffffffbfffffff6dff1af6faa20aa266fdf76d942
  | 5, 7 => 0xab6805bf803002bf00019b576dfffff76755d7e00af3ebfdbffffffcffffffb7ff8b80fea80ac060560789000000002ab6a2b300000005784b9b6ddef6dff99655b6ef80028a01206000000cc00007faa4bfd203fe7fea07fff3
  | 5, 8 => 0x25efb667bb66fccbbadb65cb9e38f027cf16be798fbf3e5eaffffffeaffffffc49fe0900b6a80ac000560780000fffffffffffffaaebf925782e03faa02b0181581e24003fffff55257533ffffffea1d08718376083a5041941030
  | 5, 9 => 0x556d45660000000af1b55240000153000003fe01ed5db4ceffcc99135f8009cb7efffffddefefffffdb7f56fdffeed2bcd9fffffb6d88d7b7df9cfdbbf3aebb6dd77fffffffffffffffffc93fc
  | 5, 10 => 0x88620910000000129f9ff8f5ffcff75457920af3fffff55257533ffffffea180000155b515980000002bcda30419866191334c4249abb4649331cd322669aa493549736dbbdedbff32cab6ddf12a24b3100336664806db22
  | 5, 11 => 0xff5497fa407fcffd40fffe7fffffffffffff55d7f24af173c71e04f9e2d7cf31f7e7b6eedb338cbb7665957ff2b00ab6805bf803002bf00019ffffffffffffffffffffffffd52554001532ab00248005bf7fffffff7ffffffedbfe
  | 5, 12 => 0xb7efffffffefffffffdb7fdfffffaa92ba99fffffff50ffd525fe901ff3ff503fff980000000000002a8a036d4392ab6fffffab3eefbf00779b576dfffff76777dfe49bf7fffff55257533ffffffea1a678c3409d3c5ae9e43efcf
  | 5, 13 => 0xe8f402ab6a7f3f53c0edffe4a892dd480df999201b6eca4aadbffffeacfffffc01fe7ffffeaa4aea67ffffffd43fffffd5495d4cfffffffa869176d00b7f2060057e49036dfbfffffffbfffffff6dff3efefbf39fbf7efdf77ffef
  | 5, 14 => 0x25cdb6671966eccb2adb65400000556d45660000000af297bed99e659bbf6feb6db57fffffff6affe7ffffffff348f142813e783553cc6df9e0002d0002b0000001e00003a3f80abfa9fcfd4fc3b7ffffaa4bfd203fe7fea07fff3
  | 5, 15 => 0x25cdb6671966eccb2adb655fffffaa92ba99fffffff50c00000aada8acc00000015e7fffffffffffffffffffffffff5d7fb7e7fffffccffffe90200110c432200000492549736dbbdedbff32cab6ddf5bf7fffffff7ffffffedbfe
  | 6, 0 => 0xff5497fa407fcffd40fffe7b4649331cd322669aa493549736d9146593b32cab6d850b80fea80ac0605607890005a104910049000240524802b9e38f56fcf76be798fbffc00000a04a8a0c0000001467ffffeaa4aea67ffffffd43
  | 6, 1 => 0x25cfbe6799e6eccb3bdb655f4a80ff480fe1ffa81dbfcffffff55257533ffffffea1f47f0157f53f9fa9f876fff92ab6fffffab3fffff007f9fffffffffffffddf7f24ef3ffffffffffffeabafe495e747f0157f53f9fa9f876fff
  | 6, 2 => 0xffffffd5bffcfffffffff9ffffffffffffff55d7f24af368c926429a604cd3549262dbe6dbbb8cb377ffb56db6a5cf1c7813e78b5f3cc7df9f2556dfffff567ffffe00ff133c20a04a9e2d54f01f7e7d2f7da2248a267edfd6d942
  | 6, 3 => 0xff5497fa407fcffd40fffe60156d00b7f0060057e000300000000000000000000000004493338c9114451500228ff5497fa407fcffd40fffe7fffffeef3bedd55d7f248a002ada016fe00c00afc00065be6daaa08a267ffb56d942
  | 6, 4 => 0x551406da87d1fc055fd4fe7ea7e1dbffc9736d99c659bb32cab6d955bf7fffffff7ffffffedbfe254496620066ccc900db645461c70fd830e941867040c3fffffffb57ff3ffffffff980000000000002a8a036d43
  | 6, 5 => 0xfffe97ffea7ffffff0fffffd1fc055fd4fe7ea7e100ff3a3f80abfa9fcfd4fc3b7ffb6aa4800002a6000007fc033705fd501584c0ac0f92000000000548006000000000c3fd525fe901ff3ff503fff9ae78e3c09f3c5af9e63efcf
  | 6, 6 => 0xfcf5c7ab7e7fbff3ccfdffffea92ff480ff9ffa81fffcdb5524aada9ffc00003ff5fb6aa4800002a6000007fc030000000000000000006d8064b9b6cce32cdd99655b6cabfd525fe901ff3ff503fff98000000095001800000000c
  | 6, 7 => 0x254496630866ecc900db655fffffffffffff55d7f24af09736d99c659bb32cab6d954955b7ffffd59fffff803fc6d5490000054c00000ff8060156d00b7f0060057e000309736d99c659ba228aa49142e78e2809f285af9e63ed4f
  | 6, 8 => 0xffddb7ff597feaae2a92571d1fc055fd4fe7ea7e1dbffffd525fe901ff3ff503fff9fffffeaadfea7fffffffd4f00ab680495800002bf00000daa9200000a9800001ff00e8c3841fb001d2830c208187ffffeaa4aea67ffffffd43
  | 6, 9 => 0xc8fa02afea7b3f53f06dffffea92ff480ff9ffa81fffcc00000aada8acc00000015e24080155b51d980000126bd0000000000000551406da86b9e3df027ff16be79efbf3c008920029a0040025400026d5db6aa4ac807ffff92541
  | 6, 10 => 0x25cdb4441144cccb2adb205fffffffffffff55d7f24af28c38e1fb061d2830ce08187faa4bfdb53ffffea07ffff000002aa402b00000000561d1fc055fd4fe7ea7e1dbffd23c00a04a9e0d54f01b7e7804490028c8010011500008
  | 6, 11 => 0x1d1fc055fd4fe7ea7e1dbfff68c926639a644cd354006a747f0157f53f9fa9f876fffb7efffffffefffffffdb7fc9020000000200000004900768c926639a644cd354926a92e6db339db37e65956db2e
  | 6, 12 => 0x7df5d7e33e7efdfbccfffdfdbff6ccf32eddfb7f5ffdaffd537fe913ff3ff517fff9f4ff0957f53fbfa9f877fff00ab6805bf803002bf000180156d00b7f0060057e00033a3d00aada9fcfd4f03b7fffffffeaa4aea67ffffffd43
  | 6, 13 => 0xfffffff7bffefffffffffdefbfbef8a7ef9fbf7ddfff3d73e79f9cfdeaf7efb9f7f7ffffebffff3ffffffe7ffff7dfdf7671d76edfbeeffed6fbfbea882aa99bf7ddff50ffffffffffffffbbeff6ddf747f0113c43b17a9f876f6b
  | 6, 14 => 0xa30e385481844a0c3382001d9ff0d5ff4ff7fa7f1fbfffa3f80a16a9f0fd4fc3b7e7fffaebfd2a3fe7ffe67fff380aa000480000f53f000281ffbb6ffca2ff9ffed5fffcffffffffffffffffffffffffe7fe3d7ff3fdff9fe7efff
  | 6, 15 => 0xfffdf7ff7f7fffffeeffffffea92ff480ff9dda01b6ecbe3fd1ebff9fcffcff3b7ffffffffeadffe7ffffffffcf5830418026181130c42498bbde38ff6fcf77fff98fbfffffffffffffffffffffffffef7df7eadffc5fffffbefcf
  | 7, 0 => 0x7dfdf7e73f7efcebaedb75df5fc0fffd4fe7fffe1dbffffffffffffffffffffffffffffffffffffffffffffffffffffff7695f6cfffffffec7ffffffffffffffffffffffe0828a1fb060c2830cc0018742a0000002a07a8a076d43
  | 7, 1 => 0xffffffffffffffffffffffff9ff8f0b7cf97fe7f9fbf3e4aadbf56fea0fffffc01e67fffffffffffffffffffffffffffffffffffffffffffff24000aa000001ffa8000503f7ffdfbffdffffeffbffffef7df7fffffddfffff883fc
  | 7, 2 => 0xff5497720076cffd40ffec7fffd2aa900a99fffe1ff50fb7fed11245533f6febfea1ffffffeadffe7ffffffffcfffddb7771976efff6affed7fdffdfffffff7ffffffbfffff565fed61ffbffd23fffdbeaa4bf1003f66fca07ffe3
  | 7, 3 => 0xffffff559df4efffffffe97fffffffffffffffffffffffffd7554051533fff33fea1fe7f43d7f53fdff9f87efffffffffffddffefffffffff7fffffffffffffffffffffffffffffffffffffffffffffd1871c3f60c3a50619c1030
  | 7, 4 => 0xfcffc50494548ff3fcfda86fbbb6fce32fddbf6d5fffae4aa81fffa8acffffc001fe7fffffea4afe67fffffffc3ffffffffffffffffffffffffffffffffffffffffffffffffd75fedf9ffffff33fffff47f9377fdbf9fedfd76fff
  | 7, 5 => 0xa304107a40074a0c0082061fffffffffffffffffffffffffd75fedf9ffffff33ffffffaa4be8003e67fea07ffc3fffffffffffffffffffffff90640111c4322621a049357ffffffffffffffffffffff90861833008324041141020
  | 7, 6 => 0xfffe97fec07fcffff0fffe724449331cd122669aa003525bafbfffffaefffffd65ff7fffffffffffff77dfedbbedefbeffffffbbfffff7dfff65dedfffffde7fffff92ffbfffffffffffffbbeff6ddf76ffdb77fdbfff65dd6dbbe
  | 7, 7 => 0xffddb7ff597feeef2adb775fffffeef3beddddf7fb6cabfffffffffffffffffffffffffffffffffffffffffffff7cfdc7a73e7ebdf3ecfdfdfbdf7dffffff77ffffefbfffa3f800120150280ac200007ffffffffffffffffffffff
  | 7, 8 => 0xffffb7fffb7ffffffaffffffffffeef3beddfffffffdaffffffffffffffbbeff6ddf7ffaebe89f3e7fffe67ffcffffffd5495d4ceefbfdb205ffbb6ffeb2ffdffed5fffefffffff56fff3ffffffffe7fe7fe3d7ff3fdff9fe7efff
  | 7, 9 => 0xffffffffffffffffffffffffffffeef3beddfffffffdafebfdbffffffcfffffe01fe7fffffffffffffffffffffffffffffffffffffffffffffffbb6aa822a99ffed5ff50e4a851fedf8acffff3001fe7fee4bffa43ff7ffb07fffb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 91 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 91 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 976 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 976 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 976 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 976 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 23
  | 7 => 368
  | 8 => 186
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf4921782deceab9ade998c3cdabdef7dd932fda8cf129b35cb02d202c0fd26419d8dc7e5964e27299473a27e61959c345d1250c056a02c2b47bef4533f6cfb603f188b823eafc807265ef0f414556a1c105960d607a3a9d603328fab
  | 7, 0 => 0x2ba14e5f29a144a8287f38ec28370b7227b71d742795f4ba27531fb926cf67d325aa705424e08d72249f76b323bd7fd623981680237cdf7522e324e6228d49a2220049b521aab8b821811b9d20e5525020cdd001202c095d1dd37b561d5ce72518780cfb1838238b17c643f81677a1761634d81615cc623d15323cde14cb53df13f7d32513a9910b130cb9c81268610c12344f221221086011ed677b1002ae950fd0eae90f3ad1d20c7697f70b20270b0a8dbed60a27a3d7099b0d3f091783d607c4f17b079798d60644aa03060a6a3f05adbcb60508f76c04f27c6e04ddda7904bc78390469870f03b2246a035deb4a02dd72760285c8da00ddacaa002bd691
  | 7, 1 => 0x588dd5fc57b394f053f4d42852fd198e51b27c0b51413f6d508cb8124ff74e764fee32ef4f794c924ddd2f934d5756d34c76b6584a4638e348d2a5ec45213bc1449cab7f447f081143c02be142c0e66d4238d4a842281bed421dfd1941f4c3ec41c9edef3f341a963e87bd2c3e29e5f33e2400eb3e06d4c33d8060213d7fd1de3d79f0be3c5a87423b54e5a03ac8ab9f39b588833926d0fb37230fee36fff84636e9b4de35b978e2343e2e1c341521d8330fd5ca32f7a626327e91ab32607e9c3202a67730fdb59830cc821c30166e862ff1a14d2fab20bf2eecde952e8bd2fe2e51cea52e2e14752dc2dfc42db8c1c32d3c4e342d2626e52c6796e52bb7946e
  | 7, 2 => 0x82bdd06b8146080f8031dae58030abf1800163fe7f16c98d7f0181c57ef40c837e1a41d17dab24af7d6d98b07c35fc257bad60697b6057077b3c6fc47b2df68d7a7d51517a4dbe1a79f6d084787d4dbb78273e62744b2fc672ba791d728c1df77261ed79722f1a6070c409cc70584e376e872d706da735336d9e99316d9071996d0f56f16bfb4b7e6a7398016889e07367fe6ecb6770f19466dbb401668d86cd65cee4de64b2fce3640b0b2163e67dd563e0daa3638ebfe462ccf2c461f528b4617e618d60fd27c85fc444005f607b675f58cc9f5e7a48b85e542e935d8b50955d2738d75d2251fb5c35b7855c19f3645aa9b19959b50b9859775ad458ff5b21
  | 7, 3 => 0xb2ab3aa7b28eac9cb1bad7c1b14d27d4b1209a82b01f7f16affadb47af18598aae42d19aad46f683ac013418ab658904aa66fef0a9873909a9430d46a8a488f4a890d603a84c7657a80442f3a7d3d57ba7776998a7732e94a70bae03a5d11986a49e2640a46037bda22fb625a11191f4a0ef8ea5a0d8e4b1a0b572eaa0517a1a9ee8402f9ec525f09dd94d0a9db7aeba9d693aad9d2c109c9a3a2cdd9937aee398b8596997033c9d96dbb83895c5ea9c9085ce4d901edd428faa386b8eac1c1c8da82eed8d6196138c9120fe8c5bedf68c3546d98b41cc588afb01f28a6c67b38a6a919c89e1cbbf89a8159287fa661785d32e13846045eb84408b8683b5fb24
  | 7, 4 => 0xdf5e8ecfdebad3e1ddba3b5ddc944d12dc48edbadc3ecb7bdc1e7956db89aee9db640746db57d808db4e918ddb12c36ddb126aabdaeafa2fd9c403e7d8bcdf0bd7eff94dd7b78622d70629ebd7004d53d53a5323d4f9c91cd40fa247d3a96ad8d1f036bacffe75a4ceb9b6ddcdb5eb8acd221a8cccf611f9cbc0b069ca0578e5c8894cafc8024131c7e3b267c439c78cc412c2bac3f6374ac219a844c1816788c11c134cc03691f8bf9eb5febf6f9b69befef43fbe31eb63be28080dbe1ecd1cbd343ab3bd0f724abbacd4a2ba28122bba1b9cc9b99d2edcb98de3f4b7a8b42ab7a087e6b7599c14b73af671b6223002b5c72fceb44b4698b3a760c3b398956e
  | 7, 5 => 0xfffc5d93ffa51c9efef5b678fe2600bafd5d2f32fcef2995fb762a92fb48ea22fa63eaaef8ad77d9f72cb833f65cc7a3f5fe56ccf5aa601df53ae9b1f473714bf0efa983f0c1a738efea4737efc8a02fee232b98ec3446d8ebf8ab0bebc13645eb693e5beb5b6847eb1bcae4eab87239ea43a18aea27aeb4e888e5d8e879b903e804970ae772088ce6d02b6de5fdd998e3d1af63e391f66be3132718e2989782e270f368e2409462e1693461e11b01c6e0943642dfcc4edcdf9f142bdf752a01
  | 8, 0 => 0x53064a7250a5f51e4f8c4ec84b68370a4999d4f8493fdda94732c7a146710d204518904744bce07c4127055141063c8740e84f8e40c7e7073f2081f13ef803273d4653de3cecc752378e462f375cae67373921053674907335758c3a353ad8eb343d60ba31cd2cc23152d1b92eada9342dbc729b298a64c928775138281f5435264ef7d724ebbc022337f35b1aea0a4d1795e897166637bb15d593211583786213753dcd134c04e311f56dd81148f4dd113370610fccaf800f3fa5900f1efb710ebc67fb0e0eabe20dd52f760c0d30c80a318f15089092cb0833f081074f616d060e4837053879fc04d926380373a72902aad2c502364b0c00e490f200e34df1
  | 8, 1 => 0xb2f317fab29d1a79b1c03c6daec60e88ad8c860fad2b887fab2c30bbaa179779a390573ea31aba409ea809f79db428559d88b8ae9c2db8489b53d30196d0746a95cf9faa95a5e40293ed392e92e93b1e9222e7708ed83cbc8e6174548e2c693f8dbb17a38cbc55858c564a1f8a5c0031878bfb7786ca8c498552cf17847d64f584515c6283f51b857df89e587d7af2fe7b9511f57b42f73677e7dc9d769239d8762e800a7583527674b531aa748f851c73f5bfea73ce2ab6701cc08b6ffad12e6fdeeb236dbc6b37687be4eb6673a3f364fe0ced62c0d36d61ea5a3f610435b360e2837260b4fdac5d931383586cdc5d57071c3856be7b5a55eec6f455ca6f1f
  | 8, 2 => 0xff4ee851fbb07c3ffb7dff07fad91c3efa8ae9a3f9cf5244f98822def6288c93f60d202bf4d53b27f4062968f3b5d1abf3481209f27bd459f11ca230f110d2ecf08bbb4af023cf4bed407379eb937f53ea6b2033ea52f08fe682d354e2a438f4e04b7191def13f23dd4e61d9d9ce1a0cd98aad38d8a178c2d85ec19bd3803890d33ae6d7d2cc32a8d20732cdd12c9509d037d80ccf539ec1cd087d4bcbf8a2e1cad798a1c8d4d1d4c7b2b977c6961c3bc57106b6c319c056c28895cfc2838668c23db30dc0847af0bf932072bf203be4beaa9bedbd803bb0bb57e24fb8d96746b8c5c946b87c35b6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xd4100d4100d4100d4100d4100d4100d4100d4100d410000000d4100d4100d4100d4100d4100d4100d4100d4100d4100d4100d4100d4100d4100
  | 7, 0 => 0x100001000000000000000000000000100000000000000000001000000000000000000000000000000000010000000000000010000100000000010000000000d41000000100001000010000000000
  | 7, 1 => 0x100000000010000000001000000000000000d41000000100000000000000000001000010000000000000000000000000000000000000000000000000000000000010000000000d41000000100000
  | 7, 2 => 0x10000000000000000000000000d410000000000010000000000000000000100000000010000100001000000000000000000000000000000000010000000001000000000000000
  | 7, 3 => 0x100000d410000001000010000100000000000000100000000000000000000d4100d4100000000000000001d410000000000000000000000000000000000001000000000100001d410000000
  | 7, 4 => 0x10000100000000000000100001000000000000000000010000100000000000000000000000000000000000d4100000000000000000000010000000001000000000000001000000000100000
  | 7, 5 => 0x10000000001d41000000000001000010000000000000010000000001000000000100000000000000100001000010000000001000010000000001000010000000000d410000001000000000100000
  | 7, 6 => 0xd41000000000000000010000000000000010000000001000000000000001000000000000000000000000000001000010000000000000000000100001000000000100000000000000100001
  | 7, 7 => 0x1000010000000000000000000100000000000000100000000010000000000000000000100000000000000100001000010000000000d4100000000000100001000010000000000000010000000001
  | 7, 8 => 0x100000000010000000000d4100d410000000000000000100000000000000000000000010000000000d41000000000000000000000100001000010000000001
  | 7, 9 => 0x100000d41000000100001000000000000000000000000000000d41000000000000000010000000001000010000000000000010000000000000000000100000000000000100000000000000000001
  | 7, 10 => 0x100001000010000100000000000000000001000000000100001000000000000000d4100000000000100000000010000000001d4100000000000000001000010000100000000000000000000
  | 7, 11 => 0x1000000000000001000010000000000000000000100001000010000100000000010000100000
  | 8, 0 => 0x100000000010000000001000000000000000000000000000001000010000100001000010000000001000000000000001000010000100001000010000000000000010000000001000010000000000
  | 8, 1 => 0x10000100000000010000100001000000000000001000000000100000000010000000001000010000100000000010000000000000000000100000000010000000000000000000100000
  | 8, 2 => 0x1000000000100000000000000100001000000000000001000000000100000000000000000000000000000000000000000000000001000010000000000000000000000001000010000000001
  | 8, 3 => 0x1000000000000000000000000000001000010000000001000000000100001000000000000000000010000100000000000000100000000010000100000000000000000001000000000000000
  | 8, 4 => 0x100000000000000000001000010000000001000000000100000000000000100001000000000000001000000000000000000010000000001000010000100000000000000100001000010000000001
  | 8, 5 => 0x100001000000000100001000010000100000000010000000000000000000100000000010000000000000000000100001000000000000001000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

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
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 37 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 37 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_656 : ∀ i, 656 ≤ i → i < 669 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 656 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 669 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 z6_432) (range_split z6_448 (range_split z6_464 z6_480)))) (range_split (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))))))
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
private theorem z7_2640 : ∀ i, 2640 ≤ i → i < 2650 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 2640 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2650 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640)))))) (range_split (range_split (range_split (range_split (range_split z7_656 z7_672) (range_split z7_688 (range_split z7_704 z7_720))) (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800)))) (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 (range_split z7_864 z7_880))) (range_split (range_split z7_896 (range_split z7_912 z7_928)) (range_split z7_944 (range_split z7_960 z7_976))))) (range_split (range_split (range_split (range_split z7_992 z7_1008) (range_split z7_1024 (range_split z7_1040 z7_1056))) (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 (range_split z7_1120 z7_1136)))) (range_split (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 (range_split z7_1200 z7_1216))) (range_split (range_split z7_1232 (range_split z7_1248 z7_1264)) (range_split z7_1280 (range_split z7_1296 z7_1312))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1328 z7_1344) (range_split z7_1360 (range_split z7_1376 z7_1392))) (range_split (range_split z7_1408 z7_1424) (range_split z7_1440 (range_split z7_1456 z7_1472)))) (range_split (range_split (range_split z7_1488 z7_1504) (range_split z7_1520 (range_split z7_1536 z7_1552))) (range_split (range_split z7_1568 z7_1584) (range_split z7_1600 (range_split z7_1616 z7_1632))))) (range_split (range_split (range_split (range_split z7_1648 z7_1664) (range_split z7_1680 (range_split z7_1696 z7_1712))) (range_split (range_split z7_1728 z7_1744) (range_split z7_1760 (range_split z7_1776 z7_1792)))) (range_split (range_split (range_split z7_1808 z7_1824) (range_split z7_1840 (range_split z7_1856 z7_1872))) (range_split (range_split z7_1888 (range_split z7_1904 z7_1920)) (range_split z7_1936 (range_split z7_1952 z7_1968)))))) (range_split (range_split (range_split (range_split (range_split z7_1984 z7_2000) (range_split z7_2016 (range_split z7_2032 z7_2048))) (range_split (range_split z7_2064 z7_2080) (range_split z7_2096 (range_split z7_2112 z7_2128)))) (range_split (range_split (range_split z7_2144 z7_2160) (range_split z7_2176 (range_split z7_2192 z7_2208))) (range_split (range_split z7_2224 (range_split z7_2240 z7_2256)) (range_split z7_2272 (range_split z7_2288 z7_2304))))) (range_split (range_split (range_split (range_split z7_2320 z7_2336) (range_split z7_2352 (range_split z7_2368 z7_2384))) (range_split (range_split z7_2400 z7_2416) (range_split z7_2432 (range_split z7_2448 z7_2464)))) (range_split (range_split (range_split z7_2480 z7_2496) (range_split z7_2512 (range_split z7_2528 z7_2544))) (range_split (range_split z7_2560 (range_split z7_2576 z7_2592)) (range_split z7_2608 (range_split z7_2624 z7_2640))))))))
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
private theorem z8_1360 : ∀ i, 1360 ≤ i → i < 1367 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 1360 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1367 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320))))) (range_split (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400))) (range_split (range_split z8_416 (range_split z8_432 z8_448)) (range_split z8_464 (range_split z8_480 z8_496)))) (range_split (range_split (range_split z8_512 z8_528) (range_split z8_544 (range_split z8_560 z8_576))) (range_split (range_split z8_592 (range_split z8_608 z8_624)) (range_split z8_640 (range_split z8_656 z8_672)))))) (range_split (range_split (range_split (range_split (range_split z8_688 z8_704) (range_split z8_720 (range_split z8_736 z8_752))) (range_split (range_split z8_768 z8_784) (range_split z8_800 (range_split z8_816 z8_832)))) (range_split (range_split (range_split z8_848 z8_864) (range_split z8_880 (range_split z8_896 z8_912))) (range_split (range_split z8_928 (range_split z8_944 z8_960)) (range_split z8_976 (range_split z8_992 z8_1008))))) (range_split (range_split (range_split (range_split z8_1024 z8_1040) (range_split z8_1056 (range_split z8_1072 z8_1088))) (range_split (range_split z8_1104 (range_split z8_1120 z8_1136)) (range_split z8_1152 (range_split z8_1168 z8_1184)))) (range_split (range_split (range_split z8_1200 z8_1216) (range_split z8_1232 (range_split z8_1248 z8_1264))) (range_split (range_split z8_1280 (range_split z8_1296 z8_1312)) (range_split z8_1328 (range_split z8_1344 z8_1360)))))))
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

def target (x : Fin 7 → Bool) : Bool := (340281920782435699254949375049245655040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102210__k11_aux

theorem PEqualNP.Outside.V_meta_102210__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281920782435699254949375049245655040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281920782435699254949375049245655040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102210__k11_aux.upper, PEqualNP.Outside.V_meta_102210__k11_aux.lower⟩
