import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101498__k11_aux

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

def dom_104 : Nat := 0x101000001010000010100000101
def goal_104 : Nat := 0xffffffffff00ff00ff00ff0000000000ffffffffff00ff00ff00ff0000000000
def roots_104 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_86 : Nat := 0x5500550000000000550055
def goal_86 : Nat := 0xffffc0c0ffffc0c0f0f00000f0f00000ffffc0c0ffffc0c0f0f00000f0f00000
def roots_86 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffffffff00ff00ff0000000000ffffffffffffff00ff00ff0000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xffffffc0ffffffc0f0f00000f0f00000ffffffc0ffffffc0f0f00000f0f00000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xffffffffc0c0c0c08080808000000000ffffffffc0c0c0c08080808000000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffffffffffc0ffc0ff00ff0000000000ffffffffffc0ffc0ff00ff0000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffffffff00fff0ff00f0f00000ffffffffffffff00fff0ff00f0f00000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffffffc0c0f0f00000f0f00000ffffffffffffc0c0f0f00000f0f00000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffffc0ffc0ff80ff8000000000ffffffffffc0ffc0ff80ff8000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffffffc0c0f0f08080f0f00000ffffffffffffc0c0f0f08080f0f00000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffffffc0fff0ff00f0f00000ffffffffffffffc0fff0ff00f0f00000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffffc0fff0ff80f0f00000ffffffffffffffc0fff0ff80f0f00000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_104
def pairsG : List (Nat × Nat) := [(8, 40), (8, 72), (32, 40), (32, 96), (64, 72), (64, 96)]
def r1sG : List Nat := [8, 8, 32, 32, 64, 64]
def r2sG : List Nat := [40, 72, 40, 96, 72, 96]
def mpG : Nat := 0x3f
def pool6G : List Nat := [35219811878952]
def xsM : List Nat := roots_104.map (· &&& dom_104)
def goalM : Nat := goal_104 &&& dom_104
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3c498412
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4040000000000000404000000020000000200000002000000020101000001010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 105 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc0f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2d5fa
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_104 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_104 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_104 == dom_104) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_104 goalM u ys) : RunD dom_104 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_104 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_104 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_104 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_104 roots_104 goal_104 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_104 goal_104 := by
    have h0 : isConstB dom_104 goal_104 = false := by decide +kernel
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

end S_104

theorem low_104 : Lower dom_104 roots_104 goal_104 4 := S_104.noCircuit

namespace S_86
def pairsG : List (Nat × Nat) := [(4, 20), (6, 22), (6, 70), (16, 20), (16, 80), (18, 22), (18, 82), (64, 80), (66, 70), (66, 82), (68, 70), (68, 84)]
def r1sG : List Nat := [4, 6, 6, 16, 16, 18, 18, 64, 66, 66, 68, 68]
def r2sG : List Nat := [20, 22, 70, 20, 80, 22, 82, 80, 70, 82, 70, 84]
def mpG : Nat := 0xfff
def pool6G : List Nat := [19818091008020, 72645182100560]
def xsM : List Nat := roots_86.map (· &&& dom_86)
def goalM : Nat := goal_86 &&& dom_86
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x34ee9362
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00000000000000aa000140014000000000014001422002200000000002200225500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 87 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x78c07366f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafbd2f766fd4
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_86 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_86 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_86 == dom_86) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_86 goalM u ys) : RunD dom_86 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_86 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_86 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_86 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_86 roots_86 goal_86 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_86 goal_86 := by
    have h0 : isConstB dom_86 goal_86 = false := by decide +kernel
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

end S_86

theorem low_86 : Lower dom_86 roots_86 goal_86 5 := S_86.noCircuit

theorem low_120 : Lower dom_120 roots_120 goal_120 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010000010100000101000001010000, 64, 80)] (by decide +kernel) (by decide +kernel) low_104

theorem low_94 : Lower dom_94 roots_94 goal_94 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x550055000000000055005500, 64, 72)] (by decide +kernel) (by decide +kernel) low_86

namespace S_103
def pairsG : List (Nat × Nat) := [(6, 70), (7, 39), (7, 71), (32, 96), (33, 97), (34, 98), (35, 39), (35, 99), (36, 100), (37, 39), (37, 101), (38, 39), (38, 102), (64, 96), (65, 97), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (68, 100), (69, 71), (69, 101)]
def r1sG : List Nat := [6, 7, 7, 32, 33, 34, 35, 35, 36, 37, 37, 38, 38, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69]
def r2sG : List Nat := [70, 39, 71, 96, 97, 98, 39, 99, 100, 39, 101, 39, 102, 96, 97, 70, 98, 71, 99, 70, 100, 71, 101]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [73817722930784, 73697933615174]
def xsM : List Nat := roots_103.map (· &&& dom_103)
def goalM : Nat := goal_103 &&& dom_103
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1f42f39e
  | 5, 0 => 0x57a150e6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f0000000f0000000f0cc000000cc000000cc000000ccff00000000000000ff00000000c0000000c0000000c0000000c0aa000000aa000000aa000000aaff000000ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 104 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0f838798e7003ff000601f3236b7fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3d4fa3af9ae7aafff4aa691f3276b7ff5bd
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_103 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_103 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
  scr dom_103 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_103 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_103 roots_103 goal_103 6 := by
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

theorem low_103 : Lower dom_103 roots_103 goal_103 6 := S_103.noCircuit

theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444000044440000444400004444, 68, 70), (0x5050000050500000505000005050, 66, 70)] (by decide +kernel) (by decide +kernel) low_104

namespace S_124
def pairsG : List (Nat × Nat) := [(4, 20), (8, 40), (8, 72), (12, 28), (12, 44), (12, 76), (16, 20), (16, 80), (24, 28), (24, 56), (24, 88), (32, 40), (32, 96), (36, 44), (36, 52), (36, 100), (48, 52), (48, 56), (48, 112), (64, 72), (64, 80), (64, 96), (68, 76), (68, 84), (68, 100)]
def r1sG : List Nat := [4, 8, 8, 12, 12, 12, 16, 16, 24, 24, 24, 32, 32, 36, 36, 36, 48, 48, 48, 64, 64, 64, 68, 68, 68]
def r2sG : List Nat := [20, 40, 72, 28, 44, 76, 20, 80, 28, 56, 88, 40, 96, 44, 52, 100, 52, 56, 112, 72, 80, 96, 76, 84, 100]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [39635105368104, 74870075954256, 74973559395408, 52880784772136, 74921615566944, 74818940577864]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x93649d7e883076ed6946ba64
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888808080808080808000000000000000044444444444444462002200220022002200220022002201111111100000000111111110000000088880000888800008888000088880004040404040404040404040404040404002200220022002200220022002200231111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x11de174752c6885
  | 6, 0, 0 => 0x47505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc701c81ffffc000e7c07f8000383e070380e7fff183f80000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfefafe80dad6c945e7d27fa124ba3e4f0785e76ba183fc94a4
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
  | 4, 0 => 0x8ac567e2
  | 5, 0 => 0xdda2075ab2968124965ff8fb0db77178
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xd
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_104 roots_104 4 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_104 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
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

def isoMv_118 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_iso isoMv_118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94

namespace S_111
def pairsG : List (Nat × Nat) := [(6, 70), (7, 39), (7, 71), (8, 40), (8, 72), (9, 41), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (32, 40), (32, 96), (33, 41), (33, 97), (34, 42), (34, 98), (35, 39), (35, 43), (35, 99), (36, 44), (36, 100), (37, 39), (37, 45), (37, 101), (38, 39), (38, 46), (38, 102), (64, 72), (64, 96), (65, 73), (65, 97), (66, 70), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (68, 70), (68, 76), (68, 100), (69, 71), (69, 77), (69, 101)]
def r1sG : List Nat := [6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 32, 32, 33, 33, 34, 34, 35, 35, 35, 36, 36, 37, 37, 37, 38, 38, 38, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69]
def r2sG : List Nat := [70, 39, 71, 40, 72, 41, 73, 42, 74, 43, 75, 44, 76, 45, 77, 46, 78, 47, 79, 40, 96, 41, 97, 42, 98, 39, 43, 99, 44, 100, 39, 45, 101, 39, 46, 102, 72, 96, 73, 97, 70, 74, 98, 71, 75, 99, 70, 76, 100, 71, 77, 101]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [38531281995816, 73831077601350, 73817859172448, 73732345702472, 41842701846824, 38548460167207, 40738895317544]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 3
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x75b9f8393d9cb9232c6e237e
  | 6, 0 => 0xa3f1d6576bd497415aa6019c532ea611
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffffaaaa0000aaaa0000aaaa0000aaaa00000000ffff000000000000ffffffff000000000000ffff00000000ff000000ff000000ff000000ff00c0c00000c0c00000c0c00000c0c0ffff0000ffff0000aaaa0000aaaaffff0000ffff0000000000000000
  | 0, 1 => 0xf0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000cccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x743265326505432105
  | 6, 0, 0 => 0x7439866398650643981060432605
  | 7, 0, 0 => 0x4398606
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffe38c1ce666666ffff00007ffff0000ffff80000000000007fff80000e00078007ffff1ce666666ffff000000000
  | 0, 1 => 0xfc00ff007f80703f0e0f878787
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d6aaaaaae38c3ce6666666db5000055555924affffaaaaa4925494affff82490e42078007ffffbef777777ffff929555555
  | 0, 1 => 0xfc90ff207f80727f0e4f878787
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 4 => 1
  | 5 => 8
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x90d17e6
  | 5, 0 => 0xfe5ac972f037c809ccd476b381caa85671a9ae394fbc269710fb94480e7beeed
  | 6, 0 => 0xb00286749fe18c579001a4448db902a28166842f3eea6ff43cb3cd0b2c92a7901a971b4c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x8410184101000004010240102000004010284101
  | 6, 0 => 0x20000200002000000000200001000010000100000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_104 roots_104 4 s ws hint
  | 1 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 2 => checkCutEntry dom_110 roots_110 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_104 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 8 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 8 := S_111.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(4, 20), (5, 21), (6, 22), (6, 70), (7, 23), (7, 39), (7, 71), (16, 20), (16, 80), (17, 21), (17, 81), (18, 22), (18, 82), (19, 23), (19, 83), (32, 96), (33, 97), (34, 98), (35, 39), (35, 99), (36, 52), (36, 100), (37, 39), (37, 53), (37, 101), (38, 39), (38, 54), (38, 102), (48, 52), (48, 112), (49, 53), (49, 113), (50, 54), (50, 114), (51, 55), (51, 115), (64, 80), (64, 96), (65, 81), (65, 97), (66, 70), (66, 82), (66, 98), (67, 71), (67, 83), (67, 99), (68, 70), (68, 84), (68, 100), (69, 71), (69, 85), (69, 101)]
def r1sG : List Nat := [4, 5, 6, 6, 7, 7, 7, 16, 16, 17, 17, 18, 18, 19, 19, 32, 33, 34, 35, 35, 36, 36, 37, 37, 37, 38, 38, 38, 48, 48, 49, 49, 50, 50, 51, 51, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69]
def r2sG : List Nat := [20, 21, 22, 70, 23, 39, 71, 20, 80, 21, 81, 22, 82, 23, 83, 96, 97, 98, 39, 99, 52, 100, 39, 53, 101, 39, 54, 102, 52, 112, 53, 113, 54, 114, 55, 115, 80, 96, 81, 97, 70, 82, 98, 71, 83, 99, 70, 84, 100, 71, 85, 101]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [73826312865376, 55139918893332, 73886949446736, 54036113016340, 76086474330132, 73698204718150]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x2eed1da3
  | 6, 0 => 0xff3818ebfee325e5d3ddc970623d3b8f4c026c32
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c000c000c000c000c0aa00aa00aa00aa00aa00aa00aa00aa330033003300330033003300330033ff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc00cc00cc00cc0088008800880088ff00ff00ff00ff0000000000000000
  | 0, 1 => 0xff00ff00ff00ff00aa00aa00aa00aa0f000f000f000f000f000f000f000f0000000000000000ff00ff00ff00ffcc00cc00cc00cc00cc00cc00cc00cc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4328b064386a06943286643276064326506
  | 7, 0, 0 => 0x4328606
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
  | 0, 0 => 0xe00007ce38ccc1cd6672fc0f0f1f187830000fffff80000000ff0007f80fc0000ff0007f03f0c000c6070ffff000000000
  | 0, 1 => 0xffffcc1cd667203ffff00fff800000fffffffff03f0f0e0e787c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x249050e44287ce38ccc3cd6672d80f0f1b18783924afffff80204925ff4907f97fc9055ff42aff27f0e0a4e7078ffffaa92bd548
  | 0, 1 => 0xffffeebeff77a036faa00bd5000000556d42ab727f0f0e4e787c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa2d2fa1a
  | 6, 0 => 0xeda32f29e1bfe3c0bdff367366c2c4d164980b295b711ee34728b334467828751b195de414650098
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x19a95
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_86 roots_86 5 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 2 => checkCutEntry dom_103 roots_103 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_86 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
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
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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

namespace S_126
def pairsG : List (Nat × Nat) := [(4, 20), (6, 22), (6, 70), (8, 40), (8, 72), (10, 42), (10, 74), (12, 28), (12, 44), (12, 76), (14, 30), (14, 46), (14, 78), (16, 20), (16, 80), (18, 22), (18, 82), (24, 28), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (32, 40), (32, 96), (34, 42), (34, 98), (36, 44), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (48, 52), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (64, 72), (64, 80), (64, 96), (66, 70), (66, 74), (66, 82), (66, 98), (68, 70), (68, 76), (68, 84), (68, 100)]
def r1sG : List Nat := [4, 6, 6, 8, 8, 10, 10, 12, 12, 12, 14, 14, 14, 16, 16, 18, 18, 24, 24, 24, 26, 26, 26, 32, 32, 34, 34, 36, 36, 36, 38, 38, 38, 48, 48, 48, 50, 50, 50, 64, 64, 64, 66, 66, 66, 66, 68, 68, 68, 68]
def r2sG : List Nat := [20, 22, 70, 40, 72, 42, 74, 28, 44, 76, 30, 46, 78, 20, 80, 22, 82, 28, 56, 88, 30, 58, 90, 40, 96, 42, 98, 44, 52, 100, 46, 54, 102, 52, 56, 112, 54, 58, 114, 72, 80, 96, 70, 74, 82, 98, 70, 76, 84, 100]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [72731215800416, 28648543768596, 41842718558248, 72731820299334, 74879571742740, 72783159628880, 41842685003816, 72628337906758, 72731215669344, 52932289644052]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 3
  | 6 => 16
  | 7 => 12
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd91d4336c856ce2407e3ee56
  | 6, 0 => 0xfdfd1678bf1ea4f5a4fced8f90015a576be17097653b719e64803cb05204903b3ffaa2fb37c11af035b991902f2285752d59dd0c2cc3c198233de51b0474f488
  | 7, 0 => 0xef1d8f74c9dcc0d1c4b9451a8afe4f4e77c76deb7435522363fab46e635d6ed14900c2cb34e3af2317d70c3001993be9
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab55555554000000015555555400000002020202020202020282828282828282855550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa014141010141410101414101014141010000000002aaaaaaa800000002aaaaaaad5555555555555550000000000000000
  | 0, 1 => 0xaaaa8888aaaa8888aaaa8888aaaa8888015401540154015401540154015401540000000088888888000000008888888850505050505050505050505050505058888888888888888888888888888888800015554000155540001555400015556828282828282828282828282828282855555555444444440000000000000000
  | 0, 2 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa155555555555555555554000155540002aaaaa802aaaaa802aaaaa802aaaaa8055555555555555555555555500000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a155555511555555115555551155555512aa22aa22aa22aa22aa22aa22aa22aa244444444444444445555555555555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1cc41894e620caa4188205
  | 6, 0, 0 => 0x398835b18e6244696018831014d220d20681cc41a58d11a5406790690818695a820631223601a0620d206399e41a58e62256e6310696818835b0206398695a98c41a4086
  | 7, 0, 0 => 0x18695a80c03106b6018e620d2b0380c488d206010695840c625c69581cd620d2b039aa41a560701cc41a56d431069581cc41cd2b0380cf20d206
  | 8, 0, 0 => 0xc41a5606
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fffffffffc007fff80000000007e0007e1c007e007fe0000000001f87fe00001c0001c06ffe0001ffffffff8000000000
  | 0, 1 => 0xf1ff19fff19bffffff81e007f0e0000398e643ffe07ffe0780f1c719c6719bff81ff801ffff0007e0007e1c3c0000000000
  | 0, 2 => 0xf0007e1f87ffffffe007fe000001f801ffffe3ffffff800000ffe07e0007e1c3c7fc67ffffe0f1c719fe7ff83c7fffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdb6adab6ae227fffa409281104f604af61d117e907fe483222912bf87fe14413d012bc8777600016fdb5fffc925495254
  | 0, 1 => 0x5f5ff59fff39f775bb501e0076060000298a443bec07ed40781f1c719c6719aee816f801b7cf104fe04afe1e7e4925411044
  | 0, 2 => 0xf32dfebfaffffffffb57ff6d7667fb6bffffefffffffed5b7cfff6ff56fff5dfdffdeffffff3f3d73bfe7ff87c77def7bdef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 24 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 24 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 24 then wireAt i else 0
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
  | 5 => 4
  | 6 => 40
  | 7 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbd2de56a9436787d7f3a0fdf445db931
  | 6, 0 => 0xfac886a2df56c582dbd65e39dac49cd7d6936ff5cf097fc5b6958f96adb1ba19ac45e05aa419e3219f37adce97485f959406effe8d5c9d228870eb767cb03c9e78a8109f721a0e6b67b02c595de93095576f6dfb45a37942365b989034efbed1345918ca321fc6b129bc494720b6c2f51f376cbd1ef183e11c041e2e19915864154a00fa14e06d2410cc2e1b10878fbf0794ed70062913b1055a1b150114de3f
  | 7, 0 => 0xffa47019d37497c9d208be0ace630649ce5d6c26be7047f6a95904f9a2731a4e9eb586be9ea5623e91edaff88ed503767d9312506b3ea21160b05f565f44859745cf79b544996c48407e18382faee1db2cdfff6127880699183a16db14e06d24112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8000482000001
  | 6, 0 => 0x508100016220400020001800044204a10200010001942040003108100005c204e102000080018000400000003000140004000570810000800080000908148409c2040004
  | 6, 1 => 0x18001400000001908100004000aa102
  | 7, 0 => 0x1000100008000000020001000180004000000018000000040001000300008000400050001000000004000600030000800040002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 3 => checkCutEntry dom_86 roots_86 5 s ws hint
  | 4 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 5 => checkCutEntry dom_104 roots_104 4 s ws hint
  | 6 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 17 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_86 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_104 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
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
def pairsG : List (Nat × Nat) := [(4, 20), (5, 21), (6, 22), (6, 70), (7, 23), (7, 39), (7, 71), (8, 40), (8, 72), (9, 41), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 20), (16, 80), (17, 21), (17, 81), (18, 22), (18, 82), (19, 23), (19, 83), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 40), (32, 96), (33, 41), (33, 97), (34, 42), (34, 98), (35, 39), (35, 43), (35, 99), (36, 44), (36, 52), (36, 100), (37, 39), (37, 45), (37, 53), (37, 101), (38, 39), (38, 46), (38, 54), (38, 102), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (64, 72), (64, 80), (64, 96), (65, 73), (65, 81), (65, 97), (66, 70), (66, 74), (66, 82), (66, 98), (67, 71), (67, 75), (67, 83), (67, 99), (68, 70), (68, 76), (68, 84), (68, 100), (69, 71), (69, 77), (69, 85), (69, 101)]
def r1sG : List Nat := [4, 5, 6, 6, 7, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 32, 32, 33, 33, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38, 38, 48, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 64, 64, 64, 65, 65, 65, 66, 66, 66, 66, 67, 67, 67, 67, 68, 68, 68, 68, 69, 69, 69, 69]
def r2sG : List Nat := [20, 21, 22, 70, 23, 39, 71, 40, 72, 41, 73, 42, 74, 43, 75, 28, 44, 76, 29, 45, 77, 30, 46, 78, 31, 47, 79, 20, 80, 21, 81, 22, 82, 23, 83, 28, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 40, 96, 41, 97, 42, 98, 39, 43, 99, 44, 52, 100, 39, 45, 53, 101, 39, 46, 54, 102, 52, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 72, 80, 96, 73, 81, 97, 70, 74, 82, 98, 71, 75, 83, 99, 70, 76, 84, 100, 71, 77, 85, 101]
def mpG : Nat := 0x1fffffffffffffffffffffffff
def pool6G : List Nat := [73784104069192, 40747516977191, 29752367924756, 76030134411334, 72731232643424, 56139973137447, 73783499560017, 73732345702472, 73886949446736, 40738895317544, 74879588585748, 73886964520016, 73732161279046, 27544754734612, 38531281995816, 72628757932360, 20921914380308, 42000940799015, 73831348704326]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 12
  | 6 => 144
  | 7 => 530
  | 8 => 372
  | 9 => 33
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc2fc5463c20daa989efcb1e059ecae0055302d85552fdb594f5ea4813f9688613b7bae9425b6137a0d54bd36074835e0
  | 6, 0 => 0x6b178bcd68b86338674df78066545ba7655c6d7864fb8abb63ca468b617777325de0ae515ba126295b5bddee57f368ff56e38e95548970b25468490e4f6081db4a219f0049fab54948075fc7453457d8441368d942d9cfd4420e7c6c4158bb6040d149393f16225b3ce0411d3c42ff203c2a75c73a079010362174c03408351831677e7331299c062fdecf212c5c186f2be0c6662bd208502839668027a68329277dc200269410792647dc78264388bc25ed591721c05f4020a123181e5ffa651ba1e3591b6400ec18c9b96b1737071512b62a7c111122ff0d9b002c0cfb0c270ba818c409e0893408453c5806892d9f056ae428050db69803a6c629017a876f
  | 6, 1 => 0xd89df51ed411ada9d21f294ed12d4ba0caccca73c99e3179c8db1523c74b49d7c4d69682c4257fddc399a2b7c360fcddc2c28570bb3db1f9b9eca127b820e00db667e2cfb56f980bb5505402b43182d2b3157a09b0acc47ab0a648deae5fe4c3acfcea56ac5eecd9ab6c17c2a899f5e0a65f85e8a2ded78b9f33f77d9afa2e6399270a3498bcb49594aa9f5292adf4ce9099eace8c6cf0f78b9096a58b35b97889c8dfc489ad446d896e5c63869b67f385a3c81a8541628c8443f8bf812009a67f23ec4277006a1b76372dc8753a1ae3751cf1d273e7a95372f13fed7261553f7198337a707c0f73701126486e69c3f66d98f4416d2a077e6d0915d56c0f79fc
  | 6, 2 => 0xfcf08f62f82022ddf735710df459d624f3d42023f3704124ed2e47b9e83b8b56e25a87c3e092658ddf4548b4ddd7b814dd51339adb656d4bdaa5119ed95f3dd1
  | 7, 0 => 0x1c8bd1f21c70473f1bff9afc1bf0ceec1b072cbb19fed26a19fe0bd5191b9f8b188abbc4187aa23a185335d2180bc521179f56e0173fb097171c5af6170c0ba6163d2d17163885b1157a293414e9bf22143cdd42142c76a413d8484413608136134c178f1333ac361250a6cc12456c1d10f7812610d0e74110820ec2106f59aa0e3a65150e150fb00dffa8a60cefce3c0bc06c8c0b37ca880ab2907d0a8a9ccb0a731c6f09e815d9098a78780929abb708c5f60d089a90f1083bae34067e8d7006178439055a94d304cf7e7604c274a2046c56c70439375003e2399003037fac02f3ef2a02b5072001d9bbc60187ef960161eef301574ffd00957acb003959e7
  | 7, 1 => 0x38c026b337ccf38237b3f19237b0ce0736c9134d36bd1918367d70b2367181b036269e4a35d7723734dbcbf6341351293375498132c06a06328181fc325076db30fc9c953046356f2fa77c282ea2529b2e8cb5ee2e8b45ee2e5488252e1cd4c82de1a7bd2d054bb12cc663a72c8f927f2c2916912bbf38c12bba257a2b9d771d29ecf39b293bf0c228e73446289969d02831dca627a47321279117b52678b849265d76572634f4c426041914252081eb2501d77b24974fb824257b6f23daaaca2378220f233d998e2304fb0d229da41f223690b121c3230320ae55402050bf272039438d1ef246871edc11f81ec4a2df1dc56f2a1d5aa8681d2f111f1cfaceec
  | 7, 2 => 0x5843081a57b3b768578f333a56cf2e8f563d0efb563011c755645e6454c5c3a154ac180853fe502253c3432c5377a57c530a146a52b2bba4522f72ed51bceae65171bdfd5127d9684f9b58fd4f475a144ed3e7264ec45ac74c430bcc4bfae40b4bf834c04b1f58a54afb74aa4aa167104a6c5dec4891edbb48471d164841fa0347c39e7f47771f3f45cce87f44b37bcb442b17de439c06ff42e4dc36428bfec1427d6d004234e4024208802a41ff797741d04df2417fc0944141bd0540f8443e407773e1405d41383f0028873e0eeced3d0300a23ced208a3cab25403ca7a79a3c4a7a0a3bdb2d253bac22e33b869eb03b6e1fb839c0a70439ac2e7f3957e127
  | 7, 3 => 0x7d7fd5b67d2405427d0d2faf7bbd82d77b22aca07b205a2c7af9936f7a728c7779a824837735e0477703b2f776f5b2c976edce1f767f722f767a75a5756f97c574a825d4747b32ce742d5f6d72b157127294d83771d4fb0671b5c231710571fe708c04e0706079157002b88b6f6568216dd17aba6d7b122f6cf638bd6cf2899a6cb6ebe16c99e6ea6c7422766c5f0b096b3c4b4b6acca3e369b666e968825ff867f50e07678286006713076566b904216674f27665f7add96566451d6489f5e16368653462e40f5e61efe95d61ecd3a16181971b5ff310fc5fa49b895f8e52905d4a518f5ccf3d1d5c34b5515ac8fa975a7d058d5a7aa17659193b2858a24346
  | 7, 4 => 0xa1c664f7a1047a5da0ad0be09f3403d49f07a1fc9eddb0b79e4b06549e36d2649dfb63cf9d67084a9c3367909b0cbe509b0709fd9a79c85d9a3d5c089a2aafab983f724e96c8486896c5f82596416d52962e6086956b3612955d90bf94a1bc9893fd4e349210642890faa97290e847ba90864efd90243caa901b65d28f3c0d418f338dec8ec594d28ec39d978da333cb8d47d5e18cd964bb8bb22fc58b25766d8adaba358ac8b22e89b5f81089b4ce248980eeec8973e9a489005f27884a06e7875bae1687446c6886d2dcde84a63bd9847892e4838f5540834dc40282b097ff8150ff1980ea673580564e057ffcc4f07fcfd85c7f79c0247ebd748f7e091308
  | 7, 5 => 0xbd3034d4bceb5732bcdb1d34bcb84041bc90d3d1bc389642bc21c0afbbc40b66ba8d4357b9be1247b8d4206eb8c6f41fb863d9fab85ccd18b846c6edb7c8b347b7b5fe2fb78a7264b6a0808bb633bef0b55bb435b530286ab4beab55b34e3acdb2b83458b1f69d32b12eba5eb125cd7daff5525cafea3999afc40f18afa095e0af9cc6fcaf9c5338af750a15aeb1f0d4aded6138adbefb81ac564c50ac1622fbab739c09ab064891aadd1ef4aa8b77f5a9e134e3a9e05fcaa9be5ca7a959a536a951a90da93f929ca82dbc4aa7d8b92da71d0a4ba641fffca60bcf3aa5ecd2b1a5ae07a4a5277123a500c3e0a4c2c051a4375f37a39e86e1a359989fa3248fb8
  | 7, 6 => 0xd600bbaed4f3ebffd44bf036d411b917d40d082cd33c15ccd2b1965ad28a48fcd2566eebd1d3c1d7d16d7dc2d15ac8aad0a2f2ecd07c3b97d0725c3dd0563805cfe00e55cf8fac33cf4b4f55cf38cdaacf007eb0ce849c83ce135fd6ce0eb41bcd7b9949cce75154cc864a19cb761153cb214f4fcb03894ccad384d9ca8794b4c97b1a82c945605bc88dad80c8595042c83e3575c80af92dc7cd16c0c716a2d2c570eca9c56630fac537b917c5186684c470b142c42598aac3d27677c3377371c3246cf4c22a4911c2279907c1df61dcc1dcdf04c0c99b53c08f2873c0659019bfd1185dbf83f7c1bedce13abe86551cbe7605d9be5ac951bde34561bd767ab2
  | 7, 7 => 0xf4959a9af4694b06f40e2feef27a756bf1df7265f19ff405f0c8d92df05a6807effb71ffedb1d2a7ed8889f2ed2e5410ec1a55b1ebc656c8eab89a10e9d2a346e984d8d0e8773174e83af8b5e82947f4e824ffe7e7f61a17e7e15f41e7d97a98e670b23be65dfd23e618b202e5e80032e5abbc3ae510ea6fe4d20265e40dfedee403b329e31ab5a9e26e299fe24be533e154a8fae1366727e0a5088edfd6b952defa5f00dee297f6ded761c1deb4d876de50faa1de4894d4dd7740f2dd5f9754dd5c091fdcdc3decdc198727db42261ddb2135bedabe21efda665ff4da1b9afdd9c529f5d93f40abd82b1f97d72631afd65b3f0fd654ba97d62b2b33d615db83
  | 7, 8 => 0xfe880d49fe0093cffdabb2f7fd0006f6fc792c06fc23983dfbccd141fb44f4a7fb36ffa2fa979d7ffa6dc145f9c94e43f8b68fc1f7481018f6fc0241f6ccd831f60933aef5ef30d3
  | 8, 0 => 0x32a3cb5931aa84b7316461b030ce2a652fb4642a2f6adf782ecb0af82de250752dba14ed2d9c2f0a2d3767d92cfa0dc62b61d0852b1fd48528e371b9278bc27426c7b7642603f20d25eb3ab625050bbd24582c8423eb509b22643afd20e98c7920d53b2f20d44a152073dbac1d29cf891cf51ab41ca7503e1c92f1f71a69146e1a18ad0219056fde17f479d3179e92531634e8be15ecdf7b15c9f8f414e4c63814d8760713e03d4013c77ffc13b0aa691363b45d12034bf41134d98b10cf47f7100673930f4b63b70ea43b7c0c5d09e50b006cfe09c00ece093852f107e8d25007a8ecb8072f7f9a0703f3cf04e2615e033360f9030285c301701e9d00274461
  | 8, 1 => 0x60de9ed75fe8db155fcb7c025fbbd8765e76f40d5e2929975e10b92b5d220a4f5cf92bd15c5e68305c09abb45bbbe13e5b104e755b0a368f5a3189ca59e3bf5458e90c7558afec955863acf8582b812f5627727b561caa3e53ad0ab1535bbafb52f4ce4052da947052c7434052307e334fd860234ef8d9b44bc1e32f4b9d19a848c49ed0485d3356479eb2bf479b573f4747e7a84729fcca454ab35b451c491b4291700b4210a9cf41bf3ebf416b83fa4129e34b411db98440cb005240bb73743fa2db913f6bf1183ee651823ea9d6383e70b6583d40903039fd135938bf936638b598033758d8c136703f89360b263135d77e8e35ca05f634ee810e333debc0
  | 8, 2 => 0x8679d8ee85d3cf878494356b84554d618379858d8335bccb82912c538269d18280761e008028538a7f1aac2e7e64327c7e439ce07dc3de7e7dbe67387cc55b347bb465297b6994847b4f81ea7adff66a7a915ed17a55ec897a4a86af796de2c778ef5fed781bbe887761408c771805597646b1b375f5044775ae762f7432ac4a741abbac73d65445739aba4d737fb8a6728000f8726fb1a8726882b6705be07b701382ee6f3bee466ece9a516ddf9bf86dc9ac696ccea5ed6ccba2d86aef6af069df90866990f250698745fb68f9e9a56810f87c67fe43646633c4bb65a3f96a641f140363e72fb76256236e61da8d7c61c4ca0961aab76f6176ff9361437d3a
  | 8, 3 => 0xb78bf1b0b7304f88b6e81122b63c66bbb521d7e2b2eae545b1b9b89cb1aaa775b12b8a76b0ba412eb0a24d24af3dcd76af1e1cf4ac857047aba938e9aaab0016a90a9eb1a8f285a3a86d7689a6132c8fa4dddfcfa3a5a005a2dc573ea23a47c4a22ad984a1227608a0580e3aa01ea3699fdffdca9e7fde839d7dd3be9cf57c319a24df759a1ae87b99f35381999769e499563c299953801d9856c76d9838f144973ed5bb973ed327971b78fa9579d74f95244d0694a40e8993ef512a9315886a92c712f7924c0e44913b1839906cc8fd9052b6638f76f72b8d9f7cfb8d1ef3018ca426748bf8ef468b46ae338ab1aaa88a31c0758a2c30a988d988be869920c3
  | 8, 4 => 0xdfae7212df80c0bcdf333469deea97d0ded08536dd2676c2dbfc84aadba22175db9cc1d4db6181a4da3f81b9d980a4dad92f797bd8233b4ed7e537bfd7db7475d76b586dd7575791d744e4e4d64c5e49d553ab03d49761c3d303e22ad2ef3c3dd2353266d22a196ad18f0176d134612bd1300d07d051f780cf7e006acb9ed109cb510693cb10881bcaa8a944ca5fb61ac963e4c0c95ae30ec949d226c93813c2c8056c20c78ef939c6160ec4c50d2899c4c3a943c4852277c3a8c66bc2797b39c24a4dcbc2054b3fc1d0a481c15b53dbc1162fb5c01f313fbf45b7d7be9151c1be47eddbbd29a123bceb6dddbcd86f7eba7e2584ba6412eab8fca74cb7f3667a
  | 8, 5 => 0xff8781e4feb4916afe9888c1fe1aa226fd6648a9fcfd74c7fc53be82fc519ce6fbfa4a8afbd7cab9fb615ed6fb2d709bfa7fc083fa46cffdfa3b72c5f9eda84ff8936417f7705476f6968bb6f5d284e5f4e5aef1f4d26aa8f43ab31cf3af6996f2d80fa1f2510bcaf2301733f1551f9cf0c136c1ef463ff4eee682d4ee573222ee4e9137ee18f3a5ece089b5eb9a0147e956365ee81538b7e7489cb8e715d5c7e65117a9e5439b84e4ee52bee3e7eb29e3db6be9e2e68686e231d891e1e9a166e19a597ce144e1cae10fd8a6dffc3c88
  | 9, 0 => 0xf7e6f7f4f1b3c92fe2409462ddcd7784d54d50f2cd3d5fe9c56e85b2c45d8fa7b777c4cfb398956eb34acaf8ac905a35aa83b7fa904481bd85e9baae7be7163e6992b6f74d8b8bdc475dbbe84328eb0136c21e2330be63352efa42272a92cbe429b903241b37b02519d9378514675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000ffffffff00000000ffaaffaa00000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0c0c0f0f0c0c0f0f08080f0f08080ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffffffffffffffffff00000000ffffffffff00ff00ff00ff00ff00ff00cccccccccccccccc8888888888888888ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffff0000ffffaaaaffff00000000000000000000ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 2 => 0xfffffffff0f0c0c0f0f0c0c0f0f0c0c0cccccccccccccccccc88cc88cc88cc88aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0f08080f0f0c0c0f0f08080f0f0c0c000000000ffffffff00000000ffffffffffffffaaffff0000ffffffaaffff0000ffaaffaaffaaffaaffaaffaaffaaffaaffff0000ffff0000f0f00000f0f00000
  | 0, 3 => 0xffccffccffccffccffccaa88ffccaa88333333333333333333333333333333330f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00550055005500550055005500550055c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cccccccccccccccccccccccc00000000ffffffffffffffffffaaffaaffaaffaafffffffffffffffff0f0f0f0f0f0f0f0
  | 0, 4 => 0xffccffccffccffccaa88aa88aa88aa88c8c8c8c8c8c8c8c88888888888888888ffccffccffccffccffccffccffccffccf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffffccccffffccccffffccccffffccccffffffffaaaaaaaaaaaaaaaaaaaaaaaa0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0000ffff0000ffff0000ffff0000ffff
  | 0, 5 => 0xcccccccccccccccccccc8888cccc8888ffffffff00000000aaaaaaaa00000000f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffffffffffffffffaaaaaaaaaaaaaaaa88888888cccccccc88888888cccccccccccccccccccccccccccccccccccccccc00330033003300330077007700770077ffc0ffc0ffc0ffc0aa80aa80aa80aa80
  | 0, 6 => 0xffaaffaa00000000ffaaffaa00000000ffffccccffffccccaaaa8888aaaa8888fffffffff0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaffffffffaaaaaaaaffffffffffffffccffffffccffffaa88ffffaa88fff0fff0fff0fff0fff0fff0fff0fff0ffccffccffccffccff88ff88ff88ff8888888888cccccccc8888888888888888
  | 0, 7 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffccffffffccffaaff88ffaaff88ffffffffffff0000ffff0000ffff0000f0f0f0f0f0f0c0c0f0f0c0c0f0f0c0c0fffffffffffffffff0f0a0a0f0f0a0a0ffffccccffffccccffff8888ffff8888ff00ff00ff00ff00ff00ff0000000000ffffffccffffffccffffff88ffffff88
  | 0, 8 => 0xffffaaaaffffaaaaffffaaaaffffaaaaffffffff00000000000000000000000000000000000000005555555555555555cfcfcfcfcfcfcfcf8a8a8a8a8a8a8a8af0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0000000000000000000000000fffffffffff0ffc0fff0ffc0fff0ffc0fff0ffc000330033003300335577557755775577
  | 0, 9 => 0xffffffccffffffccaaaaaa88aaaaaa88fff0fff0fff0fff0ffa0ffa0ffa0ffa0aaaa8888ffffccccaaaa8888ffffccccffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffffffffffffffffff0000ffff0000ffffffffffffff00ff00ff00ff00ff00ffffffffcccccccc8888888888888888ff00ff00ff00ff00ff00ff00aa00aa00
  | 0, 10 => 0x55000000550000005500000055fff0ffa0fff0ffa0fff0ffa0fff0ffa0ffffffff0000000000000000ffffffffffff8888ffffccccffff8888ffffcccc88888888c8c8c8c888888888c8c8c8c8f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f003f003f003f003f003f003f003f003fffffffaaffffffaaffffffaaffffffaa
  | 0, 11 => 0xaaaaaaaaafafafafaaaaaaaaafafafafffffffffffffccccccccccccccccccccffffffffffffffffccccccccccccccccffccffccffccffcc0000000000000000cfcfcfcfcccccccccfcfcfcfcccccccc0033003300330033003300330033003300000000000000000055005500550055f0f0f0f0f0f0f0f00000000000000000
  | 0, 12 => 0xa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0ffeeffeeffeeffeeaaaaaaaaaaaaaaaafffffffff0f0f0f00000000000000000ccccccccccccccccccccccccffffffffffffffffffffaaaaffffaaaaffffaaaaffffffffffffffffff00ff00ff00ff00fffafffafffafffaaaaaaaaaaaaaaaaaccccccccc0c0c0c0ccccccccc0c0c0c0
  | 0, 13 => 0xffffffffffffffffffffaaaaffffaaaaffffaaaa00000000ffffaaaa00000000fffffffffffffffff0f0c0c0f0f0c0c0ffffffffffff00000000000000000000ffffffccffffffccffffffccffffffcc00000000000000000f0f0f0f0f0f0f0f0000000000000000f0f0f0f0f0f0f0f0fff0fff0fff0fff0aaa0aaa0aaa0aaa0
  | 0, 14 => 0xfffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ffffffffffffffffffaaffaa00000000c0c0c0c0c0c0c0c0ccccccccccccccccffffffffffffffffffffffffaaaaaaaaff00ff00ff00ff00ff55ff55ff55ff55ffff0f0fffff0000ffff0f0fffff0000afafafafafafafafafafafafafafafaf
  | 0, 15 => 0xffffffffffffffffffffaaaa00000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffff0000ffff0000ffff5555ffff5555fffcfffcfffcfffcfffcfffcfffcfffcf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c000005555000055550000555500005555cfcfcfcfcfcfcfcfccccccccccccccccf0f0f0f0f0f0f0f0ffffffffffffffff
  | 1, 0 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffffffff00ff00ffffffffff00ff0000003333000033330000333300003333ffffffffffffccccffffccccffffcccccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffffffffeeeeeeeeaaaaaaaaaaaaaaaafffffffffafafafaaaaaaaaaaaaaaaaa33333333333333333030303030303030
  | 1, 1 => 0x30303030303030303030303030303030000000000000ffff0000ffff0000ffffff30ff30ff30ff30ff30ff30ff30ff30ffffffffc0c0c0c0c0c0c0c0c0c0c0c0fffffffff0f0c0c0fffffffff0f0c0c0fafafafafafafafaaaaaaaaaaaaaaaaa000000000f0f0f0f0f0f0f0f0f0f0f0f00000000000000000000555500005555
  | 1, 2 => 0xffffffffffffccccffffffffffffccccafafafafaaaaaaaaafafafafaaaaaaaaffccffccffccffccffccffcc00000000ffffffffffff0000aaaaaaaaaaaa0000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbafafafafafafafafaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ccccccccccccccccc0c0c0c0c0c0c0c0
  | 1, 3 => 0xfffffffffffffffff0a0f0a0f0a0f0a0ffffff00ffffff00ffffff00ffffff00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffffffffccccccccccccccccccccccccffffffffffffffffffccffccffccffccffff0033ffff0033ffff0033ffff0033c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0ccccccccccccccccdddddddddddddddd
  | 1, 4 => 0xf0f0f0f000000000f0f0f0fffffffffccccccccaaaaaaaa88888888ffffffffffffffffffffccccffffccccffff0000ffff0000ffff0f0fffff0f0faaafaaafaaafaaafaaafaaafaaafaaaffff0fff0fff0fff0ff00ff00ff00ff00afafafaf00000000afafafaf00000000ffffffc0ffffffc0ffffffc0ffffffc0
  | 1, 5 => 0xffccffccffccffccf0c0f0c0f0c0f0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c0cccccccccfcfcfcfcccccccccfcfcfcfffff0000ffff0000fafa0000fafa0000fffffffff0f0f0f0aaaaaaaaa0a0a0a0aabbaabbaabbaabbaabbaabbaabbaabbffccffccf0c0f0c0ffccffccf0c0f0c0fffffffffffff0f0f0f0f0f0f0f0f0f0
  | 1, 6 => 0xaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbff00ff00ff00ff00ff00ff00ffffffff3333333333333333222222222222222200000033000000330000003300000033cccccccccccccccccfcfcfcfcfcfcfcfaaaaaaaafafafafaaaaaaaaafafafafa0000ffff0000ffff0000f0f00000f0f0
  | 1, 7 => 0xffffffffffffaaaaaaaaaaaaaaaaaaaaffffffffcccccccc00000000000000000000000000000000ffffaaaaffffaaaafffffffffffffffffafafafafafafafafffafffafffafffaffaaffaaffaaffaaffffffffffffffffffffffaaffffffaaffffffffccccccccffffffffccccccccaaaaaaaaaaaaffffaaaaaaaaaaaaffff
  | 1, 8 => 0x3330333033303330333033303330333000ff00ff00ff00ff00ff00ff000000000000000000000000ffaaffaaffaaffaa00000000333333333333333333333333fff0fff0fff0fff00000000000000000aaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaaaaaaaaffffffff33333333333333333333333300000000
  | 1, 9 => 0xffffffffffffaaaaffffffffffffaaaaffffffffffccffccffffffffffccffccfffff0f0fffff0f0fffff0f0fffff0f0ffffffff00000000ffffffffffffffff0000000000000000ffffffff0000000033333333303030303333333330303030cccfcccfcccfcccfcccfcccfcccfcccfffccaa88ffccaa88ffccaa88ffccaa88
  | 1, 10 => 0xfffffffffff0fff0fffffffffff0fff0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffafffafffafffafffafffafffafffaffff0000ffff0000ffffffffffffffff00000000333333330000000033333333000f000f000f000f000f000f000f000fccccccccccccccccffffffffffffffff00000000000000000000ffff0000ffff
  | 1, 11 => 0xfffffffffffffffffcfcfcfcfcfcfcfc0f0f0f0f0f0f0f0f000000000000000000000000ffffffff000000000000000000000000000000003333333333333333fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00ff00ff00ff00ffffffffffffffff000000000000ffff000000000000ffff
  | 1, 12 => 0xf0f0f0f000000000f0f0f0f00000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0000000000000000000ff00ff00ff00fffffffff0fffffff0fffffff0fffffff000000000f0f0f0f000000000f0f0f0f0ffffffffffffff00ffffffffffffff00ffeeffeeffeeffeeffeeffeeffeeffee
  | 1, 13 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0ffffffffffffffffeeeeeeeeeeeeeeeefffffffffcfcfcfcfffffffffcfcfcfcfffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xf070e05155070214130050702011300503120205005030c11100050f070e0b0d5070c060b005030a020500509030702015030701080050706020500504030201005
  | 6, 0, 0 => 0x70b0d0813006000307152108006000307020522006000307110221006000903020b0d2060003071f020b006000f070e0b151e600090307020d1d60003070c0b1c0060002101b1513006000f070e0b1a1560003070e05150060003070c190b0060003070c111800600030702171500600090307020b166
  | 6, 0, 1 => 0x907020b0d1360009030702152160007020b30130060007020b2f1300600030702052e006000307022d2c006000907020b2b136000702242a13006000307020b29006000307020b2800600090307020b2760007020b2613006000903070515086000903071102056000307250224006000f23070e0b156
  | 6, 0, 2 => 0x7023f2a150060003073e020b00600033d023c15006000307023b1b006003a07020b13006000307390b0d00600033807020b0060007022d151300600030702012c0060003073702050060007020b3613006000f070e0b1b15600030702350d00600070205341300600033307020b00600030732310b006
  | 6, 0, 3 => 0x3020b272000600230706020b0060007022b1d13006000f070e2a151d600030702271d0060007020b1613006000903070c110b600030702054500600030702441d006000702431b1300600090307020b2b6000706020b1e006000706020b0d00600070e0b2a1542600030741110b006000307020b40006
  | 6, 0, 4 => 0x307022c21006000f074a0b2a15600020b0d2013006000f070e0b2a2c60009030731020b6000307052c08006000307411105006000307020b4900600090706020b2a60007020d1d13006000307480b0d006000f47070e0b2a6000f07020b0d46600030702053400600020b2b2013006000f0e0b2a15206
  | 6, 0, 5 => 0x307254e0b0060003070e0b0d006000702152113006040f07020b0d0070003101b150800600031102101b00600030c0210150060007020b4d130060007020b27130060009030702052c6000705150813006000706020b1b00600033d020b0d00600071102051300600034c4b02181560003070c370b006
  | 6, 0, 6 => 0x6020b2a20006000307020b4400600031223020b00600030731021d0060003070b2f08006000706022a1d006000307390515006000307242a080060003070b26080060004033a020b006000307020b4f00600030c110b2000600090302101b1560003070c111d0060009070205151360003230a020b006
  | 6, 0, 7 => 0x731020b130060007020b5313006000003070201005000307022a1552600033a070b0800600030702051c00600090307020b2f600070c110b13006000307110b510060009030702242a60003070b360800600030719020500600090307020b266000350070c0b006000331020b20006000903070b0d086
  | 6, 0, 8 => 0x30b0d08200060009030702431b60003070d1d08006000302101b2c006000706020b1600600033d020515006000702052c1300600030756250b006000307431b080060009033a07020b60007020b2a1555600090307022d1560003070c0243006000f07020515466005407020b1300600090307020b366
  | 7, 0, 0 => 0x34b07020b2f00700032307023515007000307022a451d007000307182a1508587000307020b5d155c70003070b432a0800700034707020b5a007000307025b151d00700090307020b1b2c700070b1b1508130070003070b1a15080070003020b155a2000700034b0702242a007000307020b2a590070003071102182a587000307020b2a57007
  | 7, 0, 1 => 0x9030702352a15700032a151d082000700030719020b1e00700030719020b0d0070000030731020b006000307020b6415007000307020b2c5a0070003020b2a45200070003633d020b2a007000311022a1d2000700030762020b16007000307020b2a6100700030702186015007000307020b2a5f00700000706020b2a006000307020b5e15007
  | 7, 0, 2 => 0x3020b2a34200070003020b102a2c007000307021b156a00700090307390b2a157000307020b1e1c0070009030702691b15700030702180515007000307022c1e1d007000307020b2a6800700040307020b0d007000307022c0d1d0070007020b2a671300700030725020b6600700030702182a15657000307022a341d007000347072a1d08007
  | 7, 0, 3 => 0x35007022a1d0070003070c620b1500700030725020b7000700036f07022a1d0070009036e07020b2a700090307020b432a700071906020b2a0070003020b2c1e20007000307026d0515007000907020b1b1513700034b020b2a156c70003020b2c0d2000700090307020b1a1570003072a2c1d0800700036b0702051500700030732020515007
  | 7, 0, 4 => 0x90307020b7415700030702351b150070007020b2a701300700036b07022d1500700030725020b4500700036f0702242a007000f07020b1a154670000030702052c0060007020b155a130070003070205150046700730307020b0d0070003230719020b00700030772020b2a00700030a07020b2a007000371022a151d00700030b2a2c0820007
  | 7, 0, 5 => 0x307390b1b150070007020b2a4513007000702151e1d13007000711022a1d13007000307020b79150070009030719020b2a700090307020b0d00700036f07020b2f0070078030702692a1570009034707022a1d7000f07020b151e46700770702762a2c00700032307020b1c00700030775020b2a00700032307022c1d007000903022a151d207
  | 7, 0, 6 => 0x4707020b1e1300700034c07020b2c007000307020b158000700020b151e201300700037f07020b2a00700030702187b150070011020b2a201300700030702187e1500700090307020b2a1c700090307022a2c1d700072a151d081300700037d07020b2a0070003077c027b1500700020b102a15130070003070b2a087a007000307020b2c27007
  | 7, 0, 7 => 0x30711020b850070007020b2c1e1300700038407020b1500700031207020b2a007000f2307020b154670007020b2c0d1300700032307051508007000307020b832c007000307020b2a82007000007020515130060047070b2a081300700030702055d15007000307020b2a81007000903020b2a2c207000b2a1508201300700032307110205007
  | 7, 0, 8 => 0x307181b1508007006f07020b2a130070003070b87150800700033d020b151e00700000302101b150060003070b15088500700034c4b020b1500700030719020b1b0070003071102181b0070086030702051500700070b2a2c0813007000903072502151d70003070c02181500700030702052a2c00700230702151d1300700036f0725020b007
  | 7, 0, 9 => 0x3020b1b2c200070003078d020b15007004c07020b1513007000307020b8c15007008b0307020515007000903470725020b7000307020b1b1c007000907022a151d1370003070b2a8a08007000307022a1589007000307021b2c1d007000307020b2a88007000f0307020b0d00700090307020b2a7a700090325020b15207005007020b2a13007
  | 7, 0, 10 => 0x907020b2a2c1370003070e0b151e0070007020b901513007000702052a15130070003233d020b15007000003070b0d0800600090323070205157000307020b2c8f0070007020b831513007000307020b2a660070003020b2a158e00700094707020b2a1370009030725020b2c7002307020b2c130070009020b2a152013700030725020515007
  | 7, 0, 11 => 0x90307020b2a8a70009033d020b2a1570007021b151d13007000307020b2a930070009030702181b157000307022a921d0070003470702352a00700090307020b87157000f07020b1b15467000307392a151d00700030725022d1500700030725020b91007000302352a152000700090307020b158570003072a701d080070003070b601508007
  | 7, 0, 12 => 0x307020b221e007000307390b2a2c0070009036b07020b157000323070e0b150070007020b158f1300700090725020b15137004707020b1b1300700030795020b1500700020b1b1520130070003070b05150800700030702352a2c0070000030702242a0060007020b2a9113007000307020b2a940070003074e020b2a00700030711020b05007
  | 7, 0, 13 => 0x33d020b1b1500700030762020b0d007000319020b2a200070009030711020b1e70009030702992a157000903070e0b2a157000307020b982c00700030702182a2c58700090307022a701d700090307020b60157000307020b3b2a00700030719022a1d0070007020b1b2c1300700970307020515007000307022a961d0070000090307020b0d6
  | 7, 0, 14 => 0x307020b9f2a00700000307022d1500600032307020b220070003020b2a1c2000700090307020b051570003022a2c1d2000700039e070c0b1500700090307020b9d2a7000903070b151e08700090307020b9c15700000307020b360060003079b020b155c7000f3d020b2a1500700039a07020b15007000307022a1d1c0070007020b2a1542467
  | 7, 0, 15 => 0x7020b432a13007000903230711020b700090307020b2a227000307022aa11d00700030783151d080070007020b1a15130070003a007020b1500700030731020b2c00700070662020b2a0070000033a07020b006000307250218155870003071102831d007000706020b2a2c007000307020b2e1e00700030725020b43007000307020b2e0d007
  | 7, 1, 0 => 0x22a151d201300700032307020b2e007000f4707020b2a4670007020b341e13007000f020b2a152046700034c07021815007007307020b2a2e0070003470725021d00700090323070b15087000f070e0b2a1500700032502151d2000700036307020b2a0070003070e0b1b1500700030725a20b15007000f07022a151d467000702182a1513587
  | 7, 1, 1 => 0x307020b0d13007000307020b2aa60070000030702431b006000f07020b2a2c46700090307020b7b15700090307020b7e1570003a507020515007000719020b2a1300700040737020b2a00700030741020b15007004707022a1d1300700030737020b1e00700030725022c1d0070003a4020b2a1500700770307020b0d007000307020b2aa3007
  | 7, 1, 2 => 0x30702182a9100700033d022a151d007000307020b2aab00700020b2a2c201300700030725020baa007002307020b341300700090307020515007000307a9020b1500700030702a82a15007000307020b1b22007000702762a15a7007000903070283151d70007022a2c1d1300700090307020b2a2e7000307480b2a2c007000325020b2c20007
  | 7, 1, 3 => 0x34b07020b0d00700036b0702151d007000307020b2c85007000903070b1b1508700072502151d130070003473d020b2a007000907020b2a341370077030702432a00700030725020b7a0070003470702181b00700030725020b27007000302181b15200070009030711020b1b70003230737020b0070003230702052c007000903070c020b157
  | 7, 1, 4 => 0x3074102051500700030732020b0d00700030756020b2a0070003070235ae1500700470725020b13007000f07020b2a2e00700030702180b0d007000307020bad1500700033d020b2a2c007000307020b1b2e0070007020b2a7a130070025020b15201300700030702181b2c00700000307020d1d0060009030737020b2a7000302ac0b2a2c007
  | 7, 1, 5 => 0xf030702051500700030e0b2a1520007000307029c151d0070007020b2ab113007000725020b2c13007000307020b2a920070003020b2a15b0007000307020b451e00700030711021e1d007000307020b0d45007000307020b9845007000307020baf150070003070e2a151d00700030719020b160070003070b2a7008007000003020b0d20006
  | 7, 1, 6 => 0x347070b1e0800700034707020b9c007000307020bb2150070007020b15851300700030b151e08200070003020b9c152000700030725020b8a0070007020b1b3413007040f07020b2a2c008000347070e0b2a007000311020b1e20007000307020b0d004670003070b2a450800700036b07020b2c00700230702051513007000307151e1d08007
  | 7, 1, 7 => 0x307020b2cb400700000307020b2700600032307020b4500700090307020b155a7000003070515080060003230711021d007000307022a221d0070007020b2a8a130070003074a0b2a15007000702181b1513007000307020b15b30070003070e0b2a2c0070000030711020500600030737020b1b0070007020b871513007000307020b341e007
  | 7, 1, 8 => 0x307020b2ab60070003843d020b1500700036f07020b0d00700039e07020b0d0070003020b2a2220007000307b50b2a15007000307020b052c00700032307151d08007000307020baa5a00700090307020b2a707000007020b2b130060003070b2c1e080070003073202432a007000307020b9c2c00700000f070e0b2a1560003070b2c0d08007
  | 7, 1, 9 => 0x30702242a2c007000903072a151d08700032307020b3400700034c0711020b007000903020b102a157000007020b0d130060000030702152100600036f070b2a08007006b07020b15130070009030702151e1d7000307020b2ab80070009030711022a1d70003072502701d0070007020b2ab71300700035007020b1e00700036f07020b1e007
  | 7, 1, 10 => 0x711020b1e1300700030702bc2a91007000323070b2c08007000307022a2e1d0070009030b2a150820700030711020b83007000307bb020b2a00700860307020b0d0070009034707020b1e70003ba07020b2a00700034c070b15080070007022a701d13007000903020b151e2070007020b60151300700090311020b2a20700b90307020515007
  | 7, 1, 11 => 0x307052a15080070003020b2a2e2000700090307020b2c1e7000f07020b2a156c700070b151e081300700090307020b2c0d70003070b831508007000307020b5d15be7000009030702051560003071102052a00700090307020b2a34700090347070b2a0870003070279151d007000903bd07020b2a700034b0702181b157000307020b2aaa007
  | 7, 1, 12 => 0x30702bc0b0d0070009036f07020b2a7000307020b15c0007000307020b7b2c007000307020b2abf007000307020b1b450070003076202051500700030711021b1d007000307022a156a5870003070c02151d007000903070b2a2c0870009770702762a157000307020b2a270070003070b901508007000903230702151d70007020b051513007
  | 7, 1, 13 => 0x30b1b15082000700020b2a34201300700030737022a1d0070009034c07020b157000347070c020b0070003070b2a910800700230711020b13007000311020b1b2000700030c020b152000700030702832c1d00700860f07620b2a157000307020b2c36007000307020b2ac10070003071b151d080070009035007020b2a70007022a341d13007
  | 7, 1, 14 => 0x90711020b2a13700090307020b831570003070b158f08007000337020b2a200070003070c020b2c00700090307c5020b2a700030218101b15007000307020b15c4007000307020b1b34007000347070b1b0800700030702182a15c3700033a07020b2c007000307020b2ac20070009032307020b2c70023070b15081300700030711020b8f007
  | 7, 1, 15 => 0x3070235151e00700070283151d1300700090307021b151d700035007020b1b00700036f07020b1b007000307020bc9150070007020b7b15130070007020b7e151300700030725c8020b0070009070b2a1508137000307020b15c70070003070b1b2c0800700090307020b901570009030702052a1570003070b2a15c6007000907020b151e137
  | 7, 2, 0 => 0x70c020b15130070003070205151300700cccb07020b2a1570009034707020b1b700030702151d5a007000307390b151e007000307020b155100700092307020b15137000003070c110b006000903020b1b15207000307020b15ca007000307020b2ab700700090307020b2a9170077030702051500700030702188715007000307390b1a15007
  | 7, 2, 1 => 0x711020b1b1300700090307020b158f7
  | 8, 0, 0 => 0x725020b2a1513008cf034707020b2a008090307020b1b1500803077c020b2a150080f032307020b150080302180b102a15008000307020b0515007ce030725020b15008000307020b9d2a0070003070b151e08007000307020b9c1500703cd07020b2a2c008030725020b7b1500800030711020b1e0070003070e0b2a1500703070b2a151d08008
  | 8, 0, 1 => 0x36f4b07020b2a008b903070b2a1508008000323070b15080070307020b2a15006c8039e07620b2a15008090307020b2a151d80307020b2a15005c80307020b2a15a7008b9030711020b2a008090f0307020b2a1580003230711020b007000307020b2a2200703cd0725020b15008036b07020b2a15008d10307020b2a150080307020b2a15d0008
  | 8, 0, 2 => 0x307020b2a2e0070903cb07020b2a158b9032307020b15008030762020b151e008040307022a151d008000307020b7b15007860307620b2a150080307020b2a2c00588780307020b2a15008000903070b2a150870307020b9c2a150080307020b2a15d200800090307020b151e70009030711020b2a703073202182a15008cd07020b2a1513008
  | 8, 0, 3 => 0x30725020b155a00800030711020b1b0070323070b2a15080080003070c020b1500703071962020b2a008030725020b150058809b90307020b2a158cc0307020b2a150080009032307020b157030702180b901500803230711020b2a008030719020b2a2c008d4090307020b2a1580307020b2a15d30080f0307020b1b150080003070283151d007
  | 8, 0, 4 => 0x4034b020b2a150080307a2020b2a15008730307020b2a2c00809030762020b2a1580903020b2a1520008030702d60b2a2c00800030737020b2a0070307d511020b2a008090307022a151d0080307020b2a156a00807020b2a151300588090307020b692a1580003070b1b150800703230762020b150080007020b2a3413007040307020b2a2c008
  | 8, 0, 5 => 0x407020b2a1513008d90307020b2a150080307020b151e13008090307020b2a2c0080307020b2a15d800809032307020b2a1587703070b2a1508008030702350b2a15008047707020b2a15008ce0307020b2a1500804030725020b15008770307020b151e0080307020b2a154200877030711020b2a00809034707020b2a008d70307020b2a15008
  | 8, 0, 6 => 0xf030762020b2a1580f03020b2a1520008032307020b151300803cd0702182a15008000307020b2a7000709030725020b15008030762020b1b15008000307020b155a0070f0307022a151d008039e07320b2a150080702d60b2a151300877032307020b15008db0307020b2a15008da0307020b2a1500803072502d60b1500800090307020b1b157
  | 8, 0, 7 => 0x970307020b2a150080003072a151d0800703079b25020b1500804039e020b2a15008030702180b151e00803071102180b2a008034b070b2a15080080907020b2a15130080307020b2a15dc008000307020b2a4500700030702151e1d00700030711022a1d00709770307020b2a1580f034707020b2a008034b07020b151e008034b0711020b2a008
  | 8, 0, 8 => 0x307020b2c0d0070307020b151e004680307022a151d00de800000307020515006000307020b2a34007000347070b2a0800707020b2a151300dd800030b2a15082000700034707020b1e0070307020b2a2c1d0080307180b2a15080080f0307020b2a2c0080003020b151e20007030732020b151e008000311020b2a20007090307020b2a15138
  | 8, 0, 9 => 0x35007020b2a00709034b07020b2a158b903020b2a152000800036f07020b2a007036b2307020b1500803230732020b15008030725020b151d0080f030725020b15008770307020b1b1500803230702180b150080003070b2a2c08007b90307022a151d00800770702762a150070003230702151d0070307020b2a155a008000307020b2c1e007
  | 8, 0, 10 => 0x32307020b2c007000903020b2a1520709030732020b2a15803500711020b2a008d1090307020b2a158032307020b1500468039e07020b151e00807020b2a151d1300800034c07020b1500709030702180b2a1580f07020b2a1513008b90307020b5d150080307020b1b1513008b9034707020b2a00800090307022a151d7030702182a1500588
  | 8, 0, 11 => 0x860307020b151e00803470762020b2a00800090307020b2a2c700070b2a1508130070362020b2a1520008090307020b2a1546803070b5d2a150800800030702052a150070007020b151e13007000711020b2a13007000307020b8315007030711020b5d2a008030702df0b2a150080009034707020b2a7030762022a151d008b90307020b2a2c008
  | 8, 0, 12 => 0x34707020b1b007b907020b2a1513008002307020b15130070003020b1b1520007030732020b1b15008032307020b5d15008000307020b2a91007030702180b1b15008030762020b2a2c008770307020b6015008b9030725020b15008000307021b151d00778090307020b2a1580307e011020b2a008034b07020b1b1500803a507020b2a15008
  | 8, 0, 13 => 0x770307022a151d008000907020b2a1513703079b020b2a15008000307020b1b2c0070307020b2a1500dd80f07020b2a1500468090307020b5d2a1580307020b1b1500468cc090307020b2a15886032307020b15008e10307020b2a150080307020b2a2c2e008032307020b2a2c008000307020b158f00709039e07020b2a1580009030725020b157
  | 8, 0, 14 => 0x770307020b2a2c008039e07020b1b15008034707020b2a1300803020b2a15201300800030702352a1500703230725020b1500803e307020b2a1500877034707020b2a0080762020b2a151300803cd070b2a15080080307022a151d1300809860307020b2a1587703020b2a15200080307020b2a1500c3807020b2a1513e200803cd0711020b2a008
  | 8, 0, 15 => 0x77030725020b15008030702182a151d0080903cd07020b2a158860f07020b2a15008860307020b1b15008034b07022a151d008d9090307020b2a15800036e07020b2a00700030702182a15587090307020b762a158000307020b432a0070307020b2a2c130080007020b1b151300709030725020b2a1580307020b2a15e40082307020b2a1513008
  | 8, 1, 0 => 0x307022a151d00468d40307020b2a15008034b07020b2a2c00897032307020b150080307020b2a1500de80332020b2a152000803470702180b2a0087707020b2a151300800030719020b2a00703070b2a1508005880302180b2a152000800034707022a1d0070003022a151d20007030732022a151d008030711020b2a0058803e507020b2a15008
  | 8, 1, 1 => 0x4030711020b2a0080307020b2a2c450080307e9020b2a15008034707020b2a004680003020b2a2c200070307020be82a15008030732020b2a2c0080307020b2a150065803020b2a1520004680307022a151de7008030702180b2a2c00803071911020b2a008e60307020b2a15008000307020b2a1c007000307022a2c1d00703470732020b2a008
  | 8, 1, 2 => 0x307025d2a151d0084b07020b2a1513008ea0307020b2a15008000f07020b2a1546703071102d60b2a00803072502180b15008039e07022a151d008090307020b2a1558803077c25020b150080003072502151d007030732020b7e15008033d07020b2a150080307020b2a2c00468034b0725020b150080403070b2a1508008040307020b151e008
  | 8, 1, 3 => 0x9030711020b2a008034707020b5d2a008860307022a151d00800020b2a1520130070732020b2a151300803020b5d2a152000803504707020b2a008030725020b15005c80702180b2a1513008036f4707020b2a0080003470725020b0070307d60b2a15080080007022a151d13007000307020b2a7a007000325020b1520007036b0725020b15008
  | 8, 1, 4 => 0x307020b15850070007020b2a2c1300786034707020b2a00803a52307020b150080307020b5d2a2c00809040307020b2a1588603020b2a15200080307020b2a1500be80903070b2a150800800032307020515007036f07020b2a2c008039e07020b2a2c0080307020beb2a2c008004707020b2a1300700030725020b2c007090307020b151e008
  | 8, 1, 5 => 0xf0307020b1a15008030725020b5d15008ed0307020b2a1500803470725020b2a008ec0307020b2a15008034b0702180b2a1580f0307390b2a150080325020b2a152000809032307020b1500809030702d60b2a158000307020b2a8a00700033d020b2a15007039e4b020b2a15008860307020b2a2c00800030702181b15007030725022a151d008
  | 8, 1, 6 => 0x30702bc0b2a2c008ef0307020b2a1500877030702182a150080307020b2a2c91008030711020b2a1d00807020b5d2a1513008040f07020b2a1500800000307020b0d006030725020b2a2c008040307020b1b150080f0307020b151e0080f030711020b2a00800036b07020b150079e07020b2a1513008000725020b151300703ee07020b2a15008
  | 8, 1, 7 => 0x77030732022a150080307020b762a2c008000307022a701d0070f03070b2a1508008
  | 9, 0, 0 => 0x3cd07020b2a150080307020b762a15008030725020b2a15008860307020b2a150080007020b2a15130070307020b5d2a15008039e07020b2a1500800030725020b15007000307020b2a2c0070307020b2a150046800034707020b2a0070003020b2a1520007030732020b2a15008030702180b2a15008000307022a151d007034b07020b2a15008
  | 9, 0, 1 => 0x770307020b2a15008000307020b1b15007032307020b2a15008030762020b2a1500800090307020b2a157b90307020b2a1500800032307020b150070003070b2a1508007000307020b151e00700030711020b2a0070307020b2a151d0080f0307020b2a15008090307020b2a15008030702d60b2a15008040307020b2a150080307020b2a1500588
  | 9, 0, 2 => 0x307020b2a1513008
  | 10, 0, 0 => 0x307020b2a15007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 60
  | 7 => 68
  | 8 => 68
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffc00003ffffc000000000001c701e39800000000000000000000f000000000fc000f8000007ffffffffffff8000000000003fffffffc0000000000000000000000001ffe01ffffe00000000000000000000e0000e1fffff80000000000000000000
  | 0, 1 => 0xfffffffffffffc0000000000000000000000001ffe01ffffe0003fc0e00001c0e00c0e00c0e000000000780007ff807fffffcff0000003ff80000003ffc03f800001ffe1e399ffffe000000000000fffffffffffffffffffffffffffffffff8007f800007f
  | 0, 2 => 0x3c000000003f0003e007f81c0000381f8181f81e1c3c3c38e380f1cce38cce38cce40000000000000000007e0007cfffffc00000003fffffffffff800001ffe1e399ffffe0000003c3c38e380f1ccfffccfffffe40000000000000000000000000
  | 0, 3 => 0xff03f0000703fffc38e33387f807e07e1fc1e07e1e07e1e0c03ffffff001fffffff000ff001e1e38e3f871980019800000d000000003c000000003f0003e007f81f81e03e0000000000003fffffe380f1ccfffccfffffe5fffff8007ff00000007ff807f
  | 0, 4 => 0xff03800007038e3038e3338007801c0000381c0181c0181c003fc0fc0f01f0ffff0ffffff9fe000000078000000071c007200ff03fffc07c3ffffff03c3e787871c701e399c7199c7199cbffffffff0fffffffff03fff07fffff8007ffff800007ffffff
  | 0, 5 => 0xff03f0000703f03c3803038000001c701e39800000000000000000000f000000000fff00f9ffffff1c078e671c6671c667200ff0380000703f03c3f03c3e007f81f81e03e1f81e1f81e1f3fc03f1ffffe3f0003f000001e000000000000071c0071c6670
  | 0, 6 => 0x38e03c73000000000000007f81c7000381c7199c0181c3fc000000ffe0000000fff00ffffffff1c078e67fffffffffff00ff03ffc00703fffff8e33387f8000001ffc01ffe01ffffffc03fc0e00001c0fffc0fffffe001fe0700000e0700607006070
  | 0, 7 => 0xfffc003ff803ffffc003fc0007f81c7000381fff99fffffc000000fff00000fffff00000000000000078000000007e0007cfffffc0003c000000038e0039007f81ffe00381fffffc0181c0000000000000000000000000001fe07ff800e07ffffffffff0
  | 0, 8 => 0xf0f0e3ffc3c733fffff8e333900000000000000000000000000000001c7f0e331c7331c7331a01ffff1c000e671c667006670f000000003c000000038e003900000000000001fffffffffffc00000000f0000fff00ffffff9fe01f8fffff1f8e39f8e3998f
  | 0, 9 => 0xff038e0007038e3338e33387f80000001e001ffe01fffffc803fc0e38001c0ffffffc0f0f8000007fff80007fffffe0007cffffffffc00003ffffc00000000000000000001ffe01ffffe0003fc0e00001c0e00c0e00c0e0000000000000071c0071c6600
  | 0, 10 => 0xf0f1c003c38cc00000000006f800000001e001ffe01fffffc80000000000000fffffffffffe01fe07ff800e07fffffe0787c00f0038000070380303f0303e7f8001ffe003ffffffe001fe03ffffffff0ffff000ff0000007e1e1c7ff878e67ffffffffff2
  | 0, 11 => 0xf0ffff8e03c733fffff8e3ff9007f81f81e03e1f81e1f81e1f3ffffffc0f01f0fc0f0fc0f0f801fe00000000000000000000000ff03fffc07fff03c3f03c3e7f807e07e1fc1e0001e000000c000001c7f0e3300033000001bfe00000000000000000000000
  | 0, 12 => 0xff00000003c00000003ffc03ff87ff1c701e399c7199c7199cbfc0000000000000000000000001fe07e0780f87ffffffffffff0f0e3ffc3c733fffff8e33397ffffe00000001ffe01ffffe03ffc38e380f1cce38cce38cce4000007e0780f8000007e0007c
  | 0, 13 => 0xffffffffc3c733fffff8e3339000001ffe1e398000000000003fffff000f000000000fc000f8000000000000000000000000000ff03fffc07c3ffffffffffe000001ffe003ffffffe001fe0000000000ffe0000000fff00fffe0000000780071c0071c6672
  | 0, 14 => 0xff0003fffffffc00003ffc03f800000001ffc00000000000003fffffe380f1cc000000000000000007e0780f87e0787e0787cffffffffffffff8e3338e333900000038fe1c67ffe67ffffe3400000fff001fffffff0000001e1ffffff878ffffffff1c7ff2
  | 0, 15 => 0xffffffffc3c73000000000000000000001e0001f8001f81e1f000000ffff0e33fffff1c7331bfffe07e07fff87fff87ffffff000000003c000000003ffc03e07878e001e1c660000038e663403ffffc0f01f0fc0f0fc0f0f9fe0007fffffffffffffffffff
  | 1, 0 => 0x3f03c0003f03c3f0003e000001ffffffffffe01ffffe03fc03f0000fe0f0000003f0f0601fe07fff80f87fffffe0787c00fffffffc07ffffffff03ffe787ff1c701e399c7199c7199cbffc38e380f1cce38cce38cce5fe01f80007f000000001f8003
  | 1, 1 => 0xff00000003f800000000fc001fffffe001ffffe00001ffffffffc0000000fe00fff00fffff060000000078000000007e0007c000003fffffffc00003f0003e7ff871c701e399c7199c7199c803ffffff001fffffff000ff000000000078719800000e3998d
  | 1, 2 => 0xff03ffffffffffffff03c3e787871ffe1e3ffc7199c7199c803fc0fc0f01f00000000000000000071c078e671c660000000fff0ff8e03c7338ff3f8ff3f9f87fffc701e399c7199c7199cbfc0000000f00000000e3800e401fe000078000000007e0007c
  | 1, 3 => 0xfffffc0003c00000003ffc039000001ffe00001fffffffffe03c00000000f00000000fff00e401fe07e0780f87e0787e0787cfffffff03c07c3fffc3fffffe7f807fffe1fc1fffffe000000c00000000ffe0000000fff00fe01fe07e3f87f9fe3f9fe3f9fd
  | 1, 4 => 0xfffc00000003ffffc003fc0007f81c701e399c0181c0181c3fffffffff01f0ffffffc0f0f8000007ff800fffffff8007f80f0ffffffc3c7ff8e3ff8e33397f800000000001ffe01ffffe0000000fff0f1ff000000000000000007fff80007ffffffffffc
  | 1, 5 => 0xff00003c000000003ffc03e000000001e000000001f8001f003ffffc0f01f0ffffffc0fff80000071c0000071c660000000ff00038e03c730000038e00397ff87fc7e1ff9fc719fc7199cc00000fc0f01f000000fff00f9fe0000007ff00000007ff807f
  | 1, 6 => 0xffffff8e03c7338e3338e3339787871c7e1ff9fc7f9fc7f9fcc0000000000000fffffffffffffe01f81c0780601c0601c0602ff00fc0003f83c00000000001807f81fffe03ffffffff81fff3ffc38e380f1cce38ccfffccfffffff8007ff00000007ff807f
  | 1, 7 => 0xf0f0e38e03c7338e3338e3339007f800000000000000000000000000fff0f1ccfffffe38cce5ffffff1c7ffe671c667ffe67ffff0e38e03c733fff33fffff97fffffffe1e399ffffffffffc803fc0fffffffffc0f0fc0f0f9ffffff1c078e671c667ffffff
  | 1, 8 => 0xff00000003f8000fc000fc3c1fffffffffffffe00000000000000000e380f1ccfffccfffffe5fe01f81f87f0781f8781f8783ff00000000000000000000000787871ffe1e3fffffffc71ffcbc3c38e380f1ccfffffffffffffe01f81f87f07800000000000
  | 1, 9 => 0xf0f0e3fffffffffffff8e3339007f81fffffffffffe1ffffff3fc000fffffe00ffffffff00fe000007fffffffffffffffffff000003fffffffc000000000007f800007e1fc1e0000007e000c03fffffff01fffc0fffc0f0f801e007e0000e07fff871c6670
  | 1, 10 => 0xff0003ffffffffffc03ffffffffff81f81fffe1f81e1fffe1ffffc38e38fffccfffccffffffe000007fffffffffffffffffffff00fc000000000fc3c0fc3c1807fffffe003fe001fe000000003fc0fffffffffffffffffffe000000007ffff800007ffffff
  | 1, 11 => 0xfffffff03fffc3f03c3fffc3f807ffe00000000000000000003fffff000000000000000000000000001f87f0781f8781f8783fffffffffffffc00003ffc03fffffffffffffffffe01ffffe0000000fffffffffffffffffffffffff80000000000007ffffff
  | 1, 12 => 0x3ffc007fc000000000007fffffffffffffffffe0000003ffffffffffe00ffffffff00fe000007fffffff8007f800007fff0003fffff803fffffffffffff80000000000000001ffe01fc00000ffffffffffffffffff01e1ffc7fc7f8fe7fffe7fffffe
  | 1, 13 => 0xfffffffffffffff03c3f03c3e7fffffffe00001fffffffffe03fc000ffffffff000000000001fe0007fffffffffffffff807ffffffffe3fc7f3fe3f3fe3f3f7fff81fffffffff81e1fffe1fffffff000ffe00fff00ffffffffffff8007ff00000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x44444bffd11003ffffc92400bc44449f7d7f7fe92400924aa8154440249f544024955fc900ff9999b7ffffffffffffb6daab7888893fffffffd248012495501111129244452bffe01ffffe0154440249d544024955f4900fffffffc9244495492554925548
  | 0, 1 => 0xffffffffffffff6daab6dbff455555bb6d5577fffe01ffffe0047fc0f00911e0f00e0f00e0f066664b697996afffa87fffffcff1100927ff90092557ffc03fe6666dfffbfbddffffecb288dc000006db776d56db556db556fbbbbb5b6eeeb50007f800007f
  | 0, 2 => 0xdd9992db7f75a892557f2403f88ff81f01623e1f81c1f81e1e3c3c38e381f1cce38cce38cce4aa220124aaa20124aafa4807f77776c00000002db7fedb6aafe26265ffefefbbffffedb6aadfcbcb9eba3f3ddfffccfffffe4888895b6a22005b6ff9248017
  | 0, 3 => 0x33ff27f4b4c793fffc3df7bbe77007e07e1dc1e07e1e07e1e0c03bbfdb6001bfdb6aa000ff001a1a30a2e061100019800000d111100903c410090143f0003e08ff81f81e23e1b0141b01e1a3ffffffbebfbfffffeeffffff5fffffdb6fffb55b6fffffd57f
  | 0, 4 => 0x33ff27c424c793cf383cf3bbc08f881c0122381c0181e0181e0cffc9fd2f33f5ffff0ffffff9fe220124efe20124aafbe807f55ff4bfffd57c3ffffff27c3ffc7c79e793f3ddc7199c7199caabbbfdb60abbfdb6aa036ff01777768005ddff800006db7fe8
  | 0, 5 => 0x11ff03f0344783f03c3d0383e444449e793f3dc820008208881dc440249f764024955fff00ffffffff9e4fcf779e7779e777a11f70380044703d03c3d0383e08ff81f81e23e1f81e1f81e1f33003606d4cc0a0001f000000e66664b084986279e2079e7778
  | 0, 6 => 0x808083ae8fcf75248012495502affa5e792a3c1e79dde11c1ebfe664b6dfff6a24955fff00ffefefdf1c0f8e67befffbef77f77ff6ffff5d793fffffdf7bbfff9992db7ffdabffeabffffffccffc9f92b33f5fffe0ffffff023ee0700088e0780707807078
  | 0, 7 => 0x88666c927ff902492a924aa903bffb7f7d6e7ebfffddfffffeb33336fffccd2afffff249002fba220124fee20124aafe4807ffffffedb77f5aadb7ffdf6abfaaffa5fffaabc1fffffe93c1fc8888949222295db600db6ff00effedffffbbfaffffffffffff
  | 0, 8 => 0xf4f4ebffd7d733fffff9e733bc4444924911254000000000000000000c3606110c3110c3110a23ffff9a488f779a757807778f410009257d100925579e403b80000000000000492aa492005ddccc96dbf76d5fff55fffffff9801b077b670d8618f8618887
  | 0, 9 => 0x77ff6fcf25c793cf3bbcf3bbd7f9992d357f5abffe89fffffe957dd2e38151c0f7dfff49e0feaaaa97fffaa207fffffe4807ffffffffff334abffffedb6aaff7777fb6d5577ffff55ffffe0267fe4f24999eaf00e0f00e0f044444a491114afdf007df7f80
  | 0, 10 => 0x9091000202088000000000047b1912db6fedabffeabfffffde222249248892a24955249002eabee97ffaaae07fffffa4f07f11f1038004470390343d0303e7f88809251112a92401248ab233333692d0cd2a000af0000007ededdfffbfbeefffffffffff7
  | 0, 11 => 0xf0f6ef8e07c733cf3bb8e3bb96effedfc9f33f5fc9f5f81e1f3ffffffe4f99fafe4fafe4faf867fe4c804009049250492554811ff93fdbc47fff4bc3f03d7e66006c05a198140001e000000c000000414040000011000000bfe22000044400000004920048
  | 0, 12 => 0xf711008207c10092557df403ff9fff3e713e3d9e79d9e79ddebfe6649248892a00000924009023fe07e0788f87e4fafe4f87ffcfcfbfff7f7bbfffff9e733bffffffb6d5577ffff55fffff23ffcf9e389f9ccf3cccf3ceef4233207e0788f8360287e0287c
  | 0, 13 => 0xfffffffff7f7bbfffffdf7bbfc04041ffebeb98924008208883fffffb6dfdd6ab6dfffedaaff9999b4924449549255000000077ff6ffffddfd7fffffffffff8000009240012a92400000aa000000024977640249556db006ffe664b0c4fc6279e2279e777a
  | 0, 14 => 0xff9993fffffffdb6d57ffd57fc40000493ffc80000009240083ffffffbebfbffdb6aadb6ffd02222036078868360287e0287cffffffffffffffefbbbefbffd1111129a6c4d2bffe23ffffe1513336fff445bffffff249552fe1fdffdf0f8fffdf7771c7ff2
  | 0, 15 => 0xfffffffff7f7bb6daab4d3bb4089980d81e21a1f80a1f81e1f111112fff64611fffff2cb112ffffe4fedffffaffffafffffff331100903cc90092543ffc03e05858a001414660000030c662047ffffe4f11fafe4fafc0faf9fe22036dfff6ab6daafffaaff
  | 1, 0 => 0x115503f03c4103f03c3f0003e55555bffffffffffe01ffffe82a802d0000aa0f000000360f01bbffb7fffeefd7fffffe4f87f11fffffdbc47fffdbebf03ffe7cfff9e793f3dde71d9e71d9ebffe7cf3c9f9eee38ccf3cccf5dc01f816877050168781f8503
  | 1, 1 => 0xee00000243b800024140fc001999992000665aa00001b6dffa3b888949b2ee95fff05fffff07333325b27ccb5120287e0007cdd9993fffffffdb6d57f6d57ffff8f1c713f399c7199e7999e80199b49200095db6aa000ff000000000010108800000410880
  | 1, 2 => 0xddffdbffffffffffffff6fd7ff87c79f7c3e3ffd7599c71bbc8cffc9fd2f33f5db6a0db6ffd19999b79e4fcf779e7730c2232f6f0ef8e07c7338f73f8f73b9f87f7fe783e3dde79ddc71ddcbfc4402089f84020844f3c00f423fe05a0788b05a0787e0507c
  | 1, 3 => 0xfffffecb2fedaadb7bbffeabd333337ffeccd2bfffffffffe5fc84002083f24024944fff00e533ff27f27ccfd7e0787e0787cfffffffdbeeffffffebfffffe66226dffe99815ffffe492005c44440249f764024955fdb00fe23fe07e1f8bf8fe1f8fe1f8fd
  | 1, 4 => 0x666c00000002492a8002a804cffc9e793f3dde21c1e21c9e3fffffffffddfaffffffedfafe888897ffa224afffff924aa97f0fcfbcf07c7bb8e3bb8e33397f99929255552bffe01fffff2202224fbe1f1ff492004105540eeeedffffbb6affffffffffff
  | 1, 5 => 0x33ff26d03ccd82db7c3ffeabe08cc81681e22c0480a1f8001f047fdbfc0f11f0fe4fafc0faf8888897bea22007beff9248017ff9993cf27e7b986113cf113d7e787dc7a3fb9dc719fc7199ccce640fd2f33f56db50fff55f9ffbbb5b6fffb55b6fffff807f
  | 1, 6 => 0xf7f7ef8e07c733cf3bbcf3bbd787871c763ef9bc779bc779bcc8888949222295fff55fffff2fdc01f81e0740701e0701e0702880090000220280000000000008ff81fa5e23ebfa5e1f81ebf3dfc78e381f1cce79ddf7dccff777768005ddb5000006db5568
  | 1, 7 => 0xfcfcfbcf27e7bbcf3bb8e33394cffc924911255201412014120000006db574c46db55659446fffffffbeffff77beffffff77ffff3e7aeafef77fff33fffffd7ffffffffffffffffffffffffe67fe4fffffffffd2f0fd2f5f9e7e7cf1c0f8e671c6679e777a
  | 1, 8 => 0xee002406c3b8140fc140fc3c1eeeeed6dbbbad40015400001a00000069a372d56db446db5564cc00d80d8330281f8781f8783ff33240022200249002492aa4787871d743e3bbd7599c71bbcbc3c38e381f1cce79dde79ccefdc01f81f8770781b0501b0780
  | 1, 9 => 0xfcfcfbfffffffffffffbef77bddffdbfffffffffffe1ffffff3fd552fffffe40ffffffff00ff111127fffffffb6daab6daab7000001b6dddb552480124955077004807e1dc1e0360a07e0a0c47ff6fe4f11fafc0fafc0f0f861e847e9298e27fff873ce674
  | 1, 10 => 0xffbbb7ffffffffffd57ffffffffff81f93fffe1f93ebfffe1ffffcf9efbfffddfffddffffffe888897ffbbb6afffffb6daab766006c000000000b43c0b428180666d2480025400154000000047fc0fdbf77f5fdbf5fdbf5fe000000001996a800002492aa0
  | 1, 11 => 0xfffffffb7fffebfb7fffffebf80777f24800255249540015401ddddb00000000924aa924aa900000000d8330280d8280d8283ffffffffffffffffffffffffffffffffffffffffff55fffffa0888896db776d5fff55fffff6e6666480000000000004925548
  | 1, 12 => 0x88936d8006fd248000015407ffffffffffffffffffffffffffffffffffff6affffffffaafe00000124aaa200002a8000037ff776ffffffb57fffffffffffbb888000000000492ab6da017fbbbbfffffffffffffffffff6fe7ffcffd7f9feffffe7fffffe
  | 1, 13 => 0xfffffffffffffffdbebfdbffe7ffffffffddf7fffffffffff7ffe664ffffffff49200db655d1ffbbb7fffffffffffffffaaffffffffff3fe7fbff3fbff3fbf7fffc9fffffffffb7ebfffebffffffffffffffffffffffffffffffffdb6fffb5492556db5568
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 101 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 101 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 240 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 240 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 240 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 240 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 16
  | 6 => 243
  | 7 => 1206
  | 8 => 823
  | 9 => 33
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd00eb1e4cd6c451fc551db96c3224322b4d8cc56af666b35804b5de97010a2146e1002e84d153e6f422f6f81419b6e3140b001942cbfbfec1a637f7808880182
  | 6, 0 => 0x3ece97853cefd2323bca9f2735d77237354e207334ca07c53377963532af5bd42f8e270a2daaf8e42d6a87432cb808072b9d3d9e28c9758328a13698288c250b282603a9275d0bf526f87cb72699aa2d25726922256214e22501b16323fac34c22a76769227dd52f20d60d7a20b765292094d32a2050bf271fa6f68d1e2eed261dc8ca321ce9c0ba1b1aef2519b6677a190bef2318c7d54d1873ced117a4ec29149dc7231453e0d41273cb661082415e0f87263c0dc1fa3a0cc1fbba0bfac4260bc06c8c0a0a75af09d5873b097f589908f52f32083bae3408032f1807efa62307dc9dab05f6bbac05da0f7805164261050ec96f04fdce1103d63541025aaae9
  | 6, 1 => 0x7e3f4bb57d4f26197d49ce327cb42e527c3677787b34caad7a33b7f37933caae7898c7a87853955577fb5e8a774829627735e04776cae02d75f94b5b754df342747b32ce7308298872a9809b725d929a7249fd20723a36987002b88b6f847f7d6d1752666c7f18436bc31a6e6abd086c6a0d61d968f9e9a568a48e95672a177566900e9563fabf316301468f60b6ae885f7eae535f5756b85ce8b1945bd298605b6dd9675ac8fa9757e91b0f559a384f553703aa5447c6bf52f63e9551cabb7c511f33e3511aa855505ff6074fd34e254ecbe3054e0507784db4dc5e49b5ba81493d314f4878206e464a36c4462baa9b437093fe408f186f3f8761713f1ee85b
  | 6, 2 => 0xcd25c8c7cae00d6dc959d2ddc8453d60c8121cfac6f9422dc640c30bc5816fcac5487237c43b4dd6c40e01fdc3e52323c0442bcdbe5830e6bde34561bd910848bceb5732bc90d3d1bb45af9bb863d9fab676786eb63f6138b58f98e8b4c20deab4b016b4b431688cb42428d7b1abea1faf82d71daf24fe63ad32a730acbe349baaa909efaa80b562a970daf8a88b8982a74b81dea6f1974aa2f5bfbea2dfd0d8a237fcb6a02b8d439f1736079ee983959d5bed8b9ad5ea269a706eee9943a1ed97d1c7b496305f2094447779942ed1b992b88bfd90eb8a8f904a4e398fc7cf128ea2c6d78e8baf6a8cb5c7c0831a502e82dced808149cd7e8082a3867eadbcdb
  | 6, 3 => 0xfec072e2fb9d6d4afb2d709bfb13fcb2fa5f0694f9f19046f9c18b22f87ac630f62e4627f6124d06f231b960f1ff58a8f1b23549f0aa62f9efeac7cbee9c8f93edce4b90ed897f37ec3613bceb5b3a09e983565ce969044ce861e93be85cf7d1e7319203e65df0cce5c6b88de403a6d2e27bea94ddbc72b7dc19fe4cdc065e25db1bff6fd928b456d6e4a0f5d6666a29d4d41fb7d482d852d3b1cc2dd2566eebd23b298ed20f20fbd06e59d0d031b644cfffe8aacf7ddf04cf519f62ce7cf3c2ce13d6b5cde2d54acd8e6525
  | 7, 0 => 0xc51f0e90c18f2de0c09eee00bff36ba0b8ad0ed0b6f40850aec1de60a8682730a797a7b0a74d4000a5bf8ed0a5779500a3ba75e0a35e04f09fc4ace0990f8f6097a4108093852f10909518d090857150891d3ec0868d31f0821da9d0819df0f08188a68080ed28007df2d3d07538b610752c6750703f3cf06da9beb06d02214067b72fa06702c4b05fc727d05f4b6be05809f57054191a10536ccb804bc783904b838b30453a716036d905c03688d650352193f02ed822502d6b59702af43b602884e51025ec0ba02553d4c01dfc60501701e9d0162624001520e14010131ed00fcbcf600e3454100df4cef00ddacaa00c98b4100b0dc93005a07ef002483ea
  | 7, 1 => 0x18fa9369188e4ccf187b76141874ded0181c0ca3179eadf2175808f01749637517352684173388a517261e40166030cc162a77ff1615c02c160187df157ca56d153fddbe1515ef1014e84c7414b99c1a14a271321467593813b55814137d159a1347375a132f3bae132087721300b6801297dbf8124b489e12344f2212275c79120d0f3e11ded80711bc74d311b81fcf11a83f7a118e29a21184775f1164664f111f02281101aadf10a7b39f10931955105fae6e10315fad0ff995ac0f9bb3750f950e8e0f92de010f7709dd0f682ec40f6354fd0f5ad0bb0f00e8f20e2b22870df55ab60dac57240da73adf0d69f8b30d65691d0cbe7aec0ca0f5270c902a49
  | 7, 2 => 0x26c7b7642686edaf2604df5825f6fac725c1039625b64e9e24d1ae5b24b9d8b02490f63623f4142323eb509b23d2b7bd23aa15062372d72e236cd5f922ee6797227764612246f04722340cba222cbc9921e0260021aef5ac21abed41219409bf21607633213c928e20e55250208cfc25205b4efb202fec4420173dd72014f6c61fe02fab1f83d1e61edf54e81e502afe1df8bd821d8b96251d5524821d3f06c81d3650a61d18c2e81cbc460c1cadccc41c71e4881c3db6211c1b4f211c0c404f1bf5e1041bc4a2331bbca6341b7ea7731b61e0a31b37b0251afada881aeea2231ad7126d1abab8251aa030a61a20c47019d25a4c1980683a1931313f19011df9
  | 7, 3 => 0x30ea050630e893b330ce2a6530c1874830be63353096061d3073ff6030166e86300dcf04300a6134300882d52fabdae62fa12ac32f97392e2f8cbdb42f8b44352f3605002f0206e32ee83a8a2edc79862e51cea52e17c79a2e0e63d32de920fd2dd66be52d9ecf902d7813492d72c6fd2d46e0c92d3c4e342ce16d0d2c25ca3b2bf013192ba205482b87e9732b7c21eb2b2ee6b12b0f830c2b03cfe62ae907422acc7b582a23497e2a11410629ea602029e3487529e099c429b9032429af40fd2975de82295b615628fb3b4428f20b2728ccdb7c28a985ec2891e9e227e6dd3527daf619279266f9278bc27427658a05274f2814274327e3271b948826cb3306
  | 7, 4 => 0x3d6d90453d41f7523d1524cf3c94d2bd3c3132a73c0ba7ee3bcbb1963bb7bdcc3b6b59533b38293d3ad32eb03a6dfa2b3a14a5ed3a0ea20039f2e42d39b6d15139886664395d73d239566fbc393e297538dddf43389ff052383e24a8381f1bcf3786d8fd36e9b4de36e3b34d367e9fd23652973f3610934135c8ed5935c41b6835c3b4fc359441ce3550415f35182b3f35179ab534fe19b334ee810e34a6c2d2346607f833c8214233c7430733a2557d33a1d4ea338ca33333689a1a3347b6d533444f003315346132f0501732c021e8328d461d3283065332607e9c3229cf8a32041ec831d426d331d1db6931cb1f3231bf0950315b24cc30fdb59830f2eb11
  | 7, 5 => 0x4abd17144a386e6c4a2d75e249f3b1cf49af2347495d7fa14910dbce48e27d64481ce81547fd546c477d641f4763d5124729ca9d46bee00b46690a4246007c0b45c6b7f845b5c21a459003fa4567e38b452a8d1e449cab7f44902830446036eb443990f34434ab2043dcf02d43c02be143b7b70343ad9ed6433f736f433f4c4342eee0c342eea78f42d1484942d0432442aed54d429614b6428814b9427382b7425b2d46424564a341ee1c4e41c196ce41b9b3a14128b858412677a840f3479240b0f8cf4088dc53405f465d3fd212853fbe81843f710af23f674cd43f61959f3f4384b93f0ca2f23ea0d5ee3e9e3d9f3e5784fc3dc122773d7fd1de3d737815
  | 7, 6 => 0x5ae63bb05a9addfb5a44c58d5a25d2055a1bbdbb59f28e5759b96e775966002a5913636a58ec5100589098175886daca57896fd05760a78356b3e7e056996fef5682f50d566de4245663235b5627727b55e5f96d55d15a34552531245517ad0b54d16d1a54aaae38547a4150543192965400ab9953c3c5a052a49ade523518725175f30850163bdf500498bf4f92cc6e4f6337d84f283e6d4ee0995c4ecbfa234eb01f0b4e50438c4e04f6154e04851c4dd8066a4d974eeb4d8ff10f4d77ae3e4d74e13f4d39769e4d3882744d3320ad4c9b77ea4c87408b4c76caea4c65e0384c2a4e434c22658c4bd606374b55cbb84b4d97c54b4b224f4afd6da54ad4bf8d
  | 7, 7 => 0x67506bad67479495673ef015672a9d2f671fb65166dbb401659b51006599a71c653df48665392d3d650b8bc764e4a61b64bc79c5648d9fc763e0daa363d7187c63c74c1963abe7b763902cd563175b5762fb681962d1bbfe62ccf2c4628166f962750143622ef63a61d4a40061c90b8661b2090b61685c10615a61ae611c07ec60c2b5c8603cf8c25fd7cb9f5fd6dc105fc444005fb94ce95f7e8fdd5f57bf115f4173ee5f153dc55ef28c9d5ed23b835ece81bf5ec9502f5e84028c5e0501665dff45cf5ded0e415dde03f45d85eb5f5d49a8ce5d448e255d2738d75cbb1baa5c8581a55c6f06355c64ed535c13b8715bf34b495bebecf15bc1c96e5b3fd6e4
  | 7, 8 => 0x7618654276163cae75d2088d759330d27567283f755bd4ce751a0d7c74f0820b73dba24373dafdd973d834ca737fb8a6735540f0730835df72d5e80772a9d8df72397c5b71bb6861719afeef7188c43a716726357165625d70e66c6970abd6ca703e3a6a6fdf32616fbf24636fb786d66f9c2aad6f7a267b6f58f7c36f4ed3d16eabc5f96e0f47026e0351376dfee1b66d7d4e1a6d463c936cc13a4b6cb568e46c895a616be9d66b6b04a4196aeacc3e6ab608506a96cf486a7398016a58b33e6a24140c69fc764669f72db069e10c5869ad892a69913fda68f9e9a568d49d9f683442a46825a1bc6810f87c680b800c67f8662167886c83675e6a28675ce0b8
  | 7, 9 => 0x85416ee3850bda2084eed7ce848f91948470c92784651491846045eb84443d848420165c8395fa1282729e0282649a2081e30ec38159c9f0812d36fe8100254080fa3ff280b0623380ae20f780945194806297bd80381aba801f15557f570ff07f1aac2e7f16c98d7e9994d17e8830077e1641fe7df9ddbe7deab6337dbea5f77d4e079d7d31c4957d2cd0197cf842807bf5e21c7b873a9a7b4e4f277b4e07a07b2246947a68497c7a5ea19079fe75a0798cf91f79739b36796f77757909d34878ef5fed78ee77ba78975718786ac26e7856e101784d66bc77c7038b7782cff677823ac777210dc9770b5dba76abe47e76a18abe76547652763e52c0761b0032
  | 7, 10 => 0x923d62e1923af09791e201db91cd47c691c74ca491bbdcff916f59219162ab099127174e9113a2ba9112bb219110daea90fc68cc90c20f4b908c724c904a5705901e67d38fd751e68faa386b8f7be49c8f7116658ef38f198eec82708edb3c378eaf71d78e9086588e57796f8e4d7ea48e1301d68deb1aab8d9f7cfb8d9a8b918d93fd858d31ab898d2c90848cccd5118c36d43f8c19c0bc8bc23f968abe55c88a6c67b38a5d4af88977fe138972a068896d434e896c9c9e890e9ee688cdd0f988856b3a886bb654881bae09880948ff87ef607b87e4af5d879cb8be8775b44a86edd945869476eb864f6fe9861c2e0f860e25108608a6778583aa298575eea3
  | 7, 11 => 0xa2c013dda22fb625a218ec29a1d88848a17419bf9fe3b1b99f6208409f25729f9f0c4dd99ef5815a9ef1b5419ee8402f9ee33ce79ed43a009ecddde99ebae6bd9dede79d9dbfc3e49dab915d9d693aad9d1992669d12b76f9cf080119cc227399c8f7fe39c2486ca9bc6f2c49b86401d9ad328379ad212ff9a552cae9a323d8799ffa31e99dcb4f399d39a8b998be164996a544a993a63059927118b98ede31198dce247983a80e4981e022997bb0c7997826af9977856cc9757991a974c7aef974973f5973bf67296d51fb796673857964f252a96306b7795faf2c595e6026194a40e89941104059401c94a93dbdd1893cbe0d2936d051b92ce3a7a92451e03
  | 7, 12 => 0xb18dea06b12126ffb01a02feafab6cc1af586127af52cb6aaf30a67baeac7f4fae996afaae5f719fae59e497ae57ae2cae4ba084adb39d25ad8ac0eaad8494a0ad121609acc4bd5cacbe40f2ac65e7a8ac5bd2c7ac523555ac2d1129ac2c6002abf99103abf60691ab4a57d0aafa63baaad8b033aacff15eaa1d5a1ca9ff5d3ea9d234e8a978411ba966df96a93fb1fca919e2aca8c8c70fa84df81ca84c7657a833c942a8338574a7b4ecc9a76b286fa70ff54ba6f2a527a6e34638a6d67604a6bf98b2a6b6a45ca6971700a62aa0f6a5df2d46a5b7b460a5b5c75aa57dbc0da55672b6a5196083a4dddfcfa4a0d751a488fc3ea3120dc9a2d4b0bba2c5ab50
  | 7, 13 => 0xbd3a3532bd343ab3bd339cbebd2d7484bd0e6ebebcb499b3bc9cfae4bc62989dbc4b637fbbd9aa7dbba7e2a8bb34bab4bb22517abb1f6992bae4bf4cbae25455bace1b3bba1b9cc9ba1050b3b9c5edefb9bf6210b9bed186b918c9e5b9012b50b89f86c5b89c9b0fb89a4bd5b88b3d03b888dc0db8154242b80c26fcb7f17decb7abe818b7a1f54db777c4cfb764878cb7599c14b745e89db739b4d9b6f26fbbb6d16685b6a4277fb69c38cdb690892eb620173eb5d52153b57cd63cb50de9bfb4f9721ab4ccb289b48a66c7b46c44ecb42f5aa3b42af98ab3b4a7e4b398956eb374fb76b34acaf8b2df2d80b2789a5bb253f4acb1ea7882b1c90baeb1a96937
  | 7, 14 => 0xcd277a05cc5c66e1cc493475cbedf5bbcb735301ca427d5fc9e741a6c952d68ec952a32ec9173a43c8a1fef6c8a1028ac87af868c8753608c8113e97c7e261f9c7b1a5d8c76058dbc646d81fc620ae6ec5fce653c5fba838c5c05a0ac5baed76c5786091c57107dbc55a2346c465a25dc45d8fa7c439c78cc40e01fdc3ec82f8c34a2fbac33a5035c32c8b33c2c98d13c2aac395c283dc0cc26c7280c23c49c4c21db6f2c1f3b497c1ef4465c1e6d52bc19019f2c18604b2c1609695c1275bc5c11c134cc10ff2eac057b4e0c047c27ec041c7fec03691f8bfc350b4bf9eb5febf9a88d3bf5e6533be47eddbbdd6c696bda6d551bd816734bd67066dbd5007a4
  | 7, 15 => 0xd8ab8c6dd8726130d84cc917d8124109d7ac0990d7547389d74b9fccd73385e9d6ecf6dfd6cf9d79d66d17e9d633f60ad621e117d6132763d6076318d5dce761d5d889d2d5b7f70fd512fa53d49770b0d48eb43cd4872c3ad486754ad471cf30d46a395dd42cda16d41d58d6d4035e0ad3fc6daad3e17c61d3dcf19fd3bf3db6d39d0fdcd34c6c91d3162454d2abcf64d2606753d227c0c0d2218c4dd2178536d1d4c5dad1a91410d17678aed0e504acd0dbb2a3d0a536ebd0463fbbd008803ecf6442f3cf40c71fcf1008b0ce6bcf8ace4da72fce46616dce30afc8ce143b7dce0d269dcd9d804ecd811539cd7830fccd679067cd5ae5fbcd3d5fe9cd2792d6
  | 7, 16 => 0xe3d9d697e2e68686e2d72b5fe2c2be6be27f78bfe25d25b7e24d3f82e2409462e2269ec9e21090ece20e9720e17ae10ae15bf8cae13cfe9de0cf0ae9e0a2eb0ae08e32fbe02ea024e01c9ac7dfe0ac09dfc005fcdf9f8c10df739917df4da885df2f56a6df25a9e8df0df2f6dedfcd84deaa51e0de593c3dde495e59de409382dde8cb00dda7b50cdd5737c6dd4169eedd375138dc9f5b07dc8abbcedc475d5cdc185a64dbef145fdbe64988dbc2816ddb8b9fa6db57c61adb33a2eadb126aabdafe5c63dae8fa02dad3b4f7dac79d07dac1a11dda7d8061da7580f9da140eb8d9ec8cf9d9b8e341d988d2ead969bdaed94f34f3d9484cd6d90dbaecd8c55910
  | 7, 17 => 0xf406f4ecf3e65ab9f3c3f0e4f3a53ff6f36e7553f342bbfbf264f621f25056e8f1ff58a8f1e1c55ef1940522f0f93e04f0f52b22f0efa983f0c5b5e6f08ed41ff06e3af4efd62251ef9277bbef1d2838eeefc172ee9f484bee763e2eee67cfafee5db8d9ee5c41c7ee573222ee1c31ffed3c9defece089b5ecdf4bdaecd6a87fec9fdfe5ec953893ec4ed445ec296628ec26a709ebadf43beb8a9a0eeb5b6847eb12ade9eb0a9791eab87239e9ef556ce88adf22e84f7ceae8196dc2e7e1bd1ee73c13c8e6bd7ad1e6ac7296e6422b07e5eb0704e5d3c32de5661d35e520ea3ce519b546e4d821d4e49709d2e46f6aa2e42b15fce4002b32e3e2b5b8e3e02e5b
  | 7, 18 => 0xffd53bdaff6babe3fed01455fea131e0fe9edf05fe9888c1fe49696bfdacc1effd9ba2b8fd5aec58fcef2995fcead502fc6ae0b8fc5978d2fc56c853fc2a563dfc09642efbc7885bfb48ea22fb3c0fc5fb3400ebfb28c0b0fb0763e3faf72a31faebec65fac6a98ffaa06856fa82cad5fa73d564fa0e9511fa034d49f9b12052f906bdb1f905cab7f8d869e2f8936417f88a04c2f874c9fbf87247fdf84907b6f8452433f7f01294f7aedcd5f79fce03f75ce064f6d0cfe9f6a56695f64e45d9f6016e92f55daa45f4fcfb72f494a606f48dc47df447d024
  | 8, 0 => 0x127e084312621fea1203cd3d11f56dd811aa665d1148f4dd10fb98ac10bf01891082a12f0fd78a7a0f3fa5900f3ad1d20f0eb80d0e6e27760e0815b50d82bce40d35e4690d0d0f390ce9471e0c96cc030c773f860c0d30c80bfe0a830b0609310adca4e30ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a1fa6d6090539cd089092cb0833f08107db97c8074f5184072b442106e1b524069910f8068a022606507192064e1a2f05dedabf053879fc04f8aa7204d9263804c063540449746d03adfa42039fa6b503976f44031a46c502c61e3b029f3d030207384501dbcf08018e46f80149a9e5012c952501203cb5011ae94c00ddf2a3009aa86a009a68d5
  | 8, 1 => 0x292cd5a028e43b1e28c93b4a27fb74ab27b71d74277001772629e4ba25c7729b254a64ef24ebbc0224b7414724b67c90247c3e7f2406283b23d8dc0a237cdf7523771c992374e4992337f35b22a83ace224ab5592227758f217a73ff216a7a5e209f677720413c611f714bb31f6c42e51f598dcd1f233dd11f1de2f31e9031351e4504de1dedaf2f1da0ad9c1d6cc1251c726da01c4f9d401b7a5e6c1b5837d81b23c1681afe2ed51a19358c19cec221198c707318f6971718d249fc1884162217d0b1b817beeb921795e897168f19c1165c07191526407d149d5878143b447a13f1825713d5d671139e092c1398ef5013741cbf136fccfe13172ba712afea60
  | 8, 2 => 0x3d4653de3d421e443cecc7523ceb48163c82caf53c5548163c1a0eb13bef7fd43b44520b3accaced3ac240543ab903833a93fdb63a5d6d8d39b5888339a40a08394fb8b4379bce5137839df3375cae673739210536749073367039433665029135a63ddb3577b4ba35758c3a353ad8eb351f28e73517af4534f241283415ef49340a2dc33380ffa7330faf92326090e2322fe9df31cd2cc23157935130f8a768307e3de2304d10ac2ee480802e8161812e5e87332e5ad0f42e33970b2dc2dfc42d964cd22d85324f2c6d94d32c54b4db2c3f58a52b7606152af013f42adb030f2a7f57d22a709c152a4383fa2a134ad929c14690299e18fb298a64c92946da27
  | 8, 3 => 0x520cb61851e8ca485169f3c250f2b44d4f8c4ec84f47666b4f3dc68f4f2eb7bd4f23b3f54ee79c974ddd2f934d1f0d0a4c976bcf4c3413564c197ce34beff0934b8bd0864b7de2204b1a6c944a558d764a225d604982a83a48f213334881287348729a8748262bfc47aa86504750e8494732c7a14719203d462a81b7460f7327455186bb44bce07c44a1f91244542e9c44474d234424224d43ce3f7143b590c343007ac44299814b423aaae841cdcf1041bedf3841a5e610416d3a764157e95441579f7d4127055140fbaa5140e84f8e40c24e17404f1c0b404bf1994005044c3ff68f7c3f465bba3f3c68383ef803273e95daab3e26646d3d79f0be3d5b3878
  | 8, 4 => 0x6673a3f365bf9eef65a9e554658d4dec6589e6d0650d018564f452d7648b31c7640b0b2163e0daa36342d33f632cf89862e4a824623d59bb61ef8f45619d587e616e6cfb615cecf9611f4c955ffebdc45f42f66a5f0070025ee1b02f5ec4e5225e46c38d5df314645d9313835d2960755d2578a05d16d8ca5ccd19515c2d31435c1482955b642e405ad63cb15abc8ed05ab1743c5a9e160e5a659f515a04d7e259edaa7459ad0f6d592756c6583fe4dd57fb0ff157b36da457a264895709eed657071c3856f6dacc56cab36256be7b5a56bc14ea562090c755802c595566f34b54faa4b654b439e854acda40547a381d536d36bc52d9dbb35288adbf5259d3f6
  | 8, 5 => 0x769239d87656ba3b765248257610422375a3384475846a72757c98e97579939174e40e3c744b2fc67433b9e773f2d57473f1f2d173e2a59b73c806ee737eae2a7349f806730253f47289c4427265fc27724be98d723112c2722f1a6071e3484c712eded3709f29e0709007b36ffb47d66ff842d26fefbffa6fe334a96fdeeb236f18262b6ecdba586e9f6f316def1a866def14606d9071996d7021b16d0443e06ce1db266caaddd26ca5b7746c7230226c3fb0cc6c2af9786be59fe46b6945db6af684036ad2bbe86aad1ab569f4777369a020e9694327da68f2e2c1689a8b93687be4eb686b79bd67c3833567887f66670c27f966e9ba7566a00faf66849277
  | 8, 6 => 0x8a59084f8a11f00d896abc1d891d8b73890870db88f3d1a288d9bf0888d05816887fc317879cb8be878f7c00873abcfc873a7812863e8dca862c0e7885a5fba6848e7339847d64f5845f52cd84515c6283eba4b283a7510f83a2a3aa834f78638338b34d8324efd282f60cfb82bdd06b81825f1681609163814eb243813494a080f8674380bf2f29805cdfa18059a2527fd0a08c7f4e6f717f3218677eb1fcf27e66cd0b7e29b6107e1902957ddf8e827d8efbe07d7af2fe7d4fed507cd1c3137bf5a68f7be224367b34b1e67b0410d47a7d51517a4f05177a32246e79fcbc3979eac4a47922f37978cb407b78bbf1df789c2ad6775fe21d7703944876f5200b
  | 8, 7 => 0x9d4346a79d1eedb49c702a6a9c2db8489c0081ff9b35b8879b2729919b2579739af4a6149a6fb15599e605dd98a02c33988a940b986b230f980b9786971b0b0c971576b396c7ac3d96bfd52d96207c3895dafd7595a5e40294ba15be94354ce093ed392e92fa430d92e0a5cc92b76c1d9292db569247594f92251e7691d4f78c919acc22916cbbed9117501e90e558af90bff9e990bdf752904481bd9016997d8fd5b8278f9deae28f532f108f50254b8f2bc7448f15c2b78e8a72468e53f6198e2c693f8dbb17a38d8d8c8c8d7050208cf9d90f8cac0e998ca08ee28c564a1f8bf9ac1f8bd5dd3d8b313f378b0f80e88af104c38aebb8cd8abc432d8a80765f
  | 8, 8 => 0xae0840e0ade478c5adb40031ada8e087ad59fbe6ad0ecbffac905a35ac6a2aeaac4113c9ac36fad4ac0707d9ac03c689aba72f48ab8d39dcab8343f3aa8f5ebaaa0ea173a9dcb0daa9c4022ca9a9ef92a9167427a87d0737a854886da8249728a81cf1a1a7da70eca7b6a8d1a7b45779a7a52599a787170ba7451c10a7325707a6c36e48a69ea38aa6762c30a641cd3da5e1048ba570bcdca4a1cf37a477a994a44f8f04a4219285a408e3d7a381d7eaa2856c09a230c1eda1f93924a1798e48a0d911b6a09fc5889fe86e8d9fabd1cf9f9d36f59f7083209f665d639f0c4dd99ed6f20d9ea809f79e5286c59ddc40279dbed3489d99e6009d74f3089d5b548d
  | 8, 9 => 0xc35c2706c31a71ffc30c1d85c2938dd3c28895cfc25b793ec249bed2c1c961a3c1c7c6d9c1b2fdc6c1a17268c188a4c0c16ff612bffa6377bf604b5fbf455558beaa9bedbe46a967be447e4cbdbf2075bcfc50b1bccc0212bca76cc7bc9a7581bc99bf6dbc61b383bc493651bc358b80bbe65413bba1d803bb004d94baf6b536bac7e909bac266c8ba5dd02cba193071ba1050b3ba0fad65b94a71c2b917cd8fb91526ddb8e99161b8a6039ab883a0bab873dd03b7687b7fb6b87180b6ad522db5f3d32ab5c96880b4005fd8b3a73663b36f1e86b359fd8cb30751c1b270e6dfb1902a73b1835a13b0def860b02a5e0aafe6373aaf890e33af18598aae42d19a
  | 8, 10 => 0xda3bba91d9d02d79d94d664ed8bf007fd8a058a1d85ec19bd85dc771d7cb2525d7202886d6cc961cd5a17579d56e1b5dd513ef94d4faffb6d4950c5cd4029aa7d2ffd68cd220727dd170931fd0a04b2ccf2bfc21cf1e1ca8cee4c0d7ce791111cdfdc547cd75390ecd221a8ccd087d4bccf611f9ccaea0ebcbeb459bcb56f0a8cb4cccc0cb4a5d35cb29cfb9cb22ca65cb1b126ccb0bf4d2caea6e3dcaada87dca247a61ca0f6bfbc9eba3e0c9dc7472c9a9074bc954b4f9c89dcc01c88e04d1c8755623c7ca2bc0c7b2b977c74fc98cc749d4ecc6b13515c6961c3bc665ab70c5d12534c5bd75a7c5abd254c4fea445c4724e40c401c7bcc3c94e1ec397ce49
  | 8, 11 => 0xef56e089edc89cd9ed4cb68ced407379ecd2ff23ec49cb77ec02065ceb94363ceb6e52dfeb693e5be9c11186e9b0e5b2e98d012ee955a311e92179cde90c618ae905cf20e8518078e7f270b6e7b46f4be7919837e6c9add1e6b6c017e6666fb2e646e807e642a797e605e7c2e5b9d19ce5b3348ae548998ee5427ecae4f1973be4c3df4fe48b24f7e39c45fae2b31bb3e2699555e25122e0e1daa23be1b418c1e0d994a5e079795be052c65fe02ff8c6dff6d8e6dfdc66f4dfb16006df7e4a35df632782df3590d5df14aed6dd4e61d9dcdb46dbdcae7700dc63cb42dc400327dc11c6f9dbadbba2db22e5a3db194a79dadfddefdaaf06cdda67937eda3e4308
  | 8, 12 => 0xff1600c5fea82cddfe2600bafe120a71fdcbb131fdae81a5fcd07d12fc9a46a4fc566e63fc481500fc1715cdfbb7c077fba678c4fb8c9ad2fb7f6cb6fb10db2cfa8ae9a3fa15893bf9f4cbb4f98187cef9305a69f8213c27f7e6f7f4f7e43a7df7a2ccccf6ba45b7f6b1a46cf6775773f65cc7a3f65a6128f5fca222f589f083f50052a3f4eb2b32f4ea3e47f4d53b27f4a87c20f498f3c6f4985f28f4873ac1f3481209f2d2750bf2cdd8a2f29f9c74f110d2ecf0fa02bdf0f93e04f0cb414af0ca0198f0c94cbff0af7675f09d6ea6f06af465efced22eefa70086
  | 9, 0 => 0xfbb07c3ffb97cd91f98822def4ea3e47dec9a6b6dac79d07d292fa8ecd087d4bcbc2a3a1c439c78cc2f82f95be137c31b2f317faaa179779a31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e586cdc5d3f2081f13dd5d1c13d421e44343d60ba31caa44b2eaf1240227957f715d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x800940448053ac218260600000000000012a4210100000000003902c02a604000000000000000000000009521080800000000000000000000e40b00a9810000000000000000000000000000000
  | 6, 0 => 0x2c4210102984304c0c000000420200000801010000000000b7484304c0800000000080000006101000000000295584304c0c000000001000160152050b3086098180000000000000000000000620c5205000b00a902800000000232ac21826060000000000003100a9010000000001c00071084040000000000000b00a902e1119304c0c000a22a4060000000000000aa0a10187984304c0c00421824051d610c1303
  | 6, 1 => 0x84b086098180084020808000000000200048842020000000000c5499450c0c14c218260616610c1303003106290282984304c0c00000242020015448202000000000084984304c0c000000000200160152020f30860981800000000022a4ca28606000000000400108041010005805480800c418a404000000000100310629010005805481400000142020000040109001084a9010001521080800000000080016015202
  | 6, 2 => 0x90609010019512080800000000020000000001003106290280058054814004a9084040046015205000b00a90280000000000008c02a40b1526514303e23026498182984304c0c2ac218260600000000040012808900f5584304c0c000000000e0000000004000000000000058054814000000000384624c13030b308609818000000000000000000080021095202c202c6098180000000000000001c2020000000007
  | 6, 3 => 0x20000000000400000222020000000000000000000400000000005b82a88060600120c1202000900a9010001a120808000000001085610c1303000b00a90100058054808000d0904040000000004000004208304984304c0e02c21826060000000000000000000000000028404002c02a40400160152050001c2410100000008404000a90840400038482020b3086098182984304c0c00000000080000000001
  | 6, 4 => 0x25484202000000000404984304c0d3ac21826060000080101053086098180000000010004c88040600000000006e0aa201818000000001000000000000021095202000000000061012304c0c004a908404000008010100000000000000003840400c418a40a00620c520500308a090280000000013886082c60600000000040002c2410100012210808000b0904040000000004
  | 6, 5 => 0xc402a4040016015202003106290280000038404000000c20200000000040b3086098180095210808000000000200620c5205000000000380000000010000000000e0000000000000b00a9028000e21080800c402a40400210c1202001b24210100000000010000000000200000000016e0aa20181c1584304c0c004a908405c4604c9303053086098180095210808006c90840412610c1303
  | 6, 6 => 0x271181058c0c00000000000000000004201b02a9818000000001000090904040016015202000242410100000000003886c90260600000000000000009080801845048080000000000000000000000310a090171181324c0c000000001000254842020002c4210161081304c0f8860a2a606000000000000000000000000000000000000000100000000005000900a90100118054814000000000012610c1303
  | 6, 7 => 0x11850481788c099260600000000018a9328a18180000000000004a9084040a610c13030000007080800000000102cc2182606000000000000030091018005805481400000000020000000000000000000080000000020004212a4040000084106
  | 7, 0 => 0x2c0510180000018414002002c406000000e1030020a8210180000000020002ca284060000000003000000000080000000010000000000200000000090021a4090180000000004000001420a004140a20300000800810004001880c00091824060000000000000000000380000000010000000000e00460152050000008880800000000000000000000000000000300000240810018430480c00000000000003806203
  | 7, 1 => 0x1c0310180000304414000000000c0000000000000b00110180000000004000018220a000000000a0000000000800d920480c00c418a40a000490d203001b02a90180000000010000b1024060000084105000000000080000210408000000000200000121010000007082800000484040009182406001000e2030000062882800000000000000000008001000e20300000000020000000001c000000000e0000000001
  | 7, 2 => 0x2c0710180000054414000002a20a0000000000000000000200000000028002a8a8406000000000500000040810001604880c00000000000004901203000000000100000018404000001420400000000000020a60901800001204080009080406000000000200000000010008101880c00000000100000000000000000a88280000000014000000c20200000000000002c031018000000000c00000000140000000004
  | 7, 3 => 0x18430480c00c2182406000590520300000050818018831481400c022a406000000000700000628828009910080c00000902040004806203000000708100000000000008080c406000000810500102809018000e20480c00000000020000000000003108a9018000000000c004082a4060045115203003086090180000000020000b01c40600000c110200000000028000001840800000000060000100102
  | 7, 4 => 0x12a421010000000001c000002a204000000000400000000040000e20480c0000014204000000000000000000008010130480c000001420a0000915203000000000380000000000000901c406000480a20300000000020005945080c008081c406000284020300000000008000000000c000001420400610c12030001c031018001205480c004280c40600610c12030000000000000001204080000000000000000a105
  | 7, 5 => 0x8a0818001a30480c00090804060000012101000000508280000000020000018220a0000000006000240710180000000000000010820a000000000100000000028000021041800000242020000002101000000708280000304408000000001000000061010002c821018000000001c000002a204000000a105000000000200000000010000000000600029152030010a071018000000000400c21824060000016105
  | 7, 6 => 0xb08100000054414006ca28406000000e105000000000000000058414000000000200000000020002c4090180000000024002a8804060000000003000000000400000054408000d102406000000000800000420810000000001000c482c40600048c1203000000000380000028404000518240600000151050000000002000001204080000000000000000000300000070828000004841400001082040004840203
  | 7, 7 => 0x200000038404000009020a0000016105000240110180000120408000000000800000000010000c0b1018000000001000000000080000048102000000000200000000004000000000800000000000000003081000000000000000182204000000000900000000018018015480c000000000e000000000800000608828008130480c0082880406003051520300000000020000000000400000000080000000001
  | 7, 8 => 0x4208100000054414000000000c0000084105000000000180000000004000002420600000151050000009081001883148140009102406000000a1050000000004000000000140040a0240600000000030000000000800000384080000090204000000000100000000000008101880c00000000020000000003000000000480000000004000b024406006008520300000240828000000002000000000020000015102
  | 7, 9 => 0x90828000002840400000000000016514203000000000000000000000000000000800000c110500102031018000000001000000000020004901203000000000080000000028000018220a000000000900024031018000003841400c418a40a00000000050000000002000000084080007102406000000000100000010808000000000c00c418a40a00058812030022a0b10180000000000000702c40600604c9203
  | 7, 10 => 0x3086090180000000028000000000a0000000004000000a08180000000024000002a20a000000000200310629028018831480800000000100000012102000000000200000048414000710240600000841020002c011018018405880c000002a20400000000040000000002800000000080000024204004511520300024071018001221480c004ca2840600000000000002c6090180000000020000000000600000c5102
  | 7, 11 => 0x24209018018520480c000002420a000000610100034609018018041480c004080c40600154542030000001080800003144140000004202000000000200000000040000000001000c21824060000012105000000000080000400414000500c406000000000000000000020000000000c000b014406000280220300000400808001945080c0000000000000000000100102209018000000002000c21824060000000004
  | 7, 12 => 0x2c609018001201880c004218240400000000010000000002000d9210808000018a2040003881203001b28a101800000000000000000004000000000000000050808000000002000000000020000000000001020b1018005510080c00000142020045115203000b00a90100000000004000000000000000841050000062882800580548140000000004001011520300000000038000a03880c000000000e000000a103
  | 7, 13 => 0x18a0510180000000020002c02a4040005802203000000000200000000014000000000c000000000100000000000018132480c000000000200000000050020a0310180000000000000000000000000061050000000002000000000200000000002000000610300000090810001203880c00051824060000000001000000000380000210408000902c406000388420200308609018000000000000000902040003806203
  | 7, 14 => 0x38001a30480c0009102406000010010200000000018000004840400000000020000000004000006088100000000010002a80440600000000040000004081000000000040000000012000580a203000000000080000000000000010820400610c120300308409018010503880c00000000060000000001000aa2a101800000000100000022202000000000600000070808018430480c00000242020000008105
  | 7, 15 => 0x100000000020000018220a000000000000000000048000000000400ca1024060000000001001b28a1018019530480c0000004202000000e10500032031018005510080c00000000060000000007000aa20101800000000040000000002006108120300000000010000a15480c0000000006000000210100000000010019440480c006c902406002651420300000000020018430480c008c9824060061081203
  | 7, 16 => 0x54414008a22a4060026440203000244090180000000000000000000e0000000006000000708080000038404000001420400058c12030000000004000000184080000000002000000000400000050828001202880c000b108404002040620300312609018018430480c000010820400000000020000003080800000000100000024206000000000000000000050000a00880c000018a20a0006514203
  | 7, 17 => 0x508080058054808000010820a00204062030022a031018018430480c00000000020041481203000000000380000210408000000000200000d510300000240828000a10080c0000000002000000000100000608828000000001c000000000e0000048102000000000080000000014000900c40600058c5203000000b0828000003841400c218240600154c120300102071018018132480c000b0804060016514203
  | 7, 18 => 0x2c011018019520480c000000000200000000000020a091018001901880c004081c406000000e1020001c8a9018000000001c0000000010000000000500000000040000000001c000000000e0000015105000002408100000000004002a82c4060000000008001328a1018000a30480c00000000060000000008000002408280000304408000000000c0000002101000240710180000210414000002c2060060416203
  | 7, 19 => 0x420828000000001c0000000008000000e10200000000020000021041400000000060061081203000000a8828000004841400000000020000016102000000000200000018404000b014406000004810200000000020000001840800c2182406000000000400000608810000021041400c2182406000000000800000000000000000000400000000140000000007000140110180000048404000ca284060000000004
  | 7, 20 => 0x800828010d00880c00c21024060000000004000b00a9010000000000400000000020000006103000000000180000008414000001c202000000000400004849018000000000c000518240600058402030000000004000003144080000000004000000000700000050810001901880c0000000006000000000a000000708080000000000000001c2060000000007001b28a10180000000000000000000e0000000004
  | 7, 21 => 0x80000000010008c90240600000c110500000000020000000000000c218240600000000080013220101800000584080000090204004340a20300000000048018505880c000d10240600624c12030000000004800000000200000000006006041620300000090810000000001c000000000600028c1203000000000280000048414000019220400204122030002c609018000000000000000a82060015440203
  | 7, 22 => 0x1020910180000018408000922a40600000000000002c031018000201880c004ca28406000000000500000000038005510080c0000000002000580a2030000003081000001204080000000000004040a20300000420810018430480c000002a204000000000700000000000000a10080c008082a406000000000400000000008019420480c00c418a40a00058022030000000004000001204080040a2a4060036440203
  | 7, 23 => 0x80000000004000018a20a00048c1203000140a9018000000001c0000000004000580e20300000030828000203880c000000000c000000000300000000008001630480c000000420200065142030000003082800000000140000000008000000000300014031018000000001000000000000000000004000b00a90280000000020000000000000000c510200102609018018420480c000002c2040030509203
  | 7, 24 => 0xb00a90280084028808000d202406000000000000000628810000000002800000000040000000001003086090180000200404004c880406000080e2030000000000000000184140000000002000590d203000006288100000000014000000000000610c12030000000000000000000140000000000000000000400000628810018930480c000000000e00058c120300000050808001642480c000501c4060000006105
  | 7, 25 => 0x80000210408000000000000028c120300000420810000002841400000902040000000001000000000200000000014000a9824060000000000000000000300000000004000000000e00028402030002c80901800000000100005080406000000000700000090810000000001000000000140000000004001300a9010001610080c000501c4060041504203000000000180000000000000000c20a0030406203
  | 7, 26 => 0xaa0310180000018404000b0144060000048102000000000180000000014000a82c40600000c11020002c409018000000001000000000000000000007001b220101800000000100000000002000000e10500000000000000050441400000000120000084102000000000400000434414000d102406000480220300000000008000000000c000b00c4060000000006000000000080000000028004c8804060000000000
  | 7, 27 => 0x8000000000c00000000100000084105000000108080000000024000d102406000080620300032031018010d10080c00000000100000000007000000000100000038408000000000e00000c5105000000b08280000000004000000c20400160152020000000000800001204080000000000004150420300000000018000004840c000b01c406000580a20300232609018004042480c00c21824060005484202
  | 7, 28 => 0x2c201018000003840400c2182406000000a10100000000020001610080c0082a084060000000004000040710180000304408000001420a000088520300000000008001202880c0000000010004040a20300000000008001603880c00c0a12406000000610500014031018000000000c00000000100000000003003086090180000000008000012a2060005812203000240110180000000000002a81c4060000000000
  | 7, 29 => 0x18a40901800000000000000024206000000000000000000050001a20480c000000000200610c12030000000000000580548140000000002000000210100000070810018430480c000009020400100062030000060882800000000040000000002000000e102000140710180058054814000000000a000001610300000000038001630480c000000000e000000000a0002c609018000000000c00000000020000000009
  | 7, 30 => 0x10000000001c000c80c406003048520300000000038000000000400001002020000000004000b0011018000000001000050824060000016102003086090180058054814000b1024060000000000000000000380000000004000000000000048c12030000000003800000000100000000002000000610100202609018004003880c000001020a0004884202000000908080000000018000b01c4060030406203
  | 7, 31 => 0x40710180000304408000001c202000000000400308609018000205880c000b02440600000000010002c809018000a01880c0000028206000000210100000000018004003880c000b00c4060016015202003086090180000000010002a90240600000c1102000b00a90280000000000000000001000000000040000000001000c504880c00000000080000000001000000a8810000000001c00000000100000012105
  | 7, 32 => 0x182031018000005841400000000000000000004000000000000000038408000501c4060000000000000242a90180000028404000002c204000580e2030002c4290180000000014000502c406000000000300000000000000001841400000000020000000003000000000080000000014000000000200610c1203000000b082800000000240000000010000000a1020030264901800d910080c00000000040000084105
  | 7, 33 => 0x90808018430480c000000000000610c1203000000b08280000000010000000000600048402030000c8490180000054408002ca28406000000e10100000000008000000000000090044060006514203000000000380000038404000002420200610c1203000000000380000000004000c80c406000000000100000000010011930480c000002a204000000000700000000000000032440800000000020000016102
  | 7, 34 => 0x40001601880c00090804060000000000002020310180000314414000021a20a000000000300034409018004001880c00000000020000000004000000000100000054408006082c40600039092030002c209018011920480c000002c20a000000000a0021a0310180000058408000000001200000000010000000000800000000100000000000000008410200000030818000000000000000902040000000004
  | 7, 35 => 0x180000000028000000001200000000070002c4090180000018404000002c204000580e20300000000008010103880c0009182406000001610300000000018000000000c002001c40600100852030000000002800d910080c00000000020000141102000004208280000000014000000c20a000000000400000000018005515080c000000000e000000000400000000000000004440400000000140002802203
  | 7, 36 => 0x14000000000e000000000800000070808019005880c000b024406000000810200000240810000000001c00c882c4060000000000003020b101800003144140000000002000000000800000090808018d05880c000000001400000841020001c031018000a01880c000900440600000c510200000200848001501880c000c80c4060000000001000b00110180000048408000002c20a0000000008
  | 7, 37 => 0x20020a00000000030020a0110180000200404000000000000000061030031062902800000000040005182406000280e20300000000018000000001c000000000c00000121020002c409018018430480c000a81c406000000000100000000018001202880c000000000e0000000003
  | 8, 0 => 0x8000000000400000000000000000003000000b08180000000014000001c206000000a10300000088808000000000800000000000000000003000000000080000000004000000c20600000000010000040881800000000200000182206000000000500000000020000040440c000000000e000000e10300000608818000015040c0000208206000000000700000090828000001840c00001082040000081103
  | 8, 1 => 0x4a881800003044080000000000000000000100000050818000010040c000000000a000000000100000200818000040440c0000000002000000000300000070818000000002800000000000000006103000000000400000000010000000c2060000109103000000b08180000000004000001c2020000000002000008a8818000004840c0000000004000000000200000070818000005840c000002420a0000000007
  | 8, 2 => 0x40881800000000000000082206000000000500000000008000005840c0000004206000000000000000000000000030440c0000000008000000000200000000048000005440c000001c20600000000090000005081800000000100000000002000000e10200000000010000000000400000000020000000007000000108180000000008000021a2060000115103000000b0810000030440c000000c2060000006102
  | 8, 3 => 0x9081800000000140000000004000001610300000000010000005840c0000014206000010110300000090818000000000c000000000a00000c110300000000008000001840c000018220600000000010000003081800000000080000000002000000000000000010818000020440c0000080206000011510300000030808000021440c00000802060000012103000000508180000000014000000000e00000c1103
  | 8, 4 => 0xb081800000584080000182206000000e10200000608828000000000c000000000a0000000002000004088180000324408000020a206000000610200000050818000000000000001822040000000001000000b081800000000040000000004000001610200000608818000032440c000000000000000d510300000010818000004840c000002a206000000000200000070818000000000800000000060000000002
  | 8, 5 => 0x8000002840c0000000002000010510300000000028000040440c000000000a000001610300000608818000000001800001022060000000004000000308180000000000000000000600000000040000009081000000000100000024206000000000300000420828000000000c00000000080000012101000004a8818000030440c00000000060000000003000000b0818000004840c000000000e0000000004
  | 8, 6 => 0x30000000000c000000c20400000c110200000030818000005840c0000000002000010110300000000028000010040c000022a2060000000008000000000100000000004000010220600000841020000000001000000000080000000000000000000100000000050000003840c000000c20400000000090000000002800000000080000000004000000000300000000000000030440c00000000060000000000
  | 8, 7 => 0x828818000000000800000000000000040103000004208100000018404000001c206000000a10300000428818000030440c0000000006000000610100000000010000025440c000008220600000551030000003081800000000200000000002000008110300000200818000001840c0000000002000000e10200000090818000005840800001aa2060000000008000000000080000008404000000000a0000055103
  | 8, 8 => 0x608818000001840c000000000e0000000004000000000280000000008000000000a00000000010000020081800003144140000080206000001210300000408818000003840c0000000004000011410300000010818000000001400000000040000000001000000000400000434414000021a206000000000200000030828000030440c000000000a000000a10300000000028000000001400000142040000000005
  | 8, 9 => 0x180000314414000000000a0000002103000000000280000048404000002c206000000000400000000008000000000c00000000080000002103000000908080000018414000000000a0000000007000000a88100000000014000001c206000000000700000000000000004840c0000000004000010d103000000b0810000000000000000000060000084102000008088180000000010000000000a0000000001
  | 8, 10 => 0x2a8818000004840c000002c20a000001210300000000008000000000c0000000010000009510300000000028000001840c000002a204000000000200000070818000005440c0000000004000000a10200000000010000035440c0000000008000000000a000000708280000000020000010220600001051030000000001800000000000000192206000000000200000050818000020440c000000000c0000006103
  | 8, 11 => 0x800000000180000182206000000e102000004a8818000030440c00000000000000002101000000000100000000014000000c2060000109103000006088180000000010000001420400000000020000042081000003144140000000004000000e103000004288180000018408000000000600000c1102000000000100000000004000000000a000000000700000090818000031440800000000000000000003
  | 8, 12 => 0x10000003840c000000000e000008110300000090818000000001c000002c2060000000001000000308280000000014000000000a0000000003000000000080000000004000000000a0000016103000000000380000058414000001420200000061030000000000800000544080000228206000000000500000848818000000001400001022060000000007000000908080000000014000020a2060000012102
  | 8, 13 => 0x28000020440c000020a20600000c510300000000010000003840c000010a20600000c5102000000b0828000000000c000022a206000000a102000000000400000000010000000000a000005510300000820818000000000c00000000020000000003000004088180000000014000010820a00000000010000003081800000000100000000004000000000100000030828000035440c00001822040000000005
  | 8, 14 => 0x408818000002840c00000242060000084105000008a0818000000840c000002c206000000000800000090810000004840c000002a20600000000020000062882800000000040000000002000000000200000000008000000001400000042060000000007000000308280000000014000000000e0000000003000000000100000058408000000000a000000000200000090818000032440c000018a2060000000002
  | 8, 15 => 0x20000002840c00000000040000000001000008208180000000010000002c20a0000000005000000000400000000014000001c202000001210300000000000000020440c000002c20a0000109103000000000000000000020000000000a0000015102000000000080000000004000018a20a000004010300000000008000020440c00000000020000006101000000000280000314414000000000a0000040103
  | 8, 16 => 0x2a0818000005841400000aa2060000054103000000a88180000000008000018a2040000000001000000000380000008404000000c206000008110300000000010000035440c000000420200000c910300000420810000020440c0000082206000000000100000000008000004840c0000000000000000000100000000000000000000400001822060000000000000006288280000058414000000000e000000a102
  | 8, 17 => 0x10000031440c000001420a0000109103000000000080000210414000000c2060000081103000000a881000000000040000004206000000a103000000908100000000014000000000a0000000002000000000080000028404000001c2060000085103000000000100000048404000002c20600000021030000020081800000000100000208206000000a101000000908180000000000000000000e0000016103
  | 8, 18 => 0x2800003144080000004206000005510300000000008000020440c0000000000000010d10300000000028000030440c0000000004000000000300000000038000000001c000000000a0000000008000000308180000304414000002c206000000000700000070828000000001400000000020000000007000008a0818000000001c0000000002000008410500000050818000031440800000000060000000001
  | 8, 19 => 0x608818000010440c000018220a000000000200000000008000000000800001922060000016103000000908100000000014000001c20600000000010000040881800000000000000000002000000000600000000018000001840c0000208206000000000800000000038000030440c000000000e0000000001000000a88280000000014000000000e00000401030000003081800002104140000000004000000a105
  | 8, 20 => 0x108180000000028000000000800000c110300000000028000045040c0000014204000001610300000000010000000001000000a820600000151050000000003800000000200000000002000000e1010000009081800000000000000000002000000000600000000010000005440c0000000006000000e101000000000000000000000000002c206000000000100000628818000003840c00000000000000012105
  | 8, 21 => 0x50828000005440800001022060000000002000000000280000000004000000000a000000000500000050828000010040c0000000002000000e10100000000020000000000c000000000000000161030000000001000000484140000000004000000000000000050818000040440c000000000e000010910300000000038000005840c0000000006000000210300000000018000000000000000000080000000002
  | 8, 22 => 0x6088280000028414000000000a00000121030000007082800003044140000004206000000000500000000020000015040c0000024206000000000500000070828000000001400000000100000000002000000908280000304414000020820600000000010000007082800000284140000000004000010d10300000608818000020440c000000000a000000000200000408818000010040c000000000e0000006103
  | 8, 23 => 0x9081000003044140000014202000000000100000608818000004840c000001c2060000015105000000708280000000004000000c206000000000200000000028000021440c000002a20a000000a1030000020081800003144080000000000000011510300000010808000000001c000000000e000000000400000030818000010440c000002a20a000000a103000000508280000000010000018a2060000016103
  | 8, 24 => 0x200000000014000000000a000000a103000000000080000000004000000000a00000000040000000002000000184140000000012000000e10300000000018000002840c000002a20a00000000000000000002800000000040000004206000010d10300000608818000000000c000018a206000001610300000000010000000000400000042060000015105000000b0818000000001400000000000000000001
  | 8, 25 => 0x2420a0000000001000000000100000000004000001c204000004110300000000028000000001000000000000000000007000000000100000000010000002420a0000016103000008088180000000004000000000a000004010300000608810000000001400000000040000012103
  | 9, 0 => 0x1800000000040000000004000000000200000000018000000000c000000000200000000030000000001800000000080000000006000000000300000000010000000000c0000000006000000000300000000018000000000c0000000006000000000300000000018000000000400000000060000000005000000000280000000014000000000a000000000200000000018000000000c000000000a0000000005
  | 9, 1 => 0x1
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 4 => checkCutEntry dom_104 roots_104 4 s ws hint
  | 5 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 6 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 7 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 8 => checkCutEntry dom_86 roots_86 5 s ws hint
  | 9 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 10 => checkCutEntry dom_118 roots_118 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_104 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_86 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
private theorem z6 : ∀ i, 0 ≤ i → i < 144 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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
private theorem z7_528 : ∀ i, 528 ≤ i → i < 530 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 528 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 530 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))))))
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
private theorem z8_368 : ∀ i, 368 ≤ i → i < 372 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 368 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 372 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split z8_336 (range_split z8_352 z8_368)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 33 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 33 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938462301225508117702246400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101498__k11_aux

theorem PEqualNP.Outside.V_meta_101498__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462301225508117702246400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462301225508117702246400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101498__k11_aux.upper, PEqualNP.Outside.V_meta_101498__k11_aux.lower⟩
