import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110681__k11_aux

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

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xff00ff00aa000000ff00000000000000ff00ff00aa000000ff00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfff0ff00f0f00000ff00000000000000fff0ff00f0f00000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xff88ff88aa000000ff00000000000000ff88ff88aa000000ff00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfff0ff00faf00000ff00000000000000fff0ff00faf00000ff00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfff0ffc0f0f00000ff00000000000000fff0ffc0f0f00000ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfff8ffc8faf00000ff00000000000000fff8ffc8faf00000ff00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_121
def pairsG : List (Nat × Nat) := [(24, 56), (25, 57), (25, 89), (40, 56), (40, 104), (41, 57), (41, 105), (48, 56), (49, 57), (72, 104), (73, 89), (73, 105), (81, 89), (88, 89), (88, 120), (96, 104), (97, 105), (112, 120), (113, 121)]
def r1sG : List Nat := [24, 25, 25, 40, 40, 41, 41, 48, 49, 72, 73, 73, 81, 88, 88, 96, 97, 112, 113]
def r2sG : List Nat := [56, 57, 89, 56, 104, 57, 105, 56, 57, 104, 89, 105, 89, 89, 120, 104, 105, 120, 121]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [45188581517368, 80440867764328]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030303000000000303030300000000c0c00000c0c00000c0c00000c0c0003000300030003000300030003000300808080808080808080808080808080b030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x781f8ce30e1b9fe8eb37fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7cbfbceb5fffffe9eb37fe54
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 6 := by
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

theorem low_121 : Lower dom_121 roots_121 goal_121 6 := S_121.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(20, 84), (24, 56), (28, 60), (28, 92), (40, 56), (40, 104), (44, 60), (44, 108), (48, 56), (52, 60), (52, 116), (68, 84), (72, 104), (76, 92), (76, 108), (80, 84), (88, 92), (88, 120), (96, 104), (100, 108), (100, 116), (112, 116), (112, 120)]
def r1sG : List Nat := [20, 24, 28, 28, 40, 40, 44, 44, 48, 52, 52, 68, 72, 76, 76, 80, 88, 88, 96, 100, 100, 112, 112]
def r2sG : List Nat := [84, 56, 60, 92, 56, 104, 60, 108, 56, 60, 116, 84, 104, 92, 108, 84, 92, 120, 104, 108, 116, 116, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [48500052612152, 83752337553512, 57365267764280]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x21e0e213
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22222222000000002222222200000001100110011001100110011001100110088880000888800008888000088880004400440000000000440044000000000202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x3e03f80370fec70e1e0003c0c3766fff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f2bfb4f73fee75ebf394fd9cf766fffca9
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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

namespace S_123
def pairsG : List (Nat × Nat) := [(24, 56), (25, 57), (25, 89), (26, 58), (27, 59), (27, 91), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (49, 57), (50, 58), (51, 59), (51, 115), (67, 99), (72, 104), (73, 89), (73, 105), (74, 106), (75, 91), (75, 107), (81, 89), (83, 91), (83, 115), (88, 89), (88, 120), (90, 91), (90, 122), (96, 104), (97, 99), (97, 105), (98, 99), (98, 106), (112, 120), (113, 115), (113, 121), (114, 115), (114, 122)]
def r1sG : List Nat := [24, 25, 25, 26, 27, 27, 35, 40, 40, 41, 41, 42, 42, 43, 43, 48, 49, 50, 51, 51, 67, 72, 73, 73, 74, 75, 75, 81, 83, 83, 88, 88, 90, 90, 96, 97, 97, 98, 98, 112, 113, 113, 114, 114]
def r2sG : List Nat := [56, 57, 89, 58, 59, 91, 99, 56, 104, 57, 105, 58, 106, 59, 107, 56, 57, 58, 59, 115, 99, 104, 89, 105, 106, 91, 107, 89, 91, 115, 89, 120, 91, 122, 104, 99, 105, 99, 106, 120, 115, 121, 115, 122]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [47396228261944, 99314447890521, 99141188925544, 124568335505768, 82580064450649, 125667963922531, 45188615201592, 56192456153400, 47396865796152, 44359687035192, 91582315903065, 82581238855769, 124633280100441, 45197205006392]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 7
  | 5 => 72
  | 6 => 157
  | 7 => 43
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf3e610f9ed434fa7dba12031aced79b0a992192377abb16164e83794
  | 5, 0 => 0xd84e8001d6e28bcad6633dabd40a9fd5d3987ca4d228e882d14eb12ad0d4c053c94ce2a9c4455356baa59854b163c4a6b07d599ba0427e429743ea0093f74c6b907b2b5889f7e61086a7befa8557eaba849d7302829bfc0f76aec9bd75722a577388e4276eff67486ec591036e6f5d726c8561d367c5c22c668df7a465e0652f648c744864733e7161caa4805e1d6ce35acad5a95697198e548cf9c25402bccb53c7f531529c09f24fd551db4a53dd0748d5830445d05e7836d7fa1235eabde731c217173097264a2b19ffea2a75ef2f27b7d7332553118f206ef7121f80de301d5a41a319f7d74819130d1118425e3312f808710ed9f05607d30b8500f97a09
  | 5, 1 => 0xfa22cde9e874b640e5f69f1be5083a0fe2b47150e24f52dede086b38db0a6eac
  | 6, 0 => 0x65d06c7e6568570f625ec7066191650a5ebc9a965724fb50569c0c2d5548aee354c47c1953da3c6552ff57d2526a0d0b4eb1d2f34d73d5954b8d001c4b4ae38048cd1afe488ef4d547e74e8c4762a5f94592d0da454dc4c3435caf9d41e4e9c04172085a40e77fb540a0c0f23d5f90e03cf7e42b3cb1e3223992de3f37fd27b937abcd053415f89133d004ec3361c57d3341d9a732c2e53030a5d6d22c9017ea2a91b45b2712f18a2630013825f99cd32302ca7c201409b61ff75add1e4628e61c0767f31a613ac919130d1116f8541615e7169a140d0c2b10c68f3a0ec029060c076f2d0a21ceb306f8bd6406d6224f06381e0505aa185c012ff42d00036e50
  | 6, 1 => 0xccdeb539cccdb1f3cb1180a7ca5e17e6c948e0c5c2e0e9d6c19369e0c024fb2bc015c6afbf4b1562be4972d8bce3cb19bc8f26b7bc803c24b82792ccb71ac66cb37edee2b2f3e1c2b12d60a5afd93876ae29c769ab6dd8beaa61fd62a98cc057a8515acca82ca8aca48d9448a2cb3473a28cf1809edcd3239e5110449e4a1c879add009099d45a4f985e6b729662dc6190df352d8e901a0d8e2dc6118e2346828c6510fe89a92253849e699d845896377dacd9be7d60940c7d3b66707c11cded7a82c5b976486223757260297373bd037063da316fdde88f6fb28fb96f7fa37b6ec591036c366ea66b7494c66b31d87f6aafed8668b8a61b67c5c22c66d9ad03
  | 6, 2 => 0xff2fb71dfeb4efa2fd50be05fc45a9d0fb3c217ef4f69a62f3ef82caf234ca9aefe1089eee0e3d00e9f1b767e9b79b2ee735c8bce6f3cdb2e6d783a8e3f498aae03f77f5dfec8ff4df0605d7dead62f0dd4895a6dc873243d717d1f4d645b68cd4cce91cd344cef7d1a44cfad13714a8cd1a0691
  | 7, 0 => 0xff2fb71ddf0605d7daef8eb2da6193ead717d1f4ce6c705ecd1a0691ca5e17e6c8bc1351c8901368c71ce7d4b313b80cacf257f6a097e20390717f2f8048d7967dacd9be7d4e94aa60d528e860128e28569c0c2d530637b94e9cd5044b992bdd41e4e9c0418bafcc3f074be33a0d165439f6e67134901c96344d270631d42deb2a4cf9df2748436a249a578423b408a9202033551a1e1dce17019fdc11d9147d0d8d18330d6fd83d05e26ce3
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf080f080f080f080000000000000000f0f00000f0f00000f0f00000f0f0000f000f00000000000f000f0000000000a080a080a000a000a080a080a000a00f080f08000000000f080f0800000000f0000000f0000000f0000000f000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xa000a000a000a000a000a000a000a00f0c0f0c000000000f000f0000000000f000f000f000f000000000000000000f000f000f0000000f0000000f000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0000000000000000f0c0f0c0f000f000000000000000000f0f0f0f000000000f0f0f0f00000000
  | 0, 2 => 0xa080a080a080a080a080a080a080a08f0c0f0c000000000f0c0f0c00000000f0c00000f0c00000f0c00000f0c000000000000f0f0f0f000000000f0f0f0ff0c0f0c0f0c0f0c0000000000000000f0f0f0f000000000000000000000000f000f000f000f000f000f000f000f005070507050705070507050705070507
  | 0, 3 => 0xf0f00000f0f00000f0f0000000000008080808080808080000000000000000f0a0f0a0a0a0a0a0000000000000000f0f0f0f000000000f0f000000000000f0f00000f0f00000000000000000000a0808080a0808080a0808080a080808f0f00000a0a00000f0f00000a0a00008080808080808080808080808080808
  | 0, 4 => 0xf0f0000000000000f0f000000000000f0f0f0f0f0f0000000000000000000080808080a0a0a0a080808080a0a0a0a00f000f000f000f000f000f000f000fa080a080a080a080808080808080808f000f000a000a000f000f000a000a00a0a0a0a000000000a0a0a0a000000005050505050505050505050505050505
  | 0, 5 => 0x300030f0f0f0f000300030f0f0f0ff0a0f0a000000000f0a0f0a00000000f000f000f000f000f0000000f000000a080a080a080a080000000000000000f080f080f080f080f080f080f080f08f0c0f0c0f000f000f0c0f0c0f000f00f0f0f0f0f000f000000000000000000f0c0f0c0f0c0f0c0f000f000f000f00
  | 0, 6 => 0xf0f0f0f0f0f0f0fa0a0a0a0a000a000a0a0a0a0a000a00f0f0f0f0f0f00000f0f00000f0f0000c0c0c0c0c0c0c0c0000000000000000a080a080a080a080a000a000a000a00f0f0f0f0a0a0a0a00000000000000000030003000300030f0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0f
  | 0, 7 => 0xa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0fa0a0a0a0a0a00000a0a0a0a0a0a0000a0a0a0a0a0a0a0a0a0a00000a0a000030303030303030303030303030303035050505050505050000000000000000c0c0c0c000000000c0c0c0c00000000f000f000f000f000f000f0000000000f0f0f0f000000000f000f0000000000
  | 0, 8 => 0xc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f5050505050505050f0f0f0f0f0f0f0ff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0f0f0f0a0a0a0a0f0f0f0f0a0a0a0af0f0f0f0f0f00000f0f0f0f0f0f0000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0dc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f
  | 0, 9 => 0x3030303000000000303030300000000f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0cf0f000f0f0f000f0f0f000f0f0f000ff0c0f0c0c0c0c0c0f0c0f0c0c0c0c0cf0a00000f0a00000f0a00000f0a0000f0f00000f0f00000f0000000f00000000f0f0f000f0f0f000f0f0f000f0f0ff0f00000f0000000f0f00000f000000
  | 0, 10 => 0xe0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0030003000300030003000300030003f0a0f0a0f0a0f0a0000000000000000f0f0f0f0f0f0f0f0f000f000f000f00f0f0f0f0f000f000f0f0f0f0f000f00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0aa0a00000a0a00000a0a00000a0a00000000f0000000f0000000f0000000f00
  | 0, 11 => 0xa0a08080a0a08080a0a08080a0a0808a0a0a0a0a0a0a0a0a0a0a0a00000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0af0a0f0a0a0a0a0a0f0a0f0a0a0a0a0af0f0f0f0f0f0f0f0f0f0f0f00000000a0a0a0a0a0a0a0a08080808080808083030303030303030000000000000000f0f0f000f0f0f000f0f0f000f0f0f00
  | 0, 12 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c2020202020202020202020202020202f000f000f0000000f000f000f000000a0a0a0a0a0a0a0a0a000a000a000a00f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0f0f00000f0f000000c000c000c000c000c000c000c000c
  | 0, 13 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0ce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0c78040c3808d4103058a40c140894100808740c14200406080804
  | 5, 0, 0 => 0x18e1116294305160490d6007c88b02494406224851e600203111675401c222c09b50020311340140083244c0050020311080140082a44b8050020311024d40080c4408750058a91020140062204a135104410b242980080c448005
  | 5, 0, 1 => 0x18897280140065414080500203112e4d4405042c00a60018b11024d40060a2c0a9500203114a0140080ca008d5009c88b029940080c4408950020317480140062294a0050018b01480140080c451805001910b420140080c450135
  | 5, 0, 2 => 0x1018898242980082208d00500c440622054008220581350018b11400140082208093500203223001400622057805002031100b140065c2c780500203112e0140080cb458a5001888e020140062c440805002031126b140080cac7805
  | 5, 0, 3 => 0x208822e01400856080805001828b6c014016220580050018191020140086a4458a50058882020143110a2c90a6002010b1a2940082a440935002060b0201400804046b450018b112e0140080c4598050020311262940080c44c325
  | 5, 0, 4 => 0x20301484d400504e808050018b1100294037101889750019c8b02494006702c08d500dc31622054008225d8005
  | 6, 0, 0 => 0x20342228003000c45d0128018000101888126a00406230408060018881785003000c4600128018006384458100c00406222c0a660020a911604030010195110201803f101888b00c00406222df006002031116f403001019d01480180080c05e2400c00406222c03b6
  | 6, 0, 1 => 0x18581485003001018098480180080c460a000c0041102c003460022411160403008edc40622058008220808068c20305160400d70118406222c0300107c88b020180080d1458f00c02206222d080600203162204030010188811ad180434e4458100c0040623000806
  | 6, 0, 2 => 0x1888130500300104410b002980080d0889700c20305042c0807002032b22040300101888068298037104458160c00406160520060020311748003000d08b1102018037104410b02c01b880c440b46002031140f0030010188812e018008222c0c900c00406222c68a6
  | 6, 0, 3 => 0x110406226003001134581480180080d3088100c00311702c0806002030b409003000c442ba02018006222c09400c01b880c4458a6002259116040300101888b024d8008232858100c00406442c0806001971116040300101968b020180080c4479800c0041116c000a6
  | 6, 0, 4 => 0x22911174403001018881004d8037101a11102c003111680a006002088b034003001018898400180080c4458164c20311026001270000406225c02880c445812429c00884440b000c00406220051e60020311033c03001108882020180000c5888100a0044e22080806
  | 6, 0, 5 => 0xdc40622e80b0010188d7020180080c440d600c01b880c440bc600208ba02c00300101888b035580080d505811ac0041104e80806002088178c003001044101780180530c1458100c0044d222c0806002031116800300101a1110029803f6e2031116c00406222db006
  | 6, 0, 6 => 0x20311176803001018881016580086a4458100c1888516040127002058148c00300100858148018008845488100c00406222cb806002010b02006b0010180a400d180080c4689800c0040622e800a60018b1116040300116010b020180080c45e0014c00406222c90a6
  | 6, 0, 7 => 0xdc3111604a3080c4428b0029c0080c445de00c00411042c080600dc4062204c300222c0b0280180080c445dd14c008821604a006002030b480053001044098600180080d7088b00c00311025003460020882026003008e2031102018037101858148c02d86222c0926
  | 6, 0, 8 => 0x20311c404030822085810049c0080c4500068c0040684052006002028216040300101888b002980080ce458100c00461222c09b60020301498003006e2031116058406222c0921ae00311165000a6002032822040300101888bbe0180080c44c0014c0041116058006
  | 6, 0, 9 => 0x40684440806002031103940300101a711020180080c4458152c00419222c0806001a111025003006e20311168180080d0888126c00406c82c08060020311178c030010445a060018008c21888b14c00411042d0006
  | 7, 0, 0 => 0x101888b0200db880d0888b0201c406222c0b000edc406222c08071018882160403d3101888b0201c406222c08f00e0040622e80806cc2031116040380101888178018406222c0a400e20311160400d7101888b02500388b01888b0201c406a84458100e20345222c0807
  | 7, 0, 1 => 0xb620311160403880c445810029c406222ee8100e22906222c0807101888b03440380101888b40018406222c08024e00406222c080610188e8160403800c44581280180080c4409800c203110a2c0807101888b0280038010185814801a2080c4458100e20311ce2c0807
  | 7, 0, 2 => 0x101a111020180080c4458014d0c406222c080711a4311160403806e2031116058406222c0a100e0041116058006002088216040308c21888b0201c4064e4458100e0040622040346
  | 8, 0, 0 => 0x406222c0806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f7f00000f83f80f803f00000007f8000006cc6676000000c7fc0003c000003f3183edd6676ffffff00000
  | 0, 1 => 0x6c06636c6000007f80003c7e00000003c000003fc63371e78783183ed00000c63c7e00000ffc000fffc0
  | 0, 2 => 0x36dc6676c60000e7fc0c03f00e003f003fff0003fc63f7f00000ffc00000000003c7e07fbffffc9239989
  | 0, 3 => 0xf83f80f8000000361000003183ed00000ffc000f8000f83f8000000000361c6076f80380f8036000361c6070
  | 0, 4 => 0xf80000f8000ffff80000000003edc6076ffc381f804000036dc607000006c07fb6318000d6640ce7c1229989
  | 0, 5 => 0x39ffff1803f318000d7fc0003c7e0003f00036d00000003f7fc7fffc63c7ee7ffffffc7e00000c63f7f07fbf
  | 0, 6 => 0xfffff31806cd6676ffff80f803fc633710000000036d06636ffc3ed0000039c080fffff07c07f07fc0
  | 0, 7 => 0x3183edfffff318380d66763183edd003639cc8e18787ce7c1200000c60000e7840003c7e07f80ffc00007f80
  | 0, 8 => 0xc63371fffffce7c12fffff31bfffd7fffffc3edffff6ffff80fffffc63f7fe7fffce7f73ef9f9c63fffe787f
  | 0, 9 => 0x39c00018780c63f71e787fffff81f807fc63371e7ff8303f80d003ff83f800003fffc3fffffc0f83c00f803f
  | 0, 10 => 0xc6337de7e7e39c0801800031bfff00000ffffff07fbffffc7effffff9bfedfe67f300380d003600007e07f80
  | 0, 11 => 0x3003e1d60763183edd6640ffffffd66763183edd7ff6fffffffffc03183edc607039cc8e00000f83ffefffbf
  | 0, 12 => 0xffffffe7878fff371ffff831808c10606003c0007fbf3183ed06636c63f7fe7878fffffff803fc60301e0040
  | 0, 13 => 0xfe3ff1ff87ff7b3fdf7e7e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffff85564f83fa4faabfad685a7ff9b7397edd6676ffea5bfffdba83da47aabf7397edd6676ffffff85564
  | 0, 1 => 0x2115ec56636ffea5bfffdbad7dfe05524ad7dfe7ffbfd6b371e78787397ed84464ffffff85564ffea5bfffdb
  | 0, 2 => 0x7397edd6676ffea5bfffdbf83fa4faabf0015a400024ffffff85564ffea5b85540ad7dfe7ffbf8c681229989
  | 0, 3 => 0xf83fa4faabf52936184060ffffff85564ffea5bfffdbf83fa4800247297e5d6276f83fa4faabf529361c6070
  | 0, 4 => 0xf82a00faa9bffffff855645297e5c6074528201800407397edc6474ad7dfe7ffbf738249d66528c681229989
  | 0, 5 => 0x15a400024ffea5bfffdbad7dfe7ffbf7397ed84464ffffffffffffffffffffffffffff85564fffffffffff
  | 0, 6 => 0x7aa9b7397edd6676fffffffffffd6b371850607397edd6676ffffff855640000007aa9b07c05b05540
  | 0, 7 => 0x7397edfeeff7397edd66767397edd6676294c8e187878c681201100d6a251e7858ad7dfe7ffbfffea5bfffdb
  | 0, 8 => 0xd6b371ffafb8c68127bb9bffffffffffffffffffffffffffffffffffffffffffffdefb73ef9f9d6b7f5e787c
  | 0, 9 => 0x29480a18783febff5ffafffabfa5faafffffb7bffffbf83fa4faabff83fa4faabf57c25b85540f83fa4faabf
  | 0, 10 => 0xf7b7fdf7e7e00000000000ffffff85564fffffffffffffffffffffffbbfedfeeff7017a4d223605405a05500
  | 0, 11 => 0x7297e5d62767397edd6676ffffffd7776ffffffffffffffffffffff7397edc6474294c8e00504fd7ffefffbf
  | 0, 12 => 0xffffffe7d7cfffb7bffffb21048c10606ad7dfe7ffbf7397edd6676ffffffe7d7cfffffffffff52820180040
  | 0, 13 => 0xfebff5ffafff7b7fdf7e7e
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
  | 6, 0 => 0xfb77716bed00fb90e2a9b6aec71ce7d4bd59e7d6bad819c4b35ba5d9b1f9aa30a5acac34a22e638ca18ae3999e5d4a4792fbb26a8b6051ec84574ada7de1286562b20a1860d528e85a3039fb530637b94819b5bd439962c1425eb7692c3c2ef5291c484a249a578420203355
  | 7, 0 => 0xe388f41b9c90aff18dcd670d5f6186d85ae762a901e41728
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
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_125
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (24, 56), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 56), (49, 57), (52, 60), (52, 116), (53, 61), (53, 117), (68, 84), (69, 85), (72, 104), (73, 89), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 84), (81, 85), (81, 89), (88, 89), (88, 92), (88, 120), (96, 104), (97, 105), (100, 108), (100, 116), (101, 109), (101, 117), (112, 116), (112, 120), (113, 117), (113, 121)]
def r1sG : List Nat := [20, 21, 24, 25, 25, 28, 28, 29, 29, 40, 40, 41, 41, 44, 44, 45, 45, 48, 49, 52, 52, 53, 53, 68, 69, 72, 73, 73, 76, 76, 77, 77, 80, 81, 81, 88, 88, 88, 96, 97, 100, 100, 101, 101, 112, 112, 113, 113]
def r2sG : List Nat := [84, 85, 56, 57, 89, 60, 92, 61, 93, 56, 104, 57, 105, 60, 108, 61, 109, 56, 57, 60, 116, 61, 117, 84, 85, 104, 89, 105, 92, 108, 93, 109, 84, 85, 89, 89, 92, 120, 104, 105, 108, 116, 109, 117, 116, 120, 117, 121]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [49603875006520, 124370262702169, 84856160925800, 48500069455160, 45188649866296, 96951595455544, 84787711195220]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x6f92113d
  | 6, 0 => 0xce189fc0ab927ca78b6345507330ab09730c10854962669d
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00cc022222222222222222222222222222222cccc0000cccc000000000000000000033333333000000003333333300000000cccc0000cccc0000cccc0000cccc00033003300220022003300330022002200c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333333333330000000000000000
  | 0, 1 => 0x3333333300000000333333330000000000000000cccccccccccccccc0330033003300330033003300330033cccccccc88888888cccccccc8888888b3003300000000003300330000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x3716c060b43716604316a06094371060378160643716057
  | 7, 0, 0 => 0x4371606
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 32
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38fe01fffccc86cd65999af03f00000000ffc0007ffe00f03f007e01ff0000cc01ff980f00f1f9e1e3ffffff800000
  | 0, 1 => 0x3fff8001ff0000007fffffffc701fe0003ffc6cd7fff9a00000001fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa5fcfe2ffffccc8ecd65999afa3f55d00153ffe0aa7ffeacfa3f55feabffa5ecee2fffbc5f13f1f9e1e3ffffffd15553
  | 0, 1 => 0x1f558001530000002eaaac5a0301d00003ffeeef7fffbea5e0aa2ffeac
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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
  | 5 => 1
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x20e08efe
  | 6, 0 => 0xc3e03a50b31c75fe73bf584e5c54911351458ca53d78b30f328aca9e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x100000c4100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1669
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
def pairsG : List (Nat × Nat) := [(20, 84), (22, 86), (24, 56), (26, 58), (28, 60), (28, 92), (30, 62), (30, 94), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (50, 58), (52, 60), (52, 116), (54, 62), (54, 118), (68, 84), (70, 86), (70, 102), (72, 104), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 84), (82, 86), (88, 92), (88, 120), (90, 94), (90, 122), (96, 104), (98, 102), (98, 106), (100, 102), (100, 108), (100, 116), (112, 116), (112, 120), (114, 118), (114, 122)]
def r1sG : List Nat := [20, 22, 24, 26, 28, 28, 30, 30, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 50, 52, 52, 54, 54, 68, 70, 70, 72, 74, 76, 76, 78, 78, 80, 82, 88, 88, 90, 90, 96, 98, 98, 100, 100, 100, 112, 112, 114, 114]
def r2sG : List Nat := [84, 86, 56, 58, 60, 92, 62, 94, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 58, 60, 116, 62, 118, 84, 86, 102, 104, 106, 92, 108, 94, 110, 84, 86, 92, 120, 94, 122, 104, 102, 106, 102, 108, 116, 116, 120, 118, 122]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [50707698575416, 125542806730856, 59572880954424, 85994344036454, 48500086036024, 46567350752312, 85891534567508]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 2
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe275b629a4fced8f
  | 6, 0 => 0xfb022fceef1d8f74c9dcc0d18afe4f4e77c76deb777b35664900c2cb47cb630801993be9
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa8888aaaa8888aaaa8888aaaa888955115510000000015511551000000002828282828282828282828282828282855555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828202028282020282820202828202055555555555555550000000000000000
  | 0, 1 => 0xaaaa0000aaaa0000aaaa0000aaaa14141414141414141414141414141416aa22aa22aa22aa22aa22aa22aa22aa200000000555555550000000055555555aa00aa0000000000aa00aa000000000000000000000000015555555555555556222222222222222222222222222222250505050505050500000000000000000
  | 0, 2 => 0x550055005500550055005500550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x661140a4188205
  | 6, 0, 0 => 0x832a6006208a9781883125c0620da22818622a580620d65481944188a9620c49021887188a06
  | 7, 0, 0 => 0x83115206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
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
  | 0, 0 => 0xf1bfcb7f99ffc1800065ff000e00f3f9e1f3ffc0007fff00f03f007e00ff003cfc01fefc0000c37981f3ffffff800000
  | 0, 1 => 0xfc0ff81ff00f1ff0c061e0cc1beff65fffe003fff8000ff00000001fe000000007fffffc1b2cb6599ca0e00f3800000
  | 0, 2 => 0xffc303fe0103
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfbbfdbffbbffe7e8ae6fff5c5e97f3f9e1f3ffe8ae7fff5cf83f51feaaffa57cfc2ffefc5a97d3f9a1f3ffffffd155a3
  | 0, 1 => 0x7c0ae015500a1680c061e0ce7feff6ffffe0017518000a3a568ac2ffe5c0000002eaa5cc3b2cb6599ca5e97f3d141a3
  | 0, 2 => 0x5a8303d00103
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb1348241
  | 6, 0 => 0xd37497c9d208be0aa2731a4ea17fd5a814e06d24
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc4100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1f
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (22, 86), (23, 87), (24, 56), (25, 57), (25, 89), (26, 58), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (35, 99), (38, 102), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (49, 57), (50, 58), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (67, 99), (68, 84), (69, 85), (70, 86), (70, 102), (71, 87), (71, 103), (72, 104), (73, 89), (73, 105), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 84), (81, 85), (81, 89), (82, 86), (83, 87), (83, 91), (83, 115), (88, 89), (88, 92), (88, 120), (90, 91), (90, 94), (90, 122), (96, 104), (97, 99), (97, 105), (98, 99), (98, 102), (98, 106), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (114, 122)]
def r1sG : List Nat := [20, 21, 22, 23, 24, 25, 25, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 35, 38, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 67, 68, 69, 70, 70, 71, 71, 72, 73, 73, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 81, 82, 83, 83, 83, 88, 88, 88, 90, 90, 90, 96, 97, 97, 98, 98, 98, 100, 100, 100, 101, 101, 101, 112, 112, 113, 113, 113, 114, 114, 114]
def r2sG : List Nat := [84, 85, 86, 87, 56, 57, 89, 58, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 99, 102, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 57, 58, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 99, 84, 85, 86, 102, 87, 103, 104, 89, 105, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 84, 85, 89, 86, 87, 91, 115, 89, 92, 120, 91, 94, 122, 104, 99, 105, 99, 102, 106, 102, 108, 116, 103, 109, 117, 116, 120, 115, 117, 121, 115, 118, 122]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [125780019598438, 51811521751096, 99314447890521, 85891551017300, 58469091928120, 87063807670376, 60607683582264, 125685143779427, 49603909211704, 111253468231784, 86995357939801, 48500102616376, 99158435575912, 47396296217656, 58400068821816, 111391375841640]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 5
  | 6 => 166
  | 7 => 888
  | 8 => 533
  | 9 => 35
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb3014d828899e42782c6cdf43d2983bf088014e9
  | 6, 0 => 0x60cce5f65fba61d95d3febd55b86cc9b5960bc74594311d45861a1a058509965583554085768cfbc55bfdfbe522f30924df8f87f4acead644a722e7149895e8e497cdd0546d9b8fa45c1318141ea668a41c2774f3e4447f93b96a0e83a49b7883701c3713651b677347aa6c633ec85142f5afea62f28b14a2c24cb7026b8d516232f8d6f21fe232b216fa6791f059b2a1ce117df1a17f57217f6bf5a175bdb2f16fa998512f62ab612cae0dd12992067127ddb0a0f16fb550ec867210db140450d861cc90c774f060a5c09f50a2f024c09d210e409a901a907d2875506025b0704b9af39047c4d100472614903ec145901e21a6a01c6b55201b1e652003fdc58
  | 6, 1 => 0xc18e893ebf5f408abf446e33bf1c6504bf191d62bbdce0babb7f77f0bb1c93a7ba1a5619b96108cfb8f1f560b8132133b798594bb77db34eb42b32aab37d4853b2e5e3d4b2ca9e77b2536edaab398ddaaae25044a93c9b21a80c5703a6a57e0ea5627e44a3f82057a37f74eea175b3e2a169a27da0567bf09fee95a49d2048ba96fddd3695f6bfc4939642b493660e9c92f0970f91e1eea18cdb9e198c9852738c13bfcf8acce82c8aa19b29890e09fe884a16ca86ba15df85e0620785597ee38537690b812efffb7ff27e9a7f54d1e87c18facf7bea158a75d8d16b74f6400e71b906dd7131d7d370892a48707cc69b7009635a6dfaef2267b7d26c650bf367
  | 6, 2 => 0xfcf2c7fafcd3854dfc8ff7dbf74b0d6af5d78a13f3fe206ff331b5b4eef4141feed5eb64ec42c843ea636016e8dffbfae8ba62abe7ac0757e75b8941e72d2ce0e704dad0e66d5272e34217c4e309892ce1be42e8df4548b4ddfcd24cdc0b2ae1d88de144d3d480acd06a3261cfe6f016cf812a2acd4f13c2cd2d96a8cb78c11ac9439cb4c5cf0c20c5cdff1ac4dde563c463debec289b0ab
  | 7, 0 => 0x13b55814137d159a13525e1412ee57bb1297dbf811d316a81129b4bb110d860010b1f34d1092fa650fc78a690f4dab8f0ebad8e80e977a600de89fb60cc9a0420c7135af0c633c1a0b9faaee0b802fe30b37ca880b3753da0ad0f4b90a91bd830a8910280a74d4000a5779500a16031a0a15f3e70a0f49de0a03363809a901a9098f4acd097f3202090bc32608ff05a50891d3ec0863fbfc085d631f07dca6b807b4cd8f07689f9506e6a5af06cb4f9006931115061fa53005d95f5204b9af39049e69dc047e33be046c56c703ac647f0352193f033ef2f102f1115b02c3a51a027125bd024a685701d9bbc601c0a2e70187ef9600bd3370008cadbf0026efe0
  | 7, 1 => 0x246cacb8245298f523ae3ad021c1e7cd21af3d442182218f2174f9112169b05721330ddb212d350220b904b820ae554020a9d5a320a3fdbf20a3203c208cfc252086e9f0207ba2a3204a2fe5203dc7d22039438d200418631f4709081ed15e401e2d3a7e1e2997161e22fe391e0e51b91df8bd821db97ebd1ce8747d1caf01861c71e4881c4848351c355ec21c1b4f211c0da5871be5404a1abab8251a82b8fc1a6f990019f6988819edad7f196137c719574436190d62d61815c0da17e67a60179f56e016ac913716a5f85a16672ff0165248d91645f60615e7beba158ea45c1549c6d4152e33751525436f1515ef1014e9bf2214a27132147ae8ee13db80c4
  | 7, 2 => 0x366f70bd366830343652973f364a85543649fda23582d567353190ad352a871634f5a8ff34b1ebf233c7430733153461328181fc325fc72431db9e16318250eb30fdd95130c18748307aa7fa300855542fbed9f72f8cd8d72f6347442f3605002f1cdf502ec3067e2ea2529b2e30869a2e2d98992dfeff862de73c532d9ecf902d8fa4172cd3970b2ca18c992c8e4ecd2c668d972be83dee2b7c21eb2b57f9062b0f830c2adb17f52a994cca2a6230c02a5c92ff29e3487529af40fd2931c02929018c1128d16eec28c747de28b48a2f2891e9e2282aaa3b27c49a3a278b7ca52773b8db274327e327240e7a267a268c26668a432604191425c8bcd825c807b9
  | 7, 3 => 0x491384b7485aadf048471d16471a17ac46dbfe32466efa644634331746250cd24621067a45d98c7f4563981445553f8844a83e89446036eb441aed8743fe618743ed5e42434e2aa44311732d42870bdb427afdc54266915441f61e4f41dd505641dca50e41add9084141bd05412677a8406732c9402224163f66c3a93f61959f3ef440913ec2225c3ea6761b3e8175fb3e7ea2cb3e5784fc3df1af803d9558c63d8a41553d6d90453d3953f53cbf393b3c763adf3c2e3a943bf15eaf3b8dcaae3b614e5e3af99c2c3af7f12a3a15bdcf3a12801f39c3ebeb39ab11f4398ac868395d73d2393e29753927368d386169bc3846089138128bbe36ae2358367e9fd2
  | 7, 4 => 0x5acaf7bb5abed7735abda2825a3f1ea55a25d20559fde2ca59b96e7759b0721d595a8fb5593190ac58bae34858990b0c586e969a57105f8756b5173b56b3893555eca32755bfdfbe554d3e565506e36754ff352254e7a8d65497707f5476faa35429d84b5422d80d54101a5e53b74a9a535bbafb5339be94529eb8125283bea7523cf5d751f3d5ae515586d5512a4ed8510967b850216f3b4ff0fb434fc893494e78ead74d745a754d4648444d00fea84cdeec904cd089404cc975b84ca055284bea8d404be803844b94d3bc4b7f74904b5bdbda4b04e2a14a77870c4a2d75e24a01ee4049dd75b749db5121498c6bec49895e8e497f9b44496638ed494dc8ea
  | 7, 5 => 0x6e3e6d736e295eb96d5cf94d6cf2dada6cf2899a6cec92016ce793366c0ef7276b7f01cc6b73e6246b12ba756ac05b686aad43f06a5d6d8d698375266946f39b68c92074687dea256877ac1867dfa94067626fc167506bad66e94840669225b266769177662ec624662ab78766028f3c65f834e665cb6ba365b6965d659b510063d7187c63a10d95636e1bed630a18df62f9466b62f2ad8e6285beb262270064620f1b3461d4a400612176f46105ed1760b4ef9f606b45c55ff310fc5fd7cb9f5f8e52905ec60b925e7a70745e0501665dfd2e695ddd122b5dd449385cf3b5ca5c6f06355bf9ce315beaa7ec5be9bf4c5bb5aa935b2f385c5b21f82e5b0e7164
  | 7, 6 => 0x7d475ee27d31c4957d2177ed7cbda2ed7caee35a7c8e66227c5e952b7bf4613e7bd4fcb57b77cf027b4e4f277b3f20127b2246947b205a2c7a9ea1747a9af9cf7a33cbf279fe75a079f31e18798cf91f78cfeaa478c7fc7178be759478af36c178a679a978860f82786ac26e77f5cd54776d562d76f2570576963864768628ac75be4e0675b7627275b65fd3758df98c7589061175522111751f57d874ffc07c74be6d94746f70fc7446a19b743ee0ce73ec8ea573e68f5273a2ad457372886072de5312723e8fa472378e6171809d017165625d70dfdc7e70d40c7e708c04e070833a4e70652fe07058a8d56fdf32616f6568216f0d31046ed9ebf36e93a462
  | 7, 7 => 0x939642b4937bc7e492ce3a7a929de29c9254013c9248a43491d10b0191c827d0919a97cf91945fd99126fbd29110daea90f6c0a6908c724c8ff34ee78f89be728f4736618e9086588e5935b78e51afca8dc931fe8d4c72af8d44168d8d32f1478ba7fbe18b4ea12b89fc154189e0aa1889d827e98951777288dc4f8288db1f0e8884ab7f880cee868746381b86cc72ee86a577988698f625868ac88b8687d549867d885d8645f25585ad787d857a9b808505c938848f9194847892e4840328a083fff404839770f6836a57f8832734518266625e82649a2081a40185816145a28142ead880b062337f6643967f0d5c5f7e89b94e7dd76e347d7f39fa7d4fed50
  | 7, 8 => 0xa6672961a638dc61a616e4bfa5f12649a5b7b460a55672b6a52edc54a52e01a8a4d55030a4c2c051a47572e7a44f2b4aa447f228a3c6529da3120dc9a2d4b0bba23c6f93a22264b1a1d88848a17419bfa14e09a6a0c97d86a0ba57419fb676039f73db939ef5815a9e9bcccd9e86ebbb9e522e459dbfc3e49d68ba619d0baa739cf785229ca0039b9c8b4a339c2486ca9bab27c59b875ffd9b86401d9b5d29f39ad328379a8db0ae9a5d01ff9a552cae99ffa31e99f0740999d72d4099d39a8b9964da9a991a769d9907b8ee9886f9ef981f8bc4981c1dba979656a29743c19996ec295d96c385039650510e962e6086960ed42695738f3a94b35c5a945e3438
  | 7, 9 => 0xb94cd0e8b9113bbdb89a4bd5b84bc6d0b805080eb7d5f1a2b74f03d0b739b4d9b72f2cf1b6d0dfbbb6783b91b61ca8deb5a4d64fb5a3bbd3b574d8fab55bb435b54488cab514ae47b4c678f3b4b86120b43bbb56b4098ec8b363658eb354735fb28ace4bb25f9167b2115aa0b10c4537b032edd5afdf39f1afcb7faaaf7cf345af6debc9ae322b3fadf88a58adc0bf04adadf1bbad5ae6cdad49e388ad3007c6ad062a91ac9d4b7eac65e7a8ac5bd2c7ac2a84c5abc91156abc3169aaba17a17ab8d39dcab392a54ab2b35feaabf6592aa8645b2aa5056b2aa1d5a1ca9c70475a93c9b21a92d13a9a865ba7da82e5aaba736751fa6f2a527a6d67604a699e0a7
  | 7, 10 => 0xcdd53e1bcdbe22e3cd955fcccd2dcdf1ccd6c374ccb0237dcc88d239cc669e25cc3dd6abcc15e770cbe243f8cbc6fe9bcbc5e90bcb82671bcb7526edcb214f4fc9b8d592c93799a9c861f688c825cba5c7d6f5bac7c0d10dc5c05a0ac59b4121c5464492c537b917c53386e3c4a55fa2c4a27a40c3246cf4c2ac82fec24e5a2fc18604b2c17e92afc151670dc0c99b53c0c41093c0ad224fc08d3bd0c047c27ec03e47a5bfd1185dbf96f89dbf7ad17dbf5f408abf16cc31becbed58be14056cbe0edd4dbdf972cbbdc78934bda6d551bcd10156bcb84041bc9cfae4bc53f60abc1a0e58bbc864ccbace1b3bbaa00935ba80a4a1ba1a5619b9ec1687b952dc14
  | 7, 11 => 0xdc198727dc16dd87dbbbd8b2dbb49797dba99926db8a3933db57c61adae8fa02dab1d0d2daa84752da7d8061da706628d9ec8cf9d9c766add92a8695d8c49050d8b3a6c1d88de144d8211faad7b762f6d7b6f9d4d79fc674d786c149d77898e0d74b9fccd739dc77d723b091d6e6c563d6cee20ad69cffafd66a4724d61e9a62d5fe0f03d5221d85d4918872d4550fcad43ee6d4d42dbc0fd40d082cd39c51fed3984e2ad2bf91f9d275bea4d2495e30d240b5b8d202a09cd16fa2d1d0d19668d0ced0ddd0563805d04e8caed0463fbbd045cd86d02cc86ad01e5080cfcce651cf7698aacf575a83cf007eb0ce98c8f3ce860bb7ce85770ace3c247dce2e473c
  | 7, 12 => 0xefd50b66ef5f6388ef5ebdf8ef5ca711eef4141feecfa477ee5ea42fee587d50ee163b0aee10966dedc280a3edb1d2a7ed853575ed10be9eecc76811ecb0f16cec8630b2ec84cd3dec581153eba62559eb477ce2eac73b67eab89a10ea72a264ea5ac554ea267ae4ea0dd1fae9d38161e9d2a346e95de944e8bdf12de8a59ddce8975068e7e1bd1ee6bd7ad1e6ac7296e6912d39e668c321e5d3c32de592816be485ba91e401bf97e3e67a3ae35afae6e32c2062e2a5312be2a40986e293de15e28e07fae22c6feae200074ae1e899f6e1db59c8e0f8803fe0d06929e02fe6a6e0277a65df75648adf358e02dea0d563de50faa1de096a95ddbea2e1dd455094
  | 7, 13 => 0xffb09ff9ff8db104ff797c13ff68985bfee3b517fe8323fafd9c6aa0fcead502fcce3241fc792c06fc6db308fc6a6169fc5a1117fc5978d2fc56c853fc09642efb9fd784fb4fc4e3fb44f4a7facd6278fa747ee5fa6d2ca9f9f6ba5df9a1a99ef989d76bf9573119f8fa125af8e643b8f85763bff7c4f1aef7ae3510f7a0f4e2f7826cdbf766e720f6ee1d63f6d0cfe9f6be1b59f5ef30d3f58fcb81f54e4889f534cf4df51b9b1bf4b52652f49329d8f48dc47df430bb52f367cc98f3667e36f2c866d9f2a5904bf22a4755f1fdc921f0ca90eaf0b3f493f008d9a9effe0a6f
  | 8, 0 => 0x2073dbac1f6c42e51f598dcd1f233dd11de9b2d51d6cc1251d48f2521cf51ab41bfa5e071b7a5e6c1afe2ed51a8a871e19adf713191da05119056fde18f6971718d249fc179e9253168f19c115c9f8f413e03d4013d5d67113b9b2991398ef5013525e1412afea601297dbf8127e08431212504612034bf411aa665d1134d98b10fb98ac10cf47f7100673930fd78a7a0c96cc030c7be21b0b0609310abeb7b10ab35a530a7c280e0a6e173a0a4627ff0a1fa6d609362f25090539cd07e8d25007778738072f7f9a03adfa42039fa6b50335e21d031a46c5030b9f2e02c61e3b02b2e7c0029f3d030207384501dbcf080150beaa01203cb5009a68d50028e6e6
  | 8, 1 => 0x3e70b6583db6d5af3bef7fd43b6409d33b6203c23ac240543ab903833a4ff2593958a0f3394fb8b437839df3357b3705351f28e73517af45340a2dc333fa8a6f33af252d3380ffa732a3cb59326090e2321af59831e4c1ee316461b03157935130f8a768307e3de22efb36e42ecb0af82e8161812e1d54c32de250752d8fa4172c75d4d22c54b4db2c07c3d52b7606152b6edaf12b61d0852b1fd4852adb030f2a4383fa2a23fcd82a134ad92a03bd0c29cf964b299e18fb28f77bf628e43b1e28d33cda283e12892770017727335ae826bb18582629e4ba2603f20d25050bbd242898c823c8f7f122cbe4a5224ab55921f21be5213adaef211ed87820d44a15
  | 8, 2 => 0x5c99a7b05be9bf4c5bd7019d5b03cc9f5b0107145aa50f235a659f515a3189ca58d9d41758afec955709eed656cab36256bc14ea5628883b561caa3e55802c59555817c954faa4b65497707f53af9a6d536d36bc535bbafb52d9dbb3528778155259d3f65214412e51e8ca4851b693ab5184b1504fb656414f3dc68f4ef8d9b44ee79c974eca5aec4d654bd94d625a1e4b7de2204974c04748c49ed048812873485d335648262bfc47fa03ff47e83f4847aa8650479eb2bf477d573b4747e7a84729fcca44a1f9124464ac9d431145a44273a13c4210a9cf41dca50e41cdcf1041bf3ebf41579f7d4129e34b3fb6052e3f3c68383f2f8ff33ea9d6383e8e344a
  | 8, 3 => 0x7947844078bbf1df78684b4e7761408c775fe21d7656ba3b75a338447506df3b74202eff741e585273f2d57473effae773d65445739aba4d712eded37124643071219ea5709007b3705be07b6efb5b9c6e9f6f316def1a866ddf391b6d7021b16ccba2d86c9dac1a6c7230226c53776b6c3fb0cc6c2af9786c21c35c6b35032c69a020e96990f2506905f1de68cac95767c383356722695266e9ba7566a00faf6633c4bb661c891c65a9e55465a3f96a657e3cb162e151656285beb2623d59bb61c4ca0961437d3a612176f460de9ed75ffebdc45fcb7c025ed814615ec4e5225e7a70745e46c38d5e10b92b5dfdfb1f5d220a4f5cf92bd15cd9d4965ccd1951
  | 8, 4 => 0x92251e76919acc22916cbbed913ca0a890f3b9b09016997d8fd5b8278f7e85b78f0d1f5a8ebcff4e8e51afca8e446f9c8d9263128d8d8c8c8d3fc2168cf9d90f8cf5db518bfe1f158bf9ac1f8b46ae338b313f378af104c38a59084f88d05816887fc317887d9a7e878f7c00873a781286b12f5d869920c38679d8ee85618e7784c7ef0684554d6183eba4b28379858d8335bccb82912c5381a96b4a81825f16817a4a4980bf2f298096d1e380761e00805cdfa18059a2527f4e6f717e29b6107d4fed507caee35a7c9d6db97bf5a68f7be224367be06ce07b71e4607b6994847aa53a517a915ed17a72d5957a4a86af79fe75a079eed83c79eac4a479d6d6de
  | 8, 5 => 0xb3294770b2f97e81b270e6dfb1c7f7b8b1b9b89cb1835a13afb0dd90af890e33ae0204a9acfa78fdacf5c393ac857047ac6a2aeaabd1ae2faba938e9aba72f48ab8d39dcaaab0016aa913bfaaa8f5ebaa9167427a7325707a707e295a6ca2c42a69ea38aa6132c8fa4a1cf37a3bc95ada3a5a005a2bcd0bba2856c09a22ad984a0996627a01ea3699f7083209d74f3089c702a6a9b5d29f39b2729919b2579739a6fb1559a1ae87b99f3538199563c299953801d98ede31198a02c33986b230f9856c76d973ed5bb971d1063971b78fa96bfd52d961097e395f617029575775e9462b9ff943c37c09415222e93ef512a936e5d7d9315886a92fa430d924c0e44
  | 8, 6 => 0xd3dcceafd3261dd9d2e7ae7fd220727dd1bae1c4d134612bd051f780cfe6e6c3cf7e006acee4c0d7ce88a557cdfdc547cd8669b3cd75390ecc498e70cb9ed109cb1b126ccb0bf4d2caada87dca6f605dca247a61c9317ce4c8056c20c74fc98cc749d4ecc712a95cc5c05a0ac57e8c6bc57678aac4c3a943c397ce49c35c2706c25b793ec2054b3fc1c7c6d9c1b2fdc6c13ca045c0b1d38bbe3cff8dbdbf2075bda79e73bca76cc7bc61b383bbec2fc5bb73ec4ebb314856bac266c8ba5dd02cba51b58aba0d321fb9b6b765b9797ea2b917cd8fb91526ddb8a6039ab6b9fdb8b574d8fab54ee1f2b4cd11d0b4c678f3b3a73663b36f1e86b359fd8cb3491b5d
  | 8, 7 => 0xf6968bb6f65a6128f5d284e5f4e5aef1f4d26aa8f4a87c20f412b20ef39a63bcf28e22a6f2301733f16dda4df1585dc2f1551f9cf0c94cbff06af465f02010b5ef3c85c6ee43f5cfed235708ec628b55ec49cb77ec02065ceb6e52dfea5ac554e9f35729e9b0e5b2e98d012ee90c618ae8975068e7b46f4be6dd75bfe6c9add1e6b6c017e5439b84e4ee52bee3e7eb29e3db6be9e1b418c1e02ff8c6dffc3c88dff6d8e6dfdc66f4dfb16006df7e4a35df632782df3041e7deea97d0de2301cddd2676c2dba8f6f6dba22175d8bf007fd85dc771d85153c2d7e537bfd7db7475d7575791d702bf77d64c5e49d6069045d4f48d21d4555e61d4289873d4029aa7
  | 8, 8 => 0xffa59132ff42f187ff11ddb5fea82cddfe1aa226fe02d276fd7c02acfcfd74c7fc9a46a4fc5a1117fbd7cab9faea3f8cfa3b72c5f9305a69f891dd94f8213c27f81e769cf7c4f1aef7a2ccccf7705476f6ba45b7
  | 9, 0 => 0xf7e6f7f4f4ea3e47e0183b01dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eaa83b7faa11191f4904481bd7be7163e6aa615615c19f3644328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272a92cbe429b9032425b09a1419d9378512859ef0120d0f3e0a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff0000000000faf8faf8faf0faf0faf8faf8faf0faf0ffffffffffffffff0000000000000000ffcc000000000000ffcc000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffccffff00000000000000000000
  | 0, 1 => 0xccccccccccccccccccccccccccccccccffccffcc00000000ffcc000000000000ffff0000ffff00000000000000000000ffff0000ffff0000ffcc000000000000ffccffcc000000000000000000000000ffccffcc00000000ffccffcc00000000ffff0000ffff0000ffff0000ffff0000ffccffccff00ff00ffccffccff00ff00
  | 0, 2 => 0xaaaaaaaaaaaaaaaa0000000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ffffffffffff0000000000000000000000000000ffffffffffffffffffffffffffff0000ffff0000ffff000000000000
  | 0, 3 => 0xffffffff0000ffffffffffff33333333333333333333333333333333aabbaabbaabbaabbaabbaabbaabbaabbffff0000ffff0000ffcc0000ffcc00000000000000000000ffffffffffffffffcccccccccccccccccccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaa000000000000ffff0000ffff0000ffff0000ffff
  | 0, 4 => 0xcccccccc00000000cccc00000000000000ff00ff00ff00ff00ff00ff00ff00ffffffffff00000000ffffffff00000000ffcc0000ffcc0000ffcc0000ffcc0000ffffffccffffffcc0000000000000000aaaa8888aaaa8888aaaa8888aaaa8888cccccccc00000000cccccccc00000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | 0, 5 => 0xcccccccc000000000000000000000000ff00ff0000ff00ffff00ff0000ff00ffff00ff00ff00ff00cc00cc00cc00cc00ffffffffffffffffffff0000ffff0000aa88aa88aa00aa00aa88aa88aa00aa00aa88aa88aa88aa88aa88aa88aa88aa8800330033ffffffff00330033ffffffffffffffff00000000ffff000000000000
  | 0, 6 => 0xffccffcc00000000ff00ff0000000000fff0fff0f0f0f0f0000000000000000055555555555555555555555555555555ff00ff00aa00aa00ff00ff00aa00aa00cccccccccccc0000cccccccccccc0000f0f0f0f0f0f0f0f0ffffffffffffffff00ff00ffffffffff00ff00ffffffffffcccccccccc00cc00cccccccccc00cc00
  | 0, 7 => 0xff00ff00ff00ffff00ff00ff00ff00aaaaaa88aaaa0000aaaaaa88aaaa0000aa88aa88aa88aa88aa00aa00aa00aa00ff00ff00ff00ff000000000000000000ffff0000ffff00000000ffff0000fffffafafafafafafafa0000000000000000ffff0000ffff0000ff000000ff000000ffccffccffccffcc0000000000000000
  | 0, 8 => 0xffffffcc00000000ffffffcc00000000ff00ff00ff00ff00ff000000ff000000cccccccccccccccccc00cc00cc00cc005555555555555555000000000000000000000000ffffffffffffffff00000000aaaaaaaaaa88aa88aaaaaaaaaa88aa88ffff0000ffff0000ff00000000000000aaaaaaaaaaaaaaaaffffffffffffffff
  | 0, 9 => 0xaaaaaa88aaaaaa88aaaaaa88aaaaaa88cccccccccccccccc0000000000000000ffccffccff00ff00cccccccc00000000aaaaaaaaaaaa0000aaaaaaaaaaaa000000330033ffffffff00ff00ffffffffffffffffccffff0000ffff0000ffff0000ffccccccff000000ffccccccff0000000000ffffffff00000000ffffffff0000
  | 0, 10 => 0xffff00000000ffffffff00000000ffffaaaaaaaaaaaa00000000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f0ffccffcc00000000ffffffff00000000aaaaaaaaaaaaaaaaaa88aa8800000000aaaaaaaaaaaaaaaa8888888888888888ffccffccffccffccffccffccffccffcccccccccccccccccccccc0000cccc0000
  | 0, 11 => 0xff00cc00ff00cc00ff00cc00ff00cc00ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaacccccccccccc000000000000000000000033003300ff00ff0033003300ff00ffffccffcc00000000ffcccccc00000000ffffffffffffffffff00ff00ff00ff00
  | 0, 12 => 0xffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffff000000000000ffffffffffffffffffffffffff00ffffff000000000000000000ff00ff00ff00ff0000ff00ff00ff00ffaaaaaaaaaaaaaaaaaa00aa00aa00aa000000ffff0000fffffffffffffffffffffffafffafafafafa0000000000000000
  | 0, 13 => 0xffffffccffff0000ffffffccffff0000ffffffff0000000000000000ffffffffffffffffffffffffffccffcc00000000ffccffccff00ff00000000000000000000ffff0000ffff0000ffff0000ffff00ffffffff00000000ff00000000000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffff00000000ff00ff0000000000
  | 0, 14 => 0xffffffff00000000fffffffff0f0f0f0f0f0f0f0fff0fff0fff0fff00000ffff0000ffffffff0000ffff0000ffccffccffccffccffcc0000ffcc0000aaaaaaaaaaaaaaaaaa88aa88aa88aa8800ff00ffff00ff0000ff00ffff00ff0055445544554455445544554455445544ff0000ffff0000ffff0000ffff0000ff
  | 0, 15 => 0x33333333333333332222222222222222ffffffffffffffffccccccccccccccccffffaaaaffffaaaaffffaaaaffffaaaaffccffccccccccccffccffccccccccccffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff000000330033003300330033003300330033ffffffffffffffffffffffff00000000
  | 1, 0 => 0x3333333333333333000000000000000033333333333300003333333333330000ffffffff00330033ffffffff00330033ccccccccffffffffccccccccffffffffccccffccccccffccccccffccccccffccffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffffff0000ffffcccccccccccccccc8888888888888888
  | 1, 1 => 0xffccffcc00000000ffccffccccccccccffffccccccccccccffffccccff00ff00ff000000ff000000ff000000ccccccccccccccccccccccccffffffffffccccccffccccccffccccccffccccccffffffffffff0000ffffffffffff0000ccccccccccccccccffffffffccccccccffffffffffffffffaaaaaaaaaaaaaaaa
  | 1, 2 => 0xffccffccffccffccff00ff00ff00ff0000cc00cc00cc00cc0000000000000000ffffffffffffffff000000000000ffffbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa33333333000000003333333300000000ccccccccccccccccffffffffffffffffffccffccffffffffffccffccfffffffff0f0fff0f0f0fff0f0f0fff0f0f0fff0
  | 1, 3 => 0xffffffff00000000ffffff000000000000cc00cc00cc00cc00cc00cc00cc00cccccc00cccccc00cccccc00cccccc00cc00ffffff00ffffff00ffffff00ffffffffffffffffffffffffff00000000000000ff00ff00ff00ff00ffffff00ffffffaaaaffaaaaaaffaaaaaaffaaaaaaffaaffffccccffffccccffffccccffffcccc
  | 1, 4 => 0xaaaaaaaaaaaaaaaaffffffffaaaaaaaacccccccc00000000cc00cc0000000000ccccccccffffffff00000000ffffffffcccccccc88888888cccccccc88888888ffaaffaaaaaaaaaaff00ff0000000000ffeeffee00000000ffeeffee00000000ff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0
  | 1, 5 => 0xff00ff00ffffff00ff00ff00ffffffffccffccaa88aa88ffccffccaa88aa88003300330033003300ff00ff00ff00ffccccccccddddddddccccccccddddddddffffffffffffffffff000000ff000000ffffffff00000000ffccffcc00000000ffccffccffccffcccccccccccccccccc55554444555544445555444455554444
  | 1, 6 => 0x55555555550055005555555555005500ffccffcceecceeccffccffcceecceeccffffff00ffff0000ffff0000ffff0000ccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ffcccccccc00000000ffffffff00000000ccccccccffccffccccccccccffccffccffccffccffccffccffffffffffffffff
  | 1, 7 => 0xffaaffaaffaaffaaffaaffaaffaaffaaffccffccffccffccffccccccffcccccc00ff00ff55ff55ff00ff00ff55ff55ffffccccccffccccccff000000ff000000ccccccccccccccccccccffffccccffffaaaaaaaaaaaaaaaa0000aaaa0000aaaa0033333300333333003333330033333355555555555555555500550055005500
  | 1, 8 => 0xfff0fff0faf0faf0fff0fff0faf0faf0cccccccc00000000ffffffffffffffffccccccccccccccccffccffccffccffccaaaaaaaaaaaaaaaaaaffaaffaaffaaffff33ff33ff33ff33ff00ff00ff00ff00ffccffcccccccccccccccccccccccccc00000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffff
  | 1, 9 => 0xffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffffffccffffffccffffffccffffffccccccccccccffccffccccccccccffccffffff0000ffff0000ffff0000aaaa000088888888aaaaaaaa88888888aaaaaaaaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000
  | 1, 10 => 0xcccccccc0000cccccccccccc0000ccccaaaa00aaaaaa00aaaaaa00aaaaaa00aaffeeffeeaaaaaaaaffeeffeeaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffaaffaa00000000ffaaffaa00000000fafafafafafafafaffffffffffffffffaaaaaaaaaaaaaaaaffaaffaaffaaffaaffffffff00ff00ffffffffff00ff00ff
  | 1, 11 => 0xffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaffccffccffccffccffccffcc00000000ccccccccffffffff0000000000000000fffafffafafafafafffafffafafafafaaaaaaaaaaaaaaaaaffffaaaaffffaaaaccccccccffffffffffffffffffffffffffff0000ffff0000ffff0000cccc0000ffffffffffff0000ffffffff00000000
  | 1, 12 => 0xaaaaaaaaaaaaaaaa00aa00aa00aa00aaffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00aa88aa88aa88aa880000000000000000f0f0f0f0f0f0f0f0fffffffff0f0f0f055555555555555554444444444444444
  | 1, 13 => 0xffeeffeeffeeffeeffeeffeeffeeffeeffccffccffccffccffccffccccccccccffffffffffffffffffccffccffccffcc0000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffcccccccccccccccc00000000cccccccc
  | 1, 14 => 0xfff0f0f0f0f0f0f0fff0f0f0f0f0f0f033333333333333333333000033330000ffccffccccccccccff00ff0000000000ffffffff00000000ffffaaaa00000000ffffffffff000000ffffffffff0000005555555555550000555555555555000000ff00ff00ff00ff00ff00ffffffffffffccffccffccffccaa88aa88aa88aa88
  | 1, 15 => 0xffffff00ffff0000ffffff00ffff0000ffcccccc00000000ffcccccc00000000ffffffffffffffffff00ff0000000000ffffff0000000000ffffff0000000000ffaaffaaaaaaaaaa000000000000000033333333333333333300330033003300ffffffffffccffccffffffffffccffcc00330033333333330033003333333333
  | 2, 0 => 0xff00ff00ff00ffffffffffffffffffffffffffffff0000ffff0000ffff0000ffffffffffffaaaa0000000000000000ff00ff00ff00ff00ff00000000000000ff00ff00ff55ff55ff00ff00ff55ff5500330033003300333333333333333333ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000
  | 2, 1 => 0xffccffccffccccccffccffccffccccccffff0000ffff0000ffaa0000ffaa000000ff00ff00aa00aa00ff00ff00aa00aaffcceeccffcceeccffcceeccffcceeccf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00f0f0f0f0f0f0f0f0f0fff0fff0fff0ff
  | 2, 2 => 0xffccffcccccccccc0000000000000000ffccffcc00000000cccccccc0000000033333333330033003333333333003300cccccccc00000000ccccccccccccccccf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffffaa888888aa888888aa888888aa888888
  | 2, 3 => 0xff00ff0000000000ff00ff00ffffffffff00ff000000000000000000ff00ff00ff000000ff00ff0000000000000f000f0f0f0f0f000f000f0f0f0f0fffffff00ffffff00ff00ff00ff00ff0000330033000000000033003300000000ff00ff00ff00ff00ff00ff00cc00cc0000000000ffffffff00000000ff00ff00
  | 2, 4 => 0xcccccccccccccccc0000cccc0000ccccffffffff00000000ffffffff00ff00ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ccccccccccccccccdddddddddddddddd000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000
  | 2, 5 => 0xffffffff00000000ffaaffaa00000000cccccccccccccccc00cc00cc00cc00cc0033003300330033ffffffffffffffffffffffff00000000ffffcccc00000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffff
  | 2, 6 => 0x5555555555555555555555550000000000550055555555550055005555555555ffccccccffccccccccccccccccccccccaaaaaaaaaaaaffffaaaaaaaaaaaaffffffccccccccccccccffccccccccccccccaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffff00ff00ffffffff00000000ff00ff00ff00ff00ff00ff00ffffffff
  | 2, 7 => 0xffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccfffffff0fff0f0f0f0f0f0f0f0f0f0f0f0f0ffccccccffcccccc0000000000000000ff00ff00ff00aa00ff00ff00ff00aa00aa88aa88aa88aa888888888888888888f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 2, 8 => 0xff00ff00ff000000ff00ff00ff0000ff00ff00cc00cc00ff00ff00cc00cc008888cccc8888cccc8888cccc8888ccccff00ff00ff00ff00ff00ff00aa00aa00ff33ff33ff00ff00ff33ff33ff00ff00ffffff00ffffff00ffff0000ffff000033333333222222223333333322222222ffffffffffffff000000000000000000
  | 2, 9 => 0xffff0000ffff00ffffff00ffffffff00ff00ff00cc00ff00ff00ff00cc0088cc88cc88cc88cc88cc88cc88cc88ccaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000
  | 2, 10 => 0xaaaaaaaaaaaaaaaa00000000aaaaaaaa00ff00ff0000000000ff00ff00000000ffffffffffffcccc00000000000000000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000cccccccc00cc00cccccccccc00cc00cc00000000000000000000ffff0000ffff0000000000ff00ff0000000000ff00ff
  | 2, 11 => 0xff00ff00ffffffffff00ff00ffffffffffccffccffccffcceecceecceecceecceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffccffccffcc0000ffccffccffcc000000000000ffffffff00ff00ffffffffff003300330033003300000000000000000000000000000000ffffffffffff000033333333000000000000000000000000
  | 2, 12 => 0xffffffffccccccccffffffffccccccccffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff55555555555555555555000055550000ffffffffffffffffff00000000000000aaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 2, 13 => 0xffff0000ffff0000cccc0000cccc0000ffffffffaaaaaaaa0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaa00003333000033330000333300003333aaaaffffaaaaffffaaaaffffaaaafffff0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000
  | 2, 14 => 0xffffccccccccccccffffccccccccccccffffccccffffccccccccccccccccccccffffffffccccccccccccccccccccccccaaaaaaaaffffffffaaaaaaaaffffffffffaaffaaffaaffaa00000000000000000000000055555555000000005555555500000000000000005555555555555555ffffffffeeeeeeeeffffffffeeeeeeee
  | 2, 15 => 0xffffccccffffcccc0000000000000000ff00ff00ff00ff00aa00aa00aa00aa00ffaa0000ffaa0000ffaa0000ffaa0000ffffffaaffffffaaffffffaaffffffaaff000000ff000000000000000000000000000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeee
  | 3, 0 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cccc0000ffff0000cccc0000ccffccffccffccffccffccffccffccffccccffffccccffffccccffffccccffffffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000ffffaaaaffffaaaa0000000000000000ffff0000ff000000ffff0000ff000000
  | 3, 1 => 0x550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaaffffffff00000000cccccccc00000000ffffffffffffffffffaaffaaffaaffaaffffaaaa00000000ffffaaaa00000000ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa00000000000000003333333333333333
  | 3, 2 => 0xffffffffffffff00ffffffffffffff00aaffaaffaaffaaffaaffaaffaaffaaff00005555000055550000555500005555ffff0000aaaa0000ffff0000aaaa0000ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccff00aa00ff00aa00ff00aa00ff00aa00ffffcccc00000000ffffcccc00000000
  | 3, 3 => 0xffffffff00000000aaaaaaaa00000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeffff0000ffff0000aaaa0000aaaa0000ffffff00ff00ff00ffffff00ff00ff00ffff0000000000000000000000000000
  | 3, 4 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00ffffffffcccccccc0000000000000000ff00ff00000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xe01808020d50600c040105a82414030301541208038180aa040180802005
  | 6, 0, 0 => 0x1289006020088d8120a01808440560481c04211001580602078043e0d60800c04010f055828030103c021260482806020e8158141c01808020560d8241403010058200301068021560482806020c8158100701004300560a00c040f0905d820160103c021560a04c040f0084982210018081e016
  | 6, 0, 1 => 0x800c040f0c85582803010cc021261906c120a018058120801004620560481c04301001582003010042a2f6048b8040f008158120a010b4020561602806020083585002078044c0d6048280602158158360901808022960480c042a1481585003010043c0d61400c04270083582002078044c156
  | 6, 0, 2 => 0x482806021f015828030103c6a126048dc040113015836090500c043560500c04180285d812031b8087a0561400c04210083581237010040a3c61280c040f008ed820030108402156190941203078e984a031c808023860480c6e021a81584a090183c6c176048280435130158120a1a00802056
  | 6, 0, 3 => 0x128e40445008f18120a018080a4460a0081e011304983609018dc040160a00c04010f04988609018081e0160482806022101583609050080226604828042a1301580602008a430056048200e0200815806410103c02156048200e020285d880090500c04056128247e0207805814030100430056
  | 6, 0, 4 => 0x1414406020083585003010041a4e6081440602008558500301140020d60482806022781582003010042a4e60481c044d008158120a01808980560480c0401258158120a018084005625028060200815812490380802056018081e0124015836090500c042a6238240602150158120a2300802056
  | 6, 0, 5 => 0x49648c0200815814031c808020560482806020285d8120a0980802056048200e021a8158120a2c008023c62b80c040f00815828030103c2456604828060200849812550401c020562a024060200815850460103c020d60482806022981581403010d4300560a00c0421008498120a01808a4056
  | 6, 0, 6 => 0xd82806020086181403010a8300560800c040f0a85d84a092a80c1e60604828be02008158120301004520562f028ba0200815812082e01c04056128e404011e13984a1c01808023860482806020080181203010a40a1760a00c04010916d8063701004300560481c04012d015814020089830056
  | 6, 0, 7 => 0x340e4040f008f1850030103c020d6018081e0133855836090401c04016018081e01330498ca14018081e0160482806020088d84a5d01004c84e60800c040f0085584a090103c0263605030060200815864090500c020561400c040f0685d8120a01808c40562006c120a018098c228018081e016
  | 6, 0, 8 => 0x48380602008158126d01808020b60482806021a81584a0901808542360495414030081581207010040a6c60a144060200849812590180802056048200e02158158280301004244e6128081e01358158066a0103c020d6080280602008158120a01808d20561291804010693984a4601140020d6
  | 6, 0, 9 => 0x129d00602008358120a010044c056048280602398158120a2e00c040560480c6e020285d850030103cd20d6128241003030158120207804e4056048280602388158120a010980a176129c0040f0081581203010d4520560a00c040f260498120a0b0080205637810060200815812030103c026e6
  | 6, 0, 10 => 0xd82414030105d8120200898520561400c040f1a835820030103c6a156129d4060207805836540480c04016
  | 7, 0, 0 => 0x241403010a80ac250497006020f015c4a0901808fc011c38240668010040a4e712824a203011300ae7d04828060200815c4a093e00c043502b894060207804301270481c04210081478e1b12824aa0307805c4a0901068022602b894f60207804f40571280c04013c8600ae780800c040f00855c1202108044c7702b89412760183c02057
  | 7, 0, 1 => 0x12824060200a180ae850480c040f00815c1202420044c7702b89458030103cd20d712960040f0086078e09050081e0113015c4a092e0081e2602b89406024180430057049440668010040ae820481c042100815d0209018081e0102b9944a09018081e0170480c040f101dc0ae2504808028013015c4a0901808027f02b80036090500c04016
  | 7, 0, 2 => 0x480c040f00a3c0ae0936828060200815c120301238027702b894128d0103c02057128240602460040ae092e00c0e0210815c4a094580c04050bba2828030103c98057128400602108040ae2504944060227815c12030103c987702ba244a0901808020571284c040f008600ae090500c048800815c4a0301004300543b80028030103c02126
  | 7, 0, 3 => 0x12824a203011480ae780480c040f1a855c80250480c040f02b8252e031b80802057128251603010040ae2504808022602a59c4a09018081e014ab89406021a8600a4e7128280602008600ae922006c4a0901809c4a0901809289302ba483625018080218704a440602009dc0ae2501a401e010c015c120701084022602b82414580180802057
  | 7, 0, 4 => 0xd89412030106802e093e028060200815c4a093e170060202b894120301004244e70d824060210804eee090500c040102835c4a090103c029a02b894060207a64300574c0241403010040ae1b1282406020f05dc4a092a80c420102b894a203010d4300570d89412160103c02e2504858040f0c815c649212824060102b82450030103cd2057
  | 7, 0, 5 => 0x89e012030103c02e2501808029e0c015c4a092c008023c27380c040f1a860ee057128249203010040ae1b12824060200a01c12030103ca47702b89412024e8044c05712824a2030100424e252f0081e014e015d040903808600102b8952e03010043005712824f802008980ae1b12824040f1305dc4a9b018081e0106b91c12030103c02057
  | 7, 0, 6 => 0x128254202078040ae2550024060f00815c4a031c808020527389412512c008023c70480c04013c9dc0ae9f0480c040f00815c4a5e45974040102b86c1203012100277712824e803010040ae1b04828060207805c362504970060207b82414030103c540573c0242c02078042ae250484c040102939c4a090401c040102b89458030103c6a0d7
  | 7, 0, 7 => 0x5389412030103c0ae252880c720200815c36090181c042100b894125109808020574505006020780424e09019a004a600815c12030103c02770938941203011340205712824060200a940ae0905090060200815c4a090103c542602b9e0120301068021571282404a4008980ae250480d460207815c12a22880c040102b8941202078644c057
  | 7, 0, 8 => 0x450502602078040ae510500c04010c015c12130103c027702b8240602009dc0a87712824040f110980ae250180952010c015c4a090b008420102b82450030103c6a0571280802260c0149ce092c0081e013b8f1c641b12824060f1ab89412030103d500571280c8202078040ae780480c04010f055c4a09230081e050bb8941203012106a057
  | 7, 0, 9 => 0x128248c02078040ae25048081e0157815c4a095700c040102b8941203010055a057048280602008600ae250480842260285dc4a51010044c1802b80c720207804ee0570d8941202008993ce400d894060207861c4a0901809580102b894060219804300571280d5602078041ae78048081e0113055c12515500c040102ba2828030103c0a177
  | 7, 0, 10 => 0x12824b803010840ae25048081e01598f1c4ab20480c040102b8c880250480c1e0570480c04353b8149ce250480c04b100815c120a01808027702b8945803010043c0d70d894127c0180802e321280c1e010c015c060200878307702b89412030103c981271280c040f310600ae920d8240602009ddd60250480c040102b89530090180854057
  | 7, 0, 11 => 0xd89412030129002e252f144ba0200815c36250480c040f0cb89412030103d6e0573c0240602008545ee250484c040f26015c4a095b00c040102b8240602078043e057490941203010d40ae25048088a0113015c1251018086a7702b8945802078044c0d70103c02260c1dc0ae252f174040102939c4ab5018081e0102b86c4ab40480c04017
  | 7, 0, 12 => 0x1282406bc010040ae0901808029e3b815c4a0901809760102b82406680103c0a177048a00602008780ae091400c042700815c641b1282406010f38941203010d40a3874101c040f008600ae2504944be0200815c4a030103c30ba02b824b0680103c023c712824060200ae40ae094b80c04013b815c4a09018081eb802b86c4a09018081e2a7
  | 7, 0, 13 => 0x128246802008780ae250480c048e00815c4a095f8d0040f02b8941208018086a0572006c4a09018089ce1b12824060207889c12280103c022602b89412be23008020571906c4a09078044ce5e2e8081e013b815c362501808021827382414030380802057019a07202078040ae2504809080113015c4a090103c02bd02b8940602079a430057
  | 7, 0, 14 => 0x128258a03010040ae250480c040f62015c4a096180c040102b90036250494406027128240602610040ae3212824060102939c58090500c040102b894129101808020570480cd002078040ae1b1282406021085dc36252880c04010c3894a203010a8300570480c040f00b040ae2504970680207815c4a09600081e0102b9e012030103c32157
  | 7, 0, 15 => 0x480c0433009dc0ae256580c040f00815c36030103c02183bb894aa0307804300570480c04a9009dc0ae3212824a20300815c4a09010c0022602b8240401131dc0a4e70482806020081416e2504944060231015c120301211947702bb24060207805900571282406021aa4c0ae25048086a1e13015c4a096380c1e0102bb184a090180802057
  | 7, 1, 0 => 0x690c836250480c1ee2504b44060207815c4a0901808f2050bb894120301004b4057490941202008980aed00480c042100815c36250480c044500b824a20200898ee05704828065d010040aecf018081e0167015c4a092880c040111b9003609018081e777000280602008600accd04828060200815c4a0901809980102ba282803010cc02057
  | 7, 1, 1 => 0x48201403010040ae1b12824060242005c120a0180802050ab894120207b584c05741024a207010040ae250800c040102939c4a09010044c051c3894128b018086a05704b541403010040ae320480c1e013b815c120a0180802051c3a081207010040a4e70480c040f311dc0ae250480c040f0905dda8096980c040f02b89412130103c02127
  | 7, 1, 2 => 0x6c0240602078042ae00048200e020081584a09038081e2002b89406026b804300571296072020780478e2504820040113015c4a09018081e01093a081202078046205712840a203010040ae250484c040f0285dc4a09018080a1743b86c1228018081e017128240602009e40ae2504944060234815c4a092c0081e3c0bb9e012030108402157
  | 7, 1, 3 => 0x4a880602078040ae250482806020285dc4a092a80c02052738240602079a4ee0570d8941203010d43ce25018083c180285dc4a160103c021802b89412030120c020574906c4a09018082ee1b12b6c12030103ddb4250480c040102b86c4a091a0081e017128246802520040ae2504918040f34815c4ad9018081e0102b89406390103c0a177
  | 7, 1, 4 => 0x12825bc03010040ae2504954a20300815c4a031c8081e0102b86c4a090103c6a2670480cd002079880ae250103c4c180285dc120301004ee056eb89412dc2a80c1e0571280c041a008600ae1b12824060218005c360901808027727389412130103c02057128b00602108041ae10018081e013b815c060210804307702b894120200a4c4c057
  | 7, 1, 5 => 0x4aa80602078040ae030121002183b815c4a094b80c04050bb9004a09018083c0570500c040f008600ae252e00c040f0c015c4a090500c040102b89412030103dbe0572f0241403010040ae2566824060215015d241b12824060200ba0812070103c400571280c0401400600ae250480d200f00815c36092880c04013bb824a203010a8ee057
  | 7, 1, 6 => 0x12978ba02078142ee030380842010c015c4a09018080a3871386dc2250480c1e01712824060207a640ae254c090060200815c8025048081e2602b824500301084020570482806023f0040ae2504a2c040113015c641b12824062100b89412030103dc0057160a00602078041ae092a80c1e013b815c36250480c04011c38941203010a80a387
  | 7, 1, 7 => 0x410241403010040ae8a0a00c040f1a815c4a090b008020527389412ea0103c020570480c040f00ba42ae250480c043300849c120301004eee802b894120207899ce05712b980602078040ae25048d0042100815c4a0901809ca0102b89412460103c6a0570d89412080180802e25720081e0171815c3625049d8060f00b8241403010040a3c7
  | 7, 1, 8 => 0x49441403010142ee0977828060200815c4a090180952050bb8941202130149c17712824a216010040ae2504808423513015c36250480c040149b86c4a09010043c26712824b0025480478e250480c040114815c4a097700c040102b8940401132783005712825da030100470e25018081e0176015c129b018081e010ab89412030103dd6057
  | 7, 1, 9 => 0x1282406f5010040ae2504944060238815de809018081e0102bbcc12070103c0205712824a202130142eed404828060200815c4a0901808026427389412030103de4057048280602008980ae25048081e0178815c4a090180802f002b8941213010cc02057129f00602008600ae2504af8060200815c3625018081e180bb86d12250480c04017
  | 7, 1, 10 => 0x12824060207815f6e250480c04a900815c4a090180802fa02bbe4120a0180802057190941203078142ee250480c04017c015c4a090400c042b02b82406020f1dc0a17712825ee03078040ae250480c048465015c12160103c027702b8941203010780a447128240450008980ae250480c04017b015c4a092e00c040527389412580103cc43c7
  | 7, 1, 11 => 0x128248c02008780ae2504944060239815c20030103c02050ab9bc120a01808020572006c4a09018081ee090103c4c770285ddf80901808420102b86c4a094580c0401712824040f1301488e250480c0401029b1c4a030103c541802b894060252004300571280c040f0c8600ae090180834013b815c4a0928970060202b89406390103cc4057
  | 7, 1, 12 => 0x12824060200c080ae0901808420118815d0409038081e050bb894060207888300571400c040f008141af0112c00060207805c125c018081e7702b895fe5d0103c02057128400602078042ae8a0a00c04010f015c120301005007702b82406680103c6a05712825fc03010040ae324906c4a0901805c12037e8081e010ab8941251010044c057
  | 7, 1, 13 => 0x49440602008a40ae250480e100f00815c36250480c044e0bb8500602078042a0d70d8941203010846af0712824b00207805c4a10018081e050bb89450030103c020d71280c04210c0142ef060a00c040f00815c4a09018081e0182b89413040103c02057128260602078040ae8a0a0081e0113015cf0030103c02180ab89412030103c02237
  | 7, 1, 14 => 0x1280c0445008600ae09010044c9e3b815c4a098784c040102b89420030103c020570da9c4a09018081ee25048081e2013015c4b0e018081e0102b86c4a0901808a001712824040f00c340ae1b12824a2030105dc12680103c02051e3894130c01808020570d89540090183c02e250480e160f00815c4b0a018081e0102b89413090103c02057
  | 7, 1, 15 => 0x241403010142ec25018081e0133815c4a092880c041902b824f80301004ee0570d8240602079dc2ee250480e240f00815c4b11018081e0102b89412030103c6a1270d89412030103c88e09019a004010f015c4a092a80c1e050bb8941202079304c05712824060200815bae250480c04353c815c4a094580c051002b9004a090180842057
  | 7, 2, 0 => 0x1910036250480c1ee250484c040f1a815c4a09018086a0543b8a0060207804300571906c4a030780430e780480c04010a939c4a092c0081e351e3ac036250480c040170d89412460103c02e250180908010c015c4a098780c040102b8941251018083a0570d89412030145002e09340081e0113015c4a0901c4c1e0102b894a21c0180802057
  | 7, 2, 1 => 0x48400602078042ae09018081e018c015c4a090180802058bb9e0125101808021571280c7202078d40ae250480c051600815c4acd1200c040102b800120a018080205612824a203010880ae250480c04018a815c12160103c02050ab86d1414018081e0170480c040f151dc0ae090180948013b815c362559024060200b824060207864ee057
  | 7, 2, 2 => 0x48a00602078041ae09052fc060200815c12030103c447702b8941202079484c057128b00602008349ce250180860010c015c060200860ee05273894120a018086a057128b00602280041ae25018086a1e0c015da00901084022602b894120301006340574906c4a09018086ae2504c64040f00815c4a340103c021802b86c4a090108402267
  | 7, 2, 3 => 0x4b4c0602108040ae258300c040f00835c4a098e8081e0102ba484a03010043005712824a202168040ae2516144060200835c120301084ee050bb8941203078063805712c6cba02078040ae510180802183b815c4a090180842052238941203010043c127048280602009e40ae2504858040f0285dc36250480c040f103894040f1a89830057
  | 7, 2, 4 => 0x128242c02078040ae1b0480cd00207805c12070103c02058f3894125801808023871280c04010c01470e091400c045000815c4a092c008021e1e389412460108402057000240602008a40ac2516118040f00835c4a094b80c043502b8941202078044c127491004a09018080ae250480802263c815c36250480c040f2638947202078040a3c7
  | 7, 2, 5 => 0x128240401130150ee25018e404010f015c120301114027702b894bc5d0103c6a0570480c04843b8142eec60d894120301005c362504b14060200ba2828030108402057048280602078142ee252e8081e0191015c12030103c03219038b0060207804ee0d7048a00602008149ce090180842018f815c641b1282406012738941213010043c057
  | 7, 2, 6 => 0xd89412d1018081ee2504944680200815c4a092e00c040f02ba48362504808022671282406020083470e0914118040f00815d14090500c040102b8941297010040a3c70480c0e02108142ee250480c052300815c4a390103c022602b8941234010040a4e7048a0a203010040ae250480c040f38815c641b12824a20300b89410030100430057
  | 7, 2, 7 => 0x128265002078040ae2501808021893815c3625018081e350c3c9812030103c0205712825dc16010040ae092882806021a815c4a094b80c043d02b86c4a09018081e527128240602548d40ae320d824060f009ddc4a09010d44c05273894120a010044c05712824040f00c9648e250180802930c015c120301210027702b89404010f09830057
  | 7, 2, 8 => 0x128240401134b80ae25049f006020285dc64250480c1e3502b82406021a878ee057968941203010040ae1b128240602009e5c4a0901808547902b894ba02078040a647048d0040f009dc0af2c0480c040f00815e562504ca8040f00b824060294804ee05712824a2021a8980ae000800c040f0085584a09010993c050bb89412031b80802057
  | 7, 2, 9 => 0x48081e35131dc0ae401280c040f0c015c120a01808022902b89413300103c0205712a2c0602008600ae09018081eca3b815c4a095b0d0040102b894bc5d010043c05741024aa07078040ae250480c041d3c815c132f018081e0102b824060218004ee057000a00602078041ac09019a0044500815c4a094b808022602b82406680108402057
  | 7, 2, 10 => 0x1282406029a8040ae09018080277028e1d0409038081e3502b895680901808020570d89406390103c02e1b04828060200815c4a093e00c040102b8948c02078040a0d70d89412130103c02e250480c040f9a015c36250480c040143b89413330180802057490240602009dc0ae250480c040f99015c12030103c022902bcc412070103c02057
  | 7, 2, 11 => 0x128267402078040ae250480c04a99c815c4a09012a4022602b89412039c03c020570480c0e02180040ae14018081e0102849c4a09018081f3702b90036250480c041e70d8941203010d49ce250180830052705dc362504828060200b894120a018085405712824060207cd80ae250800c040f1a815c4a03010846a1802b86c4a03010043c187
  | 7, 2, 12 => 0x1282406021080424e250480c040f0e815c64250480c021e02b86c4a092880c043572006c4a090103c4ce250480e780f00815c4a510180830050bb8941202198044c057128258e34078040ae8504944060200815c36250103c02260c38941203010040b3b7128700602078040ae780480c040f0a85dc125105008022602b824100301004ee057
  | 7, 2, 13 => 0x128402c02078040ae4012824060202939c362504a5c060200b824060200a4cee0571282406020780680e32128241e0113015c1202008784c7702b9844a2c018081e01712824040f310980ae2504cfc060207815c4a090103c033e02b824a203010051e0571282406029e8040ae2501808a0010c015c12ed0500c040102b89428030103c02127
  | 7, 2, 14 => 0x1284006020d0040ae000482806021a81584a0909808420102b89458030103c1a177128268603010040ae25049600445008f1c4a09018081e122b386c4a0901808029e70d8240602078d4eee25a1174040f00815c060207860ee050bb8941203010068205712825fa020780478e25049600421008f1c4a030103c300522389412550183c6a057
  | 7, 2, 15 => 0x12824060200d280ae82049700e0207815c4a460103c021802b8940639011140205704d240e02078040ae090400c0e0200815c4a09a40081e0102ba081207010043c0571280c7202108040ae25048081e01a3815c4a0928d18040102b89412ab0103c023c70d894bc5d0103c02e250180803450c015c802504944060202b89413440103c02057
  | 7, 3, 0 => 0x690c84a090183c0ae320d89412030785dcf0090500c040102b8942002078044c057128084201130600ae25048081e6913015c4a090180908050bb90012030103cee057128269c02078040ae094580c04013b815db014018081e0102b894120200d344c05712824060207d300ae250800c04010f015c8e092880c040102b8941203a583c02057
  | 7, 3, 1 => 0x128240602420040ae25018081e200c015c4a092880c044202b86c4a09288080226712824a202150980ae8a018081e0133015c4a030103c035106b86c4a0901808660170481c040f00d400ae1b04944140301005c12510500c042a02b86c4a0901809520170481cba02108040ae25018081e01a7815c362504808022627382450030103c0a177
  | 7, 3, 2 => 0x485006020780424e25049541e0113015c4a090180802122db894060207930300571280c040f00d500ae0901808ee052705dc4a090103c035302b8941202a90044c057048a00602078040ae090180842353b815c4a09018080a4e22389412552e00c1e0570d824060200878eee1b12824060207989c4a090b0081e3502b8941255018043c057
  | 7, 3, 3 => 0x12b6c12030103c0ae2504918040102939c12550181c420102b8941203010040b587000241402008980ac092880c04770285dc12030103cef5702bb40120207806ac05712824a2030101488e090180802a53b815c4a090180a520102b86c1202078044c777128248c02280040ae82049f00e0200815c4a5e2e808420102b89412030103c03557
  | 7, 3, 4 => 0x1282406020081416e09018081e7702911c12030103c035b02b894120301014701770da0812070103c02e250480c040102d69c4a0928918040102bd644a09018081e017450500602008149ce090180908353b815c0009018dc040102b02414030103c6a0570480cd402078040ae0901808a0013b815c06680103c021802ba484a09018080a177
  | 7, 3, 5 => 0x128241003010142ee250480c040fb0015d0a0901808027902b90036250480c0421704d7c040f00c7c0ae9212824060200815c36250800c040f00b86c4a0301084021870480c0e02108d40ae250800c040f0c815c4a090180abc0102ba28285101808020570d89412030103cd2e2504858041a00815c120a0180aba0102b894135c0180802057
  | 7, 3, 6 => 0x190941203108040af66b2824060207805c4a09018081f6402b824060258804ee0571282406020081470e14018081e01b1815c36250494406021538940602079483005712824060207d880ae0905010060200815c4a090b008021e02b89412553e00c02057048501403010040ae09230081e013b815c4a090183c02051b38941203b08081e017
  | 7, 3, 7 => 0x128240602498142ee2504944060210015c4a0901da81e0102b89412020f0980a177128240435132780aee112824060f00815c4a030103c0369b43d9c120a0180802057
  | 8, 0, 0 => 0x9412030100526057000941202008784c0576a0941251018080205841024060207804ee058128240602078040b6e812824a203010044c05812826da030103c0205812824060207806d8058128b012030103c0a178b389412030103c6a0581282406024203c020581280c040fb5804300580009412080180802057128240602078064205812825de5101808020581282428030103c6a058
  | 8, 0, 1 => 0x4102406070103c0205812824060207806a205804944060207804ee058b809412030103c020584109412030103c400580d894120301084020581280c040f008619c05812824065d0103c0a1786a024060207804ee05812824060207dbc020580006c4a09018081e357000940602078600a1770480c040f00898ee05812824060207806ac0581282406680103c020587c89412510180802058
  | 8, 0, 2 => 0x12afc06020780430058128240602078040a128128242802078044c058128240602078040a3880d9e04a09018081e0184502428030103c0205812824060207806e20583c09412030103c32058001004a09018081e057128242803010043c05800094128b018080205712824b0030103c6a058128240602078142a17812b3412030103c0205812824055d078044c0584909412030103c02058
  | 8, 0, 3 => 0x128240602ba83c0205812824060207dd002058129f41202078044c05812824072a0103c02058000941203010149c17712824b002078040a3c8000941203010846a0570006c4a0901808021e7128240602078d40a0d8129f41203010043c05812a6012030103c6a058128240602078040b73812824060207806e405812824060207806d2058b38941202078044c0581282406023f03ca4058
  | 8, 0, 4 => 0x128240602bb03c020580009412030103c0a4470d8941203015741e0181282406023f03c0a1783c0941203010840205812824040f440044c0580d896ca09018081e01812824b003010043c0584906c4a090180802058128240602078064a0581297812030103c0a178128240602440043c058000941251018080a17712824060244005000587989412030103c020580006c4a090103c02267
  | 8, 0, 5 => 0x128257e03010040a4e80d8941214018081e0181282516030103c0205812df012030103c02058128240602078040b7b88086c4a09018081e01812824060207806f405812de412030103c02058128240602bc03c020586c09412030103c020584509406020780430058128240602078147817812ddc12030103c0205812b9006020780430058000240602079dc0a17712824b002078044c058
  | 8, 0, 6 => 0x941202108044c0570d8941300018081e01812824a20301004f205812824040f008980a0d8128240602078d43005812826fa030103c0205812a601202078044c0581282406160103c020580022828030103c0205712824a2bf01808020584109412030103c0a1780dd9c4a09018081e018128240602008780a0d8128240e5d0103c02058b309412030103c020580009412460103c02057
  | 8, 0, 7 => 0xd89406020780430058450941203010040a4e80d89412030103d1001812bfc12030103c0205812824a2030103c0a17812825de030103c02058128240602078040b7f812824aa030383c0205812824060207806fc0580480c040f009dd9005804afc060207804ee058128240602078980a1780d894fa09018081e018128240602078d4ee0582006c4a09018081e018128b012030103cd2058
  | 8, 0, 8 => 0xd8953009018081e0181282406020087830058128240602078040b8181282536030103c020581282406070103c6a0587c89412030103c020580002406680103c0205712824a20a018080205845094125101808020581282406390103c0205812824060207805d20582006c4a09018081e0581282700030103c0205812824280301084020580d8941258018081e018128240602078040b248
  | 8, 0, 9 => 0x12a6012030103c4405812824060210a20020581282407820103c02058128240e02078040a3c812824040f00898ee0580006c4a09018084201745024060207804ee05812824040f00898300589589412030103c020580d89412030103c020d8129f412030108402058128240602548040a3c8128b012030103c6a05812824060200878ee058128240602008993c05812824060207806c6058
  | 8, 0, 10 => 0x1282406ab0103c02058128240607010043c0580009412030103c0212712824060207dac0205812978125d0103c0205800094120301004f2057128240585078044c05812824b00301114020584109412070103c020580d8941203010040a4e81280c058407804300581282406fd0103c0205812824b003010840205812824065d0103c6a058000940602078d430057c189412030103c02058
  | 8, 0, 11 => 0x12e1c12030103c020580009412130103c02057000941203010040a877128500602078040a0d8128240602108040a0d812824ba02078040a3c80009412580103c023c7128b01203010043c058128240e02078044c0583c09406020780430058128240602078d40a158128270c030103c02058128240602078040b1e812824b803038081e0580d894125101808020584509412030103c98058
  | 8, 0, 12 => 0x94060200878300570d89412030103c027780024836250480c04017c509412030103c020580889412030103c0205812825da5101808020581282636030103c02058c489412030103c020580009406390103c020570d89412030103c02188128b01202078044c0588389412030103c020580d824060207804ee0581282406020780710058128240602078059c05812824040f0089aac058
  | 8, 0, 13 => 0x1280c040f00861c6058128240602008780a15812e2c12030103c0205812824060207804f40581297812030103c6a05812824f8030380802058000941251018086a05712824060207806440580480c040f009dc0b20812824ba02078044c058128240602078b40205800094040f0089830057129ec12030103c02058000941203010d40a4e700094120a018080205712824065d010043c058
  | 8, 0, 14 => 0x128240602108043005800094bc5d0103c020573c09412510180802058128240602078d40a3c80d8941203038081e018000240602078d4ee0579889412030103c0205812824040f008980a15812824060207804f20584509412030103c0212812824060207805900583c0941203010040a4e81280c055d07804300581282406023f03c6a05812824b8030103c020580009412970180802057
  | 8, 0, 15 => 0x941202008980a4e712824060207e340205812824060207804cc0583c024060207804ee05812824040f00c944c058128240602078040a6481282718030103c020581282406340103c020584509412030103c0a17812824060210804ee0584109412030103c6a0584509412130103c020580d8945809018081e018b3894060207804300581282420030103c020581285006020780430058
  | 8, 1, 0 => 0x941251010044c0570010036250480c040f712824060242004ee0581282414030103c020580d89412032e8081e018128240602078071e05812825c8030103c020580006c4a030103c0218700024a20a01808020574906c4a09018081e018128240602078d44c058129781203010043c058000941203012a402057129f406020780430058c709412030103c02058128240602008142a2f8
  | 8, 1, 1 => 0x128242803010040a4e800024040f00898ee05712824a203015740205812960060207804300580d89412030103c0215812824047e078044c0581282407910103c02058128240602008780a3c812824060701084020581280c040f4400430058000c84a090183c0205700024060200878ee05712e4012030103c0205812824a2030103c6a05804d7c060207804ee058129781202078044c058
  | 8, 1, 2 => 0x1280c040f008600a0d81282728030103c0205812a6006020780430058b3894125101808020580020812070103c020570480c055d07804ee058410941202078044c05812824285101808020580d8941203950081e0180d89412030103c0a178c989412030103c020581282692030103c02058128b01203010840205812e4812030103c02058410941203010043c05812824040f008980a3c8
  | 8, 1, 3 => 0x12824040f008980b248129f4125101808020586a0941202078044c05812d0812030103c020581602450030103c0205812824060207806a005804850060207804ee058128240602078072a0580006c4a0901808024e712824065d01084020580009420030103c020570009406021080430057129f41203010040a4e86a0941203010043c0586a09412bf018081e058128240602008784c058
  | 8, 1, 4 => 0xd8941203011f81e018b306c4a09018081e01812824b003010040a4e8cb89412030103c0205812824a202078044c058128240602108040a1586809412030103c0205812824060207e5802058128240602440040a4e8450941203010cc020580494414030103c020580d894bc09018081e0181282406025483c020580006c4a092880c040170009412510180854057b3824060207804ee058
  | 8, 1, 5 => 0x128240602008141a4e80da084a09018081e0180480c040f44004ee0583c09412030103c021581280c040f008600b68800000120a01808020560d89412030103c023c812824a25801808020581282407460103c020580006c12030103c0277712825da030103c02058128240602078040b2083c0240602078040a1580009412550183c020573e824060207804ee05812824a2030122002058
  | 8, 1, 6 => 0x9412160103c020574c024060207804ee0581280cba02078040a0d8128240602078040b98867894060207804300580db504a09018081e0186a0941203012900205812978120301084020580d89412030103c022681280c040f00860ee05812824a203010040a0d8128240602c203c0205812a60125101808020583c09412030103c0a178128b00602078040a0d804960060207804ee058
  | 8, 1, 7 => 0x12e6412030103c02058410941203010840205812826be030103c02058048500602078040a1589586c4a09018081e0181282450030103c02058000941202078980a17712824a2240180802058128240602108040a3c81906c4a090183c0205800024060210804ee0570d8941251018081e01812824a2030103c54058000941203010780a17712824060207805660580480c040f009dc0a0d8
  | 8, 1, 8 => 0x24060701084020576a09412030108402058128240602009dc0a4e8128240602108044c0584509412030103c6a058129ec1202078044c058128b006020780430058128240602008600a4e800024060242004ee05712824060207807340580002414030103c0205700094125c018081e05764824060207804ee0581280c0e0207804300581282406460103c020580496006680103c02058
  | 8, 1, 9 => 0x128b012030103c020d88089412030103c020580480c040f00860ee058000941202008993c0571282516032e808020581280cba020780430058128257e02078044c05812824a20301004ee058b389412030103c0a17812d9412030103c0205812824040f00898f4058128240602078053805812824060207805c60581282428030103c0a17812824a2030100430058128257e03010043c058
  | 8, 1, 10 => 0x12824a203038080205812824060207e74020582009412030103c02058128b0120301140020581282600030103c020586a09412340103c020581280c040f008600a15812bf012030103c020581280c040f00da430058128240607010040a4e800094127c0180802057410941203010c0020580006c4a09018081e177ce09412030103c020580480c040f009de3e05812e6c12030103c02058
  | 8, 1, 11 => 0x940602008600a4e712824060207e78020583089412030103c020580480c0e0207804ee058128240602078042a0d812c1812030103c02058128b0125101808020581296006390103c02058450941202078044c0580480c048407804ee05812824060207804620580480c040f00c84ee05812824b0030103c0a1780d89412030103c6a058128b01203010040a4e8450941203010043c058
  | 8, 1, 12 => 0x1280c047e0780430058128240602008142a4e812824a203010040a388129780602078043005812824a2032e80802058000941203010840a17700094a203010043005712b341251018080205816024060207804ee058128240602078141a178001e012030103c0215712a6012030103c0a1783c09420030103c0205812824065d010040a4e8128b012460103c020580d89412bf018081e018
  | 8, 1, 13 => 0x480c040f009dc0a1580da284a09018081e0184109406020780430058128240602078040ba180d8941202078044c0581282406130103c0205812824b0030103c023c80d8941203010043c0581280c040f008600a3c8128240602078040ba0812824a203010040a1580009458030103c020d70480cba0207804ee05812824f8030103c020580000c040f00860ee057128240602078073e058
  | 8, 1, 14 => 0x9412340103c02057128240602078040b688128240602078600a178129781203010040a4e80480c040fba004ee0586a094060207804300581280c040f00898300580002450030103c02057000c836250480c1e0171282448030103c02058680941202078044c05812824040fcb0044c05800094120301210020573c09412030103c6a058128257e03010840205812b2412030103c02058
  | 8, 1, 15 => 0x24a20301004ee05712978065d0103c0205812e8812030103c020583c0941203010680205812824a203011f802058000941202078d44c0570480c0e02078040a15812824060200814784e8000240602009dc0a4e73c09412160103c0205812824b0030103cc405812825a6030103c020581294406020780430058000941203010d43c0571297812510180802058128240602079dc0a178
  | 8, 2, 0 => 0x12824060207e90020581282406070103c0a178d189412030103c020584109412510180802058000941203010040a3870480c047e07804ee0586789412030103c020583c0941203010043c05812824065f0103c02058410941203010040a4e84509428030103c020584509412030108402058002484a09018080205712824a203010040a3c82f024060207804ee058128240602078063e058
  | 8, 2, 1 => 0x6a0941203010040a4e8128240602c283c02058128240602008980a4e80480c040f009dc0a3c83c0941202078044c058
  | 9, 0, 0 => 0x9412030103c0a17712824a2030103c020586a09412030103c02058128240602078044c0584109412030103c02058128240602078040a3c800024060207804ee0571282406023f03c020581297812030103c020580009412510180802057000941203010040a4e7128240602078040a15812824065d0103c020580009406020780430057128b012030103c020581282406070103c02058
  | 9, 0, 1 => 0x128240602078040a0d812a6012030103c0205812824b0030103c0205812824060207a20020580006c4a09018081e017129f412030103c02058b389412030103c020581282428030103c02058128240602ae83c02058000941202078044c057000941203010043c0573c09412030103c020580009412030103c6a0570d89412030103c020584509412030103c02058128257e030103c02058
  | 9, 0, 2 => 0x12824060207804ee05812824060207804300580009412030108402057
  | 10, 0, 0 => 0x9412030103c02057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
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
  | 0, 0 => 0x1fffe0000000fc00007fedfbff1ff99fff6ffffffffffffffc000000000000e0000000000003c3800000000000000fc07ffe00001fffe3fff000fc00007f81fbfc1fe01bfc0f1ce0603b666d9733599997336aff038fff800000000000000000
  | 0, 1 => 0xe0038e3c7871e7c39e1e1fc38ce0038000000003c38000000000ff000fff800000000000000000ff000fff800003c38000000000e0038000000000000000000000e0038000000003c39ffffc0000ff000fff800003ffe00003ffffe0038fc07ffe03c39ffffffff0
  | 0, 2 => 0x1ce0603b666d9400000000000000000fc07ffe00001fffe00000fffff000000000000000000000ff000000000003ffe00000000000000fc0000000001fffe3fff0ffffffff80000000000000000000000fffffffffffffffffffffff000fff800003ffe000000000
  | 0, 3 => 0xffffffffc001fffffffff1ffc71c3878e183c61e1e03c731ffc703be66d9f3f799997336bff000fff800003c3800003fffc00000000000003ffffffffffffe0038e3c7871e7c39e1e1c00001ce0603b666d9733599994000000fff0007ffffc001ffffc0000
  | 0, 4 => 0xe0038000000003c38000000000fffff03f8001ffffe0001c000ffffff000000003fffffffc0000e0000ffc000003c3800003fffcff038fffffffe40000000000001c00003b60618733581817336ae0038000000003c39e1e1c00001ce06000666c03335999973360
  | 0, 5 => 0xe00380000000000000000000000000003f8001fc001fffe0000f00000fc07ffe00001e1e03c380ffffffffffffffffe00003ffff00000000666c0303199997336000000038666d870319999733681ffc7ffffffffc3c600003fffffffff000000003ffe000000000
  | 0, 6 => 0xe0038000000000001fffe0000000fc00007f81f8000000000000e31f9fc4999268cca66668cc9500000000666c00001fffe33360e0038e3c000003c39e1e1fc38c00fc00007f81fbffffffffffffffffffffffffffffe0001fffffe0038e00787003c39e1e1fc380
  | 0, 7 => 0xfffff03f8001fc001fffe3fff01c00003b00000333599997336a00000038666d8400199983336000000fc07ffe00000000000000ff000fff800000001ffffc00001cfc603b7fedfc000000000000ff000fff80000000000003fff0e0038ffc7fffe4000000000000
  | 0, 8 => 0xff038000000003fffffffc000000000fc07ffe0000000003fff0e0038e3c7871e4001e1e03c380e31f9fc499926800000000000000000ffffffffffffffffc00001ce06038666d87335999973368ff000fff8000000000000000001ce0603b666d97ffffffffffff
  | 0, 9 => 0x1c00003b666d8733599997336ae0038e3c7871e4000000000000e0038fc07ffe03c39e1e1c00001ce0603b00000333599997336a1ffc7fffffffffffe0001fffffff038fff800003ffe00003ffffe0038fc0000003c39e1e1ffff000ffffff800000001fffffffff
  | 0, 10 => 0xff0000007fffffffe0000000001ce0603b00000000000000000000fc00007f81fbfc1ffffbfc0fe0038000000003fffffffc00001ce0603b666d970319999400001ce0603b666d97031818170308e0038ffc7fffe7c39ffffffffce0038e3c7871e7c3800003c38c
  | 0, 11 => 0xfc0787000001e1e03fff0ff000ffffffe03ffffffe3ffff00000fc000000000000003fff01ce0603b666d97335ffff7336ae0038e3c0000000000000000001ffc703f8001fc3c600000000fe0038000000003c39e1e1c0000fffffffffffffc001fffe3fff0
  | 0, 12 => 0xfff0007ffffc001fffffffff00fffffffffffc001fffffffff000000007fffffffffffffffffff000ffffffe0000000000000000000fc07ffe03ffe0001c000f1ce0603b666d9400199983336000fff0007fffffffffffffffff1cfc603b7fedfc000000000000
  | 0, 13 => 0xff038fff800003fffffffffffffffff00000000000000003ffffffffffffffffffc39ffffc0000e0038fc07ffe00000000000000ff00003ffffe03ffffffe0000ffffff0000000000000000000001ce0603b666d9733400003336afffff000000000001fffe00000
  | 0, 14 => 0xffffffffc00000003ffff00fc00007f81fbfc1ffffbffff00fff0007fffffffe00003ffffe0038ffc7fffe7c3800003fffc1ce0603b666d97031999973368ffffffc07ffe03ffe0001ffff0e0038fc4199260c0866668cc9400ffffc00001fc0000001ffff0
  | 0, 15 => 0x1ffc71c3878e18304181803062ffffffffffffffc39e1e1fc38cffe06fffe66d97fff99997ffffe0038e3c7871e7c39fffffc38cffffffff8001ffffe0001fffffff00003f800003ffe00000000f1ffc70038000183c6000000003fffffffffffffffffffffc0000
  | 1, 0 => 0x1ffc71c3878e180000000000001ffc71c38000003c61e1e03c73fffff00380001bfffffffc0003e0038fffffffffc39e1e1fffffe0038e3c7fffe7c39fffffc38cffffffc07ffe03fffffffffff0fffff000000003fffffffc0000e0038e3c7871e7031818170308
  | 1, 1 => 0xffc7fffe400000003fffce0038ffff871e7c39e1e1fffff00000fc000000000000003fff0e0038e3c7871e7c39e1e1fffffe0038ffc7871e7c39e1e1ffffcffffffff800003ffffffffffffe0038e3c7871e7ffffffffc38cffffffffffffff33599997336a
  | 1, 2 => 0xe0038ffc7fffe4001fffe3fff0e003803c0001e4000000000000fffffffffffffc0000000000001ffc703b666d973f79f9f7336a1ffc70000000003c61e1e00000e0038e3c7871e7ffffffffffffe0038fffffffffc39fffffffff00fc00007ffffbfc1ffffbfc0f
  | 1, 3 => 0xfffff000000003ffffffe00000e003803c0001e7c380001c000ce0038e3c0001e7c380001fc38cfffff03ffffffffffffffc000fffffffffffffffffe000000000fffff03f8001fffffffffc000f1ce0603b7fff97335ffff7336aff038ffff871e7fffe1e1fffff
  | 1, 4 => 0x1ce0603b666d97ffffffff336ae0038000000000001e1e000000e0038ffffffffc00000003ffffe0038038606187c39e1e1f03081ce0603b666d94001fffe00000fce3e000000003f3dffffc000000000fc07ffe00001e1e03fff000fc00007f81fbffffe01bffff
  | 1, 5 => 0xfffff03fffffffffe0001c000fe0038038666d87c39fffff33681ffc700380001bffe0001c000fe0038ffcf9f3efc39e1e1fcf9dfffffffffffffc00000003fff0fffff000000003c39ffffc0000e0038ffc7fffe7c39e1e1fc38ce3038fc4981060cca60608cc95
  | 1, 6 => 0xe31f9fc0199200cca66668cc90e0038e3c7e7de7c39ffffff3ecff000fff800003ffe00003ffffe0038e3c7871e7fffe1e1fffff00000000000003ffe0001c000fe0038000000003fffffffc0000e0038ffc7fffe7c39e1e1ffffce0038ffc7fffe7ffffffffffff
  | 1, 7 => 0x1ce06ffb7fff97335ffff7fffae0038ffc7fffe7c39e1e1ffffcffffffff9993ffffe0001ccc9fe0038ffc7871e400000003fff0e0038e3c7871e7c39fffffc38c1ce0603b666d940019999400001ffc7003878e183c61e1e00003e31f9fc499926800066660cc90
  | 1, 8 => 0xfc00007fedfbfc1ffffbff6fe0038000000003ffffffffffffe0038e3c7871e7c39ffffffffc1ce0603b666d97fff9999f336f1ffc7fc3fffe18001fffe3fff0e0038e3c7871e7c39e1e1fc38c00000ffffffffc00000003ffff00000fc07ffffc001fffe3fff0
  | 1, 9 => 0xfffff0007ffffffffffffc000000fff000000000001ffffc0000ff038fffffffe7ffffffffffffe0038e3ff871ffc39e1e1fc38fff000fff800003ffe00003336a0000003b666d9703181817336aff000fffffffffffe00003ffff00000fff80000000000003ffff
  | 1, 10 => 0xe00380007871e7c39e1e1c00001ce0603b00019733400017336afce3e03b666d97f3dfffff336afffff03b666d97ffffffff336a1ce06000000003335ffff400001cfc603b7fedffffffffffffff1ce0603b666d97335ffff7fffafffff03f8001fffffffffc000f
  | 1, 11 => 0x1ce0603b666d9733599997336ae0038ffc7fffe7c39ffffc0000e0038ffffffffc0000000000001cfc603b7fedffff5fffffff6f1ce0603b666d97fff99997ffffe0038fffffffffffffffffffffff000fff800003ffe00003c38cffffffff800003fffffffc0000
  | 1, 12 => 0x1ce0603b666d9733400014000aff000fff800003ffe00003fff0e0038e3c7871e7fffe1e1fc38f00ffffc07ffffc001ffffffff0000000007ffe00001fffe0000000000038666d8400000000000000fc00007f81fbfffffffffc0fe31f9fc4999268c0860608c084
  | 1, 13 => 0xfce3efff7ffff7f3dffffffffee0038ffc7fffe7c39fffffc38cffffffffffffffc39ffffffffc00fff0007ffffc001fffe000001ce0603b666d97335fffff336a00000fc07ffe0000199983fff00000000000000000000003ffffe0038e3c7871e400000003c38c
  | 1, 14 => 0xfc00007f81fbfc1fe01bfc0f1ffc71c3878e183c6000003c73e0038e3c7871e4001fffe00000fffff000000003fff999940000ffffffc0000003fffffffffff0e31f9fc4800000cca66668cc95fffff03f8001ffffe0001fffffe0038ffc7fffe7031999973368
  | 1, 15 => 0xff000fff800003ffffffe3ffffe0038000000003c39e1e1c0000fffffffffffffc001fffe00000ff000000000003ffffffe000001ce0603b666d940000000000001ffc71c3878e180001e1e03c70fffffffc7fffe7fffffffffffc1ffc71c3878e183c6000003c73
  | 2, 0 => 0xfffff03f8001ffffffffffffffffffffff800003ffe00003ffffffffffffe66d9400000000000000000fc07ffe0000000000000000000fc4fffe68001fffe3fff51ffc70038000183c61e1e03c73ff000fff800003ffffffffffff00000000000003ffe00003ffff
  | 2, 1 => 0xe0038ffc7871e7c39ffffffffcff000fff80000333400003fffafffff03b000197ffe0001c000ae0038ffc7e7de7c39f9f9ffffc00fc00007f81fbfc7fe1fbfc7fff000fff800003ffe0001fffff00000e007e7c00001fffe3f3e000fc00007f81fbffffe01ffc0f
  | 2, 2 => 0xe0038e3c7871e4000000000000e0038000000003c39e1e1c00001ffc71c0078e003c61e1e03c70e0038000000003c39e1e1fc38c00fc00007f81fbfcbfe67bfc9f00fc00007ffffffc1fe01bfc0fff000fff800003ffe00003ffff00000038606187031818173368
  | 2, 3 => 0xfc07ffe0000000003fff0ffffffc07ffe0000000000000000000fc0000000001fffe00000ff03ffff807e0403e0000403f0ff000ffffffe00001fffe3fff01ffc70000000003c600000000000000fc07ffe00001fffe3c38000000ffffffffc00000003fff0
  | 2, 4 => 0xe0038e3c7871e4001e1e1c0000fffff000000003fffffffc000fffffffffffffffffe0001c000ffffff03f8001fc000000000000e0038e3c7871e7cfbe7e7fcf9d00fff0000001fc0000001c0000fffffffffffffc00000003ffff00000ffffffffc000000000000
  | 2, 5 => 0xfffff000000003335ffff40000e0038e3c7871e7c380001c000c1ffc700380001bfffffffffffffffff000000003fffe1e1c000000000fc07ffe03ffffffffffff00000000000000001fffe3fff0e0038fffffffffc39e1e1fc38c00000fc07ffe00001ffffffff0
  | 2, 6 => 0xe31f9fc4999268cca666680000e31f9fc4999268cca00008cc95e0038ffc7871e7c39e1e1fc38c1ce0603b7fffff33599997336ae0038e3c7871e7c39e1e1fc38c1ce0603b666d973f79f9f73f7bffffffc07ffe03fffffffc000000000fc07ffe00001fffe3ffff
  | 2, 7 => 0x1ce0603b666d9733599997336afffff03f8001ffffe00000000fe0038e3c7fffffc39e1e1fc38c00fc00007f81fbfc1fe01bfc0fe0038ffc7871e400000000000000000fc0666c00001fffe3fff000000038666d8703181817030800fc00007f81fbfc1fe01bffff
  | 2, 8 => 0xfffff03f800003ffe0001c000f00000e00787000001fffe3c380000380387871e7031e1e1f030800000fc07ffe00001fffe333601ffc7fc07ffe003c7fffe3fff0ff000ffffffe03ffe00003ffff1ffc7003060c103c61e1e03062fffffffffffe00000000000000
  | 2, 9 => 0xfff0007ffffffffffffc000f00000fc0787000001fffe3fff0e003803c6061e7c398181f030c1ce0603b666d9733599997ffff00fc00007f81fbfc1ffffffc0f1ffc71c3878e183c61e1e00000ffffffc07ffe00001fffe3fff000000fc07ffe00001fffe3fff0
  | 2, 10 => 0x1ce0603b666d9400000003336afffff000000003ffe0001c0000fffffffff871e400000000000000fff0007ffffc001ffffc0000fffff03f8001ffffe0001c0000e003803c0001e7c39e1e1c000c00000000000000001ffffc00000000003f8001fc00000000000f
  | 2, 11 => 0xffffffffc001fffe3ffffe0038ffc7fffe7c39f9f9ff3ecfce3ee3f7e7df7f3df9f9ff3eee0038ffc000003c39ffffffffc00000fffffffffffe0001fffff1ffc700380001800000000000000000000000003ffffffffffff1ffc7000000000000000000000
  | 2, 12 => 0xfffffe3c7871e7ffffffffc38cfffff000000003ffffffffffff00000000000003fffffffc00001cfc703b67ef9f3359f9f7336a000000007ffffc000000000000e31f9fc4999268cca00000cc95fffffffffffffc0000000000001ce0603fe66dff33599997336f
  | 2, 13 => 0xff000fff800003c3800003c38cfffff03b666d940000000000001ce06ffb666d9733599997fffa00fc7000078e180001e1e000001cfff03b7fffff335fffff336a00fc70007f8ffbfc1fe1fbfc0ffffffffffffffc001ffffc000000fff0007ffffc000000000000
  | 2, 14 => 0xff038e3c7871e7fffe1e1fc38cff038ffff871e7c39e1e1fc38cfffffe3c7871e7c39e1e1fc38c1ce06fffffffff33599997ffff1ce06ffb7fff9400000000000000000fc499926800000000cc9500000000000000cca66668cc95fffffe3f7e7df7fffffffff3ee
  | 2, 15 => 0xff038ffff871e400000000000000000fc07ffe000019998333601c000ffb00000333400003fffaffe06fffffff97fffffff7ffff00000fc0000000000000000000000001c3878e18000000003c73fffffffffffffffff99997fffffffffffffffffff3df9f9ff3ee
  | 3, 0 => 0xffe0603b666d97fff99997336aff000e3c000003ffe00003c38cfffffe3ff871fffffe1e1fc38fe0fffe3c7fffffc39fffffc38cfffffffffffffffffffffffff000000000000000000000000000ffe06fffe66d94000000000000ff000fc0000003ffe00003fff0
  | 3, 1 => 0xe31f9004800068cca000080005fffffffb7fff97fffffffffffafffff000000003c39e1e1c0000ffffffffffffff335ffff7fffaffe06000000003fff999940000fffffffff871e7ffffffffffffffffffffe66d97ffffffffffff000000000000003c61e1e03c73
  | 3, 2 => 0xfffffffffffe03fffffffffffffffff03fe66dfffff9999f336f001f9000199268000666680000ff00003b000003ffe00003336affffffffffffffffffffff336afffffffffffffffffe1e1fffff00000fc0666c0000199983fff0ff038000000003fffe1e1c0000
  | 3, 3 => 0xfffff0000000033359999400001ce06ffb7fff9733599997336afffff03b666d9733599997336affffffffffffffffffffffffffffe3effffe7df7ffff9f9fffffff000fff80000333400003336aff000fc07ffe03ffffffe3fff0ff000000000000000000000000
  | 3, 4 => 0xffe06fffe66d9733599997336affffffffffffffffffffffc38cffffffffffffffffffffe3fffffffffe3c7871e400000000000000000000000000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x924a5900555a0155ffffe155b07dfde6ffffedffff5ff99fff6ffffffffffffffeaa15555eaa4ff6000920000003d7eaaaa155b0924a5fd27ffe0155ffffe3fff049fd048dff81fbfc1fe01bfc0f3ce0e27b666d9733599997336afffffffffffffeaa15555eaa4f
  | 0, 1 => 0xe427ae3c7871e7c39e1e1fc38cf66ff920555b47d7fffffd55b0ff900fffaaa4baaa000002aa4fff900fffaaa4bbffeaaaa3fffff66ff920555b468215555c0000f66ff920555b47d7fffffd55b0ff900fffaaa4bbffeaaaa3fffff66ffff27fff47d7fffffffff0
  | 0, 2 => 0x3ce0e27b666d9622111116224a924a5fd27ffe0155ffffe3fff0fffff920555b46aa15555c0000ff900920000003ffeaaaa155b0924a5fd27ffe0155ffffe3fff0fffffffffffffeaa15555eaa4f000006dfaaa4b955eaaaa3ffffff900fffaaa4bbffeaaaa3ffff
  | 0, 3 => 0x6dfaaa4b800000002aa4f1bd851c3878e183c61e1e03c733df0e27be66d9f3b599997336bff900fffaaa4bbffeaaaa3ffff0000000000000155eaaaa155b0e427ae3c7871e7c39e1e1fc38c3ce0e27b666d9733599997336a006ff000555b440015555c0000
  | 0, 4 => 0xe427a820505147c39e1e1d41806db5a02d8001feaa00001c000ffffff920555b47fffffffd55b0f6000ffe2aa4a3d7eaaaa3fffcfffffffffffffeaa15555eaa4f3ca0a27b62659733589897336ae427a820505147c39e1e1d41803ce0e272666d07335999973360
  | 0, 5 => 0xe427a8205051468214141c0000924a590dd55ab955ffffe155bf924a5fd27ffe01419f5f43ebc0ffffffffffffffffffffffffff3460e272666d071359999733603460e27a666d87135999973368099006dfaaa4b828000002aa4ffffff920555b47fffffffd55b0
  | 0, 6 => 0xf66ff920555b47d7fffffd55b0dbff5d8dffdbfaa815555aa80fc31f1d84999268cca66668cc95924a5b52777e0155ffffe377f0e427ae3c7871e7c39e1e1fc38c49fd048dff81fbfdffeabbfdbf6db5a6ffaaa5feaa00001eaa4fe427ae30787147c39e1e1fc380
  | 0, 7 => 0x6db5a02d8001ffffeaaabd55bf3ce0e27b666d9733599997336a3460e27a666d87135999973368924a5fd27ffe0000155542aa40ff900fffaaa4baaa000002aa4f7dfde6ffffedfeaa15511eaa4fff900fffaaa4bbffeaaaa3fffff66ffffe7fffe68215555eaa4c
  | 0, 8 => 0xfffff920555b47fffffffd55b0924a5fd27ffe0155ffffe3fff0e427ae3c7871e7c39e1e1fc38cc31f1d84999268880444488805000006dfaaa4b955eaaaa3ffff3ce0e27a666d87335999973368ff900fffaaa4bbffeaaaa3ffff3ce0e27b666d9777fbbbb777fa
  | 0, 9 => 0x3ce0e27b666d9733599997336ae427ae3c7871e68214141e820cf66ffff27fff47c39f5f5febc03ce0e27b666d9733599997336a099006dfaaa4b828000002aa4ffffffffffffffffffffffffffff627aff27af547d7febebffff0006ff6dffffffc0015555eaa4f
  | 0, 10 => 0xff900920000003ffeaaaa155b03ce0e27b666d9622111116224adbff5d8dffdbfbfdfffffbfdbff66ff920555b47d7fffffd55b03ce0e27b666d9733599997336a3ce0e27b666d9723191917234af66ffffe7fffe7d7fffffffffce427ae3c7871e7c39e1e1fc38c
  | 0, 11 => 0x92020fd27af40155febea3fff0ffda5ffffffebbffffffe3ffff92000fd22aa40155eaaaa3fff0beeafb7b777f9777fffff777fae427ae3c7871e68214141e820c0990000d8000b828000000000ff66ff920555b47d7fffffd55b0ffffffffffffffffffffffffff
  | 0, 12 => 0x6ff000555b440015555c0000006ff6dffffffc0015555eaa4f0000000000000155eaaaa155b0ffda5ffffffebaaa155542aa4f924a5fd27ffe0000155542aa403ce0e27b666d9733599997336a006ff000555b4555fffffd55b0fffffffffffffeaa15555eaa4f
  | 0, 13 => 0xfffffffffffffffffffffffffffffff920555b46aa15555c0000fffffffffffffffffffffffffff66ffff27fff468215555eaa406dda502dd55abaaa155540000ffffff920555b47fffffffd55b03ce0e27b666d9733599997336afffff920555b47fffffffd55b0
  | 0, 14 => 0x6dfaaa4b800000002aa4f49fd048dff81fbfdffeabbfdbf006ff000555b4555fffffd55b0f66ffffe7fffe7d7fffffffffc3ce0e27b666d9733599997336a6db5a6f22aa546aa00001eaa40c20f1d84199260c4a66668cc949225afd22aa54555eaaabffff0
  | 0, 15 => 0x1bd851c3878e183841c1c03863ffffffffffffffeb9f5f5febcffff0efffeeedbffffbbbb7fffff66fff3c7d7be7d7ffffffd7bcffb5afffaaa5ffffeaaabfffff6d90002d8000baaa000000000f09900001800018280000000003ffffffffffffffffffffffffff
  | 1, 0 => 0x1bd851c3878e182801414028431bd851c3878e183c61e1e03c73fffff921d55b5ffffffffd55b3e427aefffaf5ffc39e1e1febcfe46ffe3c7d7be7c39f5f5fc38cfffffff27fff47fffffffffff0fffff920555b47fffffffd55b0e427ae3c7871e7831c1c1f830c
  | 1, 1 => 0x6de2aa4a000000002aa4ce427aefffaf5ffc39e1e1febcf924a5fd27ffe0155ffffe3fff0e427ae3c7871e7c39e1e1fc38cf627affe7af5e7d7febebffffcffffffffffffffffffffffffffe427ae3c7871e7d7febebfd7bcffffffffffffffbb5ddddfbb6f
  | 1, 2 => 0xf66ffffe7fffe7d7fffffffffc6425a02c0001e68200001c000cfffffffffffffeaa15555eaa4f3ff8f37b676f973f79f9f7377a1bd85100050a003c61e1e01430e427ae3c7871e7d7febebfd7bcf66fffffffffffd7ffffffffff49ff548dffdbfbfc1ff55bfc0f
  | 1, 3 => 0xfffff920555b47fffffffd55b06425a02c0001e68200001c000ce425ae3c2821e7c38a0a1fc38c6dfff02dd55bfeaa15555c000fffffffffffffffffffffffffff6db5a02d8001feaa00001c000f3ceaf27b777f97335dddd7336affb7affffaf5fffffebebfffff
  | 1, 4 => 0x3ce0e27b666d9777fbbbb777fae427a820505147c39e1e1d4180e427aefffaf5fe8214141eaa4fe427aa387071c7c39e1e1f4388beeafb7b777f9777fffff777fafeeff920555b47f7fffffd55b0924a5fd27ffe0155ffffe3fff049fd048dff81fbfdffeabbfdbf
  | 1, 5 => 0x6db5a02d8001feaa00001c000ff66ffb7a777fc7d7ffffff77f809900001800018280000000003e427aebcf8f1efc39e1e1fcb8dfffffffffffffffffffffffffffffff920555b47fffffffd55b0f66ffffe7fffe7c39f5f5febccc3170d84989068cca62628cc95
  | 1, 6 => 0xc31f1d80199240cca66668cc90f66fff7e7f7fe7d7fffffff7fcffda5ffffffebbffffffe3ffffe427ae3c7871e7d7febebfd7bc00000000000000000000000000e427a820505147d7febebd55b0e427aefe7af5e7c39e1e1febccf66ffffe7fffe7d7fffffffffc
  | 1, 7 => 0xbeeafffb7fff9777fffff7fffaf66ffffe7fffe7d7fffffffffc6db5a4ad8881feaa00001c880ff627affe7af5e7d7febebffffce427ae3c7871e7c39e1e1fc38c3ce0e27b666d9622111116224a09d85001850a18280141400003c31f1d84999268cca66668cc95
  | 1, 8 => 0xdbff5fdffffffbfdfffffbffffe427a820505147d7febebd55b0e427ae3c7871e7d7febebfd7bc3ce0e27b666d9733599997336a9bda5fd3fffe197dffffe3fff3f66fff3c7d7be7c39f5f5fc38c000006dfaaa4b800000002aa4f924a5fd27ffe0155ffffe3fff0
  | 1, 9 => 0xfffff920555b47fffffffd55b0006ff000555b440015555c0000ffffffffffffffffffffffffffe427ae3df871ffc39e1e1fc38fff900fffaaa4bbffeaaaa3ffff2420a27b62659703181817234aff900fffaaa4bbffeaaaa3ffff000006dfaaa4b800000002aa4f
  | 1, 10 => 0xe427a820505147c39e1e1d41803ca0a27b22259733488897336afeeffb7b777fd7f7ffffff77fafffffb7b777fd7ffffffff77fabeeaf920555b0777fffff555b07dfde6ffffedfffffffbbfffff3ce0e27b666d9777fbbbb777fafffff92dd55bfffffffffd55bf
  | 1, 11 => 0xbeeafb7b777f97335dddd7336af66ffffe7fffe7d7fffffffffce427aefffaf5fe8214141eaa4fffffffffffffffffffffffffff3ce0e27b666d9777fbbbb777fae427aefffaf5ffd7febebfffffff900fffaaa4bbffeaaaa3ffffffffffffffffffffffffffffff
  | 1, 12 => 0x3ce0e27b666d9622111116224aff900fffaaa4bbffeaaaa3ffffe427ae3c7871e7c39e1e1fc38c926fffd27fff4555fffffffff0004a5000555a000015554000003460e27a666d8602111116224849fd048dff81fbfdffeabbfdbfc31f1d84999268c8864648c885
  | 1, 13 => 0xfeefffff7ffff7f7fffffffffef66ffffe7fffe7d7fffffffffcffffffffffffffffffffffffff006ff000555b440015555c00003ce0e27b666d9733599997336a924a5fd27ffe0155ffffe3fff000000000000000000000000000e427ae3c7871e68214141e820c
  | 1, 14 => 0xdbfd0d8dff81fbfdffeabbfdbf1bd851c3878e183c61e1e03c73f66fff3c7d7be7d7ffffffd7bcfffff920555b47fffffffd55b0fffffff27fff47fffffffffff0c31f1d84999268cca66668cc956db5a02d8001feaa00001c000ff66ffffe7fffe7935ddddfbb6c
  | 1, 15 => 0xffda5ffffffebbffffffe3fffff627a920505147d7febebd55b0ffffffffffffffffffffffffffffda5920555a03ffffffe155b0beeafb7b777f9622155556224a1bd851c3878e183c61e1e03c73fffffffe7fffe7fffffffffffc099000c3828418280000002843
  | 2, 0 => 0x6db5a02d8001ffffeaaabd55bffffffffffffffffffffffffffffffffffffffffeaa15555eaa4f924a5fd27ffe0155ffffe3fff0924a5fd6fffe2955ffffe3fff5099000018000183c60a0a01433ff900fffaaa4bbffeaaaa3ffff0000000000000155eaaaa155b0
  | 2, 1 => 0xf66ffffe7fffe7d7fffffffffcff900fffaaa4bbffeaaaa3ffff6db5a0290001d6aa00001c000af667effe7efde7d7ffbfbffffc49fd048dff81fbfc7fe0bbfc3fff900fffaaa4bbffeaaaa3ffff924a5f527f7e0155ffffe3f7f049fd048dff81fbfc1fe01bfc0f
  | 2, 2 => 0xf66fff3c7d7be68215555e820cf66ff920555b47c39f5f5d41801bd851c2078e003c61e1e03c70e427a820505147c39e1e1d418049fd048dff81fbfcbfe23bfc9f49fd048dff81fbfc1fe01bfc0fff900fffaaa4bbffeaaaa3ffff3420a27a626587135898973368
  | 2, 3 => 0x6d22aa40000000002aa40fffffff27fff46aa15555eaa40924a5fd27ffe0155ffffe3fff02400a272002404020000040240ffda5ffffffebbffffffe3ffff09900000000000280000000000924a5fd27ffe0155ffffe3fff0000006dfaaa4b800000002aa4f
  | 2, 4 => 0xe427ae3c7871e68214141e820cfffff920555b47fffffffd55b0fffffffffffffeaa15555eaa4f6db5a02d8001feaa00001c000fe427ae3c7871e7c7be3e3fc79c0025a0000001440000001c0000fffffffffffffeaa15555eaa4f000006dfaaa4b800000002aa4f
  | 2, 5 => 0xfffff920555b47fffffffd55b0e427ae3c7871e68214141e820c099000018000197deaaaa155b3fffff920555b47fffffffd55b0924a5fd27ffe0155ffffe3fff00000000000000155eaaaa155b0e427aefffaf5ffc39e1e1febcf924a5fd27ffe0155ffffe3fff0
  | 2, 6 => 0xc31f1d84999268cca66668cc9541150484888068880000088805f627affe7af5e7c39e1e1febcc3ce0e27b666d9733599997336af627af3c7871e7d7febebfd7bc3ce0e27b666d973779b9b7377afffffff27fff47fffffffffff0924a5fd27ffe0155ffffe3fff0
  | 2, 7 => 0xbee0eb7b666d9777fbbbb777fa6db5a02d8001feaa00001c000fe427ae3c7871e7c39e1e1fc38cdbff5d8dffdbfbfc1ff55bfc0ff627affe7af5e68214141eaa4c924a5fd27ffe0155ffffe3fff03460e27a666d8703191917234849fd048dff81fbfc1fe01bfc0f
  | 2, 8 => 0x6db5a02d8001feaa00001c000f924a5f107d7a0155ffffe3d7b02427a2387071c7031c1c1f0308924a5fd27ffe0155ffffe3fff09bda5fd27ffe017dffffe3fff0ffda5ffffffebbffffffe3ffff1bd85143070e103c61e1e03472fffffffffffffeaa15555eaa4f
  | 2, 9 => 0x6ff000555b440015555c0000924a5fd27ffe0155ffffe3fff06425a23c6061e78318181f030c3ce0e27b666d9733599997336a49fd048dff81fbfc1fe01bfc0f1bd851c3878e183c61e1e03c73fffffff27fff47fffffffffff0924a5fd27ffe0155ffffe3fff0
  | 2, 10 => 0x3ce0e27b666d9622111116224a6db5a020000146aa00001c0000fffffffffffffeaa15555eaa4f006ff000555b440015555c00006db5a02d8001feaa00001c000fe427a82c5051e7c39e1e1d418c000000000000000000000000000000000d8000b800000000000f
  | 2, 11 => 0x924a5fdffffeb955ffffe3fffff66ffffe7fffe7d3dfdfdffbecfce7ee7f7e7df7f3df9f9ff3eef66ffffe7fffe7d7fffffffffc000006dfaaa4b800000002aa4f099000018000182800000000030000000000000155eaaaa155b01bd85100050a00280141400000
  | 2, 12 => 0xffffff3c7d7be7ffffffffd7bcfffff920555b47fffffffd55b00000000000000155eaaaa155b03ce8f27b676f973359d9d7336a00000000000000000000000000c31f1d84999268cca66668cc95ffffffffffffffffffffffffff3ce0e27fe66dbf33599997336f
  | 2, 13 => 0xff900fffaaa4bbeb8a0a03ebcffffffb7b777fd6aa15555e224abee0effb6eed9777fbbbb7fffa00485000050a000001414000003ceff27b777fd7335ddddf336a49fd548dff8bfbfc1fe15bfc0ffffffffffffffeaa15555eaa4f006ff000555b440015555c0000
  | 2, 14 => 0xffb7af3c7871e7fffebebfd7bcffb7affffaf5ffeb9e1e1febcfffffff3c7d7be7eb9f5f5fc38c3ce0e6ffeeedbf33599997bb6fbeeafffb7fff9622155556aa4a000004848880280000000088050000000000000044a222204490ffffff7f7f7ff7fffffffff7fe
  | 2, 15 => 0xffb7affffaf5feaa14141eaa4f924a5fd27ffe01115dddc3bb60be800ffb2aa49377eaaaa3fffafffaffffffffbffffffff7ffff92000fd22aa40000000002aa40000000c3828418000000002843fffffffffffffffffffffffffffffffffffffffffbdfdfdffbef
  | 3, 0 => 0xfff0eb7b666d97fffbbbb777faff900f3c2820a3ffeaaaa3d7bcedb7ae3df871ffeb9e1e1fc38fe46ffe3c7d7be7c39f5f5fc38cffffffffffffffffffffffffff9200090000000155eaaaa155b0fff0efffeeedbeaa111116aa4fff900ff22aa403ffeaaaa3fff0
  | 3, 1 => 0x41150004800068880000080005fffffffb7fffd7fffffffffffafffff920555b47eb9f5f5d4180fffffffffffffffffffffffffffff0e920444907fffbbbb555b0ffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000001460a0a01430
  | 3, 2 => 0xffffffffffffffffffffffffff7df5e27fe66dffbb59999f336f000f1000111240000444480000ff900b7b222493ffeaaaa377faffffffffffffffffffffffffffffffffffffffffffffffffffff92404fd26eec0155fbbba3fff0ffb7a920505147fffebebd55b0
  | 3, 3 => 0xfffff920555b47bb5ddddd1120beeafffb7fff97335dddd7bb6afffffb7b777fd7bb5ddddf336afffffffffffffffffffffffffffff7effffefdffffffbfbfffffff900fffaaa4bbbb488883bb6fffda5ff27ffe03ffffffe3fff0ff900920000002aa0000000000
  | 3, 4 => 0xfff0efffeeedbfbb599997bb6fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3c7d7be6aa15555e820c924a5900555a00001555400000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 421 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 421 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 421 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 421 then wireAt i else 0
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
  | 5 => 2
  | 6 => 96
  | 7 => 670
  | 8 => 571
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdcb608bc7253414a
  | 6, 0 => 0xaa9c4fc7a840591c9f197dcc9ec6624b9d1cc0c39b5d29f39a9b5d9b98fab0dd97652a6596ff7b0c96d307c08a9c869085002f4980fef78a805a8623756cf26370acc0316f9118e16f1c74b16ba3eadd6a8c251a6a2d22416a11dce467d056d0628b6c5f5f3d528a579dba5d55c0c4935467872751adb1674f30967e4d9787324cf296e64abc29ab45ccd73b43ce4039407be86c3f4140cb3e01544c3d0f431c3cc953333c0758fa333d6f5730073c212dfdebf52c68667524d2b3921f8dc9211de420361ca01d261b363e011a720fe116f179511393cb591311c14c11cc76e70eb00e290ae3fd4c0807a234077ac4f407211aad04a43e4e00d09cfb0072688c
  | 6, 1 => 0xfe30f604fb2d7e1bf909b5bcf490ecd5f25d4c77f22a4755f1fa74d4f19eeec4efb29978ea4fc323e1cedac1ddbc72b7dc7051f5dc38ad68dbf7199cd5d3c0afd23b298ed19b5391cbf3b145cab14746c8350e0cc5d1e4c3c56769fbc11ed75abb3352c6bb0c2a20b9e620d2b21a17efb1dfda3caefcd196ad2ac57fad0f8022
  | 7, 0 => 0x1a39ebfb1931313f19011df918f85fc118780cfb17bf34b417756428175f864b175808f016d9da46166030cc165ad6cc15c963171557faf41524509814eff6b113cca60e13a619721269369b12344f2212244500120d0f3e114521371100ace410c2f5050ffd77280f5ad0bb0e57d3860e18e35e0e150fb00de4d43d0cd582ae0b5267ab0af6d4f80ae507220ac65b250a35e04f0998f67109928d3a0975d7d209717e6809380fd4090035de0868d31f07b3f6a507778738076ca8b506eb86ba06d3820c060df97304bc78390484cc9b045ad592044817e3039d8bc8037b898702dd727602d6b59702c625c80285c8da0150beaa010f314d00ddacaa00d09cfb
  | 7, 1 => 0x3096061d304fadc82fce003c2f4f3ae72f3496002f2ce4cc2e44bd4a2d7556fd2d3aff422cc663a72cb24ee02c6d3d172b9b32122b7899f42b6ded562b6264c42b33cd122ae9ebb22a9d14172a97ccdf2a71b0ff29b9032429aa786a296ceded2930187f28e7344628a985ec283e12892822d25f27e6ad5c277030e427568a0e272670ce26cf67d326bde4b625fbf88525c1039625b09a14259602d1251ff9a023f4142323daaaca233bb5892316509722776461226f8be6222cbc9921b89a8621811b9d20f3be7620e5525020d7c669209172371ffdbfd21ff036351fc528921f5c86281e9c7e4d1e4bb9171cadccc41c0f84c21ae84c021a8ed1bd1a4084d8
  | 7, 2 => 0x4e0ac3704d5727714d51e2714d3882744cafc42b4c83a5fa4bdc2bbb4b5f02b54af18d1d496f4bf4492d725748eba98648d1af47488aaf3a487a7262484b38dc4842a79c4841fa03463b88924598f8e744f1bd3d449cab7f445e0ad843d9593543ce403943865724428bfec14263e6ac41d1236f4128b85840b38b234062af3140383abf3f04cb973dc4c6ca3da1925e3d6d39193d58aac73bbfd1513b869eb03b6b59533abf5c35395041b7390150a338d819b037a9b3b8377e35a036c2c61036b585e2369c324d357ec4563525da10347febe2347ab70e33a2557d33a14aa8332ccb8f330fd5ca32b0d2f13293c93d327dfa053104722e30cc821c30be6335
  | 7, 3 => 0x6730136c66fc8cd366c431b2668c1d8966552c5b662b61906627726264e7d4c5642f99e063e0daa362c2cbd06261d50e6236c44d61e7721761cd841f61072352602730d05ff72cc25fd6473d5e21f32a5e0842b65de5ef405dd98a345d3e28165d3864b65d378f395d2738d75cbea7345c9683485c19f3645c09febe5bd7019d5bc1c96e5bac8a5f5b5bdba75b4549cd5b2597be5a1bef2859f5a74758b753e75821f3d6580195ae577cac46566cd1dc563cbfc755cf12405566d9d954aff8ce5442c47553fe502253f4d42853c3432c53ab03fa53877f18537e628e533d8a4952e892b351b27c0b4fce385c4f9572af4f7e7cf44f794c924f475a144f315584
  | 7, 4 => 0x85325e868507db2c841b593183fc51d983bdb7d783b3d109835d25dd82efcd1082c7909582bc655a82b9ab5582688dbc817ed1338159c9f080c26a088096d1e380564e057f34ac6f7f16c98d7eda0b387ebd748f7e36f1407e0e72a97dd0fff87c7c8b577c4de4f57b4e07a07aa53a517aa2ea4378c5d11c787d85aa780b4f00769cd14174d787c874c24d2f746f14e672b66a12725c1e62720bcf6a720aae977199e6aa702ab3f26fe18a426fb99b076f307cc56ea2cc196e3170506e1c139a6de78ef06ceafa406ca2f2a26c8448876be9d66b6bb9b00a6b35032c6b34f9f16af397156a9dabb86a9486996a77f3216a24140c6889e073679e92206770f194
  | 7, 5 => 0x9cbc98229c8253ef9c6c5b109c115c8e9b78c7539aff38ec9a9a9c9d9a3a2cdd993a63059922983598d5e95c98d142879876011e97ad9c0c9745669a96dbb83896908a20966c1a709606b4f095d69e2595aa9881957cf3de946ee2fd943f0d8693cb9c5e937ccbb89303171f92cbdb9a92581d0291748ace9113a2ba910866ae90bc028e8ff1716e8fe92bad8f212ce38f0d1f5a8ec5d16a8e6aeefe8e1b7a948df3f5888deb1aab8db185918da15e9c8d31ab898d2c90848cc75b0d8b09eb378afb01f28a9398608a87e8498a6c67b38a344baf89a81592896d434e88e82bac87ef607b87658eed875bae1686f378b486a6bff68647bd1d85ab29b38536f97a
  | 7, 6 => 0xb5ece8e1b5c738d6b5a40fa5b567d13fb5582c3eb4cd11d0b4b13997b47ea17ab3a760c3b398956eb34a013ab3116145b2df2d80b2de4f3db2d3af00b2b73e45b1d6f7a8b1a32fb5b17be717afe89d7eafa095e0af473628aee8334faedc33f9ada54cd5acf5c393ac52b293ac482b2eab4ccaeba9c1d4f0a9430d46a93de178a7501816a6daaecca6b7216ca67bea5ba5b70c88a5a23351a54d5282a51f38f4a4cde5cda4cb275da398e6b4a2d7f20ba2d128c4a294f7bea28cf627a2349ef6a16d9a7da144e972a11191f4a10f0647a03607f4a00a0aa49f8d98769f0c4dd99f07a1fc9ec6624b9e17f4859dede79d9d1992669cfce74e9cea299f9cde526c
  | 7, 7 => 0xc7f931bac7dde41ec7adb006c799ca83c7383d11c6ebced0c694e9fcc65ac91bc61e73d1c5d810bac5ba0898c57678aac5687563c56630fac53766f3c4a1cf13c45af3f8c3ede37cc3de79fcc3418c63c1b2fdc6c1894602c1816788c16ce0f6c15d3254c14a74a5c07bc497c05b6139bfd91259bf9a88d3bebb03bdbe631552be3c2c7cbe3316a8bdb64b1ebd6609febd0f724abcf6d852bc7cbc86bc59c526bc1792bdbbf9b445bbc3745abbb86253bb3418a8bb119da2bb08f23ebac6fd98ba5aac42ba0ae387b9b1511cb966b376b9375b9fb8cf2e03b8364a28b7ae08a2b7a087e6b777c4cfb7599c14b754e947b72bcdb7b71603e4b678c9cab5f12616
  | 7, 8 => 0xe01c9ac7e018ad59e0183b01df71e8a8debaf748de6f68a2dda7b50cdd8c6fafdd1950dedc7051f5dc3d052adc2f9540dc203b73dc1e7956dbef145fdb8828b0db2e107ddb126aabda970990da925f1dda208f12d969bdaed9541a87d7607f91d74fbb92d6dac6d3d6037abbd600bbaed600ba5dd5dd21aed515bb5fd4f9c91cd4a27a0dd428b06cd3628d8ed168923cd0f9b3c2d0af28cfd0a87634d020475ccffe75a4cfb91ec9cf64d7cccf57979ecf1008b0cefcf6b9ced7c19dce143b7dcd9d19fccd3d5fe9cc700e40cc5d2d7dcc446739cb48f4f9cb176c72cacf588dca63322bc99f36c0c994b0ecc9544dabc945605bc8c84686c871f6cbc854c46d
  | 7, 9 => 0xf68800fcf6819ca5f5e039d2f55246cef4df953bf494a606f4809262f47418e3f3cf99bdf3c522d2f3b7e2a4f383f695f3643e79f323f456f2a33805f1ee5b8bf1e5d68df1558e16f0af8180f0a4b23fef3c85c6eefdf988ee1c3b25ee0f2c2aee08eb95edb5ee6decfb6a2aeca061deec1a5c24ebc656c8eb7388ebeb6727f9ead661aceab87239ea86bbddea6f674aea4dbb54e9f35729e9c8c069e8eb90d0e8d49d57e8b96856e7f9ecdfe7759e87e75ca57ce6d02b6de67c1493e603d098e5e99108e4d7559fe40ca985e3d9d697e3d48edae2c36058e2997e16e2225662e1d7d1d1e193e6c9e13de105e13c4d92e13c0a65e0f0d7fce0dd078ce02ea024
  | 7, 10 => 0xffed5e5cffdf9f6aff8e5b83ff49b02fff089962fd9364acfd3b8b21fd0dbf9cfd0886c5fcd99326fc38c45cfbccd141fbb3eaeffba17b77fb8547f4fb7b65c8fb64dd8cfb003052faa06856f9ff19d6f928661ef8e7fe4bf88b93dff88a04c2f888fb72f86db615f8534844f7aedcd5f6bc8ae0f6a6a6fd
  | 8, 0 => 0x194af0fa190c087617beeb92166078f4165c071915ecdf7b1526407d143b447a13a6229013741cbf136fccfe136e7e031363b45d13172ba71207000811f56dd8113370610ff72b020fc3b1df0f5b4b4d0f3fa5900f0eb80d0e5a47ce0e5087eb0dcb36fc0d35e4690cd5cba30c773f860c5d09e50c3965cf0c0d30c80bfe0a830a944c7d0a7b81a90a39349c0a2c156509d68ccf09b19a35092d7b5908ff991c08f35af2089092cb084ce4640833f081082f42f207db97c807c4f17b06f85203069910f8068a0226068504fc0681adb4060e483705dedabf053879fc04f8aa72048b09aa040b579703b7b653033360f902364b0c011ae94c00e34df100274461
  | 8, 1 => 0x38e1339038b5980338066d96378e462f375cae6737599ab236b8da2f36703f8936650291360eea82360b263135fd664935758c3a3415ef49330fd5ca32b0d2f1316d48f4313616a92f6adf782ee480802eada9342e4d59812dc2dfc42dbc729b2d8ab2772d85324f2c76797b2b6276682ae1f8ba2a709c1529c14690292cd5a028c7ba93286ba29d281f543527b71d742788a41f26e82b01254a64ef24ebbc0224582c8423d66c0123ba19b02386ef392337f35b22a83ace2227758f212b630320d53b2f209f67771fdcceb81f521a9e1ee09f861e4504de1e1f0c7f1ceb37d71cca14431c4f9d401b23c1681aea0a4d1ab270b81a69146e1a3c9bce19cec221
  | 8, 2 => 0x53f2a6e153a138d55398c6f25320374052f4ce4052c743405146eedb50a4bc874fd860234f47666b4f23b3f54ddd2f934d1f0d0a4c976bcf4c197ce34beff0934bc1e32f4b8cf7014a558d764982a83a487a726248729a874732c7a14674aa7a46710d20465611ed462e36a1460f732745c4a49d458bae09455186bb454ab35b451c491b44fac76444bce07c443d19be4340ea8c43007ac4426ce24241a5e610416d3a76416b83fa4127055140bb7374404f1c0b404bf1993ff68f7c3f96d4a93ef803273ebff62d3e95daab3d79f0be3d64d1663d5b38783d4653de3d421e443c5a87423ac0c3fa3a5d6d8d3a4adc8f39b58883393070e1392c4c5d38fa1ff6
  | 8, 3 => 0x6fefbffa6fed42076fe334a96e6019a66e1c139a6deb298d6ddf9bf86dbc6b376db13d6a6ce1db266bdfc9916ba5f3e66ba28d866b6945db6acc2b266ab65cf36aad1ab5696c7d4d68f2e2c1687be4eb6820446d67fd978d679d2e7c670c27f966c3c2166684927765a07173658d4dec6589e6d0653f837665386bc5650d018564ea79b163e0daa3632cf89862e4a82462df2e226256236e61cbcfb861aab76f615fcb71611f4c9560e2837260b4fdac5fe8db155faa0f485f0070025e76f40d5d9313835d5a6afc5c09abb45b4549cd5b104e755aec5f875abc8ed05a5db14f5a04d7e25985c237586cdc5d5843cc1457fb0ff157071c3855ca6f1f547a381d
  | 8, 4 => 0x87d44ae6878bfb77873e4523873abcfc86ca8c49866a8faf863e8dca85096e75848e7339847d64f584515c62843c13038269d1828245fc6c8162dfe380f86743800163fe7fe33ba27fd0a08c7f4caa8d7f3218677ee8f9c37eb1fcf27e6dab6a7e66cd0b7e5546467e439ce07e22d36f7df89e587dbe67387cd1c3137c5139427c35fc257b4f81ea7b34b1e67b0689127b0410d47a7d51517a73dcc5796de2c778cb407b789c2ad6781bbe8877f911f877d54625778082467703944876f5200b769239d87610422375ae762f75835276744b2fc67433b9e773f5bfea72ddcc4d726882b6723112c271d18b37716e180b70c409cc709f29e0700d6a296ff842d2
  | 8, 5 => 0xa8249728a7d6ccb2a7b45779a7451c10a6c36e48a4c972f6a4bc5e18a34944c9a2dc573ea2b5914ca250b03aa1227608a0580e3a9fdffdca9f9d36f59f665d639f1e214a9f0c4dd99eb0b8559e6b37349e57715f9e2ebeaa9d99e6009d7dd3be9d5b548d9d4346a79c35912b9af4a6149a2e810c9a1f044199e605dd980b9786973e1753971576b396f806e596d0746a9676bde99631d63d95a5e4029501a085946db52f93ed392e92e0a5cc92b76c1d920cf37f90bdf752904481bd90063eec8fac9e2b8f2c762c8e6174548e2a5d028dbb17a38d6ad0bf8d6196138c564a1f8bd5dd3d8b240d1c8af699a08abc432d8a31c07589e55ab8891d8b7388895147
  | 8, 6 => 0xccf611f9ccaea0ebcbf8a2e1cb4cccc0cacc134fcaa8a944c9c2ec3ac88e04d1c7b2b977c665ab70c5abd254c541960cc4fea445c401c7bcc3fbbc62c3de79fcc3951c46c31a71ffc2838668c24a4dcbc1c961a3c1a17268c18d666cc188a4c0c11ea7c2c01f313fbf932072bf604b5fbf203be4bf043721be9151c1bd29a123bcfa3e40bceb6dddbc493651baf6b536ba7e2584b94a71c2b893fc46b7f3667ab78bf1b0b6e81122b64c94f2b38388a0b2eae545b288bb04b1c03c6db0ba412eafe6373aafb0ccd5aec60e88ae42d19aadeac070adb40031ad2b887fac0707d9ac03c689abb93d63ab31a285aae6729ea9dcb0daa89c5e09a87d0737a854886d
  | 8, 7 => 0xe5b9d19ce5b3348ae4fa4eb6e4f1973be4491768e2b31bb3e2a438f4e2699555e1daa23be15a8946e11b01c6e052c65fdf752a01df333469ded08536dd4e61d9dcdb46dbdbadbba2db9cc1d4db22e5a3da67937eda3bba91d9ce1a0cd980a4dad94d664ed92f797bd909a4cbd8a178c2d8a058a1d886ad6cd7cb2525d7a55292d76b586dd744e4e4d70629ebd6d9413cd58cc4afd56e1b5dd544fd3ed4faffb6d4a43cbbd49761c3d3c2bc15d3c19d67d3770f2dd303e22ad2ef6187d2ef3c3dd2cc32a8d2353266d22a196ad20732cdd157a9bfd0a58c92d0a04b2cd08ef8b3d0198869cfa4eee7cfa4cb5dcf2bfc21ce21b05acd221a8ccd12eb77cd087d4b
  | 8, 8 => 0xff4ee851ff26a433fdcbb131fdae81a5fc566e63fc481500fbb7c077fb8c9ad2fb7f6cb6fb443382fa8ae9a3fa15893bf88aecd1f7e6f7f4f7cc7253f6b1a46cf5b7f4c5f589f083f50052a3f4ea3e47f4d53b27f4abbd70f4873ac1f3f7ad9df3e99500f3b5d1abf3481209f2d80fa1f2d2750bf2becd6af29d48ebf284aa95f2721ab8f1c13b9ff110d2ecf0ec9208f0cb414af0ca0198f07ed1b1ef56e089ef463ff4ee40ed3bed4cb68ced407379eb9a0147eb96dffce9ece1f0e9c11186e955a311e8518078e7ab06f8e7a23e5ee79942e3e7484ecae682d354e6666fb2e646e807e60659a2e5ca1755
  | 9, 0 => 0xfbb07c3ff98822def1b3c92fcd087d4bc9544dabb2f317faac905a35aa179779a4f402a5a31aba409222e77085e9baae7b9511f56992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe83f2081f1343d60ba2eaf1240227957f715d5932113753dcd11f2fca40ebf39420c51f0e9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x24ca10a6000046180214c00000f32842980000992505430000000841004040042194424c000007328429800010c6510d3000002c8c10a6000047085008c00004ab28429800011c2141430000238428146000065518214c00008e12a4a180001cc45514300003a84ca086000075181420c00008e1322a180001d54608530000000001882060072115450c00000f230429800001c6508530000300ca10a60000001182048040086a30429800000042100201003b28420860000470d5350c02404c9282a200421d426504400
  | 1 => 0x102440000001884348000000328031000000005855200000004a9284000000058028800000000000001000000000210200000000000020000118214800000532842980000000010810200230ca10a6000036580214c00008e10a0a98000002650853000022a8c10a60000600c5214c00002aa30429800019565085300003906a8286000036518214c000062a3042980000dd46085300002384292a6000076494150c00006aa3042980001d42141430000132842086000047085038c00008e1aa0a1800005565085300
  | 2 => 0xc0a1040000000c9320800000010a07100000000014010200000000142040000095038800000000009081000000281420000000070a840000000d503880000001322a10000000410122000000007024400000000605080000003108a900000004551420000000428044000000016054800000001407100000004340220000000010a840000000060388000000000000018000061416200000000001c20400000000484040000000000000000000016102000000b22a400000018045480000001b04a9000000061508200
  | 3 => 0xc42024000000188354800000010a4a90000000028122000000000210202000008535480000002306a9000000000016101000000b028400000000002840400001b2051000000021412200000004a8a8400000000604880000001aa2a10000000000811010000000004202000008502880000000242a10000000610d520000000c082c4000000016038800000021a05100000001649420000000050a8400000010405480000001aa6a10000000000141020000084208400000010d01880000000b2091000000045504200
  | 4 => 0x1014400000000201880000001b24290000000614c8200000000a81c40000000c5048800000022a071000000043504200000008c00c4000000055038800000000c051000000031485200000008c12a4000000016048800000013282100000000010010100000820284000000194214800000002c429000000060085200000000b21a400000001615080000003188a900000004100e20000000842284000000000038404000012a091000000042508200000000002c200000000005040400001aa09100000003140e200
  | 5 => 0x42a1a400000001a21480000000aa0a100000004345420000000c01aa4000000016410800000010a0a100000006005520000000c012a4000000054050800000020801100000004340e20000000628284000000194008800000020805100000004350c200000000a8244000000016008800000001c0a10000000420c8200000008a824400000008505480000000aa0910000000054542000000042a2a4000000016028800000022a2a1000000021455200000004a828400000001601880000001aa0a1000000004814200
  | 6 => 0xc221a4000000184254800000012a8210000000355042000000000100204000011500880000000aa01100000003140a20000000ca8144000000016254800000002c6a9000000025014200000008682840000000c5008800000032a09100000006508120000000ca90a400000009502880000001aa051000000025406200000006a80c400000000203880000002280a100000006010d20000000ca202400000009500880000001aa0110000000434122000000000180204000011505080000001282a100000006510d200
  | 7 => 0x1a8200000000031440000000000308000000000951000000000024200000000030440400000000a8800000000081100000000022a200000000041040000000006088000000000d5100000000001c2000000000150400000000001080000000010510000000000282000000000430400000000042880000000000a10000000ca2124000000085058800000002a05100000000540620000000c018a4000000058054800000022a051000000045406200000002a8144000000016314800000032a071000000061115200
  | 8 => 0x808800000000094100000000019220000000001544000000000640800000000114100000000021220000000004204000000000868800000000041100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x200
  | 6, 0 => 0xc8602e030a0182c15050501a1309044041007838080d03030160a048200e06028100602
  | 6, 1 => 0x30184e26128881a060989046221085830180b080301f0305c3c02080741a1c09824361a
  | 6, 2 => 0x1184028101a8d04404198243c32018c4602f170b45811158185402118185218140882e1e
  | 7, 0 => 0x258d87239251249045239188a44218e48441200fc6e341f0f4723c1c8ec74391c8e06e36
  | 7, 1 => 0x2f914bc5d1b970b650248e47e472d164b0572b154a8372294ca451281109e36271346e4c
  | 7, 2 => 0x1d0dcde64371b4d86b229a8d236239a0b6671b9986e453294cc863310dc924924984c036
  | 7, 3 => 0x401fc927e359bc8a7d221f0727b1c9e8f278201dcec393a9d0c2731b1c88e372c97ce270
  | 7, 4 => 0x482391e4647174a08d46114ae8b241d11489441c0688743215086d1b0dd0682408d07253
  | 7, 5 => 0x309240c4723a653036030d892783c25c72964aa506c93328dca6361b0e5249124964c878
  | 7, 6 => 0x22240ec391ca7c6c522c1b4de824f124a87f291446e9d4e0e4c8904d8e4f27b1a0e53449
  | 7, 7 => 0x1caa522a8248d8f63853914c67b20a991c4952a91463b5118542362417c6e452c280e839
  | 7, 8 => 0x1a0d96249321dd604757a315cad561f8803a3ba5d2a642c8d072ab1c0dd54391d0dc8a39
  | 7, 9 => 0x430d970905b96d6c9337ad48aa22296d1e832e8e47236281151cb41c95cb636599ad649c
  | 7, 10 => 0x2c9d80cbb22125403922915648624a313e391b9c17437418dc929e32ae4a67b3b298708f
  | 7, 11 => 0x58310f05b1d9b48c374f2c504c31c1fcc839612c18270602fd7c341b154fc795eaf08861
  | 7, 12 => 0x498e49a493c31ce0a1632386c4a628e55c4824a087e36240e482393a238685b4f8f87a70
  | 7, 13 => 0x248e472b5658d194c91b9c872065711872ad2217870974aa41745b1c9648c5524a4472c8
  | 7, 14 => 0x1cb446e361bb40d4cf32018d636671a1385b33b00924966af91c381b9f06ecc569650c86
  | 7, 15 => 0x1b34c7c39250e490b62c9ad6a783e28868443b10472832d9c86e451f0f4dec01db488a6e
  | 7, 16 => 0x232347ea06b2c8aa8a1b925128822b55725b38249a84f423009ab65c8d9044553224924b
  | 7, 17 => 0x220d8a8683391488db248d87039588dc8eda490dc0c453c2c092066c914bcd83f281ae37
  | 7, 18 => 0x248e50c0649a0cf8e122b81be7b650dc0851393786c446e9b8c66b6e0d0ca37431ecd459
  | 7, 19 => 0x309146c764116514e81ba2510e7730e4b6e55d114ec843d9146ee42a38d20513cb889234
  | 7, 20 => 0x8c78491249e37248dd804524af88a3924914c64b2c915d6701c8e5d48c74b287247
  | 8, 0 => 0x1cbcc70ef22925e4ef1b8e472391c9146eef431d9e2f01b9146e3977bb88aed1c9646eec
  | 8, 1 => 0x763f5e6fc22a0c72fb7c911f4f976be120391cbdc6ef21ca19ec831cbb5ea7876bd07259
  | 8, 2 => 0x7b3b86e391cbbc8c37808e473001c915daf64196dfe907f1c1e4ec1b9e08a3777bed04f3
  | 8, 3 => 0x78a0df2391b99070fb220dd06f31bbcc6e833dbd5daf1778dc72f1810e4c8f2781190cfb
  | 8, 4 => 0x821146eff7f1149239383f47303798e48aef1bbd88a374111472ec1bbf08a391bbc604fb
  | 8, 5 => 0x790de0af37bbed0cf67bbb1e2372dbce00f176bd0e0f11c91872391cc0a0af977bd88aec
  | 8, 6 => 0x41114de441bbb1defd24a186e37763c5f6fd1bbedfa3941c11e6f31c8e5e247768e46e76
  | 8, 7 => 0x1cbd08af21cbd9e03724bb1e30779bb9db027f1d8e0371b9148a76794008a6f760de0c83
  | 8, 8 => 0x1ca0c8e377c8e48afb38111070581bce12591cbb106371cbd4730876bf5f6381b8e60c46
  | 8, 9 => 0x2d8e472ff1b8e5fc45788dc6eed22bb072471b8e48d043c42472397ebb20cef1bbf0f038
  | 8, 10 => 0x843f472371bbec7237830e4725b481bd0707483b46ef61c8e46e3741bc9ecf1418e5eaf6
  | 8, 11 => 0x378dc8efb78bbc8b0983bb0c8ec7dbcc72451c8e5ec45228dc88fb79bf606ec79114b283
  | 8, 12 => 0x80bcc8b0579bf5def476a0c6ef27a0e46e83761246e39844086efd3b3e072f679bb48878
  | 8, 13 => 0x1b914726f1bbf1ecfb1c96506641ca186e397b3c46f043c219deed1cbcc72391b915f6ec
  | 8, 14 => 0x833c06ef11b9650437483b5e4347941c6e831cbb5da3741bcc8af27c2088a76790dc72fd
  | 8, 15 => 0x763b1ee78791186e477ec0472461bc0df639799c1f65b7dc206eec383edf837763d9da82
  | 8, 16 => 0x809bc72391b8dcc8371c91472f27da0e0a471cbb5eeef78be1db017f8dc70397f425dcf6
  | 8, 17 => 0xe600fd2dbf9faf37da0c6e391cbb1f6903b20de639798ddfaed1bbbc6efd
  | 9, 0 => 0x228e48a39228dc8a39228dc8a451b9148a451b9148a391c9148a371b9148a45
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 166 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 166 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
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
private theorem z7_880 : ∀ i, 880 ≤ i → i < 888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 880 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 888 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432))))) (range_split (range_split (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)))) (range_split (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))) (range_split (range_split z7_784 (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))))))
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
private theorem z8_528 : ∀ i, 528 ≤ i → i < 533 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 528 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 533 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384))) (range_split (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)) (range_split (range_split z8_464 z8_480) (range_split z8_496 (range_split z8_512 z8_528))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 35 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 35 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340246016483813013541590453381798821888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [7, 15]⟩, ⟨.and, [16, 12]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110681__k11_aux

theorem PEqualNP.Outside.V_meta_110681__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340246016483813013541590453381798821888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340246016483813013541590453381798821888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110681__k11_aux.upper, PEqualNP.Outside.V_meta_110681__k11_aux.lower⟩
